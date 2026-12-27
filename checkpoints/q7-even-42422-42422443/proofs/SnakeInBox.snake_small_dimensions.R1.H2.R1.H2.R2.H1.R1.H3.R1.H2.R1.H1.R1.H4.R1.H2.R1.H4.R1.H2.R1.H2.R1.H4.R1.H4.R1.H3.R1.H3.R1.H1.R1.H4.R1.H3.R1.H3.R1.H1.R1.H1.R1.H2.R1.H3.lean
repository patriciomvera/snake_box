import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s40027 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309881) (lf 7969885230639977381902) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1144027563976278094) (lf 990906279847919676) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 1135002771931217966) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 1022405086275698708) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1384581) (lf 3391845) (lf 8560136008302017871892) (lf 1384581)) (node (lf 26941055082509) (lf 810742494416699420) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 7896125300132025040954) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 936838889090973732) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 102263641554972) (lf 7674692296060883664922) (lf 11879456911)) (node (lf 3959857203) (lf 117654455762972) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 1035940071327170636) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072821) (lf 1044959921273897028) (lf 2072821) (lf 2072821))) (node (node (lf 14563942553) (lf 918833288956182580) (lf 7231952429390097743908) (lf 14563942553)) (node (lf 33539064422427) (lf 963864884968865836) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348761) (lf 126451354222682) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260681) (lf 8560027917512914272268) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597573) (lf 3547567) (lf 990874391325884436) (lf 1597573)) (node (lf 11342766243) (lf 1135024762163740679) (lf 990900782826569796) (lf 11342766243)) (node (lf 118210990497987) (lf 837768492777685044) (lf 118210990497987) (lf 118210990497987)) (node (lf 7047274537) (lf 1022407285433204758) (lf 7047274537) (lf 7047274537))) (node (node (lf 11476770955) (lf 3375473) (lf 990876590483390486) (lf 11476770955)) (node (lf 103915728511117) (lf 963865983540641820) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 8265105217603160948794) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 124809335062566) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 9060515868) (lf 990882088712699936) (lf 12013707411)) (node (lf 33538930286629) (lf 126450683117596) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1008919572671840334) (lf 14430134419) (lf 14430134419)) (node (lf 7852597337) (lf 5460875833932270125068) (lf 7852597337) (lf 7852597337))) (node (node (lf 33537319477275) (lf 1144013270325116980) (lf 6789194543922755797030) (lf 33537319477275)) (node (lf 33539064504349) (lf 1135001672419672108) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980386013) (lf 126451354222692) (lf 16980386013) (lf 16980386013)) (node (lf 3195157) (lf 936825693676224524) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3490125) (lf 720657308400746516) (lf 565253)) (node (lf 3825606697) (lf 138547391594586) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 927840485996347444) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 846761398985261082) (lf 909411) (lf 909411))) (node (node (lf 112711552835723) (lf 3449251) (lf 7969822184643240591382) (lf 112711552835723)) (node (lf 34637904994319) (lf 98963563118620) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945487) (lf 9371954898024021098554) (lf 122609573945487) (lf 122609573945487)) (node (lf 974965) (lf 1022420481854636088) (lf 974965) (lf 974965))) (node (node (lf 12147957909) (lf 837764097616855084) (lf 8560118000500578123808) (lf 12147957909)) (node (lf 134702591025317) (lf 7527082324569524437036) (lf 134702591025317) (lf 134702591025317)) (node (lf 990910679371776148) (lf 1144027563506401358) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 14020088513050675347516) (lf 7231790286609372577804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10403111055) (lf 102262098051079) (lf 8560136023695180660784) (lf 10403111055)) (node (lf 139100906021037) (lf 7527109347266800336942) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556769360) (lf 1022407284762116108) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244321) (lf 7674512145478718750734) (lf 3244321) (lf 3244321)))) (node (node (node (lf 204807) (lf 3277145) (lf 7674638249566820237332) (lf 204807)) (node (lf 3959791659) (lf 138547391594596) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 1144013269855060020) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 1022424878290599968) (lf 1958091) (lf 1958091))) (node (node (lf 13892706443) (lf 3473791) (lf 7969714100451206758426) (lf 13892706443)) (node (lf 1450033) (lf 1008918473160097820) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 963882476483821644) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023651) (lf 124809335242812) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 837765192095219719) (lf 990900780410650656) (lf 3825410071)) (node (lf 135252279705766) (lf 9297996777246626889772) (lf 135252279705766) (lf 135252279705766)) (node (lf 119311441748119) (lf 1144031961552814166) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783967) (lf 7969687071156861091852) (lf 17114783967) (lf 17114783967))) (node (node (lf 1297089471455625232) (lf 112157702848517) (lf 1044936275599540280) (lf 1297089471455625232)) (node (lf 12416589985) (lf 7896134300734210031662) (lf 12416589985) (lf 12416589985)) (node (lf 15101272225) (lf 1022405085873045518) (lf 15101272225) (lf 15101272225)) (node (lf 3457325) (lf 6936723447322287325198) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3473723) (lf 990906276760911886) (lf 155655)) (node (lf 99517413531813) (lf 1008923973201428566) (lf 999917877149237308) (lf 99517413531813)) (node (lf 112713432342723) (lf 9298167915131978907694) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 846758100450377748) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646737) (lf 3539301) (lf 1044916484390240276) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 963864884028997660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124496039062568972) (lf 918836586081779770) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484269) (lf 124809335046180) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940557) (lf 113258757996572) (lf 8560136011600552755226) (lf 14026940557)) (node (lf 12550840499) (lf 1144031961552699420) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322190992) (lf 1035940071998275660) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040503) (lf 124809469542470) (lf 1040503) (lf 1040503))) (node (node (lf 32437539397651) (lf 963869285229969460) (lf 846766894060372004) (lf 32437539397651)) (node (lf 94905178124558541550665754) (lf 9371909854331165917228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 139646433362010) (lf 6510288921) (lf 6510288921)) (node (lf 3195149) (lf 990888684440387596) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3260741) (lf 6789095454835348815892) (lf 1597575)) (node (lf 127005338427555) (lf 1144031961552699399) (lf 1044957172494827588) (lf 127005338427555)) (node (lf 127007486173379) (lf 9297996781644673400884) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584161865) (lf 1022420479572934678) (lf 7584161865) (lf 7584161865))) (node (node (lf 13624270987) (lf 3482023) (lf 6789122477532624715798) (lf 13624270987)) (node (lf 130304812884109) (lf 1035923578652311580) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 9298122885732774887482) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 846773493613166640) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 7516422151) (lf 6789194540624220913696) (lf 14161207443)) (node (lf 64324987297813) (lf 126451354222620) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832787653) (lf 1144027563506221134) (lf 14832787653) (lf 14832787653)) (node (lf 1693418338862694456) (lf 7674485122781442850828) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 18143888187405) (lf 927843786880041018) (lf 8560118003799113007142) (lf 18143888187405)) (node (lf 68723570860061) (lf 1135001672419770412) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 139646433362020) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326229) (lf 990900779068473356) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3457359) (lf 999887088138846228) (lf 1613957)) (node (lf 11879653543) (lf 123154228609120) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 9371873829932193398836) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 1022431474957811738) (lf 811083) (lf 811083))) (node (node (lf 918828891447050372) (lf 3219847) (lf 990895282181341206) (lf 918828891447050372)) (node (lf 91277957880799342247591950) (lf 927843783054671900) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405532684431) (lf 1144016568390025274) (lf 131405532684431) (lf 131405532684431)) (node (lf 974947) (lf 1022435875017654328) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 94566926204972) (lf 7969840204539308245024) (lf 10256777027746147745798)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854576788) (lf 1035945568885227606) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549821) (lf 999880490532110348) (lf 16980549821) (lf 16980549821))) (node (node (lf 87971266216078) (lf 1135009369739460666) (lf 999913478297354288) (lf 87971266216078)) (node (lf 139100905971885) (lf 8264979110216524578862) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212065) (lf 846753702403866636) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227941) (lf 5903633721598635327502) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3440987) (lf 6936804515414115024916) (lf 335889)) (node (lf 11745468587) (lf 126452897808486) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 9298167918430513791028) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 124809335013408) (lf 2056395) (lf 2056395))) (node (node (lf 1140973581) (lf 9060515845) (lf 6789140494130157486106) (lf 1140973581)) (node (lf 62125695672337) (lf 1135019264605519900) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 9298122895628379537484) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 1044959920737026108) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 963865983540641799) (lf 8560226086891635212320) (lf 5972893717)) (node (lf 135251876954262) (lf 918828889500385324) (lf 135251876954262) (lf 135251876954262)) (node (lf 119311441649815) (lf 1135024762163953750) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089185) (lf 6789122472035066576908) (lf 2089185) (lf 2089185))) (node (node (lf 1843361) (lf 1144026464464650316) (lf 8560226100085774745656) (lf 1843361)) (node (lf 103366442483872) (lf 927837188266770478) (lf 103366442483872) (lf 103366442483872)) (node (lf 843875) (lf 1022418280012775438) (lf 843875) (lf 843875)) (node (lf 3178801) (lf 7674638246268285353998) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3244349) (lf 8560262105793049591822) (lf 286731)) (node (lf 810742502000967812) (lf 117656804687958) (lf 122058944577598) (lf 810742502000967812)) (node (lf 1630279) (lf 9298194936729743179822) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 936830092997951508) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3457383) (lf 8560181044298291658772) (lf 7379454317793767374980)) (node (lf 90673421238059478307602444) (lf 1035922479140667420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301381) (lf 927843783860142138) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 1022418281623388198) (lf 7584211047) (lf 7584211047))) (node (node (lf 7674638256168252850316) (lf 8926216220) (lf 990910675612794906) (lf 7674638256168252850316)) (node (lf 1466531) (lf 7516930076) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 9372081008709192351820) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 124809469624400) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 98962757812231) (lf 8560136017098110894116) (lf 50031738707987)) (node (lf 103916399648923) (lf 1135001672419590188) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 1135030259721994336) (lf 14564384921) (lf 14564384921)) (node (lf 3326221) (lf 7674674273965792755724) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3211591) (lf 7969687075554907602964) (lf 1335443)) (node (lf 1384489) (lf 8926298202) (lf 1044957172629045318) (lf 1384489)) (node (lf 8486430125394151096454) (lf 918833286070501428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638249640) (lf 1022435872735952918) (lf 15638249640) (lf 15638249640))) (node (node (lf 1155085) (lf 3391859) (lf 6493992586751244533782) (lf 1155085)) (node (lf 8707709976289488486540) (lf 837768490630152220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920481182758551622) (lf 1035930175722438714) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856716849) (lf 936845486160740400) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 138546786828295) (lf 990888685782564896) (lf 1220629)) (node (lf 101716973740197) (lf 139646433361948) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482329) (lf 9298167932724164952142) (lf 16443482329) (lf 16443482329)) (node (lf 1007707) (lf 5534689831825006821388) (lf 1007707) (lf 1007707))) (node (node (lf 10478020867438799962124) (lf 1008908580038639674) (lf 999907980068044838) (lf 10478020867438799962124)) (node (lf 68723570745373) (lf 7896017207143898185774) (lf 68723570745373) (lf 68723570745373)) (node (lf 17114603743) (lf 9372081023002843512934) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 8560226075896518934540) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3359063) (lf 6936714443421567451156) (lf 319495)) (node (lf 12416524453) (lf 123152819290119) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 963869283820683316) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 1044959918455324698) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593089371192508422) (lf 3441021) (lf 990910675344359446) (lf 9961593089371192508422)) (node (lf 96218744414351) (lf 102261292744732) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781587041621250719886) (lf 1135009369001164858) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 882808887701962812) (lf 811059) (lf 811059))) (node (node (lf 14429659287) (lf 94566926385196) (lf 936836688792502304) (lf 14429659287)) (node (lf 12416606375) (lf 9371756731943835041836) (lf 12416606375) (lf 12416606375)) (node (lf 65426915254343) (lf 1008923970986836054) (lf 65426915254343) (lf 65426915254343)) (node (lf 9335178535360133824700) (lf 990874390789013516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122056529330318) (lf 1144016568994218042) (lf 1044956071641022512) (lf 122056529330318)) (node (lf 1432213954964701230) (lf 9297996778346138517550) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 15101321377) (lf 1022431474018287628) (lf 15101321377) (lf 15101321377)) (node (lf 3211559) (lf 8559982882616152113166) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598057) (lf 3318163) (lf 990893083023835156) (lf 598057)) (node (lf 11745452195) (lf 139646433361925) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1144013269855141940) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1022408385884373028) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 94567060045852) (lf 999890387076431898) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 1008919572671741980) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 1035940071327088716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 124809065988158) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 95666437914670) (lf 7674593222366639472676) (lf 10268893333)) (node (lf 1405154423310975000) (lf 927836087278747692) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8191327264458147414166) (lf 1035951066443415642) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 7969714092754625363980) (lf 3195139) (lf 3195139))) (node (node (lf 12013838499) (lf 1008919575154917454) (lf 1044957171689521208) (lf 12013838499)) (node (lf 13356277955) (lf 8265105211006091182126) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 936826794463068174) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 7969822180245194080270) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 6493929535256949604372) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 117655261069319) (lf 120960775290942) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 9372080992216517935150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274597) (lf 124809469132820) (lf 7047274597) (lf 7047274597))) (node (node (lf 2885787659) (lf 3391851) (lf 990910675210141716) (lf 2885787659)) (node (lf 103915460059277) (lf 810743593928343580) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 927843785336537146) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 1022424878693253158) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812127763) (lf 123154362794012) (lf 6493992592248802672672) (lf 1812127763)) (node (lf 1482805) (lf 1035951066443415580) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 8486466157483194499150) (lf 1761491) (lf 1761491)) (node (lf 2089207) (lf 1044959922616074328) (lf 2089207) (lf 2089207))) (node (node (lf 12550627467) (lf 98963563118599) (lf 990906278237306916) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 9298167914032467279916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558312547387064346) (lf 9371981940512506298464) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260687) (lf 7969840193544191967244) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3342663) (lf 6051252713483388846100) (lf 1089541)) (node (lf 7046766631) (lf 7516930053) (lf 1044957173300133968) (lf 7046766631)) (node (lf 1646665) (lf 9371864822732938641460) (lf 1646665) (lf 1646665)) (node (lf 15638003880) (lf 1022405086678351898) (lf 15638003880) (lf 15638003880))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 6789194535126662774806) (lf 81000833945388945089052676)) (node (lf 26941189349415) (lf 98962086723612) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609573945547) (lf 1008908577824047162) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510992432) (lf 124809335144496) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 139646432673799) (lf 7231952427191074488352) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 783720899873718316) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449493) (lf 1144027563506303054) (lf 16443449493) (lf 16443449493)) (node (lf 2056379) (lf 6493920523659648335884) (lf 2056379) (lf 2056379))) (node (node (lf 14966595739) (lf 1035930177802911802) (lf 999900284157624368) (lf 14966595739)) (node (lf 12685107373) (lf 8486313017503677579310) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 1022398488668962828) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 1044956069225103372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3490135) (lf 990882087907393556) (lf 1368199)) (node (lf 15637881001) (lf 126452763508836) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 98962758123572) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 1022418281220735008) (lf 1941707) (lf 1941707))) (node (node (lf 11745239183) (lf 3359103) (lf 6789122479731647971354) (lf 11745239183)) (node (lf 8781442908838841073806) (lf 1144016568389681180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 927853679464792140) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 1022431477239513148) (lf 2007267) (lf 2007267))) (node (node (lf 1761431) (lf 1144008872278605868) (lf 7674728328156437577760) (lf 1761431)) (node (lf 16577405079) (lf 837764094731173932) (lf 16577405079) (lf 16577405079)) (node (lf 103367511405016791359471638) (lf 9371954913417183887446) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884832141374) (lf 6789095450437302304780) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 53328528777233) (lf 1008918475643289676) (lf 990895284463042616) (lf 53328528777233)) (node (lf 1548473) (lf 918829987535618094) (lf 1548473) (lf 1548473)) (node (lf 123709890896033) (lf 1044959917515800588) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326247) (lf 8560009904213916385294) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1384583) (lf 3473761) (lf 7674692292762348781588) (lf 1384583)) (node (lf 12550758539) (lf 1144052852273938437) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 1135006070466281524) (lf 13893197963) (lf 13893197963)) (node (lf 7584194605) (lf 1022420480512458788) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 98959536390151) (lf 999895884634652698) (lf 5436088337)) (node (lf 11879686313) (lf 1135020364117164060) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573325) (lf 1008918473428697164) (lf 123709085573325) (lf 123709085573325)) (node (lf 958517) (lf 1022431477776384068) (lf 958517) (lf 958517))) (node (node (lf 10805780629) (lf 1144009971319816197) (lf 990888686051000356) (lf 10805780629)) (node (lf 12416622761) (lf 9298086849239174463532) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 126450683117658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 6936714439023520940044) (lf 3383707) (lf 3383707))) (node (node (lf 55528357437477) (lf 113258624057422) (lf 7674728343549600366652) (lf 55528357437477)) (node (lf 14161600707) (lf 9371909855430677545006) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 124809469083662) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178809) (lf 999902480899211278) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 990900779202691086) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1144027563506122759) (lf 999913479102660668) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1144009971320176686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1022407285298987028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1646725) (lf 3424613) (lf 936830091722735636) (lf 1646725)) (node (lf 33538393350157) (lf 837764092583575580) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 918836584605384762) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 1022431475628900388) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 112159112134684) (lf 7969840201240773361690) (lf 14026940559)) (node (lf 3557187619) (lf 1035945568885194780) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322191048) (lf 112157703045196) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549813) (lf 1022431477910601798) (lf 16980549813) (lf 16980549813))) (node (node (lf 14564139161) (lf 927840488210939956) (lf 7674674287159932289060) (lf 14564139161)) (node (lf 34638576115739) (lf 8486466138791496826924) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401673) (lf 1135033558256894042) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 6936768482219049484300) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1138823) (lf 3178821) (lf 8559964871516177481748) (lf 1138823)) (node (lf 11745435815) (lf 1135024762902249558) (lf 999907982081310788) (lf 11745435815)) (node (lf 118211393167559) (lf 8264979113515059462196) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584161893) (lf 1022408384944848918) (lf 7584161893) (lf 7584161893))) (node (node (lf 13624254603) (lf 3408241) (lf 8559982887014198624278) (lf 13624254603)) (node (lf 130304007577741) (lf 95663551791132) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 963872581550260282) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 124809469280294) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 126450682527751) (lf 8560027928508030550048) (lf 14161191059)) (node (lf 33538930286613) (lf 7517011996) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836819) (lf 113256409284686) (lf 14832836819) (lf 14832836819)) (node (lf 7047159865) (lf 5682236762817187397644) (lf 7047159865) (lf 7047159865))) (node (node (lf 15944730714125) (lf 1144013269854748679) (lf 6936768496512700645414) (lf 15944730714125)) (node (lf 68723570860085) (lf 1144008871808630828) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 1135033558256894052) (lf 16980353229) (lf 16980353229)) (node (lf 3227925) (lf 120955674804236) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3359055) (lf 7674566191972782178324) (lf 1155205)) (node (lf 7046832169) (lf 139646903238746) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 8486430114392524308532) (lf 5436416069) (lf 5436416069)) (node (lf 1007727) (lf 1022420479841370138) (lf 1007727) (lf 1007727))) (node (node (lf 774698310208405636) (lf 3473785) (lf 990893083158052886) (lf 774698310208405636)) (node (lf 34637770743823) (lf 1135006070465789980) (lf 34637770743823) (lf 34637770743823)) (node (lf 113813078204559) (lf 1035930175722520634) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 1022424879901212728) (lf 958563) (lf 958563))) (node (node (lf 810731505810817156) (lf 918828890909671468) (lf 846764695037116448) (lf 810731505810817156)) (node (lf 103915996881045) (lf 7600869300864496861228) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854691476) (lf 9372081009808703979598) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1711436586065756220) (lf 7674512144379207122956) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14966546583) (lf 102263641997370) (lf 122057602351152) (lf 14966546583)) (node (lf 12685058221) (lf 7600896323561772761134) (lf 12685058221) (lf 12685058221)) (node (lf 193520556769312) (lf 1022408384273760268) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277089) (lf 990873291411587086) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598023) (lf 3342681) (lf 990888684977258516) (lf 598023)) (node (lf 3959808043) (lf 139646903238756) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769540) (lf 1008905279289163828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958059) (lf 1022425977802244128) (lf 1958059) (lf 1958059))) (node (node (lf 13892968591) (lf 3506559) (lf 990879889286758426) (lf 13892968591)) (node (lf 62125695688749) (lf 112156897542172) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192783) (lf 8265105227498765598796) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 122058407960636) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 918829990421299246) (lf 8560181050895361425440) (lf 5972893719)) (node (lf 135252279705750) (lf 9371783753541599313964) (lf 135252279705750) (lf 135252279705750)) (node (lf 122610110881991) (lf 1035945569556414550) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114718431) (lf 990876589812301836) (lf 17114718431) (lf 17114718431))) (node (node (lf 10625756950164750401552) (lf 112159112429644) (lf 7674728341350577111096) (lf 10625756950164750401552)) (node (lf 1515697) (lf 927837186790375470) (lf 1515697) (lf 1515697)) (node (lf 15101206689) (lf 1022407284896333838) (lf 15101206689) (lf 15101206689)) (node (lf 3506477) (lf 7674593210272011567118) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286727) (lf 3506491) (lf 999913476015652878) (lf 286727)) (node (lf 6641602578041397330052) (lf 1008923970718318599) (lf 122060556173372) (lf 6641602578041397330052)) (node (lf 13758931139) (lf 9371954891426951331886) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 1022420479438716948) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1384601) (lf 3359079) (lf 7674728321559367811092) (lf 1384601)) (node (lf 90673421184014633310388236) (lf 94564040146972) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 9298077849736501100602) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 124809469263908) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 117653515763717) (lf 990906277566218266) (lf 11879587985)) (node (lf 12148170915) (lf 123151745499164) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229322158224) (lf 9371981929517390020684) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974951) (lf 1044959921408114758) (lf 974951) (lf 974951))) (node (node (lf 50029725442067) (lf 98964972716084) (lf 7674692301558441803812) (lf 50029725442067)) (node (lf 94905178124558541550600218) (lf 1008900880974168108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691792317210438467608) (lf 1144052852273938522) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 999895883695128588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3293509) (lf 6936669407425293664276) (lf 1204363)) (node (lf 15503515811) (lf 123154228576346) (lf 990906280519008326) (lf 15503515811)) (node (lf 127008023044291) (lf 9371783757939645825076) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584161833) (lf 1022424877619511318) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476885643) (lf 3506545) (lf 7674566193072293806102) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 95665028186140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 9371909862027747311674) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 1022420481317765168) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 9060614172) (lf 7231916398394055458848) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 1135033558256893980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832787605) (lf 1008919572940324942) (lf 14832787605) (lf 14832787605)) (node (lf 13872483031964266987576) (lf 7969633027961332547596) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 33537319477269) (lf 963872583899070522) (lf 999902482509824038) (lf 33537319477269)) (node (lf 33538661785629) (lf 1144008871808729132) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101321431) (lf 1144052852273938532) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 7969930265536739541004) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3244369) (lf 8560009907512451268628) (lf 1105927)) (node (lf 12416524455) (lf 123154362826848) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 963869282344288308) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 1022435873004388378) (lf 811051) (lf 811051))) (node (node (lf 918828891648401540) (lf 3375485) (lf 999902481436082198) (lf 918828891648401540)) (node (lf 97318524510351) (lf 963872580610506780) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491791) (lf 1035930176393625658) (lf 131406606491791) (lf 131406606491791)) (node (lf 974931) (lf 124809335210040) (lf 974931) (lf 974931))) (node (node (lf 1252047977019793414) (lf 1008900883457245228) (lf 990895282852429856) (lf 1252047977019793414)) (node (lf 9002839869819446395028) (lf 810742497637990444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 117655261102166) (lf 1761367) (lf 1761367)) (node (lf 16980484317) (lf 8559955859918876213260) (lf 16980484317) (lf 16980484317))) (node (node (lf 999887088542466190) (lf 1144016568389681157) (lf 8560226095687728234544) (lf 999887088542466190)) (node (lf 1135011022429913260) (lf 837765194913890350) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123710025179345) (lf 1022420478901846028) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260709) (lf 7305586271203111387150) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3473755) (lf 828743699457835028) (lf 598033)) (node (lf 11611234467) (lf 1135033558861054054) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 9371954894725486215220) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 138003474546720) (lf 2056363) (lf 2056363))) (node (node (lf 2214731791) (lf 126452897726469) (lf 6936714446720102334490) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 1144026463994478620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395921) (lf 9371909871923351961676) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859795) (lf 124807723647038) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 95666437832750) (lf 990910676015448096) (lf 3825475609)) (node (lf 1515577) (lf 9298077842039919706156) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1144031961552912470) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072801) (lf 6936696424625011425292) (lf 2072801) (lf 2072801))) (node (node (lf 2617548835) (lf 963883578881130574) (lf 990910677626060856) (lf 2617548835)) (node (lf 1597507) (lf 9298086850338686091310) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 846754801915494414) (lf 811075) (lf 811075)) (node (lf 3211569) (lf 999895883829346318) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3277117) (lf 122060555796494) (lf 548875)) (node (lf 810742502202318980) (lf 1035945570965700694) (lf 1044942872669356094) (lf 810742502202318980)) (node (lf 56630151028807) (lf 9371981913024715604014) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 1022431474555158548) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3506535) (lf 990906277163565076) (lf 1138699)) (node (lf 97318390292645) (lf 94565516541980) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 8265069188806141919290) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 846767996055027750) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 9060433948) (lf 122060555894810) (lf 1204243)) (node (lf 1466515) (lf 138546787336220) (lf 1466515) (lf 1466515)) (node (lf 5839151171) (lf 963883575995449422) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 1044959922079203408) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707979) (lf 1035926879402246196) (lf 936838887815757860) (lf 50031738707979)) (node (lf 1126003273486450858) (lf 1144008871808548908) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1008925627905540248) (lf 1144037459110953056) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162383) (lf 990893082486964236) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3227975) (lf 990876590349172756) (lf 1597587)) (node (lf 2751782949) (lf 9060515930) (lf 999917878491414608) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 8265060178308352278580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541313192) (lf 124809334931478) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 24740957921293) (lf 3424627) (lf 6789140491931134230550) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 918833285130780700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364581849158054887438) (lf 102262098313274) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129722695761) (lf 1022431476434206768) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29139004497941) (lf 138547525812252) (lf 999895885037305888) (lf 29139004497941)) (node (lf 101716973740181) (lf 1144052852273938460) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836757) (lf 9371954909019137376334) (lf 14832836757) (lf 14832836757)) (node (lf 1007675) (lf 5682263784414951669772) (lf 1007675) (lf 1007675))) (node (node (lf 10478020865789331144716) (lf 1008908580172857402) (lf 8560226090190170095654) (lf 10478020865789331144716)) (node (lf 11658617006051033448476) (lf 810743596478529582) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 140202699579599) (lf 1144052852273938544) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293463) (lf 990910674673270796) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3408215) (lf 738671706910261268) (lf 581639)) (node (lf 15637749925) (lf 1135030260326170720) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 9298122882434240004148) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 1022407286104293408) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 1044956069896192022) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 1035930175722176540) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 1144016568390123578) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 679987) (lf 1022424880169648188) (lf 679987) (lf 679987))) (node (node (lf 1237139) (lf 94565516541959) (lf 120957016981536) (lf 1237139)) (node (lf 12416606359) (lf 7527109346167288709164) (lf 12416606359) (lf 12416606359)) (node (lf 48934106488855) (lf 8486511197877514797142) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 8559964867118130970636) (lf 2089087) (lf 2089087))) (node (node (lf 122056126677134) (lf 927853682350473292) (lf 1044957171152650288) (lf 122056126677134)) (node (lf 174830805049390) (lf 9371783754641110941742) (lf 174830805049390) (lf 174830805049390)) (node (lf 123709890961617) (lf 1022435872064864268) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227943) (lf 6493974567954688507918) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3375457) (lf 8560117993903508357140) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 139646903238768) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1035926877858742324) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 1022413883442593828) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 95666437472284) (lf 6936768489915630878746) (lf 3288473613)) (node (lf 11879702701) (lf 113256409186332) (lf 11879702701) (lf 11879702701)) (node (lf 101553901283135817486237712) (lf 112157702963276) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007157) (lf 16846143550) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 1035923580733145134) (lf 6789194542823244169252) (lf 10805780631)) (node (lf 1515701) (lf 8265069181109560524844) (lf 1515701) (lf 1515701)) (node (lf 9076798002144061571222) (lf 123152819290202) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 990879888347234316) (lf 3227907) (lf 3227907))) (node (node (lf 11476983971) (lf 113256409186309) (lf 936852081955291196) (lf 11476983971)) (node (lf 13624713411) (lf 8486466139891008454702) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 1022431474152505358) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 999900281875922958) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 6789077440436839301140) (lf 1138821)) (node (lf 10847144904496058220550) (lf 117656804786262) (lf 122060286918718) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 7527109350565335220276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1044959918052671508) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812062219) (lf 3457387) (lf 122060555845652) (lf 1812062219)) (node (lf 103915728511141) (lf 837765192095219740) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886822541) (lf 9298086856935755857978) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1022425978204897318) (lf 7449927759) (lf 7449927759))) (node (node (lf 3422740499) (lf 6711115781) (lf 6789140497428692369440) (lf 3422740499)) (node (lf 33538930286643) (lf 123152819290140) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728707) (lf 963883577471844430) (lf 1728707) (lf 1728707)) (node (lf 16577781975) (lf 15235530972) (lf 16577781975) (lf 16577781975))) (node (node (lf 102264984453258) (lf 98965107114036) (lf 999913477492047908) (lf 102264984453258)) (node (lf 1126002723126591642) (lf 9371954890327439704108) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558312547386998810) (lf 1135030259722092640) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3293455) (lf 990895281510252556) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106501) (lf 3375437) (lf 6493974571253223391252) (lf 106501)) (node (lf 3288670245) (lf 8926396506) (lf 122060556402776) (lf 3288670245)) (node (lf 4899528773) (lf 7896134304032744914996) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 1022407285701640218) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 6936804516513626652694) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 1008905279020367900) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609573945543) (lf 8486511182484352008250) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312605488510795824) (lf 124809469362224) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182836931263069331460) (lf 139647037456412) (lf 7674674284960909033504) (lf 10182836931263069331460)) (node (lf 103916265447589) (lf 9297942734051098345516) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832672917) (lf 1035941171509903438) (lf 14832672917) (lf 14832672917)) (node (lf 2072701) (lf 6789068428839538032652) (lf 2072701) (lf 2072701))) (node (node (lf 10805764239) (lf 1035930177937129530) (lf 8560118009296671146032) (lf 10805764239)) (node (lf 16980091067) (lf 810743597954924590) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621446862) (lf 1022399588180606988) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3490077) (lf 1044957168736731148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3178841) (lf 8560027921910960783380) (lf 1630343)) (node (lf 1400875) (lf 126452897726564) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1035926877187555380) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 846764697520144416) (lf 1941675) (lf 1941675))) (node (node (lf 13892722831) (lf 3383707) (lf 6936696432321592819738) (lf 13892722831)) (node (lf 1071953480082866318) (lf 927853678659469340) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53331750412365) (lf 927853680135880780) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 972880880249536572) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 810743599364210734) (lf 990899680899006496) (lf 1253401)) (node (lf 12013854871) (lf 8264979109117012951084) (lf 12013854871) (lf 12013854871)) (node (lf 12618104419557713690646) (lf 1035945568885309526) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1720444884832075838) (lf 6936669403027247153164) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1297054836503805968) (lf 112156897542149) (lf 999902483717783608) (lf 1297054836503805968)) (node (lf 12685025441) (lf 8265060175009817395246) (lf 12685025441) (lf 12685025441)) (node (lf 15101304993) (lf 1022398488803180558) (lf 15101304993) (lf 15101304993)) (node (lf 3375405) (lf 7231862345302922264590) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3490145) (lf 7969840197942238478356) (lf 1646727)) (node (lf 6862972516324592599178) (lf 1144052852743716988) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 927853687049044106) (lf 1144013269855240244) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389501029) (lf 124805576114212) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 98965106622492) (lf 6936804518712649908250) (lf 5436219409)) (node (lf 11879686289) (lf 1144027563506122780) (lf 11879686289) (lf 11879686289)) (node (lf 114912858316945) (lf 1008918474234003532) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 1022435875822960708) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 1144009971790233646) (lf 999895885305741348) (lf 12416393365)) (node (lf 1531963) (lf 9371873825534146887724) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 7517012058) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7231862344203410636812) (lf 3178761) (lf 3178761))) (node (node (lf 55528894308389) (lf 113257214492679) (lf 8560172059089269456956) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 1008901980485795886) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1044959917650018318) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211577) (lf 122055320649742) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 999907978457432078) (lf 548869)) (node (lf 88255274414894044227608580) (lf 117656804606038) (lf 8560226102284798001212) (lf 88255274414894044227608580)) (node (lf 11953940559313576148996) (lf 1008901980754280494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 1022408384810631188) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1253521) (lf 3457381) (lf 120956211675156) (lf 1253521)) (node (lf 33538124849165) (lf 918828887084204060) (lf 33538124849165) (lf 33538124849165)) (node (lf 12248998395249496195084) (lf 8265060181606887161914) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7315497005) (lf 936838890701586468) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 112159246352412) (lf 990895282449776666) (lf 10805715085)) (node (lf 3959840803) (lf 117655261069340) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 1135019264605716556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007221) (lf 1022435875957178438) (lf 2007221) (lf 2007221))) (node (node (lf 7969822190145161576596) (lf 927840484519739399) (lf 990893084097576996) (lf 7969822190145161576596)) (node (lf 32439015923739) (lf 963864885774172204) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401625) (lf 1144040757645852762) (lf 5973401625) (lf 5973401625)) (node (lf 3326217) (lf 7674638245168773726220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204359) (lf 3195205) (lf 5903651739295679725588) (lf 1204359)) (node (lf 15503532199) (lf 1144031961552699397) (lf 999913479639531588) (lf 15503532199)) (node (lf 127007486189767) (lf 837768493448773684) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258185) (lf 1022418280549646358) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403045515) (lf 3441009) (lf 6051252714582900473878) (lf 10403045515)) (node (lf 103915460010125) (lf 1008901980485435420) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 8486466146488078221370) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718439) (lf 1044959919260631078) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 126452897726492) (lf 990883188224344096) (lf 10403111059)) (node (lf 31339638464533) (lf 138546787418140) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564352197) (lf 113257214591054) (lf 14564352197) (lf 14564352197)) (node (lf 1693418338862825560) (lf 5903597691702104670220) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 33537051025429) (lf 918836587491065914) (lf 999895885439959078) (lf 33537051025429)) (node (lf 33539064438813) (lf 1035922479812231212) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553499295948) (lf 1144040757645852772) (lf 138553499295948) (lf 138553499295948)) (node (lf 3277077) (lf 122055186432012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3408207) (lf 7969714097152671875092) (lf 1220741)) (node (lf 7046897705) (lf 139647037456474) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 927840486801653812) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 1022424877887946778) (lf 909387) (lf 909387))) (node (node (lf 918813498284261508) (lf 3506553) (lf 8560117995003019984918) (lf 918813498284261508)) (node (lf 34637770711055) (lf 1144013269854748700) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439694991) (lf 102262098395194) (lf 122609439694991) (lf 122609439694991)) (node (lf 958547) (lf 1022425979412856888) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 927836086473162759) (lf 7231970441589584003104) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7896017206044386557996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070428668052) (lf 1008923970718351446) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1711436586065690684) (lf 7969660049559096819724) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14966546575) (lf 1135009369000722437) (lf 990899681972748336) (lf 14966546575)) (node (lf 16980091061) (lf 7896044228741662457902) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 1022413881831981068) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178789) (lf 999880490666328078) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335877) (lf 3359067) (lf 999895884231999508) (lf 335877)) (node (lf 3959775267) (lf 139647037456484) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 8486511179185817124916) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 1022431475360464928) (lf 1859787) (lf 1859787))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 999887088541499418) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 1035940071326973980) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412305) (lf 963882477154910284) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023603) (lf 124809469460540) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 927837189676056622) (lf 990906277968871456) (lf 2214797333)) (node (lf 1107986675349635222) (lf 7896125292435443646508) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804653084887) (lf 9298194958719975735382) (lf 135804653084887) (lf 135804653084887)) (node (lf 1148555360443678942) (lf 8559982881516640485388) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1319065) (lf 112157702848519) (lf 8560172056890246201400) (lf 1319065)) (node (lf 1515681) (lf 8265069182209072152622) (lf 1515681) (lf 1515681)) (node (lf 8302034753247350751392) (lf 1022408384407977998) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522861) (lf 999890386271125518) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548871) (lf 3522875) (lf 8560226076996030562318) (lf 548871)) (node (lf 774711505958748292) (lf 1008923973335646294) (lf 1044956072446328892) (lf 774711505958748292)) (node (lf 13758963909) (lf 1135002771931299886) (lf 13758963909) (lf 13758963909)) (node (lf 131407143297191) (lf 1022424877485293588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1646745) (lf 3408231) (lf 8560172037099036901396) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 1008900880973791260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 9371864826031473524794) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554371571884) (lf 1044959919126413348) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 14027071633) (lf 117653515763719) (lf 999913476820959258) (lf 14027071633)) (node (lf 12148170899) (lf 6711623708) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 1135019264605814860) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974935) (lf 1022435876628267088) (lf 974935) (lf 974935))) (node (node (lf 32437539397643) (lf 1008905281503756340) (lf 990895283120865316) (lf 32437539397643)) (node (lf 94905178115550791936065562) (lf 94564711612460) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272279) (lf 1035951066443448416) (lf 15101272279) (lf 15101272279)) (node (lf 3260685) (lf 8560081960708442816524) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3342661) (lf 693635710636474388) (lf 1335435)) (node (lf 15503581351) (lf 123151745499143) (lf 122060556255302) (lf 15503581351)) (node (lf 127008023109831) (lf 7600977391653600460852) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 1022425977131155478) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3539313) (lf 990879889018322966) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 1135002771930857500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139655) (lf 1008908577555562554) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718383) (lf 1022424879364341808) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 138546786828293) (lf 7305703374689027883040) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 1144040757645852700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14161584277) (lf 8486511193479468286030) (lf 14161584277) (lf 14161584277)) (node (lf 1024123) (lf 990869992742436876) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477261) (lf 102263507599418) (lf 122056931262502) (lf 33537319477261)) (node (lf 68723570810925) (lf 9372080991117006307372) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862863) (lf 1135033558256975974) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211543) (lf 990906276626694156) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3260753) (lf 6493992585651732906004) (lf 122887)) (node (lf 15637749927) (lf 1035951068523839584) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 8265105214304626065460) (lf 7047159881) (lf 7047159881)) (node (lf 1007659) (lf 124809334964250) (lf 1007659) (lf 1007659))) (node (node (lf 1171471) (lf 3391869) (lf 8560136009401529499670) (lf 1171471)) (node (lf 97318524477583) (lf 102260621656092) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 9298194943326812946490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 1044959920468590648) (lf 974899) (lf 974899))) (node (node (lf 1253527) (lf 94566926286892) (lf 999902482107170848) (lf 1253527)) (node (lf 9002857884217955877012) (lf 810742498443296812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 1135024762163773526) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980484285) (lf 7305586270103599759372) (lf 16980484285) (lf 16980484285))) (node (node (lf 122056529363094) (lf 1144016568860000314) (lf 990910677089189936) (lf 122056529363094)) (node (lf 69823216705583) (lf 8486340039101441851438) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321433) (lf 1022424876948422668) (lf 15101321433) (lf 15101321433)) (node (lf 3309861) (lf 5903651735997144842254) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3490139) (lf 7674674278363839266836) (lf 335897)) (node (lf 12550774955) (lf 1144040758115811430) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 1035926877187637300) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 124809469231136) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 94560953008133) (lf 990882088310046746) (lf 3288473615)) (node (lf 91882494582086001678942224) (lf 963883575726948380) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843418129) (lf 1008918473160212556) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859763) (lf 114355853721662) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 95666572050478) (lf 122060555943968) (lf 5972959257)) (node (lf 3825639465) (lf 9371864818334892130348) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 9372081014206750490710) (lf 122609976533143) (lf 122609976533143)) (node (lf 17047716064) (lf 720652910354235404) (lf 17047716064) (lf 17047716064))) (node (node (lf 11208532131) (lf 963883579015348302) (lf 122060556140600) (lf 11208532131)) (node (lf 4765294659) (lf 9371873826633658515502) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 1022424877082640398) (lf 811043) (lf 811043)) (node (lf 3260721) (lf 7305739393590442262542) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3309885) (lf 1044956069359321102) (lf 286739)) (node (lf 1368103) (lf 1035945571099918422) (lf 120960238354494) (lf 1368103)) (node (lf 56630687899719) (lf 1135002771931398190) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 1022435872601735188) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3342697) (lf 999913476418306068) (lf 1006739467)) (node (lf 97318390292621) (lf 1135001672419213340) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 927843784531230778) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 1022420480646676518) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 123151744991237) (lf 1044956070164627482) (lf 1543675923)) (node (lf 12550824099) (lf 139646433181724) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 8265105228598277226574) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 124809335472216) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404224881745549475850) (lf 98963563118597) (lf 1044925280483262500) (lf 10404224881745549475850)) (node (lf 1126003273486450842) (lf 1008900881242652716) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 50033349713947) (lf 1035951067114553440) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211535) (lf 846753699920838668) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3260743) (lf 999883789603913748) (lf 1597603)) (node (lf 3288670247) (lf 126452763508826) (lf 122060556337232) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 918833286741590068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108541313192) (lf 124809469149206) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 42334217805837) (lf 3473779) (lf 6936714444521079078934) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 927840484519739420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551566) (lf 1135009369000984634) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 936845487771353136) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 139646432673797) (lf 8560081971703559094304) (lf 83417800140907063963435012)) (node (lf 103915996995749) (lf 783720899202629676) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443449541) (lf 1035941170838798414) (lf 16443449541) (lf 16443449541)) (node (lf 2072827) (lf 5903624713299868942348) (lf 2072827) (lf 2072827))) (node (node (lf 10805797015) (lf 102263507681338) (lf 6936804530807277813808) (lf 10805797015)) (node (lf 11658900734476825231388) (lf 8264952088618760306734) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 14967038159) (lf 138001326563388) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 8560262104693537964044) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3424599) (lf 7231862348601457147924) (lf 1171591)) (node (lf 12416589993) (lf 1135030260460388448) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 9371909858729212428340) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 1022408385615937568) (lf 1941731) (lf 1941731))) (node (node (lf 9961593105863934074886) (lf 3506557) (lf 1044957169407819798) (lf 9961593105863934074886)) (node (lf 792729753094504590) (lf 102262098051100) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125265038) (lf 9372080998813587701818) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 891816086956720188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 94567060602924) (lf 122056528609312) (lf 14429642899)) (node (lf 12416508055) (lf 7600896322462261133356) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419557713788998) (lf 1008923971792142422) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832141422) (lf 5903651734897633214476) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1318945) (lf 963882479369502796) (lf 846777889176649784) (lf 1318945)) (node (lf 12685090993) (lf 7600977388355065577518) (lf 12685090993) (lf 12685090993)) (node (lf 15101305049) (lf 124809334849548) (lf 15101305049) (lf 15101305049)) (node (lf 3260711) (lf 7674566188674247294990) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1187975) (lf 3408225) (lf 846758097967349780) (lf 1187975)) (node (lf 11745452171) (lf 139646433361927) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 9298194940028278063156) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 1022418281489170468) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 95666571690012) (lf 7674638252865355120666) (lf 5435957261)) (node (lf 11879702697) (lf 1035941170838618140) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461298454544) (lf 1135019264605634636) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1024117) (lf 127558583386174) (lf 1024117) (lf 1024117))) (node (node (lf 12416393367) (lf 95666438012974) (lf 6936768495413189017636) (lf 12416393367)) (node (lf 1515689) (lf 927836087949836332) (lf 1515689) (lf 1515689)) (node (lf 9076770979996205891734) (lf 1135030259721961562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 999887087601975308) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 113258623959118) (lf 122058407657532) (lf 1351717)) (node (lf 14161584323) (lf 963865985285799982) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 1022435872199081998) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 8560117990604973473806) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 6936651393026784149524) (lf 1204357)) (node (lf 10847144907794660253702) (lf 1135024762163740677) (lf 1044953867785797694) (lf 10847144907794660253702)) (node (lf 98531217821732469624815622) (lf 7600896326860307644468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 1022401787874983958) (lf 7584161895) (lf 7584161895))) (node (node (lf 9597722763) (lf 3539307) (lf 1044956069761974292) (lf 9597722763)) (node (lf 97318390243469) (lf 918829986595848220) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 9371873833230728282170) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 1022431475763118118) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 8926298140) (lf 6936714450018637217824) (lf 10134659219)) (node (lf 31339638579237) (lf 1135030259721961500) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728659) (lf 9298122896727891165262) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 127558584336488) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 1135006071070359604) (lf 8560226089090658467876) (lf 18143888236565)) (node (lf 1548349) (lf 1035922479141126188) (lf 1548349) (lf 1548349)) (node (lf 12765696388194831515674) (lf 1144037459111051360) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326223) (lf 999902480764993548) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3391821) (lf 6789122476433113088020) (lf 172037)) (node (lf 3825541157) (lf 7516930055) (lf 1044956074325377112) (lf 3825541157)) (node (lf 5436416071) (lf 927840485325258804) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 1022408385213284378) (lf 893003) (lf 893003))) (node (node (lf 81000834017453136398098436) (lf 3408249) (lf 7305739397988488773654) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 98962757812252) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 1008908578629353530) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 1044959919931719728) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876947) (lf 783720902088310828) (lf 7969822190140798730272) (lf 10268876947)) (node (lf 103916265447573) (lf 9371729710346070769708) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443285653) (lf 9371981930616901648462) (lf 16443285653) (lf 16443285653)) (node (lf 68727329366077) (lf 6936642381429482881036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14966595735) (lf 102262098051077) (lf 7231970450385677025328) (lf 14966595735)) (node (lf 103916399665325) (lf 9297969756748374245422) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843297) (lf 1022401787203895308) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 5903624714399380570126) (lf 3178785) (lf 3178785)))) (node (node (node (lf 57349) (lf 3211609) (lf 6789194534027151147028) (lf 57349)) (node (lf 3154485291) (lf 8926396516) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 98963563429940) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 1022420480244023328) (lf 1958115) (lf 1958115))) (node (node (lf 113811198713999) (lf 3408255) (lf 720660606935629850) (lf 113811198713999)) (node (lf 1071953480082833550) (lf 963882476215304220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843434573) (lf 927853680941187148) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007219) (lf 1022435875286089788) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 837765192095219717) (lf 8560172043696106668064) (lf 1677910037)) (node (lf 16577257623) (lf 837764095402262572) (lf 16577257623) (lf 16577257623)) (node (lf 12618104419007622332438) (lf 117655261184086) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902529086) (lf 693631312589963276) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164750401552) (lf 112159112331340) (lf 8560136028093227171896) (lf 10625756950164750401552)) (node (lf 1548465) (lf 918829989012013102) (lf 1548465) (lf 1548465)) (node (lf 15101272273) (lf 1022399588314824718) (lf 15101272273) (lf 15101272273)) (node (lf 3391789) (lf 7674584203072756809742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187973) (lf 3514795) (lf 990895282047123476) (lf 1187973)) (node (lf 1417261) (lf 1144052852877934716) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1022424878559035428) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 102258473926661) (lf 990893083426488346) (lf 9731956877)) (node (lf 797232803100295312) (lf 117653784674332) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085573321) (lf 9298167931624653324364) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566517) (lf 124809335308356) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877013) (lf 1144009971319816199) (lf 8560081973902582349860) (lf 14563877013)) (node (lf 34638710399027) (lf 963864884297777196) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332287348809) (lf 138546787418202) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 7674584201973245181964) (lf 3211529) (lf 3211529))) (node (node (lf 55528894341157) (lf 1135020364721520718) (lf 8560181066288524214332) (lf 55528894341157)) (node (lf 1613893) (lf 95664223240238) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022399588717477908) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 990899679691046926) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 8560181040999756775438) (lf 90119)) (node (lf 99517413499043) (lf 1008923970718318597) (lf 990910677894496316) (lf 99517413499043)) (node (lf 11953940561512800755716) (lf 1008901981559586862) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563297027211302) (lf 1022418280415428628) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384593) (lf 3506533) (lf 122055723302932) (lf 1384593)) (node (lf 90671650296583557193433100) (lf 927836086473162780) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386380) (lf 8486421110491804434490) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484301) (lf 1022435873675477028) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456909) (lf 113258623778844) (lf 999902481704517658) (lf 11879456909)) (node (lf 1482931) (lf 1135024762163740700) (lf 1482931) (lf 1482931)) (node (lf 941365585509941392) (lf 1144026463994675276) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 124809335324742) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 927840488345157684) (lf 8560118002699601379364) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 9298122878036193493036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 138546787516506) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 7969786150348663422988) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335431) (lf 3227973) (lf 6493947549655459119124) (lf 1335431)) (node (lf 11745419427) (lf 1144031962022789206) (lf 122060556238916) (lf 11745419427)) (node (lf 118211393151171) (lf 837768494254080052) (lf 118211393151171) (lf 118211393151171)) (node (lf 7047258153) (lf 846759199962005526) (lf 7047258153) (lf 7047258153))) (node (node (lf 11476787339) (lf 3457393) (lf 6493974572352735019030) (lf 11476787339)) (node (lf 130304812884133) (lf 95664222879772) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 963872582355566650) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 1022418282294476848) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 8926396444) (lf 8560036935707285307424) (lf 12013723795)) (node (lf 33538661720085) (lf 139646433263644) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352149) (lf 1135020364117262414) (lf 14564352149) (lf 14564352149)) (node (lf 1693418338862825528) (lf 6493893502061884063756) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 33537051025421) (lf 918836587625283642) (lf 8560081975002093977638) (lf 33537051025421)) (node (lf 68723570860077) (lf 9371981911925203976236) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025162959) (lf 138546787516516) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293461) (lf 990899679556829196) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1351813) (lf 3440975) (lf 990879888884105236) (lf 1351813)) (node (lf 11342766245) (lf 123152013983749) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 9298086853637220974644) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 1022425977399590938) (lf 909355) (lf 909355))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7231970436092025864214) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 918836583665713180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 1135009369001066554) (lf 122609439662223) (lf 122609439662223)) (node (lf 958515) (lf 1022431476971077688) (lf 958515) (lf 958515))) (node (node (lf 1252013892092182534) (lf 963864887183458348) (lf 7674692299359418548256) (lf 1252013892092182534)) (node (lf 9002857885867424759972) (lf 810742496966901804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269451923604) (lf 117654455795798) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549853) (lf 990873291277369356) (lf 16980549853) (lf 16980549853))) (node (node (lf 14966513807) (lf 1135009369605242938) (lf 990906279042613296) (lf 14966513807)) (node (lf 16980091053) (lf 837765194242801710) (lf 16980091053) (lf 16980091053)) (node (lf 15101321437) (lf 1022418279878557708) (lf 15101321437) (lf 15101321437)) (node (lf 3195173) (lf 8559955861018387841038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3391835) (lf 8560081965106489327636) (lf 204817)) (node (lf 3959775243) (lf 126452763590758) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 1008905280094470196) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 1022435873407041568) (lf 1859755) (lf 1859755))) (node (node (lf 1187857) (lf 8926216199) (lf 8560009910810986151962) (lf 1187857)) (node (lf 62125695688721) (lf 112157702848540) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434513) (lf 963882477960216652) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056419) (lf 1044938474623098940) (lf 2056419) (lf 2056419))) (node (node (lf 3825410069) (lf 963865983540641797) (lf 999913477223612448) (lf 3825410069)) (node (lf 135252279607446) (lf 8265060173910305767468) (lf 135252279607446) (lf 135252279607446)) (node (lf 122610110881943) (lf 9371981935014948159574) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089213) (lf 6493974566855176880140) (lf 2089213) (lf 2089213))) (node (node (lf 1319057) (lf 1135019265209892940) (lf 990906279579484216) (lf 1319057)) (node (lf 1450145) (lf 8486430111093989425198) (lf 1450145) (lf 1450145)) (node (lf 827491) (lf 1022413881966198798) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 6936768483318561112078) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3195197) (lf 990910674807488526) (lf 155659)) (node (lf 810740302977712260) (lf 117656670470230) (lf 1044957171957956668) (lf 810740302977712260)) (node (lf 918844288368394372) (lf 1035923579323858990) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 1022425976996937748) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 3424615) (lf 990900779605344276) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 94564711235612) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849485) (lf 7896134307331279798330) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 1022413883576811558) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 117656804573212) (lf 8560226083593100328986) (lf 14027202705)) (node (lf 1532083) (lf 126450683035676) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 1144026463994773580) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 124809335406672) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738724379) (lf 98964972798004) (lf 999902482375606308) (lf 50031738724379)) (node (lf 94905178124557991190806554) (lf 94565516918828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 123152819322976) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 6936804511016068513804) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3162439) (lf 7674539170375017906196) (lf 1597579)) (node (lf 8486285992611741450374) (lf 123154362794074) (lf 1044956073117417542) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 7896125296833490157620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638249672) (lf 1022431474689376278) (lf 15638249672) (lf 15638249672))) (node (node (lf 7453250302387237781643) (lf 3359091) (lf 8560009908611962896406) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 1144009971319816220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 102261293006906) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 1022425978875985968) (lf 16040714415) (lf 16040714415))) (node (node (lf 7748434236364146507923) (lf 138547391594524) (lf 7674638256163890004000) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 138546787516444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832836805) (lf 1008919573745631310) (lf 14832836805) (lf 14832836805)) (node (lf 1040507) (lf 999877191997177868) (lf 1040507) (lf 1040507))) (node (node (lf 33537050976269) (lf 102263641817146) (lf 1044926379994890278) (lf 33537050976269)) (node (lf 68723570810909) (lf 7600869301964008489006) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321423) (lf 1144040757645934694) (lf 15101321423) (lf 15101321423)) (node (lf 3227927) (lf 999913475881435148) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3342673) (lf 6789140490831622602772) (lf 188423)) (node (lf 11879653541) (lf 123154228707424) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 8486466143189543338036) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 124809469181978) (lf 614443) (lf 614443))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 990906277297782806) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 1008908577555300380) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 9371981919621785370682) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 811091) (lf 103360737296444) (lf 811091) (lf 811091))) (node (node (lf 14429659287) (lf 94567060504620) (lf 8560136014899087638560) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 1144031961552732246) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980353213) (lf 7969669056758351577100) (lf 16980353213) (lf 16980353213))) (node (node (lf 122056529363086) (lf 1144016568389681159) (lf 122060556075056) (lf 122056529363086)) (node (lf 174826577149998) (lf 837765195719196718) (lf 174826577149998) (lf 174826577149998)) (node (lf 123710025179297) (lf 1022425976460066828) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 999883789201260558) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598041) (lf 3539291) (lf 7969822183543728963604) (lf 598041)) (node (lf 11611234443) (lf 138547391594608) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 98963563511860) (lf 6107521035) (lf 6107521035)) (node (lf 9224444023323630321834) (lf 1044959918857977888) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 94560953008135) (lf 999889287564787738) (lf 5435957263)) (node (lf 11216124826914795094032) (lf 113255738097692) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 112156897656908) (lf 62128917192721) (lf 62128917192721)) (node (lf 1728691) (lf 124808529051710) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1008901982968873006) (lf 1044956070567280672) (lf 5973155865)) (node (lf 3825639449) (lf 7896134299634698403884) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 123152013983834) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 7674566187574735667212) (lf 3162371) (lf 3162371))) (node (node (lf 11476967587) (lf 113258623877198) (lf 1044956072177893432) (lf 11476967587)) (node (lf 5033746499) (lf 963865983809404974) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 1022425976594284558) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 7674674275065304383502) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3162431) (lf 5903633724897170210836) (lf 548883)) (node (lf 10846892702916925472774) (lf 117656670568534) (lf 1044949469739221054) (lf 10846892702916925472774)) (node (lf 56630687948871) (lf 1144009971320356910) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 124809334915092) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812045835) (lf 3359083) (lf 8560226080294565445652) (lf 1812045835)) (node (lf 103915460059301) (lf 1144008871808172060) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 8486430117691059191866) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 124805710331942) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 123151744991239) (lf 6125057710773940551712) (lf 1812111379)) (node (lf 12550824083) (lf 123152013983772) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 963883576666538062) (lf 6107586579) (lf 6107586579)) (node (lf 17114783959) (lf 124809469689944) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627475) (lf 98964972896308) (lf 7674728330355460833316) (lf 12550627475)) (node (lf 1126003273486385306) (lf 1008900882047959084) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1558312547387064394) (lf 9298194964217533874272) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244303) (lf 7674692288364302270476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 8559982885914686996500) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 126452897726554) (lf 1044956073788506192) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 918833287546896436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541313192) (lf 1044959918186889238) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 80999653353768227677749252) (lf 3506547) (lf 8560027923010472411158) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 963869282075574300) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 1144016568389943354) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992464) (lf 1022435874480783408) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182728842672787832836) (lf 139646903238684) (lf 6936804522011184791584) (lf 10182728842672787832836)) (node (lf 103915996995733) (lf 8264925065921484406828) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564237461) (lf 1135020364117344334) (lf 14564237461) (lf 14564237461)) (node (lf 2089211) (lf 6051198665889813790732) (lf 2089211) (lf 2089211))) (node (node (lf 10805797007) (lf 102263641899066) (lf 990893084902883376) (lf 10805797007)) (node (lf 12685107381) (lf 810743597149618222) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 1022395190134030348) (lf 17114587351) (lf 17114587351)) (node (lf 3195163) (lf 122060555780108) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3473751) (lf 7674584206371291693076) (lf 1237127)) (node (lf 15637815465) (lf 1144037459580928096) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 1008905279020679220) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 1022413883174158368) (lf 2056429) (lf 2056429))) (node (node (lf 96216999387275) (lf 3539325) (lf 6493974574551758274586) (lf 96216999387275)) (node (lf 1071953480082866342) (lf 1135009369000722460) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8781650092016033906830) (lf 7896134317226884448332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023669) (lf 936852083230507068) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 1135001673023848492) (lf 1044923081460006944) (lf 14429642899)) (node (lf 16577405095) (lf 7896044227642150830124) (lf 16577405095) (lf 16577405095)) (node (lf 12618104419557713788950) (lf 9298167937122211463254) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14093884496544902529086) (lf 6493947545257412608012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 53328528777241) (lf 112159112249420) (lf 7674692312553558081592) (lf 53328528777241)) (node (lf 12685090977) (lf 7896125293534955274286) (lf 12685090977) (lf 12685090977)) (node (lf 15101305041) (lf 124809469067276) (lf 15101305041) (lf 15101305041)) (node (lf 3309863) (lf 990879888481452046) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253511) (lf 3440993) (lf 7231970434992514236436) (lf 1253511)) (node (lf 12550758563) (lf 139647037456496) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 9371981916323250487348) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 846766896543399972) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 98964972404764) (lf 990888685379911706) (lf 3288604689)) (node (lf 11879702673) (lf 113257214492700) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 1144026463994593356) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958565) (lf 1022425980218163268) (lf 958565) (lf 958565))) (node (node (lf 14563877015) (lf 1135002772535476270) (lf 7674638258362913259556) (lf 14563877015)) (node (lf 1515673) (lf 927836088755142700) (lf 1515673) (lf 1515673)) (node (lf 9076798002144061472918) (lf 1144037459110920282) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3514795) (lf 8560009903114404757516) (lf 3514795) (lf 3514795))) (node (node (lf 29140078338083) (lf 113256409186311) (lf 1044938474622795836) (lf 29140078338083)) (node (lf 13624729795) (lf 9298122879135705120814) (lf 13624729795) (lf 13624729795)) (node (lf 64328208785445) (lf 124809334865934) (lf 64328208785445) (lf 64328208785445)) (node (lf 3522869) (lf 7674692289463813898254) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7674521155976508391444) (lf 1335429)) (node (lf 10847144907794593103878) (lf 1135024762768031830) (lf 127558113624126) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 7896044232040197341236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 1022405086409916438) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 3285391) (lf 1044957169273602068) (lf 10403029131)) (node (lf 130304007577765) (lf 927837185984806940) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 963872580879171642) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 1022435873809694758) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403094675) (lf 6711115783) (lf 7674584212968361459744) (lf 10403094675)) (node (lf 29140480991253) (lf 1144037459110920220) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 9371909873022863589454) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 127558584352872) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236557) (lf 1144013269854748677) (lf 1044956070835716132) (lf 18143888236557)) (node (lf 33539064504365) (lf 94565517000748) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 9372081019704308629600) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 8560136003903971360780) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3457357) (lf 6936696429023057936404) (lf 303109)) (node (lf 7046766629) (lf 9060614234) (lf 127558248792168) (lf 7046766629)) (node (lf 5973286983) (lf 8265069185507607035956) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 1022418280818081818) (lf 892971) (lf 892971))) (node (node (lf 95117487743115) (lf 3424633) (lf 7674674279463350894614) (lf 95117487743115)) (node (lf 26941189316623) (lf 1035926877187244060) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606508239) (lf 9298167921729048674362) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312604388730732592) (lf 846777891659677752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925139) (lf 810742499852582956) (lf 990893083829141536) (lf 12147925139)) (node (lf 101716973625493) (lf 6862999537914772619308) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854691524) (lf 1135020364117442638) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1711436586065756268) (lf 666609714825691148) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966595727) (lf 102263507779642) (lf 999902483180912688) (lf 14966595727)) (node (lf 139100906021045) (lf 9371756733043346669614) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287299617) (lf 1022405085738827788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 6936642382528994508814) (lf 3211553) (lf 3211553)))) (node (node (node (lf 139271) (lf 3227993) (lf 6936768486617095995412) (lf 139271)) (node (lf 3020251171) (lf 9060614244) (lf 3020251171) (lf 3020251171)) (node (lf 15638077641) (lf 1135006070466101300) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 124805307678752) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 3441023) (lf 7674566195271317061658) (lf 11745222795)) (node (lf 1071952929991475342) (lf 112156226453532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412361) (lf 9371873843126332932172) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056439) (lf 120958896332860) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 837765197128482862) (lf 7674737335355692335136) (lf 2214797335)) (node (lf 101167016493206) (lf 837764096207568940) (lf 101167016493206) (lf 101167016493206)) (node (lf 122610110882003) (lf 1135024762163855446) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783983) (lf 7674539165976971395084) (lf 17114783983) (lf 17114783983))) (node (node (lf 1297089471455658008) (lf 1035940073407561804) (lf 122058139222072) (lf 1297089471455658008)) (node (lf 1548449) (lf 9371864819434403758126) (lf 1548449) (lf 1548449)) (node (lf 123709622460577) (lf 1022401787338113038) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 999889286759481358) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3375461) (lf 999902481301864468) (lf 1253509)) (node (lf 33538393350181) (lf 783720896249823260) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 7600977394952135344186) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1022425978070679588) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 102258473926663) (lf 999900282681229338) (lf 10805715087)) (node (lf 1466419) (lf 1008923970718318620) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 9371954907919625748556) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564533) (lf 124809469526084) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416458905) (lf 837768495663366196) (lf 828752495550857252) (lf 12416458905)) (node (lf 34638710399003) (lf 8265105209906579554348) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288983) (lf 139646433263706) (lf 6510288983) (lf 6510288983)) (node (lf 3227913) (lf 999889286625263628) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 1144027563506122757) (lf 7969930291925018607676) (lf 88253503491431971867082756)) (node (lf 55530505150531) (lf 95665028546606) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 1022401787740766228) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 999906878945787918) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p40027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219c9a547778eee21ea933c73924cd4d2e2cd85990c7a1b1439f534984f2066498553478e02150a9a2c3bb24e94d0e1b582e107d14d06331933aa4a31ce492852f58d064bd299fc51b0a3a00da99ec15903994cee39c9240a6731ce43b253378e3e05641b4457782b215c62bb86e30ae14cd623c8477006d4cce397870f0d321d5a998c2570c69181e2f48606a65f17bc353842d0e36184a996c5ef0be608ba995d24f0ea94ca63bc88970ca14c9e32888cb11b6225a992c77710d94c8e465873ea6431ce41cd531f8d024c7639793190e7e4c6e465877910ca236493e531988d61a7c39786c10d8a1d542848596a62f233c433531584da49d2989c47508e600da284c50910cd4c4697188dea61f1b2c3aa530d8be217cc01b530b8e720c3c1cd53098e221d5241fc8a9107d4c1e35c9305919a233c4515303a4962282980c8db11414bfe3459126a5fb11a439792fb91ba1dd443388d90ef2232c39f86c50b2d4be634992f78e5e1d5a97ac74525e7232c976c77925d94bc607192ef84e60b6a976c8d90ea94bae38f815906c54ba696688d8a5cf0d8c972c6ef0af14b8e460888e858f098c16352e184ba0b8c16348999132194296fc4170c0d4b7644888a910ad4b2e3ae92cb058d4b6e328886b1152226a96cc73104c60f340c7928da51a1d7296bc7310b2e1b143a152d58c7e193c35d82bb09691d563978754a5a7138c2e052d18b2e121c43288db10754b3e43292cd91b6232a3f3c8a90fcd4b2e3f388a911c11e0644f8780a5930c4c378812906c518261f88430859f016430482cf045d0d3e023824703da083a1a2c3450dba0d3a061c0430542030a0efc165022e04d40ef92c78f424b1646487bea58703c40ed412382460484378406580d2019404b80b6a5830c241c952bf860e0d8a95ec045060e0c4c0a152438e3a490a95dc6e50dde15ba2afc55f0aca1bc295cd2b92252091489a52b98482090c8a052b7889a11248b452b5808a05ec04852b38bde183433752b183da0832957c2530c694ab63828348a55717c420752a98492091c1565159a2b245742219168a54f07cc13d51598896111c8ac51278e7209b43375117a22e449c1199122a22f08e411f9116a54b090c11f9118a54701641258090a543047c0a1529f84820dc294ec11f02f6050a936c23b0022000413f81ff24da0baa94dc4510976142a94cc05b08aa0242949c04325254a5e2f787370e2a1bc2949c11f067e050a947d26f018a1a2c156528b88be18da937c043018549b63f587c791921f1a417c8c7105d49a61c686d30b39497e22f8090a4b71abc26b525991b6200a1dec3bd1b01495e0f2814d03a1495693c85c08a131dd446e45038a060224284524d82b2074a923c4db08ce121a922c427006d34ee26d85c4890b1ce413683b9072d0ef65948485031e332c39c81871b5e1cbc38483bd10ce1dd446e830f0eaa1a8492a8c0e877b36bc3848b29090a063c66592570ef2232c3978d3b1b5a0ef437a92589a772ca4242818f248e332a242cdaf16521cbc92f8ccb090a0e741d483a51b5a2e9439a87010d121d443848d3b11ba1dd4433926c9a771cbc3aa92450d1e1a7c6078d3b05e609a407182da890b2ca492b87790f7221cc46588bb10761f6c3978485174a09849268dad0e021c24402838d05fe1b1c36983010b3231cc1e2886706e649a43ba834705c223740fa925b05112016397880510161dd43bb88dd10da1d54322859aa4d31cd4384926925161a1423480b5090e16fc0d852698b861ca40ea836b07d13686342926e890b4a3c607872f05e609a494980b1036206cc0ea81311b4236b439a87010d120f1c1f4875106d61c2493487290af616fc2bf8d630a32168c2a28d0907fa11a42424da18e5e368294ac3c307d14a4e9488da11b594a4634483c705614a3e39783cd0d42098c3ad928da4e60e2a92fcdaf1652495c3bc88cb248e497c6d652658bce1bfc33f9264a51734242d186870ea14a262998348a4af2364432872f0e121d5432292570b36063c665528782b215ca942c30906994a0e1ca83970dba196c3a852818f5e22e43cb527f8e3e1bc293ec72f0d3e11ac3aa86cb0b2d49ee18786f0a4db166c234926ca4f3492c439525f8e5e497c6d0c7430df6368292fc72f249a497c5d252778dfa1a0c1d68740a4eb1ce41878392877b0e743a187450dfa1a0c63983bd174949ce46e9271919e2012937c0b5051d49b62d18d08a4d70c041c352698dee3682933c30f04e60e4a932c1fd0bf9498e26d85c0a4c3116c31b525f84da1ce41ce839306122ca41d78c72a4bb1cbc43288670ef21dd446588dd0e7e496e31d8754a4b31ce4397925711b21de4465873f0c7a1a0c2cd8ba5030e09b41cb52578e721cbc3aa830f0c8a1a842cd8c0f030e4956139839aa4a71854393524787760c3c39c9247072549461878394a49f194446e8899919e2262925c8db11b1491e39c8395030e09b45d286630e62491c6d68683249a232c3bc88650b36492c2cc524d8d061d141d88b28a49711ac69d86450e62144436286cb1ac61cfc465877911b21d546d787170b661d92923c739072a061c32d8731248e166c2348d090b4649263808750a48f09cc60788670eea237492287671b5d491635087090ea9490e2f786a9045a184a920c7190ec918c62338417096118be317808f0c61) (ReplayFast.packedGroup 6 0x10420044058082101205dc03b017502de01d80b6817300ec05c40bd807602f20a4c04f0291052e027814a828f013c0a34139807a04e2067c04d019d034e02680d281ab013406a421980a2086210dc0510435085e0288216843f014410f413b807a04ea203c041080d081601f8204843b014410e4137807a04da20dc05308351076029841c8833014c20c441f80a6107a3acc72f0eb118162f486048fbb233c3ee483d919e20f243ec8cf11011e0e46d878290a3236c445483591b62142414c89f10511f5644f87d48f97227c3e5478d913e1e323f6c89f0fd91e6644f87989067227c41a401991720062413c8b9104d1f4e45c87d28f5f22e43d747a391721e8a410c8b910651fde41087f68fcb20843f2485990fa2162420c87d10811eee43e87ba913722a444d48959152229a441c8c1117d1fce46087f2905b2304441481f903e20b2438c81f1129218e40f8862909f207c4274839903e20e240ec8711039205643888148fdf21c43f747d790e21f5a3e6c8710f991dc64648770904b2324412480f9192203a3dbc8c90f6d1dbe463876e902f231c40b47cf918e1f3a36ac8b70da91e1645a86d48f0722bc36a4651913a1942039c78500e51df63c180728ef71df403947738ef601ca00cc77300311dc63b88018a51b0f34350872f031e098c946480d901a208447292f6a6971cbc9a543878e660e1a1c7c733071d0e263998388871b1ccc1c6473f8e5a1cfa3a2c72d0e89166e398859a8b2f1cc42cb45998e6216622cec7310b3917ee2f385fa8bfb179c2fe53d38be24f4a167c249059d030e08380c2a4931cd4924460980b61822978c6af25e14fd634f9308a5831ce496052b1848e4ac294ec04525394a8602292a0a52705ec94953f384b24a2a117c059045d10ce02d8432886f016c21b443180b610c2217c05b085d10d602d84348ecb1cdc3b252418e6e4902106c0470419032602180c8818b010c06243fb8be20fea0a1c0450285039602a80e48c2717bc30940c78086031a065c043019518462f786108c1f17bc307420b808e082a109c0470425083e023820e8423011c108440f8092103a1c9c73907250e5639c8394872f1ce41cb43998e720e6293bc72d24ed1d4639a8750a7bf1cb49ef4027808e009a996c05926594aae02492aa8edf1dbc00c53f181f610f49db53ef815219ba9f6c6f1025e4f9a9f5c66704f209dc37893e98a3e148401b53e78cce1994057930ca7cb1a6430253e38cfe07f414453e1861e4cda9efc7310e5e362a9eec5f30cce083c15753db8bce17a46d153d98e1e1c446b252878b564a1a9ebc6a10d3230429ead15b0bea4482842c5190a893e8e7d190850352454a9e9c45308b20fea9e8c19d03523d8a9e7d3a3006204941178368a79b426c0d48fb6804f01e4013820ea7973f3479281a31f79200e3968802a793492c43f5373879a4f22466d37311994f2635088d98e5a23629e3c6fb0cf61d0639687408fc322a43f052cd834638e286bd0d72076068c7b347438e5a1d0a935c26324d523663a092cd11b121264548848a1b74d5c7b581a321b54d5e0ce81a91eb5200e9ab8802910b0cac3fac88511521fd29e2c88311821f7a9e1c1fd1cf14f061198ea4a7534ea4039439b85960e6a9dfc073275202f29dec663055d219643288db10e61702447c88f1182211a9ddc8a91109034602680d0a7731a64301484d89ea0784426889f0f851dfe45c877f00e54ede27a938da71a01ca9c8c073272207fa9dac883118223429d9c17501214ec62b1856903a14ebe42d87ab918e1eaa9cbc17f272d22c646788b10da94eb6257855313d94eae0ee939ba7361eba3d0c8c90f414ea69cc877c90bf217c45c93a78f82078a9d2c7ef10e21e6a962c11502911e269628788a747015c02c8368a7431bfc459c8c111661b529cfc8b910bd4e763de8793918e1e4a9cdc8b90f814e664648788a72f042c048539580ae01641b25393821a0242519ca3314620242525ca49149602429c8c7c70ef91e06039878110c14e369c6877ea71f217c9c6c8b910951f263cb88b90f9129965318a65012121b60c180908ebb1c44288859910da21f440588e30716191c3ae52d98d421c4496c4549847607fa2a0c5410db615229c5c3f907e214fa9c4c317062a4c4a980c80d104221ba42ac8c110a9225e32886b72602225a9c3c6930e224caa9c2c10f012149a6399818f24d14e0e410880ca7030bcc16b537f85e60b6a448c8a91121236646c88030eaf1cbc3ab86cd070d4df692c88caa6f71ae417082d6a6f314442cc53778cae194c92053758a22165a9b9c8cf10e94dc6465884391b6210a96fc5e925bd4dbe38786990ea94db6139930aa61f105c301487b90f64c3a9b5c6dd062a14fc2058036a6d309cc9a2536788e2127a9b2c45b01214d8e3e193618f0201ca9afc7c10ffb22e43fe480190e220029aec5110aad4d6e30586348ef31de43aa53598d261d5244dc89b0ca11dd63ba88cca5af137435d4867861e4baa3bcc73111b223743bc87751196219c96b863d0e894bee39884690d024bea9abc77911961d029aac73904e60e5a9a9d3130cdd4d4607184d2a6471cc443d930f10ca1d543bc86c126454d3e46d8864a61f1cc42cd85990c8a4c3a3adc72f0eb54d362169242a6971a7c3ad52838e724a0a43dc72d11b223743bc87751196)) (q (ReplayFast.packedGroup 6 0x3652094c2c5042d049e09481270de155e641c879caaef09c411495758d520b5aab9d56b0ee512a632986610945128625486590941127624e848f0cdd55c609a956f86e220043d3556d8c020862ab5c7ab028d55a6078803b009e04543bd87a12ac9559e32d866d094902f60d480bcaacb06a409b5563822e067409b485f80e201b4034885f0b1518de230863689ab20e43da44cf899e13523f7c6a50ec90bb63be87ef05d91e46200881f0f21558631b955f8116164aaaec10f0a19556e0428592aab3125428655578212142aaaac147002a085aaa9c6d70dc6150aaa8c6530cc21292a4ec68b2939553e0c08592aa9b023c043850aa60f19d4983554b88821dfa972c71f02b24b9499b55498e3a1aa41168610aa8f196433682ac892f1a24245c7030ea10d9e24584970cdd0d7e1b386e506bd551629285350de1550e2ee850caa8304ac04f8391033554fe2ee8592aa7b04ac378553b8d4e1c743085539822a04daa9bc3070de154d60f8820e8f1f0ce40a1406f80de01ac03881ff0f9a1e9c3c79533826a003c05b552f80de01ac00880152a5d54c61ac83530de154be05b94cb026d54b608b81a3026d54ae25d856d085d54a604f80c4aa4f025406880b92a4b4e643ca5523826a537c0a45521862600daa8fc09501a51d5e92592590ead0d9637686e106c9547697b951ba4e60e1aa8cc0a102120312922d3e929e215bc0aa9244aa2f093c1075307a60e1cfaa6ed33529b95456128820caa271e5c3d78148a6cb01249b25511a6c201cc3d888390292005c20c550f91061c9aa86c70d0afe1552a85c705267e1512a84d3b50bf1541e3668386aa0b03b4075912eaa07026c068550181f203bc7e954ff8f5e051aa7ec03d008200fc82a54fb8e3a184aa7cc4491e2553de0f5821aa9eb3c1474f86011e3153ce3e6877ca39b44c48e685bf238d53c69f48572a9df1bbc2b952e1889e4b82a76c88311bd53ae0f581fea9d30a7410654e79c360c9c74654e58d061d12a71c739061e49fa0fbc30303ee0cbaa70c1050195537e3d087aca9bb1a9c33754db81fa032aa6cc6a125ed535e3f9832ca9ab136c67354d3861e0d8aa68c23f26c1533e1dd9250a99b1bd43a154cb8f1a1e92a64c273264112262348488a98f1a8460354c598ce363c0fe8b96a9871c243ac54c1845a0da2a5fc6cb0c8a165aa5ecc9909b63222a5dc7050de149ae350926aa9730eec32d9274a96f07d42fd54b58d4e1c6c216860ea967118431c54b183fa1bfc2fd54af86e652b618392ac915f0e8c45754ab849a52a62f78632a94f0ee4a2c54a58e1622caa51c311045d528613482b0a93f09a416d549d84d219baa4dc3e506c52da63408b68a93319ec3418b9ea92f30dc26d8c44a92b0e4437854938a12166aa48c6fd27f9523e1d48b30a8971a9ca25548d8c92165aa45c09d006d52263568764a90f1a0c39f4c0f8d42303a3aec18f0eb950ae37e942aa90b1a845f4525d8dfa21ee92e887a96d31a0c5b4548386120e52a40c67b1b514bd635192f4a8ff09e41cb547d84e65122a3dc3af0dfa1d0aa3cc8110f4604d2a3bc78311954d8e9b181daa8eb10442ad54738dea4ff2a38d47118f20e846685471875e0ea4613546fa8de0ebc1d58ba8a8df31e41d88b4ca8db0224207546b881e1502a34c5190a85519e205853ea8cb10a401b5463810a1432a30c30906915046a088764a8bf1e843bd545d84c20e2aa2dc6af0cdd51661368392a71b0c2437844f3889609149c684f2a8af1c2437a9446a8ab19ec37d873ea8a709b4a24545184ee09e499f544f814249baa26c8d50f7606c2a25c42d099951261db92c0a88f49742cb863d0c8a4bcc39f5445a496165c3228754a8874eec2fc544188221552a1fc6150822183aa1ec57b0e4950ee9748740a87307c4105543787e210ba9dcd3fd09b64ee446a46d590b21b52a1ac6a50e2a114c230860ea8671a9438a86130c1e093431c54318a3214faa17c23b2809035e13a80d705b550b698b8596a8570ebc3a054298802509e40f8072a84b1c94a11c8511175508645888dca83f09cc16f541d86d60d1aa0dd3250da950663ba88bca82f1bdc30c8726a82b096431b5413910621a2a08c663072d503e2aa885510d150363f7877ca81705ec0a1540984e60e4aa03c123028550163be87ef05dd500e3b88794a8031eac3b953ff89f211c426642f785ee0bd404853fd8d021cfa9fdd2cf0e8518c626d8630a7f31bd49fbc681272e4fc6967873ea7cb4df41c553cf909221aa9dfc5630b254ee63bb85c0a72f14449c3c4690b2d4de61278212a6eb11ac2cb536b85f60be4048535788d2166a987c77d0fde0bc297ec57f0e490e3e131838e908f211c42a8554a5eb097444d44cf8cc2133a970c3f108654b5630c8724a5a30c5c9b552cb80a64fc2962c03b277d4a3e3979386a50f1a8c96a526b8e5e4b2a934c73125a1236e18993ce919f1cb497a48c988d249a23aec7330eb9077e0ce81de918f010c94748c18e264c3a45fc67525f918c634d8630917317a49f248b78e3e4a1a1cdc739073522d60d59356915f1ccc93548a9809e4b12453c5e92771227e12a9396913b1cbc9bc488b8e624dd22a4c03f0a91220634b92e087171ccc1c545f98bce17e209ac03d0269180e2f48602840300fc1004203807e080a0ffc03f03fd100e02084028803) (q (ReplayFast.packedGroup 6 0x3b642df8edcad83125406256bf847e08e473854f3a9e60812b5ec44b088e3be29c8c1eb27215aeeb5d81ab034237fab5dce0b033a390ab5cc5a32a515aceb59877aad6f03c407c8dd0ad6b1dfc3bd878b2a671e84a9956b38f4204eab58c5ef1cba39bc6df8e011cca39840d7848115ca186457156af807a010470656adad36372c0d48e0aad3706acb4d56ab804601d406256a9acca3942b53c33f2d015a9678985bf1e315a8e3448667078e0f8c15696a186e65a02b4fc051009a3792b4ec09d01c95a6e0d68db885db1ad41764e8f9d1e3af411a8ea49d1f090c11c8e8e91f7114c47d56999cda5a5e78885bf1e2d5a5670a85bf1c255a4e730819d1c895a4670785531bf95a3e44d880907195a3678786b51d7155f6339957caccb17bcb32568b82be0594718961b1c295a260da8362a75f05249d7858aaccb5994b43c61d0c462c82b0dc1712c355a163c980cead0755ac3de56818be658d2b3fc5ef2cfb2c6430c8b16acf73b2c3918f14acf359dc6c686231b2959de30c861d1b1d59d67638ec30902371ab39c4bd086159c62fa8e60acdf057c0a4566d80a6013c716566b818a59a60158142accf1b8437585ef0be215d42b984bb086159962f796639652186459140bf812202fc986566181b6134ab2fcf0f0b7e3c52b2ec5f32cb7094c1075659831e595e288859891f717bc2f8856308650bb615f82ec91ef23dc47d8090acab23cc47a8090aca71244b28c457081d4e5637086ed272958b6022962cac9f1b843768362ac9b3a3470d83251d99592e2dc85b72c931174b23d55b0a15101e039881f080d59162f78ac1157e185c55e564388ae0424249850cac8317bc03d80790c6558fe6ea81a91c2d58f67348dd50352067c70b96091c9955660849558ac2b1dfcb0a563ba81a0baab1cc1090a0958de22884d6ac6b094410756339cb2394c1928e00ac633c2478b85531c6958be124822ea59712bc965562d823e58ae04f930cac5311ac2cd5627821e142ab12c6ab0b724902b11c6930eb5585e22a96168f031e042c556218efa200494f561f8ca6196c16d561d90662182b0dc11d028558661db9250ac2f09349ad4063801a0184031858b080a20a443056158f820782b09c1ed04155846083926ea3470b148d1550d8a225432b07c3152c1b09dc1c94bd589d2138c5ea50eba1d63de40d19050ac171a2c159560982fa4a82ac6c6f72b19581e7ce918f050246faac1d5830b85581602b805503a54bb697688baabfb1464a7155f98a8a12642a154bb8a3252eaaf7c7110a22511aad6d43b0ea952e628893ea918317a44605475828a51d299ccaab26722a8a967d2cf0b394ce6b029338a7d71cfc9679374a67356b455795f7154a4ce437186ef0a1e1b6cad68aaf2b4a23cc47a87390cea1cfc465934f26ea166454f81870d5652e455093eb264152e6ad286750e7e234442a96032bfa543299cd5a5154657bc550851129722ab433a93392bf15816ad6959aa67356b455787192671580e386857f2c031cfcaffd4190e494ce6ad68aaf154611ac54f86ab29722ab4af78aa10e1a19d428895a526722a942bf873f11a22154441950d0e4a57f620886150c3a183c554533988d62a7c35585ad267157e639f92cf0b2d57bead68aaf0b6e56b455787172b4a57bcafc8aa90d22187418787650cc619741c994e3073a1d2455686750e82234c4688891110657ee3018725082215ec2b755f9ab5a2abc38b87eeabdf1c2caf755f78ece2ab2afac6ab248157ce42888caabe3234c44a86b6abdf1fbc55455ed885a1c6c2b753a78efe4e9aaf5c8dd2bd31dd439f55e78c461c92ae6c3210bf556b638495acab93061c2cc55ad8d261d5446e8775166a2ab4a5cc3bb0ece2abca5c95c90d261dac55295c72b822a74ae695acabcb168c3a855cd8ce25732af1c09f072d5786271846b096149ee39c927aabbf232caeed24b26dd576e13683b924e957661e18346abaf08bc1b0558bab1617eaaeac76b155915de2da8576aba70c1cae8c71f06c5573e3c580b6ab9b1dac5528767155e1a4cae08a9d2b9713a433b95c70d6e57263118aa68fd74e643f555c79142571692595a0ab87562c39255c18b464922adfc7252b7b508c30155bb8e4e221e44188a4870b192c1c288b08f0b226c3c248419082221aadcc849096122de28c88b6ab6f4dd499288d50e8956d69678598ab671cdc38c9536ab63210445555af8d2619dcad6c4e90d6d56ae1308386ab534dbc55455a785c21ae2ad2c6f7154d568e38c8360ab431a4cacfc7090ea955f634987090c4655f497b559d855a0acc17d80c4ab371da4557536789f24d9aaccc40b07f5507647088df2776220c2fd872703ea5072acbc6e5068d565633a8744ab135624470487d90fa228aa87d50f11bd564e31185fb2b161c9aac8c5190b25563631185f8ab1721f445e5443a886230aa5bd3bb296d22fe34988bf0ea922b63f288ac966b2cd433a958b154656345e3558f856a0ac4103826f006d56361d48744ab172cd433a869326461cfc37d8bcb031e2a9a59ac675166a1cfc37d86fd176d562644a86b8966b19d43a286750d260e74ac483b106120e54a53818726462cd2ac4c39d061219d43498aa3072a061c99155878cea1cfaac2c6fd07461d02ac1d2790ea956069818754aaff19d437e873eaafb4c0c35b557b877a) (ReplayFast.packedGroup 6 0x4b1c0ed574389261412ba0c0f5090202e2b9fc09701715cf638b85b3092d4eae0af93ab02915cee12c8090addf20043d9547982ba5bbca3c5739812a5cde07480d0ae6b060c951573388a610bab98c7bf03c55cbe04e80fd01895cb61299298ae57149c29c9530ae5311742ef8592ae4f014caa55725803a009404843418036008c048433186820cc43785533a73254ca1f9c3f3081d5c8e02983ed28515c8622f971f8bae1432b8ec331041d5c6e3538610aac70594ab15719825a066ab8bc33d2539028e05080a30cdd5c5601e81e30f7e1f043d0877f001204dab89c2c5019d584e1239612ae2312bc06843b5807a0ed2b87c03d02d211241da570d95a22af41d18b24ae170fb4300841aae1303f493757078a3215e2b82c043020a0242aa1c45d2a855c0e21d83ed08321004264c8251061125e355876487930f2424b44c38986132433757018aa60522b7fc117064a04d2b7ec28101754d6e045808d26b50a4611b8370850f0a1c31f8290adf71df4b7cc80106e15bde02884410c021df4b7ac7d704355bce01f8163009e1134a6856f1847a0dc2b77d4df026d5bb64199361000a1062b0ac0f72c290b2e05382cb01c95bae0ee92c7026d5ba622784c7286d497e087925eadcf0b34117802d01c95b96020844526c13cce04d80ce916b22d479981a11e795b66b6c81ad034236f2b71c6670be65af40628087020e083c1564ef18aa638da05ec0f101793bbe77885bf1ddd5b86b6d81a12d855b7e052930cadb7392c2df8e48ada73ba40d08e50ac575aacb1556bd8cce5af2b63d6c71cea3b041938e06ad8b03ac6f956bf88725b149e056bd8566545c15856b98d6a3992b51c6eb0db20ff42a255e58646059c09a54eb82ba51e608a814698db17bc636861d18dd4f06b5e8f0108863c4a944d6bf27823a32409c01503fd204619394ea901f05b40b28e14876b4d843d28136817f0f1c13e873b2d464a24955881110265ae4b6980bf2bca05aca3c96651d7a394407b96db1c6e5b7c1da880f0f7e076ab6fc31906465b76b0d8e1aadb705ac08c9683ad06076a05fc6890cce0f1c15696bb2db608243448667078e2644ae08141027e5aac05f56db878e17cc344820f010e022cb7056d3878e204c34486d90ea24aac94496a32db65a8c40992ab2bca0be4b6956b990264aac94496a30d121b641e387512d725b7cb6cce43033e372ab5cc689078e199c15982b1049e204c95596a32db1204e1e386670d12204cb5c82b3049e0ac2b5cc689078e204c04386d92d721d42409c813004a008c1e386670dda5a6e1c9819a90271a2436c83c70ea24aac94496a30cce264437685f304fa575cb4d81070566083c18c8349023e4c342998093102638a4a7996e51dd15a6e34483c70db21d44408866713220244b5c8689078e5a8c36c92ab2512199c4c886ed0be609f4159820f06320d2408f817d261a024c4098e2929e65b8c77454f3835a5b746ec4e299d8206b46e34991808e010c1594811a5564a24b5186890db20f1c3a886670dda17cc13e873b00f6020c044808f08722044aeb8e2913220acc10783190692047c98680931027204ca3cd6651dd1204e39d83b510261e34b328dd901e202da4c8c6ed0db209f414e809f2c5a0d1c986811329e62644a3c8ecd1cea0c9cb22547982ca5b1ca3c83b4a9e71bb436c83471dd23b04b6396449c53575c13e969b1dd23b04122816b2dca0a7404f95292c5a39e49868499092a5abcb6381251da63b6471485f501f2013ca7956e5adca5ab2b4dd5d7035a06ac4c8969b1bb2371c29996dd8e46374a4c8c6ed0db209f414e95292c5a0d1c7018499092a5abc70d8e071c26383411e83210bea05ac07c899129e5575e33386ed0be61b6415882ad2c5a575a408d2ab25125a8c34486d9078e1d4440896dbad765b6cb6e8ee92dcb14ccb71c7231db95b860a1802b2b820312b6fd6db2d765b760d08e510a661c8c72556db9d82068471f4811811e4aacb5188112db35794b69c3c725564a24b51827d0e7659943768667073217cc7748e512da6083c746832115620dfc77a56d39dd21bb42f986d906320d1c1da94e9102637643c680f12d63025c05b48118cce0f1c04792ab25125a8c34485f304fa1cec156820f063257940b596651dd23af41da88110ffa4a7aaf2d6651d994aae2f7862ea51317bc94495e526625a8c34486d9078e4aac3a895e50cce1bb429983492a2e0acc08383e71cde168cb6c55178be6545aaf2c6890db20f1c3a892ab0baa4a2429986ed2d460d2433385f3055a083c04592eb0b254a262f886890db20f1c3a892ab2da65a8c33386ed0be6023caf296b1055a4a2410756b188ba118404780890be60f9c73796d929d214ccb5856d99cba396433386ed0db20acc1a38e532a5214cc1908e391c020694b2256d781f603b46f956d388b25b42af2c6890db20f1caf256d18b46103aaebc349041d4aae1e386890db21d44b5195d725560f9cb6852ab8cce1bb42f986d905620ab424c853b25560d24047820eabaf5a8c34486d9078e1b8432e86eb0cce1bb42f785f32da60f9c15882ad020a57042a280c502f200ac04e8143293e0824aeb56d58dda1b841b056d3ad465b462f7862f2d9f39bc72c96cd8e46399ab65c2f32bad5b263918e6ead8f5b1c70583211c055b1e19183251cf15b162eb9558ad87)))) (q (q (ReplayFast.packedGroup 6 0x119c44d58738d46226ac38c05900b6184ac37c66d055d1f5610b87d50f6160863489820b0db023c117586b830e4db2c34c1ed045d619e348861d0e161812c32d39d03b9618e30e870b0e4d4d061879340b08317a4c20586189ba120ac2fc70b0c05617634a8d38b0b71674327838ab0b31a54c2358578c9e0e32bc3d7870fb5615604f819ab0a708b41b048898c462222bf1d5492fc6490ac28c8ad0d75613e07c93aab09b04b40cd584b811a022c31c48898cf217ec444882d0fca229414486470d71612633986230d6d611e26e86b6b08b563443ec87d0d6d610e2ce86491165610638988b2b07f08541b58360b07b1a9438a8610b077196433682b2b03f11c4c0f5839808e010c15558378fde18bac1ac6ad248160ce27c983188e21292c17c6d1113560b6b8481ceb05702d4342828cb05341f47cd81a92295609e342889ab04b06bc8a5582388d6167296bc69525ad608630e86b8b03f13e4269581d9b4e18646d65341a6824c8224dc48d093619bac0dc8950d7543f687e913f033e3e4aac9c6732b253d2e0d581ad1e95606631185fab02f11a42ce581581460312aced59d013e0acac09c3c1262960462389350b01f041c065580d8ca6198424f580ba4ce300ac04c6970d71601e039884f09e160168989063033a43dac01c05b085600dac00c24b045d4cee356933aa5b74b6c2ce57ff82125deaaded5bd0e4d5ff643e94b090a3214445057fb845a55d2a60c71d29815fe630e8da4afef02b404f84a4afeb0ac4b9782d4afe70ac4b97949eafe3015c02a81d0afdf49d43319240afdb1c2c348861d0c0a508c39357eb8b5e038c0e757e99122181a9a8c6af26a15f9e6e497e51c811946234865111364e0c43588c8a85b4c24288942d11b95f9604f80c8a96f188c37b86732b12588c17088e1296e0ab2bf1c25908aa18e2acbc6d72b2d5f869dd88950bf609fc35c57df845a1c74aa483610c2a0dac39357dd84e64b02bedc67b0df617eabecd50f2c455a3e399968eab131a4c33996230c465622bebc25d27c54dee3549549045a18549bd57d5a4865524be9c455085d56eeadd86b8afa302d41d58f78abc7032405095e2af9f53b4b1157cd875a097417192772f974f8cbe4c7e511ad50eea1d92f6a6fb56149be88aeab570c041cf95aaae2b0594b8a54dd8bde5372a88c04f2a2149162da9244a5a31bbc968524f8e5e493abb6c43f2ed95e362eb978cadf308f4b7c56eb82ca5baab91c43b2e455bde11c96f6abaf1954aeb56ed80a65bb2ab8c1672ae149a62349268af4f1134bd353ab82324eaabbbc15f2de1087611c821caebf1c24bbb56e382be5d7aab4c6552dc519360af9568870b19341c2463784b218daab0c4612ac14f7632a93dc83bf00f40ef57b382c65ecabcfc1672f3d4e4e02b9392abb30dccaec56ff82ce5bfabb2c0ef2ec95bf607996fcae2303bcb88570b888e5c2ab80c1632e0120461198810ad1705b4b45562b808658aab73c1012dcd55960b29564aa4f03a4a93556d847255b2a0bc70b282d5ef638a97bcaf571154bd54703877e1c0ab94c1812e515dd623a9774aa1704fca85571d84a25c72ac6c6732b195af632a96bc91831a6c460552b88a254aaa8fc0e92a3d53a612794e8aa0b03bca82550181f654025b4c67516d1526633a949891731c3c45c48a982ba22a2453c70f114d5f1e07682ef2d0b5a143f44a9ba6722a6ab84c09d2e110b2e08082caad3b03f4b4e47ef8e2a1fbaae0c6872b8150de22794368c13113c30452b1808e4ac2999c6af01c60b7a927c5e9249e4ccabc8c30d2f215f160c7859aaf8709a416b57c1a6020e32bdfc50925ed5ef62db87ee90db095443657bb849e082abdcc45f2f6f095c31c57b5889203ec3b9453d8212032a296c52d0a7a1bc2bd9c55302320522b0ed61d0b155db602985532a235444b7680032ed95ec602781630efd5ebe0f58200a7df040407282cb27dd5eb62da8570af57182c21857a98d5e1342bd3c2452f4b05bc3bf57a38082209c3bf800d08015e86083977aaa5f198c33684d680df54bc037579f864a04ea3c4c78903c55e7608484952a515e6ea19862eaf33194c33182ac805300a4207579782060392063c109018d497e12b925eaf2b02b4055866eaf2704342865791861600dabc7c1030a095e3628185a30ed94e4e0b99392a71b1ce49c6448388ce120aaecc3072bb15e2e2288430af13150429f87052541556e3c987ab01a2003c0a342dd8112556a16ac2dd0cc60b52bc3c5e90d224ca268ac5b10b6e3452381d2c10e06196c3a85773aee6127abc2c3a7159d17f646993bb0bf95e0e1b992beaf031b741b1577f87420e22bbec1052ef7027c93757798cea5612bbbc6f52b595dd6060826f015d5dce345926f094151e608a9478aee30574a9c40c78926031aa9ec27d042104b6096953caedf0254bb7421d858a0872bb7c0e901715db63d88148aed707ac10b57698082110c9b0576788a60242bb2c09b2e2159deb3b957aaec7014c9d35761907201cab60c1092d810876300821caebf06740ee575d8346025c07a93a92e815d6e249840eaeb30c94b78575788c25d3215ac7b1028d0aae155865b05695d5602983b4aea7152c0a4550b8056009400e80312a155d460a484d508395d3e38e8634ae9b0604b82574b820a5d2624c80c4ae8f04140625745826a) (q (ReplayFast.packedGroup 6 0x2ac21186ef05b6227c1b159e383020244229845d099d67862da92e5266e4ccc21382752a4163e607186af021a042cc7c59dd8ed2677245bc58d116d677666599dd0cea1d9c66659dd99761d9ccee8cccb3bf14bc25459dd8b6e1c5c24b8c9709c62f3437a873f11a6225435b86231985676e1ce95c0979b332c3498697199e62445e659d9805a00c40cd59d781c613429c8c233272155563d787d32aa9675604a80ceb3a70a84bd059d188b2012402a810110d95b8e07596e3273a3ccaa21d4170c32510ace7c3c1335167362348685016a121c2218488b39705e495059c981925f9413c8398b38f00acce2c0850285506e39893970a22506ace1c57f2771670608384a0b37f1874cc5545b84e6516acdec51126e966eebed93b528a94d5e0c79356b373063cb1459b787fa04c42a359b5a58e04eacd9c5410a36103acd8c115076966be234889ab1ab19fcc6a58b98dda62e2201c447080560960d49824abdb169caf646078e1e181ac42c667310952c633f94b0ae3b07c4b8e557380a255caa0ec6f72839656e179995aab6356c4cd559ad810e18e2cd5c469090d221633f94b103fa2212cd4c6892491669ec4f810103a166961d083a516a1668e9e6916c8a0b117428258958e2a6252cd0c86910de22cc9c1864b0719667e30a998ab31f0234cc7599d8d0e122accdd31711151566029804f0ab16666311998ab32f038c92d448b878a122accac8953315664e33999918c46579c443998ab31f0214283598d90ea1702cc5c69509c61adacc4c6910d6d661e3118b2686f30de495a5523822a548a96bc67725ad612634a84e33091651e38d9946b30b4ed439f598387e2103a929d253296966063679386b2ff138c35d597d8d261ada3f5c7eb05d565ee2718d0cb2f3060c1f453af82c64ebacbbc4e709610506382853f0a8610340a0577f831e5dfacbac1ed2cb561d63409874b2e7198425345958d9e1654cb8c73304c219e444d596fab1a579c1fe857b0a7d579e37b95e6b2db1a64abd4cdb89c613a466d4c2d89d230b2cb5c0f726c55f8637b97e0b2d30e9455e59678822133acb2c4590a8d05060a08090b2c709a4bf9596187fa151acafc6f70cfa17eacaed95d169a0e84549595d873e0e94560595b84d20ab2cacc0e305e61abca4f59578afe1702caac1e92fd5654e62f83c317216546322859cb29f187446055ed8a321634af6594d89d255f2ca5c6cf0b3965260c79816b087063cc215947885a15e2ca2c69f1889650e149829f0cdd65066c094b51a4961f639286b70af661f2c9fc66b05b564f60d68fb2a6871a449a1414f810a053ac9dc61d114d64e61d5993784ba0b8cc155935874a60aac99c18f18ad64c69749454b25f200c1c358458c466112bf0c6232fc164b6329992ca6ff1ab49bf592daaa2129c22b850ab257021417e5929884e0feac93c6930d3e34bac92c05700aa0722a6bd4d711a163a6776889aafd363a4b11414f829e0794c4f543f88ce1adca1f84b0a91b234446588b3269e523242bd7e910ad648e13198e6ab87188cae1958cb2431ccc130982788ce609ac8fc61d0c05647644e991b8a124c22c8cc6932611645ebca819ab1471cc43aa88df31462372c17c3a504c219e4c175915a4e6588ac89c67305c652c49e2d3c527c561fe38e987eb223027cba3590f86020cbac86c3cd2c451fd60fe94b10fea0cbac85d3e90ae964261d083a51691641e18099058e1254761e686a104c65472c81c5fb063a1c9ac80c5090b3163fe33c867716cd63f645988690b2d63ee07186af31f34d44c7bc66d05b51e1639785e90d321e12bfec2e30d2e188cbfe86b8b1eb4ac41af58f3871a63c692c887eb1df0c1c1b98360b1db09d416f58ebb0ce60fcc3158e991ba49c4ad558e78d46119c994587388d661cac72c0e303a14e6e9cd814ab1c7198c15858e1875a637e350975eb1bb089c1b058db8d065d7ac6cc69f0ea9635e938838cb1ab1864a5846078d32181a9b9c3a704c21a0c9b958d3879a5362c68d2672c1e08ba46dc8db024a0dd41b157ef8e320edcbc1925103865fbac67c8d528f54f969f28742b19b1f3cbda58cb86026326131838cb18f188c6c658c584825882c61c25b26f54d0e30e986326861ae2a3bc30128ee5612c60c26905e65feac5fc67311355b9e12496e6b17b092417e58bba9321cfac5cc6d925620d1ac5ad8b5186562de0f886f0aa430c44a9058b598ce137461f58b38e2e1bc2c58d549163162be3a78fb2866b0cd437858ada4961f6ac54cedd315162ae0238045069962a6c418f98a49f1a6492758a781925f9413c930ab14b038c16a58a391664c5ca4658a1848e08baa1dc6930cea50eac4fc1d1039a0294072589d812a03a405d4d158b723452c4dc5b7248162662dc8496b09b5e54c264f55835e3d523f2d82b0fca21bac4bcb9f0c322e92c4ac6a50c1d624638b86ad312121e644a8878b12716e43f758918b6e1d92c47c7170add623630a94b4a28b05642db81d09ed73dac8a384812289622e2f4869b08d6226ac44c1570a4204bac43c71d06c152962f494a48fef1fdc46b58858dc20c3c98581992746065c986588381460322c17d82f07196206601822d1b0960462d79810b0ff1a9c307587d89b217920cac1170329100e2fa8402b0f74ea4bb7587988961dfac3bc1a31ee5604627c9810b0eb) (ReplayFast.packedGroup 6 0x4cb403f807d01061b6cc469a2d125e0eac4ce588d875a0ec447b46dba7c2219cafe86db003e092c11797bd14f6333c4d0927711a64eec3418a4304ba01fc03e808314ca693c0fe97db311a2802afec86727c2092c9969a2c8db7219c00f93e1049608bca6b818702b21c7cafe86db34de585c2bc85b534d169be0c394b534d31a84c6d872f13fa2904530846b2c5267c443555fda7c2219c125932d2bf9535e433830f02b253241ca83d700fa006cd2b922ca4ff14649a3522d81ca07224e8d4d70e81270ea90927e935f1444a2b49a98d021bd430e95f127f9269ed3489b30ed669bc02a805b138669a44d989a7135e26a42ea9235202612bc91649af89f2133a4d3c9c934d226cc4e1805b00aa69cc4e89a71134e4c7c4d75a73b4d21da44d954478dea511ad38c9a90bba133ad37da690bba26cad34c5bd00f601dc2c989c30e3e69a2d36c4db331969a628c9a5cb31b69a4cc65a6ba6de0882d34d3170eea4e1c36293fcabbb577411049c393861734d0ac07b00ee164a4e1c9c3136e68544d4857b0b6667b44e852d58e164b52d33c69f2b3d665633d936f0c2e66544705a15936e17344d9857b34ce2744d328221342a270ad33c9b70af667b44e15a658d4a1c54c385a6388d650b29a8d351347e665ad30c3af34751fde1d7947b0fee0cbacf4c68333d15cb6023972cb4bf04e400a8202b4bb015c02d8578a807500c0685a5b8d164d9ad2cc71f06221bc2d2bc5b503995d9e02d9766b4ab11c42059928b4a71a243a8577f86025dfaa2ec3a528b96946187936d03865302d27c7312b6e1b3cc395a4d8a226102d25c3a704c20f34d24c6a10d8168e6d1c9357a64a4d5ad23d34f0d9e4dd2d22c1873239690e34183b10e81690698b96289f2b06a47ca58238a22608ac28c6770d2e0b8cc28982aa4e749cc1c648b9a62222e2d1fc451086564be18086fd325d4b7e38992deb47b1a9411594fab17f11e407084d6aa37179cc5f53278bce19ec99393c69007200c1c648d9a77652c2360c8d90d821b1ca8d46c1a5ee1b0446c5a3b8cea1d02d1cc3a70d06098440588d5031e1d04363838ca70309a49c05a3784a60832d1ac31504ee4c82d19c0a3018568c6187870506e60edc1a3544da89a49dad17d61b06c568b638095fcb4570eecae05951a4964d3c288995126114b7e34d92deb4531a4cad65a278a2222cad12c1fd1ef14e063569380b447027c01b480d8da61b2c1e6880d071d68860e680a503a159863828047008a0d2a27dc4fb2cc1614e958861330a61842667c307199d687e38292410cba56cad0ec55526ba106c26a8146b4371044a8640618f4600640308134b43316dca875a1780a24e42d0ac70b3325684e30c88c0b42360ec2515a0fa8aa07d446993bb2fb5648e2f399231142611ad06c14526b9682e38684170d3656fa97ec70d25f9611e34a9846b413115421859f18bce67c2c91c7333245681e0f7827aabf71c2cafd4399876e0e62d02c66d093d680e12d930ab403188c34b82e3260d67fe30a841131295f3e38497ce996332c435c59fd882267ee30c88a6af9f5f3caf355bf8c3256fac23c623308d67e61e69588b3ef67dc2e280f701e20a32cfbc0fb01ea0a32cfac6f30dba5f7acf9c14510aa4d72a22d34f288921360b680f9109967c633f92f4a6bf05ac0f1935f06e167be345849eac4303ecb1059ed8e125684a7695e6b3d70f343ad59e984ba2262a83c75b0eb2191ca8359e784c661ca42bc8570ab9679630b88c0b3c3061c2ce59dd8cf64faaba2c11702ca5d12a32c6a70456134c26680e128c960fe468888311a6224438586f30dba1b5c302983f0e4d651e0ac9946b0a711541298638af7f09ccbfd573b8dba1b5cc29558380a601443034427884e15e2a87d4490cc61d92a23c70b0cea1874b0053f18cea619caf9873ea4d3112cb7d4ccf86e64baa666d7bf1139332e384950f2b4132ee34a869717d932c607d98c4994b56842749254992f1a0436586c127e24e1a643c87510e64c5c92593870d961d624dcc45f2e7508864dc82210ed632ea569c685016a49a2110c221249626e43b38ccf2b42332a110c9b90442329445d8767199e332c384857f2bce330a4dccccd15a626e46674ad3999a1bd45698cbb044232942bf9625192e332c5e6c4e30cea1704466873e95a726e43b48cce829b05341bb83629377038c9a8925b09fa10ca4dcccb1044232942888cc30df61c44a23442388d61a7ca164221844222dc65d4221b3ba333c4dc8ccd04422f343848755196214642118c870b461c0446f888311c24eec661996f1995108e384846b0846332a4dcc22133ba333c4dc88cb269e492c93e8cb0937326e498c8cb093731cfc33a8cca884719dc274875511c22374471883f262e1ddc243859b0b8a067c5694221992e589466781590e3e16d45e689b9137608849729337084e1bbc1898311006e15cc07081d103aa108c0f48cba884715ecac14221ac4a333c0ac871f0b6a2f344dc89bb0846092c11092eb0dde0c4c2b985790af6109c01b80e103a207540f48cbb2b071c24ac14423937626e4c7c81590e3e16d4117802d00620c44b83871f02b20d8c4dd89b90b6a108ccf081d101b60ddc04859e18e3e05641b185b502fe024407f819b03a563e60ac871f0b6a1abc071924d03a263e4cf082270446678ca7885770ae6))) (q (ReplayFast.packedGroup 6 0x1822a7cd4f9089a112c78654f9a9f23c62d4cc441087e3c62b29c5f12ca56a5e78986011d396a5672a86011cdd17f633d86fb0bfa5152d49c447089a3bea77acef51cdd6a460cb819926196a3e0b693a694e336a45388c7ab51b6a2c5d68a9707522d8ad45da8b19aa0ec456c5a8b874e0e9459958f1a96263c4ad55a8988c252a2966d2cd350f06a40cf8dfea953095ca545a858be64b7ad41ce5704fe3972930c5ef04b24982d40d5f9081d69fe6e58ed309023b62a0bd419282d69ee6df8e570502394ad3cc20d06760ac2d04c24d045d5b76a58882d11a249da966d2cd1c015b2e124932cad873ae474482811ba959c611e82411ce5575e9588360a88717bc2f88569086539c673885f51d31509699683609deb59c47294a7dad86397206ec0dd284a29f49558ef506321b84376836306c20d3cb0d964c9deb4aac53e93950dc21bb477a9443078a2b14aeb83db1cde0d8cd0496dcabaf17cca2180bf1dea0f141088e8d16a2037432e86671d7a0b8c1408bbf1bb25c2416d54439dea510c06e865d0cce31f41e18bad07ba3af41718c1905ae0b6c95897091d1a0a046ec4ef594fa510c37086ed0bde17cc36c8ef518fa0d1cd3d82092d96510c333927519aa3ba453e93952bae69e2d3dca7d0dda1b84d3d4ef59dd2199c93a8a7d0dc21bb405f8ef534f762e41b04ef5817e30accd28ac494fb510c06e85ef06e65a0431794251d1a29f463e80bf16a20f64774827f07c63af253ec3d90bde18bc06e942506e65a0474694430cce49d477494e714fa0f8c94e8ef51d7a394413f837f16c529f677486670caa02fc1598a7d19aa58b4d3ccef506fe3942d3ac3252ae168262f985f1033a06a47288dd9013e04940218036a887510c39d80dd0bde18bca12876d1e3250942ea8f1ca8871cec06e85ef0af669d4d0483fd34f20dac317876d288617c4d3d8089081e167c78e5a7bb4f66a0470d5a7b8dd61b640989a7b0b3e150aa21c6750bde2cb459386f5288569eed3f8e512a5237640d781a934f569fe0d2819d34f73ba41eb8e6eb4f369e4d0483fd0af669d439d80dd0dd617bc2f985f10db218bc3b69a810a8669fc2cf9a7b041d6a0629d8f1cb4ff19d4b268c710df66616cc285f8b4fb0f0c1065a79b41215ec39d86eb0dda17cc2f886d90eda69e41a583490a860f0c2cf820d34f7023c2075a79b41214ecd3a85ef0c5e3c72d3bc6910d2a34f2d04da750e7668243b65a75a84a0372d04c5ef0c5e15ec37586d90a7e171c78f57f981fa0242b6fc24d26595ae604480870c655a362748b9aac5f17bc2f89a08a91f1a4437d9306a84b188c2f797f8a78704749f3429b8be60a6c96fc24f04194b7632e86672c9e06ec16d4a77ad1a3c7253ace6f2d72395a538c1fd17550d9695883648e5722dc6b546059d1217d477e42f18dd61b640fdc4590a8504ce007956481bb36a42f78daf0cce19542f9948f01ba49d466992ab03f604cc1ba83730c0a083cd3a41339b5217bc6d7813305e231ec1cf83a3175602fc6d942f19b5217bc6d78619063239bc7668ebd02d6090407b929f0ffe1fb417883a5166107ee0fd866701ba49d46698da90bde36bc37685f30db20bd4179820d175618141a38c7b073e4f0a0fdc66701ba49d46698da90bde36bc37086ed0be607ec5d586052c5e0d82302c36b06e631ec37b8619073e0c0444241fba556199c06e927519a636a42f78daf0dc202fc17c8db3265a63bc63d83a30267186477440dd8bde18bc1ce8da914e229d42f78daf0dda03741b5837334ee0f54b408c7b0e161bdc30c8e8d03f63af40fe80f71756529c05f8cd3166236cc180867b0e82274446988d102664eec441930f0bf2111439540dd8c0a0374047845308ba11646d48a7714e617bc6d786e10cba199433386ed25d6593c1b08d6b02a64cb498680df05b613441798d412562105c73f8f0b0bea3bda302d48f1b5229c453a85ef1b5e1bb430c8ecd1cde3c641ee816b1d7a09049758d6b0b0615fcb0a42f7824a5b7a06eca7714e617bc6d786e10cba199c37685f30be215ec30296d5042a4cb41b1814502ee024417b80d705b600dc06e81571a8235ac38992df082e4b742ad46058af636a42f78daf0dc21bb41b082150446305c34e870b0dee1864a128604a91f0f7c0ea9a770cce49d46698da90bde36bc37086ed0c3218bc774948f017e2eac1cf8361317231eaa47d48f1b6569de6d485ef1b5e199c32a83730c5e5a0463d86191d1a39bc0fe83d707c269d61568baab4e737ec77a82c51d4969c61918325231969be1d7975eb227117428558d184ba644ac42c45f2951600e596861d166157f640c88170f5e1ef4a758f53215e4f8607881650352076a433d349061e219c9f083d907294f86929988527c26344115871f061e4e8c9f494e302b2219c0cb95fd300600dc29a83fb0cda0f6493a46078aea10443035a698a3215d2d20da4111b9634643393e104960f64c68590b8cea4c72303d36f2622181ac46d12122620a047b955fd8e3e08acc01990aa9af1ec40a552538db6499c1ec88668db7007c9f0886704960dac996822f2f7a576c66786db12b625ac4bd893d24a668b44bb52538e121be43419277263a23444b2888324a51b6e66788672bb6007c9f0824b045e5ef4a6b81870db625244ac893f0e1257f492e89568db7333c43393e10496) (q (ReplayFast.packedGroup 6 0x3a662f985f10086688a176c0271df26b0c01e988502523b0c0b381ff1bda01343bd939925161e9402b81310cba199c2f985f1008e0d2475682ed063204d4089800f022e00dc722809f1b9a02dc13e9a3725623c0474c82d90d6a0afc55542ed825204c41a48ead009a3b0c0b3803d0be60d3cb2e82111d323c0413e82ec83ff009c77c9ac325161e94c42805702523b0c0b3803d0be66b3475681ff1cfa011c17b8e45022e04d418c8323069e59741088ed31d323c0413e82a535a237349cc967283ff4a2c3d29acd1d5a009c77c9ac3310a015c0948ec302ce00f419296ff026a3914004801505ee1dec02187c71b9a0a040ff5acd82523b0c09883491cfa5bfc0e08e44b58703ec07c9acd1d594a2e0138ef90f964a2c07d80ef35863ab46f68e9935930924d49c2cd26594a2e01e80271df262140948ec302ce4d840288e99001204a4761928b069e39f419288f8b10b10e4224843d35923bea945c3192ae1009ec428e45022e04a4761802706324a2ab58c1770ace164a945d28b2ae1009ec428e45022e04a47618167004e04d43d3880125160dc2b39c09701e602da013d8851c8a04a4761928b02ce04c401e86e10dd61bb437385ef0be617c436c8325064639f476980470692083cb2e802704220d3c1528ead011e3c0413e8e991b9a03cc02896b10f161dfcb939a931dee59cc9f65abf850a2a02c42d8851cc204a4b44c6e10dda5a22c42d88501d66b3a945c5ef046209149458f00b10b04a4761816703b604a476187c10f861fb4b178e7d357e0c64c425abf82523b0c09883491d5a09040b3803d0bde17cc2f8965d04220d3c1078f0104fa3a64047972705d63bdc15f8431097a37b2c42c1291d8604c4b178e7d06923ab412087c10ffa059c1b85759917a1c92b17c7c10ffa4fce0b39758825317bcb1781291d5a0f947308165357e6b643e0988527e63c02d6cc0f703b56b3e77f81c51bd962160948ead04860f9473080f702ca6b3c01e98850efd04a60949ae3357f6afcb1781a91b9a5e7477e4129b57e04a43d085f335b23734021809f29d2674c73e8ed3064e0f847308165026a044c08a930d00ae38aad6cc12927326b6cd6c8ded012a02dc13e9a8535c239f2d6cdadb35b204a4d6f8e7d07c239840b2953335c30a14d705adb81e26b8ad6cc3192d0239f41939ae0b57f6afc730812927323914d6c8dcd03466b6c1f08eacb5b703ccd7296b0b5b33914d6c83e11d5a6b6cd73811702521e840d2813506320c9cb408e7cb5b705fcb178109008604a43e3816902ba3bec715845d25464e4c74c82511cfa0f5c769827f10216b667309abf9c8a04a43d09562ac5f04a43e3803d1df26b6cb178e9935866afc75683e51cc20594775823500a20af4d6c9404b5cf0f5c7695ae58be609f414095151cf96afed5f9ae2b5bb5ec43cb5abfb5ba37b4d728dcd012a04a43e3962f1d326b0c0289adb1df24e6401e8165357e06a473e976f04661dfc3e0879701a2136c0ee5ae587aa17cca748e7d2c5e3a6409487c70f423b4c193881104fa584404f8e45022e069409a816535c70f847305add82521f1cb178e9935861e8402a9adf1cfa0f84730816535ba010c04e930d02266b047698327035604d2d6ed62f1d3204a43e39ac335be39f46e69add35c30f547695adf80aa095409493990be6011cb40820d29d20cec18c827d1b9a3b4c0d795332d62057472282f71c556b761428810b5873be42f980fb01de03d47568ded1b9a6b04a749ac31da639f413e8810ac5f6b6c77c824b265a58bc07d80ef1d5a0b346f65adb88726b6ab17d62f06aa38ac0ae9acf007a6b5e9b087b129d56b4e1f28e60ac5f092c99682b70be66b4c3d8879935ae3ab41668ded33aa03546e684ab095e53a477b8e7d2c5e08fc7805ad78bde090cd6b41298f5a6b4c09458858bde17c421c9adb310a3c042208ef7086212ec77f588584b26212d6dc5ef282a4f02d6cc5ef0d6a6b5e3178f0082533a64d6a8eff025205940de8e6082533bac3e8803d0be66b64d6b8f0135266b4409481eb1cfa011cb408251041a0ceca298ed335ba37b407680e935b56b7602b85ef0be20bdc722837f0442180477b84c70ada10dad6bdad71dd605d402b80510fa26b7473e81eb025304a40e38decb5bb09642f980470122621421c8ef90ef603d407d9adb9b9a53a47565ad984724aac7805ad78bde0224d6c823935ad6b66073808900a217bc3bd9a9335af50547805ad58dc21bb41b45ad386aa53ac7155ad180a208e43bd5acf80a2013c74c83551c556b361f38e60b59718647805a9388726a4c2209ac9a8863bda1a4c6ed0db20a6c1a49516b58f1fe41b85ac5887252a49e05ac3813a5842d60c09d01856afe14d9a851da609f40d680b6b57b3b3474683211dd16aee32e866705b65b7ad5cc0eb01ee379ad5bc6930d322e92d5ac19d26c56ace32e866700aa016416f5ab18d724c14d1d4eef9dde397ad57d66113416ab602285f30be2029408f8036a90319d4a4049d1833a2742d55c1a91b816aa63de81daa7871bb42f986d92cc20d1c1a494e927856a9ed528c7d18560ea45625aa5b54a0ebc1d08cd4b54b2ccc1d18ad89d83388c71b86011c5938a67608e59035638a4b168e06b54758b403a977ab5436a2c54b5a9f9cda38646eb864d1c696a76d4b8f02b52b6a547315a9b8956) (ReplayFast.packedGroup 6 0x16ec2e789b693931b84375854b037206f42ba85372a4917e624c8adb0bb62bc42748af683f3009c08286650822197406684d909a207e42fc852f03721b84375856f036a58c457645f98bde2bd457986650caa17c4252840f08b625b478e41f98cca104432e80cd09b213440138909009219549f389c903f212940fd41f9804e1044332865d019a1364268890900924f9c4e486e10dd61b6437686e727da17e408980ef009a14bc0fc81bd1e2d07e60de8a8715e617cc70c970f046207e41068e8a9393104437086eb0a6e04742ba8aed0a7626de78a85531c6517f61d387408bf3199432e84d115e602fc57c86fb0cf617bc57a85fd073a1d0446993bb0bf225b630b8af68bfb02fc57c8af30cce19542fe82b28c370c9c206cc1d188e0e9c5a141fb8dd617c436c81fb081d0e6612682d8820b009c30d81051c720e6473492dd1cca03bc02685f10a5e14ec24c8e67275a380420792b702d239bc01e81a501123974065827d054a0a8472b92a514ea4c3a1cccdbf259a0bc629d8e68820b186c013810505e214ec1cc83df081a06940d18dca881b36e40d38e0a873336f401382f10a7637fc0d783df1c850bc606680490bde25b4304839900f6116c22c82f127ce044c08e840c9357154c9d7440d811e0f941f38ef71d1e10321ccc96d0cca19542f8840f094a04341cc85df0a150e662f7896d0c121bac06680490db2150c1cc807904624f9c089811d081b01347838dd51e2a38cc01d80e9087e058ca0097008733195433285f1081e129408689a70bde25b430480492726103404896671c9a3c1c78a8e330aa60e64502818f1355269e02486eb0be202340458077010a0604965840e92db033432e86650be249142688457021a103c4b68181291525b672680cd0cca197492284d108ae043426b81bd134e16e406e86670dda4c842da84ab0092026c4b6809104623c1c6ea8f151c6600ec0749737087e6b724b6c5f1081e195403c840d091625b40c789ab139226dc37d95ee92db6accb20805900f217bc4b649a78cce1bb499086eb00921b8437385ef0db214dc9f6807900b25904d5989a71c9a063c4b6ca3f12da28cc51b861734e549163338665015e012437086eb0dda1b9c2f785f30db2016c97093e702aa491429b93ec820b0334013865d0cca17bc96e81052cf3182497085b509a5041630d9513020954967268e171c66540c94088a8aa2706f4756548b80921bac045807725970504206c6eb0db210342a181792e4a050a1ccc6670dda0e62082c105004d3bae36c86eb0a85041696e81051c9e3c24788948b1dca3bac70c803d1e3614bc24c93ad1e2e032c78f8169017e0a9415085a51d163aec2de823b0d6a4b2aa45c1a51dd6386296ec5f108ae5d6a30dc61b25ba3c6c06680270cba19942f7965309a61824a4595119e2212bc784548b804e14bc2f786090dd61b842b781b52c62345c68c948b0c2e346aa45c0270a5e1bac37085ef0c1215bc68b85f11e3e116cb688d1d28db1bec33d9984a5bb186c7364efd8be2027c24c946d2e913bee02b81251d313be6b298e688c37009c30d96531df5186e0dc80270c3614bc734461b9cca03bc77e8e01019a009c32e86650dd617bc2f886d91cce05a430d84ab09a2113c970840f0a9615b4afc8e1f1b7e045404a951301a1186e7328e6708923bf470081691df203bc01386e10dd617bc3048e63095e4b7474c81250aea387c2a98d171a324eb4737861b2a214eb637585f10db2116cd4052dd804e399c77e8e011b7e06bc72e8e6925ba39942248e0102d203bc9d68e01007a17bc9988633282a09341298e551ca658ccd3d9a16a75b39bc39183d91cb14b762068f018b8e3bfe3a785a49dfb009c29d8eeb1df706e47344ef99cca399c066865d0cca015c02d8ec31c3e13449d68e629dd714ec78d4ed3aa4a02da013c0271da6173477f4ed39c56009c2e38efe9d871b84375805700b615d2730c0552915373616097c683ff05f422e8592804f17bc31781ff1e02009c77d87231d863bacb328efd0ece0f941ec85a51cc23b4c24a8dcc9dd73c040138efb1df21c8c7618e450b7e6b4a722c5ef2cf107fe3b685ef0c5e3c04b328efd03fe391477d8e610e460f947614e0d823a4c32013c0271c1a14cc77e4dcd835a3732756c6e10dda526a722c0bf004e38347568dcd35463bac722528b892a14f2756c1ad1d593bae0d08ead8e9e3b4a73ec6d907be1d42715c6eb0db214fa6f6c055355917f60fa85fc886717bc2f89a3e85db2dfc05a8ce283ff009c2998e0c82530dccb0d40279dfe10cc0138ded2d264a2c6e68e611dfa5e7473e8ead01ee04a476182ed02ce070c715811503fe04e26f6ceeb251637341768e7d1d5a04a476181670dc21bb41b1929f2d1206ec3fc8e451bda1e4c07682c11e654a2e0948433004e068c72281a92d12398277bd2dd265939f621980271cfa37340d481af1cc20f6c7694e7d87ce10cc0138e612d2606acce98ed2886704a47618131048208f475683491cf9009e09480272c9d0bb60948ec30be60c6419283231cfa3b4c152821083ff04540278ef902523b0c0b3803d0bde17c43cf87a50f564d8421c843d1dee5d4c2194027804e3be40948ec302ce04c401e86ed0bde1b64c42928b0f4a6b0c0ff8ded009a1dec3e382ed1cfa0d2c1928135002a080c55f92ab3595))))) (q (q (q (ReplayFast.packedGroup 6 0x150a15ace4d033a385a09ed2ab004e4b74069865d0cca04f46f68efb2c5a016c76196ab09a211f415a8dfb0c66173c4f642b580b63bec75794f92cbe0ad4310884f10c613dc7868f031c5e154c2c54621809623ac30c862111d201ca475c04b0bde296c475862700e50ad62f786230c3a296a09ec13d25563be4b538a3f2c36050c08980d32d163c7478a8e891c665bcc15a4a3f9df2034c19e8a3f1c1b39340d08ee0947f4aacb548ef92d4e009c96e92ab01a6597cb328a3e98e7015c7064a3f804e4b74a7c80d3009217cc2f88f19147e05b402b811d18e600dc04e8dfa9df34aac77c4a3f81a6009c2f78e37147e4eac2a592e0827b009c95580490dd617c436c808d011601dc042840f0282150c09e940b1df359ec78e47f58dfe1fd2721c44909e24e3c2c540d781a617bc01384572cce4b847758eaf2cda4b746ea802725ba390c06980eb0be2115c207847d009219742f9976f0f161dfc11892891c16016401b8091021e035a12ac5ef004e115cb3392e11dd659b42f8840f08fa1bac36c854325ba034c02485f32d4e390c6fb8055020600dc95a8093046209547788ef781ee03c46e24ef19d5e1dec9cc80b91ba93baed4c8f05089a3c2a757c16d02be38c274dc05300a23a6a756c16d1cbf05ac7644e43807e00ec6e04c73809a034c01385ef18e6077415b87bd0f861e4ca8184ab0c12382c9b0803f1d065d9473f4e0b84624cb49444c73b0ca3cca636c0f92d89186e6fd8ee91d1a173c30d4c1d807a00fc7014a3f9ca23c4c71b984f0c673c647788f0a83f317bc68486231a01034e0fc863301a528de1209570936f38dc2208e2c8c6706ec75642f18bde31b430c862318e5034e95581f901a6009c6fb852f1bea37ec1f282d98e4637a20fcc0d3004e378416c845b2952498477c802701a6378417882d908b617bc3198e591cca38040b385f108b6103c02a80490cca19542f9824d04a63954729963303f2399c29784a5013a00dc08981392df21e9a0fcc0511cae03ec700803d0af611249d681f927210b6677c82d892a70f8cb2742d985e239bc732844b1c020b646df80f512a626dc0b381691cb2674473349b7936e394cd648e5500a239bc11f803f00921dec3d08a372a5a38e251bdac91caa01542f985f1014a0bdc01b8e1f022655ca4a9ce6505b236fc07a8e011cde112c4db8e53047e00fc02a80490cce195472b8a7534f60abc4a98a3705ee387c0ae930e946f36fc9668a9294676b24d6a42d985b25cba4dbce691cde26dc72c852f2d99272629d8348936f39bc77c8e650be60944b4096a7041a0c6419d8e01136e399c0b48eeb1392281624c972e939300f472e827d0896199c32a8dbf056203d40d7953335a26a4c72a49b780aa012433286550be211642978183081e5fe4252496d84b24ad21ccc3432cb907e62f9827d346e69ea082c5f30be2015404e8104836f12f43044105806e1bac37681bb036e04ba069c027020a034c1cc81f88bc719ccc2243998bde009c2558609073218bcb3285cf9e2612bc7854399804e115c2f1810d043b12ac28541f98bde12ac30485f11cc612bc7328e6d08ae594c96e840f1b7e11f4bb7878b0f4607e429b8e670fa636fc074803b009a033410e8e6f29526aec72b8e55057e08d410b89b703d63964b538e5283f31bac36c8e010a865dc42e596b11c3d034e08280d303f10b6624c8e6883f3009c0fc85f108ae103c2f7847d25ba549c31796651bb107e606680270cba19942f796790cca197406684d1004e07e422d85ef0c66033432e866704ae09347578e9b05b20afc54f41f9819a197433281f909a23c2c2f7817283f3197433285ef2cf1034e08280cd004e197433285ef082207e42e7839901a61344789817395ea25b457940d38be2115c207847d2a4e4b7402680cd1bb211041f38dc501da090c06981b525ba36ec0b98db90f5f0574cd84173a5ba36ec22b84110cba199429b8dd32cce154c57681b909ad034e076845725ba01246de80d31b76540c3cb87a30f5e2722069cdbd0136090c0768441021a01340668057272605cc9f38113023a36e41da81671b8e4a8c1288dc31b820afc0f580d32ada269e3eb879a8733104422d89a701d203b41cc92dd295237124d3c5f108b6103c23e8411134e1e2c3cb976f07324b74a548dc501aa0adc15f96df1b850e662f8845b081e033432e86650731269e2f8845b081e11f4208804d019a19743329527140a0e662688dd10932269c484970504ae09341cc8eb3057e3a724e4d771023236e4b8089c8940b4b743d1845b0bde18cca0a823104a6371c6e0803f2f3e26dc6dc89c98a6e374a1ccc5f108b6103c32e86650cce13446e884991212269c54f83992e0926de21f97a48b9f17bc2f88e6508ae594c96e840f1b7e11f401d809501d202e43c587870f26034c15b85cf2dbe395415f93311cad173e3d1804d1cde110410e8e670a6e3804bb88e1f0b9e39640b385f9848a1dfa2e7c3551caa0b1472f421d88821f4c02686eb0db215ecbd385431cb25a9c729823f2f62387c1aa8e5f043a39520fcc411020a033432e866509b213440fc80271cd217c457985cf0c2a116cb68946d15f1173e2f78af515e625b473741f98cca104432e80cd09b213440778105004e07e42fc8f1b13922bb42e789a7037a16c44db84590b25173e5768f1b037a) (q (ReplayFast.packedGroup 6 0x276a491c0d302da009cb298f0300a6154c7888e2f03863924474853b1c2523a60ce8a0490c3009cb2980d310b7039c63696b7013a5d223f5c16d0b16216c41787eb01f203dc6368f031d66107cd649a968fd7162c4308e432dda3c0a12ac02701ae594c06985ef0be2182422792e10956103c2a5853b08fa12642cf82552d6e1faa12ac0d7004e17c4227840f093214ecb2980d32d2e16fcb4a82551ba11fae0b6858b1c86218c6e88e13007606a448b80728733034c0b6802701ae594c2f785f11e265a9407c83990c12113c97084ab081e152c23e8e428733034c0b6802701ae594cb5283991bb21fac78980f929f23c2c029803b274d0e66785805301a6009c06b96531e2603e4b52816d29f214ec70d803d124502de01380d72ca653e406985f11d5a0e6405b88e91e323c4c6ec96a501f214ec24c8e1b081e00f42278f0b00a6248e3c0877b0c661e8477d95631ca123a601380d7073202dc0698ead2ca653e42f8853b11d23b247638dc71c0e16fc07c8499007a103c2278ec500a61e043bd85530f423894ab18efb1c7d23a601380d72ca614ec4e48399016e034c75694f91246035c013853b2ca6034c3918f0d01f223a2502c1170769272601e87231c29248e01380d7073202dc02687231ba628146fa48e981ae034c013877b0f421c8c70a8dd32ac63bf472543998732090c122823f1d4e272473a43999d9a090411e8ebd13923a3205bc39901a603c401380d72ca653e405b87eb0a765c5470d47eb81a6009c0d4853b1c3502de06b80d3004e02dc3f581a90a76381a3f5c02701ae594c05b839901a603c401d8ead29f21facbb18ec4816f009c06b80b70e4614ec70a40b78732034c756802701ae594ca7c81a90fd61c8c05b8f048fd717c4227840f0b3e59fa1ccc0d31d5a009c06b965329f217bcb4b96a5027a5a541cc8ec9048a02dc78292e10ada193471840b7848a034c0d480f1007617cc02997270ef61e2c3d0956502765e7c00783191d0e54f405b439981a6009c06b96532d4a16fc3918ec684ab034c01385ef25c215b43268e2e8283045cbaa413d804e14ec06bc0d70dd61b642a180d3027a067c0d68f151c9a3b84b8b8ecb02821c8c78e414181a6035c37586d9004e23a422b8543033e39346f68df7012a06b477097171d9603c42f8840f08fa52a474f83991d723a84b388e89057e0a043f596fc827b04f46ea40d78dd61b6401388e908ae150c09e80d300921b84376892301ae09546ea80f102823ae412492b5012205c41b14255821e3ae20a0c027009223a422b85f1081e3be40a080d701a628fc0b6813d0bde375401d8255036e4e3c96292b727510956069813d11d217c40138457081e28fc77c804901ae375401d814102da3bac74d92450efe1e2c96240d79df21bac36c88e90a86015c0128077272a0954b5380d6a58b3be40698a3f02da17c401388e908ae103c23e813d009217bc6ea92c501724b84049966702ae4c320a0c6eb0db2150c2f9823125123a3cb53820f2c9e015c0878140a58b00ec05c976f002237ec6f296f71bdd491677c80d3147e05b42f8802711d2115c207847d0dd61b642a1813d009217cc02a81031baa03c496282312512050410749239df2034c51f816d0be2009c4748457081e11f437586d90a8604f402485ef01ee4b2c92281b71dd6248c74d8dd5258b37b401d877f0ee61e2c05c8093001e025c639956b1c39248e77c85ef004e23a492281b71dd61bac36c84570a8637b496580d301ee28fc0b685f1081e11f409e8dd5258a014c48f89230c323c2a962c03b258a1dfc13e82810f164ac4b9f8e3aa48b1bac36c802711d2115c2a18ef92596034c07b8a3f02da17c4207847d027a49149c78dd5256e4b329c8c6550bde60ccb3e538f8bde013448f89231bf6185c49452cd80761dfc962878b04fa0a04bb792b11bc54b2e121823b04823a34b538ecca56f009c2f78eeb089a182425d8f1ea48b034c07b82e11df228fc0b685f1004e23a422b840f08fa04f4747969f1baa00ec9228ea51bca1134c3d524581a604f447485f1004e115c2078a3f1df23754b4f82e11d1e03dc0b6847d248a37da952c011042d491601d85ef2ede0afc3c587870efe1e4c7759a9b2a3d3be601388e91d3e1b84376926106c128fe9558a3e9de309649b24e9f88ae52aa51fc6eb0db2009c47484570a8617c4207847d027a374c06980f1248a4e6451f803b1e323bc477594f51d3e3be4d68524581725dbc04b8df51bda392a77ccdd30cce19542f7968b1d5a0cf4b5382b31dba3a1c1428a909de323a409e8dd3147e3bac78c8f0500a6034c078803b0be2009c22b840f08fa1bac36c8543009201649228df5020637b4d648e4b1d6e025c12180b91de21e2cb0d8ef902814916078803b0bde17ccbb7878b0f0e1e4c77c822f056e675277cc23104963ab4b934a3f804e17bc30484bb1e2d23a678a80d31e1e03e401385f10caa04f433284a5081e113c21c81fb2cbe05b4474858b10c24e7c3e08a3f1df23754783803b033e06b40298e4d1dc24d84b8b82451d953be607c81e2947f009c2f886550cca1294207845b1e3923a606980270be2195409e8665094a103c227845b11d23c72475cdc12d4e371a474c8e92cca5b641ec967a91d33c1c2a98f1b038638ca09ec0d3004e4b7409e80f91e1d04f637586d9027a) (ReplayFast.packedGroup 6 0x14bc29b81fb08fa0cec47d82b5043a36dc6ef839981e2558ca658820843b009c32a80050a5e14dc0fd8665027a129405b84592952034c9c7825702ca043c23e804901d6087402b817727ce02440898231026e0ed43d2878d2ede37642208dce8677095c2de8655004e0014297853703f6199409e84a5021e02dc23e84590cba37e46eb976f0a161e2c26b87a328865dc471a42b584ae009c00284590caa14bc29b81fb0cca04f425294a9021e034c02488fb038608746db8dfb1bde3774220864d048a08e46f497351bc9087612b85bd004e001422c86550a5e14dc0fd8665027a129408780b708fa0ad410e9526856b51e46dd42578b7a195401380050a5e14dc0fd8665027a129408780b708fa11646dc8e190a1612ac2608255aa4e376a09ec027000a14bc29b8e1704aa674c01380050a5e034c09e82571bee393478d956311f61e7c78387932ec9095e069802725ba04f4636816504aa674c2f994e9000a14bc22c8e831be639240268f1111f652a47838f13047e1104474413d81a6059412a99d3020e009c96e80b7000a14bc22c853700921bac3768055013a6b249868113025e05dca2180911d363c1c1188257027a0ed421e84411e2504f60698165016e009c0028055009202749868113026e1e9c40099d10be653a496e80f9027a3a0c1928ec684ab041c2f994e9004e4b7405b800508b2012406b825533a221b4332865d00b6134402c804b00ae034c6368165004e001429b86d90dda0d3429785ef1e0e0ad47418ed91c5e0c9ca918993082e261a15ac027000a14bc21e8e891c663a8411987ae84ab034c06b8165004e001429b85f329d2307405b852f2d8e04ec3d287a7100204f412a8e891d963c6c11e88fb1e0e014c14dc43d26c1095606980d702ca17cca748027000a14dcb6380b702761e9c40092dd1d8e5bc474141e388824d8209ec02725ba034c03480f906e23b1a06bc027000a14dc2978e16816f009c002852f0a6e034cb1f801733a6385c01380050a5e034c0d58ee0802f009c002852f0a6e0ad40694005804e001422d85ef282a5b54013800508b652aa002c0d30be6001409e80b71e32005c121823f1d6e53a412a40b7827a001411880b7004e035cb2994f901a6197433386550bde17cc2f881e3047e0a6c24c840f089e0e64117835509e25a0410694e906765fca278ce031d06388473f85bf022a26aa1ccc5f31d1e53a4944429b81a604f400281e3047e02dc118824303f20956b3296ad05366aac70141f98cce19542f98e7334f25a020f1c13d000a01b40348231016e009c06b965301a617ccb528e1b03c65a041068319067609f477481ab03f23764a99973083f304f470d80d301ae02dc00280272ca65a940f1968106763ba40d585f30be21264a74840f1d1e113c42f83550c65078e03480d3004e4a247058e8d056e08ec1aa8ebd1c6e6b24a758dfb0f625b8c3cc8e5133aa3bf46ec40179e3208fc7434005804e035c29d80051c2a034c40780b703f2188401380d72ca63c3407c94f911d2392c00b8efd1ba5005e00280d3004e035cb29880f1c2a3c3407c81f9007a3c6478297270f82005c0f141f9802e034c01380d72ca6001478680f9016e0daca7c85ef0be2182422784ab081e14ec2cf847d0932203c70a84f11ba61fac0d4884b122e1dfa00bc005004e035cb2994f901a617bcb4b80171ba607e4970856d0a7638c4326969483f302dc00b80051ba6009c06b965329f21884069802701ae594cb4b8f0d01f214ec40796950c9a23a471881c32db5005e069802701ae594c0028f0d01f202dca7c85f10a7612644079695081e0224227862111d254a4b6d4005804e035cb2980d310b6034c00285bf016e009c06b965329f20954310816d0be207e401e877b00e64e643d088390732103c044892311d25b6c00b95291ba1005e78195650c9a005c717841d06aa6a721ccc02701ae594c06985bf08fa12646e881a9026704cc05c41f981a6001401380d72ca614ecb4a4005816e009c06b965329f20954310839901a605b41b5800508fa14ec0fc84f50fd61dfc3c087c109ee36e4b488e1903866a1c0ee44f78c4205b41b587eb0f0223a427b96650352373c2a985519b76070c6eb44f79b7a6a1cb3244f581ae009cb2994f9016e09542f8800508fa14ec0fc84f7081e0224310839901a605b41b5865d0cca3bf4b9780c509a2024c27a803d11d21dfc7238ddf0f2e5c4227ac16d1c1e37fc6ed84af2eca1e5c3ce939f0efe213c2c5803f13e613d42a887212b2513de31080d302da009cb2989231c2600f43c041f9804e594c0698c6d2e5e5ada002c02701ae594c069885b01ae009cb2994f9016e0e6412a80050c42034c0b6836b03f213dc3f588610ef64e6441088eb0a76383a475d6530a76384c6ff84af1bb6071470c48618c42034c0b6836b0fd601cc42788ea89ef009cb29853b0932384c70784af2e5e376a0fcc0d7004e594ca7c80b70732095431080d302da00f4039877f109e1f0443088eb09321e0449184f70c3a07e2475c0272ca6374427b86b507c63712430c0d303c706a40f14821833e5cfa3f5c03d007e00ec4758db88c433a6c1aa966c800b034c0b680272ca601243f58861124613c4425884f0f461884002853b1c1e00f4ab180731c8e0134b3682f71bdd00164109727000a106c30c8a470b3e))) (q (ReplayFast.packedGroup 6 0x4c3474e8113032617d478981b703f639240fc8c73026a384c3d383271002077c14881c71d8e18dcb4b41fb8be653a4741962d1c26204413e97a083f302f40138a3318d906de07c80bd0be6009ca748e8318da0154021809d261a044cd6080670f8a1f2c3d281352ad638ba09aced9008604d20c9c0f90be6009ca7480bd1d0631b4d648e9d00aa010c04e930d02266b0476c806703261f143e587a5036e38bc09acefb18e65aec7098327026906de033956a832707ac034820104fa584209ec7c70ff60dc205ec0eb017a04f401380c307c607e46fa413d81d602f40c98def000a009c0618dfb0be653a46f185f50086039c2f7845d03f606dc6f2860114b604f20fdc45d000a03ac05e81931bde0fb401380c31bf617cca748de30bea010c03580e700ae05dc04882491bca18040fd882b080907ee0f580692de907e616c8dfa836f016409e419381d602f40a084bb1bf104f6436964e81af12f40a040bd817a1b64bce800507fa0154b1680d38dd6151a05ec0550086027498680273592030c2f994e900be039c37680bd01a6039415b839b027a05040a98113000a17bc70e8e211c4638b476081eb07da55b411080d70fa105062f785f12f1504f6013809d01ce034c07282b7017a0154021930d02266b2406185f329d2019c0348e371d4a39447468c731c36067409e81350f3e1f3cbb540d380aa010c04e930d0226009c06185f329d212ac26084bd01a504f670d85f329d23a34193964d07aa3ba206bc005008217bc0f585f50ee2064c6bc40d38dda009cd64805f000a010433385ef1d463a2c7278f091e3e07ac1f685f50c025c2c6bc88310ee24c840c98cc28187117ca5440bd804e027402a8043261a6b2407380bd01ca12ac26084bd1d46044c0338147004e01ac3d888331e12051400283ed08325c2cb188f1f08ba52a205ec5f3004e53a404e805500864c34d648069056e030c3d980bd0fae38f4bb58e3a8187044c0338146817b009c15b809d01866b242f994e900d21ecc40e87d701a602f473d976b1d2d034e74a976b1cf102f61bf83ce816f1f540a3402781ee03e4d5c8ef71d660274b608eb8802f130475d4005804e034c05b80051dee4b7405e400581a6009c00285370a5e005cb1f80d702ca02dc2f9813d028208c40fc81b70f161e8c09d97710632083c95592892c9a0d5471b41f98462090c122823f03f23a9a09ec01701ae009c002852f0a6e07ec23e80d3027a0e646eb88fb1b9d04f60698027000a14dc29780172c7e04f43d6865503f6199425280d708fa17bc15a821d022a5dc43d2966f0f1a152cbb792e11b9d0876013800508b2087478494431c69087647d8e2d0386391a0a0c0d3004e001429b852f002e58fc09e81fb01ae059401e847d00a610443bd844102820e640db878b0f465dc49558e511e3e070c4db41b781a6009c002852f0a6e07ec23e80d702820e64b1f976f255608720a0c5ef0c5e376200bc027000a035c06992dd036e3bec0a095630f4a005c09e87950a5e1164a218f0700a605dc02b8165007a0124787843d2eca4d846fb82312ff106de01392dd01a6035c0b2803d016e001429781b70f4a3c3c75c8e33009e3c6c47d8f07087a4d8412182411e3a498476541b781a6035c0b2803d016e009c002852f1e1e3ae4719804f022a3c6c09c88fb06323c1c21e9ad70be608c411d820f1d1104f6013800501ae034c3d095630a5e14dc0fd847d02665dc409e81411df638ca0a0c027000a14bc726413d8aa236f2099d3990f4204ca05ec0b701a603e407b8eb2816f009c002852f0a6e07ec22c80490cca195409e84a5021e52a405e8e1b016e383c0a082450472381cb9a8e04816f04f401380050a6e02f46dc86550a5e07ec33284a5016e11f42f78609036e12ac12a414181a602f401380050a6e095c703816b027a36e4078803b08b252a470d8141016e014c22093a684af034c09e8027000a14dc05e8db901e200ec22c86550a5e07ec33284a52952386c08780b708fa0124ce8886d1bb6015c025805b2ede37f4707878b02be552a05ec027000a116429b813d2952034c37686d9017a03c40758dd91b6e67441a4834b1b8e370419282f0817b02dc05e80d302ca05043c440bd8282009c002852f0a6e07ec09e80b70bde095c05e833b1b9e4e44304433b84ae02f40698027000a1954297853703f6199409e84a5016e11f41cc976f056b001401385ef067606dc15a8e46867737bc47d8df8856b17bc0db81c51e11095e013800508b214bc29b81fb027a52a405b847d01a637641cc976f043b39446fd81c51e3d02f602980d302ca00f432a8027000a14bc29b81fb0cca04f4252810f016e11f422c8049088202f43d7877b076a1e84007813b01720c646dd951700ae3704436979f1b8d02f632a8027000a14bc29b81fb0cca04f4252810f08b20124122823f047202f46e397351b8502f6013800508b214bc29b81fb295202dc23e80d32ede02f413e9a8525126b246f14141804e001422c86550a5e14dc0fd8665027a1294a5480d303aa01242f7821d00aa06dcd6499d106924a240a081c505ee3c7c7848441353d0506013800508b21954297853703f6199409e84a529520874d6499d106924a242f781b701a6095c0b285bd021e02dc28584c11e3e393c6eb8f0901e211040a0421d81a6095c09e8027000a) (q (ReplayFast.packedGroup 6 0x1d4c0408083263e4fdc97d88bf26de27e431c881c90b74d3411044f7949213dc41c811b13ba2974427c6930cee212e27495c70d6d13de30a8a5d0c3a13da41cc11b0ea60f5c3b6483794c21864aa48a6a90671a7cad648318c3a2962410c6150c46186440eca17296a55ea407ca3b0c4628c21ead5e91179046e08d83d5101e27a2408c04500860124400480f87ae011402180490eda20062cf85410fd7177425045d980fe011402480830fd50f5e03f80450086012404187010b4615042a384a10a3254fa1eac11b14c60204041863914e6200402180470bb20f544ac81fd07ae3e021eac05f07a9176604080830c72204408d8a630dee29cc400880f117a4c5c08d8a4308d21762408c11b0e165524536480f93421c1402280490e4a1c9c2bd836b0a8a1bbcd5743d5823629cc53d86f5100202040418a4308d24ff446888cb11064d3c1ea86392a9229b4348983e900301fc03e80810106188c53243d58dea011402485970a1e1b2c1ea47eb8a8256442a345d98236166c0c3936d0bb227322efc5df094d1f562f393a08f4707f4be843ef850645ea08dc11b0ed2626403f80450092020c36b87a282371da43b387eb0dea624408d8a09145627c4524851133b9046ec48811b13ea283c2bf8bcd14b9046e39685e728aa234446588d510aa220c9a787770faa27ac4f7857f0e1a144497e950d1116155c2e188b30c4a18641f7815f023668723ead45511a6225433d99990faa28ea3f5ca5313fa624450f857f0e1a29bccc98a608fab52e450b47cb8a2256da3d9d0451ee2068c87047a787720ed23d1c6e30e2e164c2a2479da2360c9c89b478d8dde151a3c4c6d70dc6151a326c23f088e19323bdd04730ee438a390d3d522dd177e238850a8bb3063c49b45d19e7a40fc0cf902a8b9705ac83745c981c654bc999456d850a24fa2a8c81d07a513deaa48a5889eb1bd4b0144f1812a03a476999d4892b1bdcadf44338c7255221f0c5e726521f6c9f143dba9620e7c9e243d7816a24da1ead43d0a890ed6179983887370c1c1b9966080bf0f1c02f40618e0a0c1cc55405f84d21a244c8405d820262f2005c44f3305002602e800d00160024003805f064e06bc03095ce87330394017802d014e02a4959986d08610de60cb831729910cee16684c32dce18349f742d9857e0baa15ac6b508965012148c087011659a4937425781de5da212ac15f2d0507ee29385390de107e60fc829103f62b64384825715960954564875526de1a84110934d15350a4646e877528aa2b4212bc1f903f62b6437995ef159909560fd8ad90d3e1c243aa88dd0e021dd4568945515ad09261929080843b52d411041fb95aa041456786f30e022b4456b867b0c46580ca2a8acb11a62254ccc973d159107e63808ad6820b04143b48ad8820b1c1455886f30e022b4456b8ad501a7188c349867b0e124d64470975f19964eecae640bda44a12bc91140178caa39f200ad64f002e02f400a80d3017e04142ec84950b49041606980bd000a0ff437586670caa1b641eb83e1055a5a9c2a340d3817a05fc00b801501ce00141fe86eb0db249bc29e8023005612542a3853f028611741bc40c381a6001200bc017017a0054021810507ce064a00bc0bd002a030c32a8665000a0ff407380170056031424f926f0b3e0f9c05f86e10cba064c0df81df8eca1db200bc1790dda17cc36c80170286064ca7483db068d030e05e80150186005c1f08193adae379c0778eb281875a9c05e801501ce199c01583d707c2231a05ec0270dc21bb405e80c30326009c00a802b2d8239a20c9c015002e0722061c015004e00141fe85ef0be6064c73281df1d32005c02c805b1bc203b472b94e901863bd4d4a8a5a83bf0014013801503263994bce811f01a70ff436c80d28327009c07780fb1bc228cc72b41358976050205ece6501de03ec6f08e5735920da200bc0430be617c47304015817a005407980e91bce009c72b81bf1d750056b2780bd01d2009c00a9ac907c2378200ad64f0326030c00b81350866009c033806b00d200140ef83e11cce3954d4a8e6307da154c20e9751106e0054b7a41dfac9e009c1f08e1e826b1b8437581350ae9064e05e80f301ea009c73280d71d65005e05e801701ea009c73280f307ce3aca00bc19301ce117428581df017a03cc07480171bcd077e06b845d032602f4074802701ce37840ef84c10a15077e0138e6c832702f4013819303be177c2e58e6c83bf03d401385e11cc9064e05e80f5004e1b8437581930aea15cc2d381410ba239920c9c0bd004e00141fe86eb0db2064c0ef821d03f607e470f421d9cce176478a41fb8b7a03cc074802700ce01ac00281fb1bc2395c73180c335920fb42a99a952c3a10720fdc00507fa1bac36c81f98bb214fa0efc0bd01ea009c73281b70b923c420dbc00507fa38aa0c9c0bd01d203d42f785f1086610dc6f984c71e2104d6228966682275a8c00240bd804e36fc05e8db701da371406bc3e12c9d02f60138dbf037e375a013c06b01ce001407880eb004e02f4b5b8db701866b246ec8dc301ae373c1f68601022636ec09a8dbd0232064c20e84d52cdd064e06b8dcf0aa6375c6e984c10b96644a09ac1c51bad044e05e80f101d636dc0e38dd6817b009c07c8067000a17bc2f9804329d202f46369ac11d06015404e9ac91db2) (ReplayFast.packedGroup 6 0x19453788110d421e9c35c484d80ca29bc33b867913ce255cc1c87bb106b20d44e34839864e0c947c748378602547241ac709073a2044032951d06020f0c4ce4811902200640328977078a0184408c01912ea00644ad806512ee25c4397807f00fa020404186930ce620440fe893d0d12595441a83c7003201f4041808100fe5954344896b12e2179cae0899112c6096c136865112bd20d600c839d07422644136895e90231c24032801912ee01f40228043008e01240418811073a57044b188351e6e415424090572e3e416241ac01912e21bfc19195929023019400c897712e201f402380810106204417e83c70c72188c8c84811803201944bb86930e5e204449e881d878e60e2408c0190086011c40895c112c65f444794811803225ac4b886730bce01fc03e808101060eec4af965504c219441eb896284930c8412447ebb0de128a3ddc043008e09b41dc960a8d8349dcbe499388c4b0f34360443387720aaa032c73b00ca1d4c3b643ff8dea0ed63dc958680cb0114021804900ca15043f58045009201942a0857b0c4a10cccf689dc80cb019440e8625086619d4349859f1206275c4ea93230e221de40c783af134a0ed44c040658c4a0ffc2cf853100ca27721ffc6250866011402485410af667b41ff47b9ab8a232a312d4731196492cad08433873610cc4cb895114ba19ec31247af84da2642360c263349118d61d386c088671bd400c897508661a849b988cb137e492c9299309142d189e4d295db1285189600c89752bb626fc13183cd074664ba219c01912ea011c9b99277137e68c44cb43b5808a011c38283b725090a1e9ac81b3a5d2561a0d8c65b0945046e23f889a820b05641af409991c22254cbe405f8d261ae201cca1f10ce271a00ec04f0f5d00660218047013220441da827d00be1c1400c885f14c207f400e89c7073e00e41e58f78807302d4497401d876a017c00c885f102229840fe80990086011c0408083125e02d47bf9a5114d618d430c8f808033017c38283b504fa204404c80190086011c01c83cb003a04144da87a312fd007602f8705076a026403f807d0102020c00e898b347223da00ec11b0032007401c801b03360ed413e805f0e0a20441e580990086011ccaa81b114621e8c48841b1a63e68e44834039836209cc02f87050de61b7404c83b50d0a00642de940926420e743a088d311aa4eec3f087bb030e00e4473898b14622444a5881fd016a5134312862703660a1c0b296148363494c02f86f3023602649fe88d3277626bc38283b51312283c41a94b080bf204441b839b133a1be440888370736267400c8a41103a287c04c846900be0ed434285bd0866271c5208511023611a4342870924ce4db41ce8187125e654405a8ad30f7220ec45d942d0912110c0d887250d261a7c42644339482207450f851102361c24040808304c20c043c2843314d520de02f83b5013220dc41c9277299a262c1d3947d135920e608d88cb2496568451d483782361bd4384804500924ff446888830e4a15ec2a2850f28ad017e30a8019103a20d402f8a30906b18544088099106a4fe441b48358c2a283c30c95491425207602280490a3216342a247a794c2188c53743b590221e9c4a483b5078628c437b811b148228ec069898a8f4f046c40880990032007400d8835103a253453087a7263e066ccaa89f4906b046c5378951263e65644fc481d813211a4408811b0d2650b440e8a1f3262568240ec0450092046ccf6857b0c461bdc28c85450dba332c1b592ea90231dac00c48018d2613de234942c8133006404c83ff9022277204cc019008a010c02488010dee179c08d870900ca15ec2c680991176579c4f1409993aa046c397924b106a275c288935d26de1e0c0a289df05fe5302032c6f7008a01242a085a113ae279c4d7867b0e7e275498e88d30a32274c44885452bda169c36b89df33fa15ba00cc081010618e441c801913b213dc37b811b0e120114024954913be18649b788df3262220c4f3872525fa1c042bd908513a9017e30c95491469006602f8019023613dc4258a3a80bf28ac00cc4f70236006402f857b33da293a02fc6f70236017c4f8806527fa26bc4658a0924964d349b78a4c80cb046c022804908d21c2452987010a8a143c3778519141250b4a22869911765f7c526405f808a0124234869f263e50b452988eb1411006623484f70cfa179c08d872f056e00e440e805f117e15ec2bf85870b12248c34f84db34ce238446e88e3107e212444d93170eee491c24184b1096a02649c3859b1a76067c07883ff00a63ccc28b87970f2a00643bf939904be0192491c045009227f44f588eb8e02421245fc05f023613dc42589f910c3498c410d27934cd017e02f881d09ee1bdc08d8709008a012404080831042185431a88610e4a1c9c2bd836b117e5cec2a248bf82361c2437797de90c3046c38484f700fe01140248083118622ec9dd94452962143c42f8545269a164a410c05f023613dc425881d10424e1c99288e326de552408d87532af5208608d870909ee1d4c28785112a922084430886da6de55ea430c8e111be4eec4418860904313dc08d87531041218637b8045009252c4392857b0a8a217e38287011339017e08d84f71096207402f8950909719f434986231095017e02f8a6e903b046c27b86f70e12)))) (q (q (ReplayFast.packedGroup 6 0x204437c801f00fa020c08d80390ed2142c0308043009212a40228a533316229444192fd3136287a022c695003201fc03e808101061cb439f930711a62254cc5896f05c6252c5258a2b0f76179ccf389b0803f01f4041811b00721da4285801b10220184021804913fa27e44e989f10dfa19d4254873f11a2220c00f92fd313627aa00dc039023620440308019003627f44b289f90dfa1a0434b876913e213a49fe88d3112a1adc00fc62313e9006e00c801b12ea137434a806112ee1a04233807d0106046c23e85070072204400f804701020114a4888d31092225425886b70822185405e9895045e25cc3009170808b01244088047232e0114845832523c60c9c1ec91f8817b00642fa897080370aec01c801b09ba136c3b48a4e803701f400c8081017a0bf4041811b08fa141c00d80e500860ca417184b305020b0c79443298d0a097403e8019010202f417e86a308ce020c08d847d0a0e20440308045008e3ad483091771d620ca41938899304e228c46986bb0e8229ba15dc0bd00c2254415d89568587010c7c282c11f4102f601c881100c210cc53786fd0586136c52786c10fd602f42d48a1727ee28ea05ec07d0106046c23e85070072006c00c80e50086008402487ef086202f42408f2e8fd700e408d8019003e00840408083095e0b142d887ef045e10c48d846c188660b0c26d8a4f0072010c02485b11f4a120490842c38866204403e8083023611f4283801b0032039402284b305863f0419383251fee0f647f742c3886612cc0308a6f0d02204437e872d00fa020c08d847d0a0e1b0416082c30fd6639c46593fc8fd720440228e111d620c9c1ee8ed68d830184537868100fa020c08d847d0a0e20449be89bf124e0ebc1dc91f28967018453788110dfa1cb4351807d0106046c23e85070036006407280471d023f749fe88d330ea0b0c8c9443380fa020c08d847d0a0e006c00c80e5008e137415d84331d023a147ee91930cee0b0416192d731ce2282219c01b00fa006408d80e510220114021804708663f0425982ab20f20f8c190906c89670f7484182c120c110ce4088327064a10cc8eb80431f2201841ef892f035244ea219c043008e0f641f182aa857719dc408872d0dfa1cfc26e86770d46119c03e8083023611f4283803900360064072801f0102234c4658849112a1aec35b8615057612cc6f8841131ce625415c822f1fc50aee26e867705820aec77698e68073046c40880610072006403f807d0102020c4bd8a7b14e6280434b872d0dfa19d43608a570a16138c3f589e908ce4ff446988950d7610cc4e682632a3629923f5c061007229ec33a801912f61a5c02180470092561c46988950d760b8417189590d161faa360c0390236280436088cb269e203a418c2e32fad203e01c8a43337a22dc51346c1807229cc0308a7b10221bf4d308936823700e400c962512f6046c4e6826300c229ec40883a3060229cc33a8937101e561208dc0392c4a29cc08d8433807200644bd82e105c610cc4ac411b80c200e4b128a7b003225ec408807f00fa0204041811b13d21eec4ac83ad04ba49dcbe58a64823700e4b128a7310221b04aed803914e6018453d86750e5a00644bd8697102201f4021804901020bf44ac83ad04ba49dc75491bd1f06046c46946c180c200e453d801912f60ee44ac86c1126d10ce0218047086520761929118902300e44d096250072268400c801f004202040418983102226242db97bd045e10c49724811807226843b4898d00c226744cb86750e1a15fccc8898e901f232c92c838d031e290a3d7c1a9033a3d5a36dc673324519461eb88308bb3188cc6840618ece01822b6c70d283501863b580610e9e1d242ec40618072298c37b8a730c4619cc00c897b0d2e02040418639008a01844d0856d12b2207417083e30d72229441685fb049309248ee832720e515b600c807d008e020413e82e303fa0bf48be40bd817a3ffa1f0c7052b650f5e311861914cd0c7e398865080cb19fc1f04039807201941dd831f0d121eba18fc835007201941dd8081010618e4384839b10221a8400c807d008e0bf436d856d129a263c18f91750756247218fc06500722044350839b0e1202040418639077620d403e801905fa1b6c2b693450cce263c37c894d008a217c82f8ea923820c7c1eb9a2d101e2774a0d8a0e90bf01140218285064e3ce22b6c043008e1bdc339862322fa56ec7c691c1064215b236dc6db007120d601c8065106a1b6ea67818710221a8400c86db142e647451d483580720b8440e806510221a8400c82e3299e061c36d8947323a2522032c081010600e431c8709073620440228047106a019417082e3103a25344a0893f0dee188c1e688372fb20c84426c32320b520d63848811137e265c41b83a1124d019601c87090736204403283c7106a26d44c788370742247241ac081010618e438488110d42011437b86730c46562435c95bb079a22944bf882d049217ea032c811003201f404082fd00ca2534cfc894080cb02040418639102201944da898f079a5fa2032c0470c4656248be83cd03fa25fa01cc06514de204400c807d010200e417082fd14c20194ac483cd2bb6271a3d3c68b094500e60328a6f102200e4171895730720ee441a403980ca29bc40886a10f4e22849259623079a4c2401c47a7909a) (q (ReplayFast.packedGroup 6 0x1d9c1dd8b3d0bb235fc58a83ab1b9e36222ecc3190ece03741dd85d90ed65704d168d931a0e358433f808114e1210642084868bb3376c2d183bb24ce2cf43b385d9167a07f433fc319268a09dc10883bb24ce2cf43b395e32fa219fa59ecddb0ece2e8c2f38b9307764d14a67926704b6061c59e8de30b462db433e84691bbe1a5c5d54de381ba1444d168b889bbf1cc496d4ddd8cf21cc412e869705c61aec4519317329622626edc3bb1ba34d1432d92489b9f188cc68980a8cff2a5c5938b31267219fcbfe45d995d6341c6878bdf075617626e3d81b11c1370e34386891b8614f43a592009b871d2c7cd4dbd811a518a6ddc67709d266226dcc445080936de9a8866d13b2089c9994ccda88a232a661c3010fa932ee2bf92fd0c3a13ca533c22d14cd31cecb2854298db12ec2dd4c0f8d321a4c6074c1d867a586a53dc27f01da08ec16082eb24da5a12539c11734e929be0c7830107425f14402985690f317140cf99aa89e703e43948725117e13ca3c8c69509c621e2320c6450c8263f23add74109021e423acca610eb21d6c99294be94db21ac437938312a10ad61838346816f090c15a4011846a55543cb80cf001e004405b4a6b81d261944b54a678d4e53ec21480e305be09d41388a01006e054ca604a658ac616ea531c18f28b9298647194c287131b4c1c44a5d82de5bea488c18f1221296e23492cf27f92966123986894af0f1cae04a5387be5702527c2e307b529360a6925701c22802525da211401292638e86a730e24cbca5a822b049a651c4f484792896291e22f863888570564921822d0d5253042158a0101be63b243cc5c110f21ada521d397031e5f02520c1e703ca02424bbc977134e085a51fc2e3301128e639899ae946327541fd47f78dfa1fda4f0c6fd1461122601d804113c228e4342848894770c5c4ec4a3591824c449fa4a33830e5862518c03f007a0e8cc874a2b8da60e32513c88325f9287e0b089a52dde4a7a50bc0f704a9211e38984170d3611ac28888470961006600c8c7285ef006417b4a1380326a42507c0192ecd270e00c89c294130064a324a058032678a500c0192a4127f600c939293f30064bc849f58032497a4f9c0192b1d27c600c945093df0064a6e49eb803253c24f4c01927d1279e00c93dc93c700649f349df80324daa44fc019113d277600c938893b7006496849d980324cd24ebc0192625275600c933e93a7006495149cd80324a6201bc019006d024600c809093931a844c449c79f12471c24091c4937f0a0c13f8f7c9377058449b447b815a11ea4dcc6eb32c200124dbc737316526d600c98f893630b74aa149ad8d5a1a9411749ab803211749c249a582c2051a4d0c717343126762d789ba932f19fcbf0429b80a60a6a19ddac906750b6607682d8826703c40994255823209524c9c72d33d126463969326931f1bd4d00498d8ce6611a4c5c6f7341526263888ccc930f1cc4cf347f58cfe1fd2024c05300910aee2da82ba93071ce4a2d4257809a095a1edc26107b517f634185fc930317ccd2c497f8dfa6982406c6a1101913ee23884fa92f71bd49f84835822e20d202ec2cd00b90026142800892ef03ac79949758e325e0a4b9c51f325125c628f9a5492df1a4c65d496b81d267524b2c3133111258e382946092bf1c149c6495b8e0a57621a3c705068d0d36382834c92b30bd411182d492af1c14a0e49518e6660ba4a6c2692fe9252e330992c92931cc4a4647858e1e1e12444c6f71111251e34a9976910b1bfc44249438dee570a4a0c73130e524fe37b9592927b058cbb6493780825c8a497c67730c1007e134937e80270904b0a400789025e8c3c580b9000e004c00f49278e0a0d3a491c29d2f410a6e07c829a923b0ec41d68ac492230ea49f249078d5a527a46cc8d911c1240e95e81fa91e756849e4958c91d7194c32c84d091cf08d4a0682d891af3dcc8b2848122b522fe0b6816b0e51223e02c805500ae0d7c1f182d48c634e5c9e7863090bf132c262866e906b0694af24811857a08d4aaa434b8e0a0d2a407c03d01ee6ad2405c5ab25c91fae00c9521266d1eee00c92c926a5189e18386268d830274ba34651803226e2313c71f2975012622080488c27059c0d4962f258516a61f6843b0809141e01d80e90ee512ce29e80c50546028a219c71f02b215d2216c4172a190f5e3868695082e18741cdc603111e12c2194c35f29460d8a161c0e30d5e507a15dc0190d5e1c6c2168613332e62fc114933527d205542bc428988ba55720a4c6730e1a15fccc8411b8e1a15fcaf340bd8d2a225442484dd287d020e07d8780810313a49cb934f10e6655a03fc67904ba0b8c144407d805e00cc0cd406182c605848f54049807e5342023c705061a0d32022c1630291010e27484dd192500e64059383264a235c2ce863d0e89008600c80572765007e0208481088650a200cc39b0031006e32986630565006601c811b003201f404187690a16007c02289750d46008452e80490086006c4f1806114de1cb400c8975102266ec0fe89510f761a2c4df84a30746098c23293268043020c08d8039008a008430a8a5d00fe0f5a022c039008e011430a808302360084328807fb12a5ef4217404780c219cc33a8a60808b007c01c876900362044030804513ce2764cc588a30eea49dcbbc8626808b) (ReplayFast.packedGroup 6 0x3ec64db865d0ec926e684b90551f610cc638289b900b207b44ea8357066143760b281daa12348dc2df923ca04703dc811905b211a42440af823b126d3f2e0268fca9bb70a046ed508b9eee03cc84550db81da03cc792508ba24642bc7bb823b050201bc00e50838882007283ad437085e0fe42a34341a9120392068c0d10f266aa2063c341018d41be2f986ed041a0d2a82ac165336a4f820f1c05303c5412650f902ea08304242865035aab2590c22e8544943f046450f502d9ea659cc851502b8e320c1c1b04fff82ce55bc09d48e9a0960074857482987b20d8a006c1652ac623a43d2800d105210027fbc5930a963fbe45494df2ee13f8e229856902ee164a36fc6e90dbe0d8a7eec5bd0ed93f362de8fc18e6e3ed639a876c9f570f949754fa588865d723adc3ed0eb53e8632a866509451e2e07a87730efe1e4c3c5973909b602e27b8cf71034e43827cacf7521ca069c8a64f8b9f1646dc11d91849f1708f412091789f0f3e1c7c58243046a46a27c5cf87234208e48dd4f87846e091412091a69eff449411b913e9ef70c8c193917e9ebb076c9ce80ce9eaf0914c3c44d5838615ba20fc5532e02135420f4813847a5ddc3fc87fb0f561f1c40981469e5f51fc01b4f158c3a28fa45ac5d1035a22d251dd4932b3d260ea0489832c1e28ea788c62331e13c260d281a71e69174686d85d080230afc0084f05812e02547e64f03810e0ca2003c443000d21962bf886533793bf624384f109693be620580369def1a0c12e872d08d61a8c77b889b10d6234c9ba86c5290d3bde36786c327d53bb697494869dd7138c34a846b09624dc4ac34ed98dea2f32769c67509e918c65518aa5153a2a7c550863115513b2622b850c9d8f24041d389329d831444a0799bc9d771874afd4b399672699a75bc7050bde1c74a9b4eb593ae4bfa328c17f021a1942759c61d0a9918d61308634866b1c1419a4eb18d06692a756c5190b1e1512751c73109d211a435d88a3262e660444c4e9f88ae557274ec1ef04153a6636e86ef0a7d3a5e0b4816d02de40f274ac65f0cd21342257c6650cba134220dc4af2eca55e420d4e8782ce0c94d2f4e85807a5ad2741c04f2ab6034400087729d03042422b974287e7117c28542cf83da0b3c02c845b2562650c4eb83f29cfb1cb4a3b4e7b8b8213cc2e1482190424b4a731c08b3255398635799d69cab1a4c5c64e4b831e0e34980889c9c9340b486e81a91eb9390e87f9035064a43ba71fc25d09d26142521cb311b12290c6b54e3d8392073407185ba9c77068c0cf90409c6b17a45ba4e31b442066a717c693328938ae33b84e92b6256ba712c05700b20d7a711d60503a6073407f80909c4321cc2e14e1d80b209340484e1982b20ca2009c16b002521e641f93170eee21e25cfc1f1042126fe4df8b9e97cf1a5c34a869117cd13fe0d781ad209113f627f84fd01212e56b0383ef87de09fc1428f8a87df0fbc7bf4b3d967a3db48a181af20812cf65ca81ab1679385e60384dd17c938562dd81bf11d5384e27484db15ed384626e8d2d1a4234cc5b9869916e9381658d8ae109ba2bc2701cf9d20fe06a48a64dff929e0e7ccb44df1850a376e2fa894e9a77138c55a4ba38112023c17e4ba1808652f465e4043808632142718c7e973f462c1408f9696eb0e945ba4b9d808200fc01d8f7a87b70f6c67c4b8d831e64725c0c3412e4a066a5bac2610d0a0c7a5aed089064a4782515d271262e063cbe285990c9e28aa5a5c63d0d8a165a59cc8e30eee34ea547c3a1106d29be8c491d5064a41d24a7cb751746253c5c68a6f0d321a7c3508df094df2dd45d1870916722d74547818f2b3e647446e8b81262e333c5378b4a96732ce437a86f917422e7c5a54b959f2a41d259ccb7517462e545d09345299e199c139818716721a845ce9a2d17012e765ba8b9d17452e7e5ba8ba3268a09cc59c86a1299e061c33387390c4e2e045ced91d17192e565ba8ddb174521e6234867709d221e42cd430b861608325bacb750ed22e525bac76717421bd4c5d88d3112a52645cf8dff17025cf45ba998b0c3a5ef45ce4dff8ece2e8437a98bb11a2220c42a8b9f0afe4bf4a238615173a6254208950d171937f6958834a9be7098c1e6838a9be32e745ba8a67167123362e288cd0e893776378853f07fa00126edc867170257bc5c64d998c2e52c22a6c70d25c6220ca5286030a9a1c925efc3ab16c5258e24583c90ca6614a2ecc3bb0ece03742ec947d06124d14aed9a31299e0dcc12d866d04ee09e438181f5030e258c3b595c1345a14cc09f852b0a7667244af87070e3a2f7c6cc8a451aee362458a8c031726353c6c2803709d20b8c05a857f0c3a0fec7d58f871f6a1154aae4d9988d2376c6cc8c17181602045fc4d9988d236645d58d6b1b5e1a1428885e90d3a377a6ccc4690e6219dc6f882e31bba02d4274828b2f0e36626f8cb9b01022e222ecc7670bb2318406e83bb0ed65704d168c6b187231540408c7a9bd30c5c0cb839497bf0c246878b6d0cf2341c6878bdf16da188c6f388a5147d376e59893391bb6377454b4de78dee20b444185fb0e4e07d41b583469bcb41fc192918e9bc7480c84a83272335376e58f8b3109d22baa6e7cbab2d1a2db259ed041035a3cfa538c67709d21afa2ecd5db0bb119fe344826d07765704ace84848bb3))) (q (ReplayFast.packedGroup 6 0x70c7b386bf0b26625488d843908b244bc4e381c7003e1d6e69a82570eb63c145ae910f212e067482a4b5d8f4a2f541608b5c9e0b3f447e3912d20a91d6e8728f7721ce45a478281a30eb5461e0be9406a2ff60d4c4f515d8ed20b741e183df0772457414c917f22ea07348c1c1770b2611643c4918181fa073a8bfc737013e54a40cd811f024a030cc4f86ad2912126c3c4515d87be0f0c8ae817d254245d6b0d81cca2bb1da41ee83d9078645d4371915ca2eb1da41e183d907ba45d46398593011605dc8bec7190fde522419451758dae45763b286530cc60abc1a78f6706bd455e0b098c4a277027cb8c5135aa8a127a1fbc737307a62541fb92b28a4b14941f0512f8d1612924e3c4a1300a271c5728add15c6262c56d512d83523cb2895c65327791eee18887baa25319cc37b958b2bcd448e3499a7684e30b5416d80590cda09c413a8a30a23b42e4c1b4bb9a2ea46d4192905e975f1e341b14b5d96ba465218bc317006d211e5dc8bb3175e211c5d8511b8cb261ba839d83523513f6601e816526c529ee8729135224644bc8a78fd9064e29ea518ca31006d40fe0b2903e853747440ed829b0f853fd688e907299b7336c5ea91e123760b047fa4fd5a33a425c8f491cb1faa443a69acda30c46187433a86f51ab635e4a5c8d34a1d34ae48278241047641548745073a302439281fc16b20e53d9e0bb8593011e0d3c10781f12b451d6e7b386b522c63ddc3ad915c9ecf44b4895875b1ecd40e690b82bd23651e763ce9039207a0c8481f5055a1ba4b1cab1500ba2ae446c83c832523153ffe0e0900b23d2467484b823d1ffd402e315900b20863ffc89d503ba3d246741929096903b40ec40e9128a017402c07590552129455e88d83230642415a426c84d2286368c27183a3075a2d52426c249109a461a8a8c2492321450633a95f1226d368e30e86231b452ede5db82e32273188c4a74bb78c462eda89bc6fd3475446e8c1906d064e475a88bc461255d3d0601e804100763d02869c20f2a6a468285fc5dd13613e161a886f10cce467a12bcf8504ad40b60e28f249ecb1ef43df87ab273240b4b37800f023202e47b24fcb80a63f2a853c56305ba4a6a7eac24114e53e367ea901702c240f2616d0a728f240ea3d2d8b509c630b200ec01d1f1a00fc79b89b90f4a09048c949b9a12e26e48f4832523391e9614d87a5213a5dc486950b988c218e4bcd808b238942de88b825722b245fc872508b8c5e422a855d139226e450488d8df11ed142364ec84cca1173e1c315906723753e367c690bea0cf3e1c8cd4f8d82be05ac85c86b5218929d62f7862f14e93e1607b8f8484af3e1407d80f31edd007685b92b921ca422c35a8f6f215603cc314801c8277406c79281db0f7e1f0c3d0813b209e425c12b908c9ea71e8409997711ea53cde7c691bb22fa0c94833403f807a00fc01d8f36a117448c8a0913520960c948454eab82661efa2efc45d0bbd39ce77a9a7b129d371600282ab1b8a3aac75e8df11ce544be8ab86b522a142de95c90e5225e469c7b35023a16e408c83351c588a64efa85bd05528f2433419390b6a33f0b6c9965177a2ee08f4122919ea37b16e4b4e478d8dba1e328dbc32720a946c632d9a04a23b18bc88e862b228142fe0af816b217d46a638c8328a113026c06840438c5e336c0219081206e0dfc84451979746398c2c950a38e32589407e4341a1ba1efc3d097712ac6428a07ec0fd013a0d028c7c0fd013a5f0c0725189a2621ad48b7425784ae3f1a09dd771027545fe8c4917ea2b7010407c919685371ad414d922e9fd303dc7f444ef81f613ba872d18f208523a6474915b207542d68728fe8827742d409d5083ae7a1c5c3f79082a037059480d515f82be4e6c0ed50838c1215e2474c8e922be42ac821908322d146068c0912314e6439a474c6b511d1439607d90e49f0f090c11d82411f0e461a8cdcf87233523a6474843d22c5469e26c80f522b52e7e5cf8211234317cc3784f87869e3e1a8cdc23d048a45f28cbc443274d464e11d9186a31f40ec35a904aa313136447486b522b541ce82e86b520e5460689486b52281193685f906d23d2478c8c1864d1f210fde1fb842e880f00fc2fa8447080d141e28387932a3d45fe8ac801d215545e68f2823f230145de8c2823f23dd447611e8245224542eea8b824f316e083a7e4c04f1f9142d685a90b3064e42ea852c32521491e763ce8323064a4472827d17720e608fc8275177847a091482d50b586460c9485a44d589aa15d27e4c04d1f9145c601e96b28b973a5c2e544ef89de03e48a1913499b7336c8a14fd582ce05940ae90a89fa7110c20240298a8e31cc01480909f0b3f4c07880f91f093f4e7b380f5225d3ca64ec925a9e4f3c9c7e980e91ecd3c967948fd501ea03bc7924fd59ede03a47ea4f2981e203e40758f28a2b744bc89a90a70896007280dc16b02be406a7f4d5052a023fa28a1c61d318d336e3118cda9f6b26dc7da505582ca66d40ed40c788ae031a793c0f101d63c9a7c6d13520ce41547c646bf88c2164a35ec6bf0c761af288cc6750dea6ac2063c109018d177e2ef850ca1ff195c33484a4a1df4f1c37d9508a0931aa4c38501f80aa029c70bc1ef13a92f6e8369049203d2f565ea8e1717b543960768fd4a05b40b47a98281216d438602d844f0121) (q (ReplayFast.packedGroup 6 0x391a762c7370cde1d7c35587632301340639b8e2d0cc61ab43558d01313d173e2e78dfa9c5b449cc2647ff8386534a3ddc0152cda00149b089370f4e1ffc73f8ec51c5a0c94bbb41f183e21fbc00e81f121761754a1a85930306148c29892970a5e1a2c3dd84a3214e50ca3ddc68b0d4a699438a85ef0e6e19b43dd48b5a08606bc7b745d1916a17447848f55204926ae3d79026861b3d640d4902883e3007429785330baa07c418682dd1e860f8c87a89ab255a1b943b28497322612a24d5d0f50d163d0c1f1801d0baa41840f8852f221e015c0bb8f6713566842887c01d0baa41847a182f307c646a27a5cf4b1f3e06a484050f5803a42ee2ea87670b493d0e0f8830d09de4902707c1ab035a3d0a186c01d0a5e17540f885230a6214cc39b87610ec61d9c87a83e707c6383c34590bb28a60d149568349040e0c34ca18297324a275a85dc68b0ec21cdc85d983b2c96128a87ac76103e2007429185310baa1cdc3c782ab0de2418418390d2a0c3023caaf4e0f8baa16920f8c3dd03e11e9e0028e0f1c0e05ac49b41f1878607c219ac52307c107c600e85310baa148c0f887a70b26023c19a47a7803a14c429181f101160cd638c87370eca434c89541f1803a1d3c29785230a62175439b876103e2023c22e83c307ba434c88d87a70b4907c61ee81f1003a17543a785a508e214bc34584a309821d8ca4f83d90b26022c0bb91a883e300742ea96470ec20074297873720ae1a2c25183dd0a4614c433286f10cda1a2c2ea82af066a07c4aaf820ea0af00742ea8efea07307ec19b9186a04306b47b14ff59ee6069c8714f7d9ea206a4810401d9efa57d400e4fa995762c741d18ace9f1b65e48e24f7d8b720072639c8fb095d2d7683081a521e91e260d48fa8891b070c0e389e28567195433382b286673dbc0d390de8663415c88f81a91ef9007624685cd003a0b74c8987610e6e0cc429c85270a6e05f42c9808f0f122d7419983e9037a25d2199c33f066607ec32a866705592d760a190d300560aacaa38f8c8f1312342e6801d05e60f8c1f3833102fa164c047807b21724714c4a852705ba1e245ae91a917cf071c9e183e096bb050cb0d802b24591e260be8593011e42e48e298951fe90cc624685cd003a2f9c19894350f110cc65f3848d0b9a1d8c19883e52a9e06f40df808f293e46a2198cbe7091a173485c801d05ba644c3b1857b07d2060c2c98459207e0cc43c694a70ec631cc5ae81c886631cdc8de809d231e09a44638331069d2d761f499a9038e527c69a835516ba40e406097732a8e07d4874ced320eb44a4386870b16053b4e58b8b251da62c0281cc0a90c6240e48e54c73811e027c89d8f8d033631ccaa380310e0a083a5f3c0c3091a173400e99a905ba644c3b187370af60f9c1f182f317ce46f49f7847b053e1a2c1a280a920162b0c5598abb331a2ae25f3c48d0b9a0074cd482f305f20f8c1f382e121721d8483a848517ce50d4a198fe303912f9e5f381c9212f0b7402b8177012211643c692ad1ece34d478290970ce61ae4452882d11061bdc2fd824915764bf455b5097957a5c348a850758386425ca1a94332f0241d2872c295054619ba84bc2f905e63fd60e191a8891b1234293817d1f8e1da42c9808f286a3fd4827c3e520e53fd60e6897525411e3e32a86670561048e0be81230f1e07ea7e8d16f1f7206b49064fc7b43e586a3c4d54f32f2164a246cfc7003a12340c1818107d112363b48fc7003a164c22c87891fa212347fa503f894211ec80dd687015248da7e8c7690b2611643c4878d1f8e0b74c89801d1fea3f4480d83e5255a074c3b28f672f31406e16e859308b21e247e881ce9feb13bc3b24fc78fde1da47e385930116060c0bb82f323513f1e00e876905ba0f8c22c878d0f1255847fa83e732263f1c8c183629feb1fbc1f3876905ba644c061801d2ac23fd422c859302ee406c39b82952a52126c356989ea03711ecb43923e9feb1e247e38fd1813e3e3433087649f8f11ec25080a92d0e48e27c6d7730189123606187372e5e03f4b4e875f0f121234a4e4f77a0f206748804f05a2de48340d5909c9a03049493a819a89df194cc71447b89de11ec82349e78df222c4bac44efb05206b40d58f4688f760947b943f7a29e412c0d78f768537188c30e8d00803b1cdc8ae85cd0ec20b74c89801d0a7214dc0be8593011e0f0c0a1802b02461954332849f018a0f744f3401da2ba173416e87630e6e030c00e82a105520a6415280a3018a126c85c83f708f60f1c2e683df07b20a9c16e991316ba34d4a7e8fd509de47447fa90e9207e0a6a5aecd3522de44540ce909c87ef50d41fb447b818645743b18737003a0a642e682dd0552028c062849b03861e343b08828886b406c7c6401d878e007214bc737309902a67028e1309c62b6a00ed15d0b9a00743b0876307be0f641ee8b5d052e0724a1a876128665ba45d7401da2ba17343b0876307be0f641ee8b5d052e0724153956105ba644c12b83c304fa1d4c05482b727020d3c69a801d300a3e8c1e9881b2bfa1fb482782ea854f114c21a40a985ba644c072802f015244bc782429787720b7406199130e6e01f47e38297054e19bcc8b847b025655142504fc785ba644c88d912f00fa3c165d78459081d2d768ae85cd07ba0f641ef83c305ba644c2bd81771fc6) (ReplayFast.packedGroup 6 0x48c1a386ed052e2f9c95f4123b50a048a0d8c0290a4e010cd0f80430ec206f495f4183808600a42939a1f00861c14014817d067a0cdc2c9807b027e149c39b87610de21234b2740298ed200a209dc9c7226100a602194af0052010c1ec90610e321d94c778307054a0d2a014c043295e1d84021800d1e020f6483082dd0e0a4afc0bb80290dde37f4c77405d87be52ba021c0430a6e14cc09d84a100b904ee2ee81fe80bb010c0be961b2542017409d85e1039904ee02e80432c3605f495081cd008605f4830805d0a4e14e40a18121252e586c827405da17e010c293853902fa050c09092972c3614cc39b85cd0ec21afc8c3949b2c7a02a4b438f1280871da416e9913008601740bb8fe30b26116425492410942148c2988fa100ae1cdc3b081c3038e1bc4093831113ae2774251865b015d0176138876905ba0174194924080bb1d6c138876905ba644c8308767008611f400687370ec20cc410985310a4614bc7d086f1287242e402e818307c6164c507835104ae50d485b96872045017685c90610e6e0b74c898fa10de250e41f4919707d60f4409d89b900aa071402e834501f206c41a0983d0492213482843ebaa925a1a109c00d00861d9c3b482710eb61d8419882dd3226418423e84a1175e1164a1b84350c265e6c109968707a226e41a280f90492076c7c08eab20b50f468b4879d06890cc616e991320c211f439b875308f62cf42e885310a4614bc0e2902d1e823e84378943921720fdc69a94352866164cb99815b03060fac03e83e906f6465c15b83d11032206c40b87fd104e1e643de85f903c20cc422587af080209148bc433187ee402c198864d1c1e100cbbb90c68f5f112c27184010ee6251406a8fdb130a07f44fb45f9a2b23f242fc90aa87ef3d2c1fb475b8ed20b74c898767008600341e5875b02ee164c22c84a11f4212a4298852324f61d84920475b87b21da4830917d07b200343b3875b079518c64d587af033e3ce2309d437286509c63b482dd3226418402181812a9e0f9c5078459286a1284254853104e24902206c84d09c61032138c4a91f420f9439b8761037a06fc8d492c904e10aa62ea85dd0b9a3402021c76900860aa430990bf0fde558431881830b261d9c22c85a5207d18c63098043055200341f49835232d010e1548613217e00340c0954f07ca0f9c35f94350ece1ffc0da81bb1ece4944c1a85a5008602a431891c920160b8c5404043935a1e9466d9a7100851ffeaa7943520c241ca154ceff07be184c85f800d0ece0f641ee83cb0fde55843f782dd268245fc0e08f67306a2074154968720763ffa154c2a903e1184e3b385a50c261d9c85f800d0af61ffc23d80a9175e0fa49bc900b15662aec55a8ac30dea4ee25d7c1830d7e164c22c9435207d1ffe3b0954f07ca06f422c8bae8c271d9c2d283d9001a1d9c1e58613038e1d6e3b094d28c270f64006876707961d843ff875a85530cc415490930c263eb240ec0a90f4a2f547d1881d138e0b04716d12d1f85271e7c481a920c5207640e82c11fad1d6e1ee83d907be00343b383cb20c242fc2bd9a35041638b43c694c9217207240bb8fe30b26625421c875b138d38b622c859302ee0722705c6550cca127a69dc6550cca129a185c30b25593406aa89240983708445cf802d2e3127764eb8ef914610e56b078de91e5d06c60d88394868b34ec55d41b193ba06c41cb430b86160d12346d165240206b47d6429792be1a3414b49ada21648040d38fac8f77069487147a7983613a461145df97720c9c1919172891f013c7e543298d5a1aacc4f42a9a0da06a47c842a583da26b2150c5df094108fe8338f8722e608fc8dd42999f5a13c480441f1a312459200ed3d12066067c7a3400d803a175429985310a4614bc0f882dd20c2003414c809f2a521a2c15085ef0cce5584b5f82a907c60ab4a579680854300742ea82dd03e20a64a94848f0d16027c006853105420f94194875f0ec63402150c01d0baa0b740f882992a52123c345809f001a14bc29185310e6e0a84331875f0d4a1aac3b187a70de20a9c0cd83fb2c1e0a94518979907ce5fc2194c5310e6e1c647164299801a00742ea906105ba14c4299852303e240d4297857b21ea030434585a3053217bc33395612d7e0aa41f283e314ea0ab4b5d81f52cca43a2154d6af0dc2197433386ed0e6e4ab486988c72d8e0f9c17996cb05e21d948de8e0b2d3e386c7378ecd02ca009cb7d4299a1ea1a2c006801d0a4614c439b82a10cc61d7c378829907c65c741564299803a07c487a848f0a4614bc15086a50d560a9c1fd85d505321d7c07e87370a621bc4060800d054a5e641f381ce854b418414e90d307d227e403d954e8543490414cc01d03e243d424780c10baa418416e852f0a4614c439b87610ec61bc424e949d04d60a640c183130b26283c03d8a30853300742ea906103e20a543b0800d07d2553c0de94350651003600e85d520c20b7429885330a4607c481a852f05420a9414c82a929fa52cc1ef83c307b20ee4006809f2a5211f4247954103364a5c092908b086a1e9c32e86e12d7e29d43b288fb0f751e9e39b812d0ebe19ba006c01d0baa0f641e183df20c214bc29881f129660aa414c82a10a66148c81a905708fa123c76285ef0cba1b8400296bf14ea422c3b2802711f61e9c0b2800d126e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc12b85390542084c3b6865f0cba1d7c81c42a187be1cd429c82a1207217bc3178a76854315945f342578266012422e82572f260d142818075020616d40e5856b023a15a44f185392072197c33484d684af04cc29b849b0092084c343853705420434081827082670f7c09985b500924cf2099c3df02660124175801d0152095c00e858f0b2211d44fb909488eb00742b390931fee433a099c3df00920bacaa881330427626c3b641338a32012417584a10a6a559c1388257003a43fcaa8847d0b1e152c3a6999d078e129423a863914f615942b18567173e183c21a82132d0e04cc7b281da85d70bac2da83df26790bae17581e304e10bae22e810d0a1509c60e48567039d039607680d5274a0baa024c049038a070405280e50092209c3b683bb078a164495080c30eda1cd428c80a500aa07c603e89c283c7040cc8940e58e2e6264a4487ef1e060392024c3df009205f49508705066e14640be8789103a16dc7d8404980924ec43d880c30f1201240f186dd104e16dc3f78765223a07441388125203607c404f97e50772066a0f1c0c30f1214642a381e32a823ed4aa241e38a32030c2a3804902221e2477c851903c601f42c785b70eda1cd43a6812d322e12742074bb78cca197426947b18b6a133a3c4c5650ad607421c8d54125d5012678480491df1078e39c9494826704ecb438f368093553428194b308fa644c073807508ba555c06185910a96070c2db85650ac610d4413876d07221cd4cce874d078e04b460d803f185a012409182431e0a1e247be81e329ad01260cd8093086a01248b78d01176e04cc7938ff702963cd43d88fbc9e4f429480b4133a1523fdc81e404983b601248af87bf0f8209049cc813301723cc2616c435027630b48af81db00924064b1790b09e1316d477c404983b6457c3e190bd218a012485943918e720e44509855e9e0b411c7b98fd7215a22a43d8c7ad0f624e643cc989d05c625aa77cc15903a126ee12089ba9da711c4c0684cc9d8b3f5ca938f729d5711c4bb94e4797360b8c605487d8d5e63dcbd445fb90fa17ea099c03d1ea65c9c0994d3580b600dc4ea83f10a8d04ce3d0977102663d32168c2d1254d18e631c862f010e0934aba80e48f131e248474d01acca5a1c354991699b74be4981805e97cf0f148ba4a7b930a29ec4dc923f239e1ad44fb4bd5ae5e696cb844bb98ca6196c16b4baf9402621a53dca7b01f203dc8e44a7ba26603ec8b349f982ca04da4fbd16720aa44324e3d20b222606848b647bb938e1eec82381a120651eee4e381ab0f75271e83e914b033a44124dcd065213e1ad484a49ada37e483c35a9202935705ac0af90c2930b444c84d819d22d9252eae09a5329b5251608f96090612066a474ce2513bd2136bd0847a908f41f4838832120b1209e3a4876c903b1db41e292a10fff586c0e44213a57223a20f8c13b02461ad410981f0862f27e41e59a35062d1ff608695428d77560435d47c98ce619e44a747afa57a0d8a3bdc02d03e6231a3adc485289e0e5a326c461266118c665f83a118d1048e091916e840b1f24102461b8cea19dc57445e18bc23c9a186c30d033e067479d45df8bbe2ee2309d17726c50c560cc8315006d17e631890d68bbf177c82e83212099178607b90da8a4b06bc7af44d18d160ac224ed9df1295126e3299972891b3fa485a401181da0042206d54709a1010e0218ff52295100e0d0819d21010f4688a819f1f710d1622e850c868308f47d2433584a650e2198c09501a1007600e877a8617424c7d681a322150aa63488220852f4594109d09303523eb2006d625001906c62388687094900460b08010805311d4057400d801a00a4b8482130a4e06c47e382972efa074214bc2130a4e06c47e3800d00525c240e941b1842605f42998537001a00a40d887370b9a1d8416e80cb1c16240a109c769042509c639b86530cc21d7c89a42138052003416e80cb052e14bc0d8821324de00bcb9982712b820284011802d08fa5dec83097090af6073c1f2975707ce1fbc1cb98350616422c10683312d0e3f54154884d06890cc669a82a9066240ec42391cb201a0b0490b4331881a213463483a918450aa690291c123f642048fe91dd01f6059c49b42978052003416e80cb0362084c93784752ef65c240e7954f08b24ddc24f4271801a0b74bbd970907be073a109c00d00525c240d887370b9a1d8c16e9061019649bcbbd802f005a0284b9982132b820e5c138849d0bde1bb4ab0820d069a34d430d8e1a84e31734014800d05ba032c39b81b10ec65dec10995c124de02841cb802f2e6600b483097090af642e410698951a6a09c40e48f051da60a5c15483e314f63fa49069075236e4272154d06107d20b8484b42978d221a5457a4271805200342e682dd019649bc39b87630142030c24d878d0ec20f940de836284270b7493780a1019611d4016977b20c25c241ef81c902ee164c22c930b041a084c2d1849d07960f648374213893e1e3434383cb07b20d2a0d8c5dd2c91060e7ca804380863e6c0cf910480870684810402980520aa4014804305ba644c0c184a11f420cd20c1c04307fa00142924123a13a06a47dc4029808600a429381230b9a687a091c04306e600a40218527343e0034014818303620fa48cb86ad0ece05f42c9807b0086149c38287370ec2) (q (ReplayFast.packedGroup 6 0x1cd425c84bf0982043c0ed824f0e6a16ec25c84bf021e076c0f784c118da04ccbdc84ab03860f8c030917701d21cd40f781332f7200ec000847b2b8236f474f92a11d320d1a000d7b922ee018439a81ef20463cb43e196e5032a0cc423e80b90ac2000422686128663557474f8ba308723e9c7fe82b70a0d06567ff9a528077481cc9e803a81d345ac7eb913f1ee603a40ca424f83920f8c12742a19e764062127d5c11d3e150474c83472c3507be08784b283b7093cca192df25620bf40f79332832b065449e8003089a458a0cac723215d000eaad8e830ee61e5c00194fe80773b1479580f11d8a3cac01d81db05421f048089001032a3fc2150c3311e550656122972681cb16ec25588111e86473407281c3038e123473583e91f0204a416087bb01aa1e543c987b70f7a0a84871904706fe026c0ca42a1a1ba3cdc84c40e58eda20447a185bb01ca071426392831f020a84473804285430a84167d0e31ea60dfc56542a1a39a0a8479687bd0f560b3c2df90cf22165ecc91540e583921db44088e6b1e860f2424691cd0b7612ac7c082c101aa1e5c07288111e8606ac0d690090b7e1a347a79092a01342647a78fb290231db41f48811025257042a0934707ea59421b3c10906ce14f27e4c57f151120462dd84c10eda20440e44f6fb3da253a79dd00d33da400a408c3e92b82150c03e96511ede15021e4d1cd0b7612ac2468e6b1f020b0406a87970f261ef479680e5a2d642b40b18811224a03941a783c9256103968908f3b04760392796d02703b51036bcc840c9d8b05ac0af90c09cd740248074a17a1ca5c2246bcfad2216459486780f104a912ce25990e506cf513c1b3478b81f20952167d0d1142e4442068c061204a39ac8b28f731d8a45ac7eb8fc9227e112401d809511ae1e2c12282ce81733b1481181db0f7e4e6406880b91e593d3e08f809f03363d3c08f97e52a52514cce24f4f8336583c7a789db13ba102c1c98c6d23613c0e8128f02a01340242df8fd69e9f583c6f48036830b0fa40c289de9d3b584c74e93329e573cac7a780eb2ab66aa2167c23d1efe3e941679120a04f05b40af90d0a04b018479281db0f7a1e4c81285bf219e556c80450259f665ce4807502381e203ac79650218dc614fa1c7c3cd071d406e8f6923f0e4648ea80ccdff15a1405e56b8ac3073e2a52797c0a91e5d40568b681ab2135403656c8a97073e2b12801d95d15a93ffe36b97809fef65745af83ab184d3fd63118abc9fd319d433c8a949fc72ccc48e8a969fb76a9461583a918f93f56a388ac1165e0e8c56a4fcb8132588a7e1c1092a513ef604499ac947f28fc7854fb996be0eb46134fb5845a0d7a7d8c7052a6d3e96848916e97472e8caae461382da184a73fce7f035a45aa7cac37307d10fee22b845107f53e4633780a3340d3e1e1bb837501212cfe1d88b3e95630e9c1d68ab09f03486490a85bf22a53df638492ed0e4d3dbe1b9929c9ecf1bdc3934f65aad2027cb5e4b67972e2e2c5bf880116cd3d666568ca1190a200465e4a5194a24eda2a1d2830332065c92487012b8216ec0e287032c1e00dc4ea938b0a8623ac6de92a09eab4924ae085030cb2194c473963720813d4e85691610aa645aa661c73319853d36349991c9e97002c03e819b2ca203844754f47947e36724d5c67b2b5901864d5806121593d0e903914b0b7e480279ccf3922d93cee898827f22413ce691a85bf24753cde0b685bf221642248044e7f9f665f9488849378bce19cc9474407800a101c49b8e7e930b668cbbd89848cd319a4254984c9e6b16dcc4d81590d4a41ca060c0c113b93cc6384926a9c5b38b47eb4f2f9c262b9a793ccff016a2e6a785cd0f09b63502784c8df0fe623849dd81fd24ca66dc1974f05a2360abc1378a308883110422392209e07411ca3c90ac9dff0014223843b1e153be6111835e9a03334463c88371829133e02a805b099d31ce11580369497292c1b14b4b8e8a2d2c3a14c2d8e5e1c3ca10936e98374c6498d8742973f492c93e4a7ba88a21ca53bc159334d28fe51f82eb09c6337a2b0d0152a4e3ee2024c3dd07b2158437086ed06c61584024874f0dc219742b381de947f13a41754a01a50225aa4fbc22506bd19a632b86690945278e1f6843b08392746417841c8ac301242b0874f0eda0f7cb9e81e32289158602485611dfd26a6b84977b03a51586024874f0eda1c5c4d485610ace3f8c3b286610a5e12a41fd856100ae1c5c39b85310de20c3c31389c301820f2a4d4c0490e9e1db42db80490e9e1db4b9e871707be26a407e81d0935301243a7876d0e2e677c3b24973823259ba4a5ca0106c503d637a9306800f03d400344958e161252473c70112950c560cb83148b9705942e5481d8e62622a3d8c67b21dd1e260af814a8ebf19e451f42d98cea662a168c23505b108ce11994f6814f029c16846ab98e62eda31cc71929a5158e11997ae8513177414442a5848e0a9217bc05505ed14e623b89728a6f1b4cd0e453580a2239a252c6fd13a112762da994687371a6c1cd40b781f602da069c6f901a511d634889a885d734cc26e8cfe80930f64024425783a25fc4092803684270f1c065413380a6013480140498266012412b83df04261db435686ab2d3a09c212bc13307be012412b42a181ee03e48e34257878e5c2413841338092) (ReplayFast.packedGroup 6 0x100e39a82dd342a14cc2d1874f0e96174406280cb005a00ac13789ef2ac21e548848403229d0a5e3b68279030707bc0c195c1333a0f1c0e681cf2c365c2449e418385ba07bc10581cf2e5e2f9c0c1420b8f76084c49e41ef8a661d3c46b85d082471db4380873505ba418413c84ff0b7607140e181ef04165704343999d078e5824bbd80c3306252cc25f8123047f613438e879484170b7483089b1041658240be848b141e23aa105c9b105ba54a479284ab33b21c0439a9061052e11ec1e383c507b20f743a6820b086a04ec01f86ab024608fc22586b514a11aae35595610d4e1c74c2641ef89fe16ec0c3876d342a1d3c0f78d9d1aaa35cc1cb8a6732da64720f7c5bb0eda168c4d882dd2a5214cc297818704f228c4cac98ff03de35646608d7719fe2e6c79382610a221f9456984692fce1ac46ef41ef8af65684cf688dd262e07ba518ca371982302c67f8a311ed638240d48dc8946f568446e931724e2239c6f98bfb113a2fc227fc76d05ba09e451b84ff2b8266741e39609130913fe51b876d05ba09e4a9484ff33460f14b044a378eda0b7413c85a30e9e54a427f4a318cee1a5c131831f1aee0f3459e4a178a2256d2502c2e125e2391a4e3d1652216067c7d649bb8b32364c99288d5278d2516b5d8e5c927b00743a785d091cf3284642939719591d765e48bfb0eba2fc246cc693298d1f962d185990fca33fa31dc63b0e89235e2d1972f039d21f6ce981072b8254a241ccde523b513fe905853309fd20d67248e3b1eda067479f4811a07a3da40d190d88f87668c3a784ff89fe380a346d6ad1ce513fe27f8f7503563d22307d7f114950e5e58d8d55072e3672229cd551b3a55ec65e8c0718ce1c4c41b427987ca09e2206c6f12a8a148c25342a185820b148d24279ae52060413c86bf05410e5e65e8d7325b2301a13cd62504f200343f7857b0d190bae1d78c66854309e415084cf03ce553c8308a05037603841ef845908a60f9c3b695c1018a61fc3ca923923e248c486a922923a63eec24080fb13750a8613c83df05d60a846f4960f0332553cd0a845308b22774518866d0cc20e4c96086e5128a183c3ca9239213e483c8f8832331690bae1ef925105430f7c13c857b0eda57041cb82a11b3a2c6c6aa8cbd05d635ca1cbcd93162e35446b78cb905d7649c5c642a1b3da188c175923884f35ca41ef81b9037e06f40c0857b03ce0f9c35f954f20c268548e284590f8616ec70a876d249214cc1508de92c1e0e5c13c834193b228c2150c87d091e0d041af94ad069e10341508ff70ef667b4cd28cc08ef737fc65c434186be61fca56822f069e1e54a7e877b068246423e1c57b001a16e4a1a868c849344248ee91c1219a46441248a1e8f6f3e3c83481a321f50d068ee9205219a44248fd8f9f210205841a04795a28659da3c2cd77031e3302346cd551ae634bc6ca8713082e3b02338c03d28be20d232cc45526b63872318c00507fa3e82309c9d5268d1586cd993468a8709441af451d8db21bb43758ddc8a0f1bb4d42834c899715fc62544c7811a021428544c59e7a20e47bc44b3a126479c1919200853b045c14e444fa8d6113c2a042cf80a60134802429d864628da000c1b700021db41678dd12b824924338829d138e2c7c1e4caff16362b844008b0a853b0a741e4920a853b2c7c58b8331163507be6a88d6f053a33e2072c9d528ce00da068c0d103de03921e4d16d202a06b408f98551f6d0b3e3b6854300021db4cd483c90b7657049248701059e19c42628cc11aee2e6c2598b1e898b1c245b384c52b42237498b84c71ade35449cb8cf8898f237c44188e12776188c4ab86ef32dd131658d8cbd1ae612ce1d2818f22090b3ecd495c1249219c42598cc11aee2c7c0c782ce896712cc05884c500862c6a259c7090966131638483311ade318c65c894f1aa233e42888469073e0c0437c883704c21e146028a671b1912ce65e8d551ae6319c5cb8d8f298a14441cf826119861f7c14744098c46255a1e4c76d335216ec0e181852b8249241e486ef0dc614747a5854128160d8a1e4c701268e14fc08f8f4a86631bdc31186932b42332c470836b112a569c1f442cf9ab233046bb8c6b19fe364c386851108d2330c434859c853b1444c0b42558c462362127d9270ea9081e58e8b1f15fe26bc58541ef81a20ebc1d88b48826704cc0edc1db07620ea45ad41db97320e9465f41b19f5218c47d483a9075e308a0cac373040e0ad20c2c37331ea0ad2099cb1d2f0a2a32074c70d1ab1039655d83ad151903465cc8b1d075631a205cc29d07d1000e37e830110050006000876d00063edc905916d035a48ec79c95c1335249247e486590506473c281955d17461144ccb400380023ce47aa876c80031db439a85bb01ca00047a18f81000607140e384c70996131450b92830086235c16785bf01f2434412a91108007000407283e30b761db400181c92b8266a49248701301e196432d88eb015e002c2a0853f1d32586c37189d5068e07b41b04061ab8266a40654003800203941f18f430b7612ac3b68187038639ac030804d01723c940d880d10d1a492434488eb1cfe16fc22490ad227e000c7bf82452c2e3e92068c0d1023e3c0a05cc1c3000203941f185bb0eda027c7a781072ef60314d2981851d56102401dc6d71295000607285bb0eda))) (q (ReplayFast.packedGroup 6 0x3941cb876d30262e5c63383bb2c1e5704af194c504225f4467d4397863e1db407286930776583cae095e304222d9c1cb85112612238446e931727764e1c6198cf907ef188ca58439798ae33b43d18d6e865f499c1ee92f0863f576c07240bd8cee02f2074ca671b6d03963b6801b01d2330465e95a111c223743f08891262e239cae085a3333a0e741e383dd07be308c5ad831f1792168c4d98ca10e02100c0728221329e324a18fc831197108fe0c78e4b0c8e6472113c3010df208ba074c0e90eda089c6ac8d9d0f0a35dc288823f18d60f14ae08cff302e21a433b8307078a364c3118de6847f1ccc1d083010df208bcca48cff2b820f1c5cd8261071a201c3ea8d92845f1ccccd0422781d21db400d8227078a0c1c1b995c1068e38940fa822f07b6122c00086530cb64ac41f38b6705ae0e94197422f844e1db41e294af2b821c0439a853b0a563adc18f83a50e6a3adc1e28373060e0d1c0fa831901d2006c5b380bf0d12065410486f10f2a18bc117826905e66564158894d07d216ecb97991106ba074a117c23f045e0f34a6c91af23c2487490988e100a205bc11b8041088a4eecb7d839719f6657c6c7439785ce336cac4867719f10c7e3b683c506e60c1c1a381f5063e2d9c1cb8d552af635cc34c8b8c872f09843498397031e64746a98e3519c50e5e6768da12b8a1f6a197c397047e0f34a6c98ad00fd0c7e3ca862f23ee0f3411f99590b76483a11fc8d90d61089e3b6832f07b6642422983db321203a400d823f0cfe0c7cae083dd07be223c072824f07ee23846338c4d18ca30fc448994e81cb1c0407186af314a0b6c113827501ca184c0a9811f03910fde37c830101d21ccc12788e111be2374448889524e20fdc6aa957b349a35ca1fbc8830df20c04399875b031e0e3431f864b344e0fda3adcd451ae2653c690431fb2122d9c130875b18ce30cc62b8c650d2663fc2f4831e8eb703a418086f90eb635547258d728eb71ccc34998ff0eb6063c1c68809100e4e0c44888951106239498483f68eb71a4c6a28d710c3a1534381c8df2b4119fec8488d9176a2cdc130867e88a71db4380801b0806114a33fc301106e2fec5f8818f24e64c2211fc837047d10be0c7982288071c7492195492092299c22a938b085d0f6e1e399a8865f0cbcc84867f0eda168c39a874b0e9e2d9c20182610e06038c35789591d3a1e5431791911dd2620c7cf80b505020f6c6194703b21203a42dd978d049e3b8c90188dd316a49c4180838d031e35cc7088cec8cff1c742f7876d0b461cd43a5874f16ce114c35492432a924124533988308aa16ecc2997b71729114e46c867f079a1ac2197c703065e0e846338c4d1caa315a197c76d078e1a2413e85a301d2006c20182b704d20bcccac9291055a16ecbc6972f03ea093c9019209237e3fe446f98b5089203ec02687f306021be4195832f06da0dbc01e963a880703a446c84530d62100c41b99328e071db42d180e93182236435883cd29b2237498b867f074231346198c570d6b1444ca4467f81d219fc1cb46b197f62e345f8467f8cfe08fc3ae46ab8c3a28d233fd2f911ba49c441b977f17f51476370851c8a4f52e465644ff8e2226aa260c71d045a63ba25fd5490c2a67d4393854506d6586c7da44598c3a446220ac725046a05bc18084152c4110d633a86f53451100e1e699151be50fde5038a0b1aa61874c3198673042229ccbe8725046e020e0b7843f01050f261808eb286831bf473e42978cea56b200dc2970036003458d430d861a204214bc2970ece006a14bc297003600346aa8d9b1ae62e5c37a82ebb486232c9a799bd04f10a5e175829709090bae00d800d04f732f46b9818f04f50a5e0c3801b052e00346aa8d9b1ae61bd41e49a43172e514c17583408793003450b8d5486831bd4288870d0772516417f894929990a5e00d8187001a09ee6aa8d9b197a35cc1d485110b324c9446a93c71b1d09e6b128d2e847f4a3462b4213839213040e640e98e1203a2105c6413239048e2dd898480371db400d8b1f03de0eec2bd876d00362c7c0f7839d16361a4c3848acf078a2aec37c8837154a1d5409188de83df57041e4412391061c9430a861d3161018603083c72ef5006e3b6801b024607bc1dd928283df048c00d876d05ba09e4299893d0e9e1d6a091c27905ba1db400d8123339e5dec1dd87032c1211ea091c2dd0eda168ca9485330a5e006c0cc8197342a284c83082790e961d3cb0780c50f8616ec4c1834105fa3e32062d4a70cfe514ca9a401b8eda0b7413c8123073a570400d80c50426010a062c76d02460e7400d95c10e6a0b74d0a82790a66174406280cb005a00ac137868903de16ec4f795610f2a082c0d081a52095082e81b81ab21cd006e3b68123073a570416e906104f254a400d873508f652ccb0485271fa23adc3ca401b8eda14cc16e8123073a5704a94906104f2006ca57839d1fee52cc105877a80371db43a5853305ba048c1ce95c12a521c0439a906104f202fca5799d92966083c1fb801b047d082e31183f68247048c14b85bb0eda1cd416e82790806082cae08687333a0f1c21a827b127910d616e970924de07240bb961b0b26030c22e8459301a028a105c20b0426010c13dc17d0b761cd43a683c7078a050cb0d963d006200ac71e81c904f6217a109c21300c1) (q (ReplayFast.packedGroup 6 0x1e563118d7e88cb232c9a788d10e5a1192358c511031e089c217440388061ac43ca8d4319aa36cc38e98ef045a30641318d8b0d2a1ccc235842f10d6546c6d547958f2a326c66888112b411e5638881e90f2a4fd447088dd0fce4c5c2178d870e3a63bc116821506e60c640f48c01079a098c798888105c2217eca983e88f2b34fc38e98ef06e61a4c10a822d17d60f3497b88e10fce0b1c44082e1252a2de2358c4030d62350c66a8c7d354a1be4180870d1b1614440c787948d631c443588c9b0d3e1d54408ccb511ba144498b9374900f220c37c86730c46640c3ea4795845e10ba358c7951a7e1a7c35847958d261ac638881e90eaa237c46e93170d6210bc62f8a8f0c7e3002358c7110e5e311c69386f90602119628898428807100c2328795193a334c33a86f50d611e5623283a90f2a35043f2c6f51b124feccde4795875217fc33a87950f961c74c77870d0dea62043a087e511a11f0e3af87c28fcb0c1c6bf86750c46379c4c787c387862e4a3cac675075234a436dc6f5097d119623286db27ea237498b99bd19661d7637a81b28eb71dd4ac346db8dea57bc64844658e220ea423286f52bde349434f95ad0cf635ea232c3a90cea1a4c3128b8d08ca4fd446e877509822cd2232c4c117c5100e20184651856327466986fd0cea1ac6a5c8cb688cb100c0f4863f29020ea42328511031e1f2c01c8c4931962fb2232cc611b1234a46bf8c0312de188c3d882632f9a1b6c8a083fd13222e4c67b84d908ca167ccf74403880626bc289867f1965100e0f484028a4f0ea4293467f8cea184e349975e8807184c201863fafaa5524c6097e31f6a00bc03e8fbd0796586c93785d08c271c440c78b8d24ba38ba201c3a90e22100c293ca8f0c4a19ec62c44038e222ffc5d98bfd0d26100a289c3af07523082201c3a90dfa26aa072c0e52c4a100a229d94f2be61d12201c0e50ece006c5788b1d16162c6c33a8aff0713144437a93ea85d711a46ef401b80361d9c0724279817a21aa068c38930b5007e0c784bf0c7a166a00dc0e50036007c6aa8d9b1ae61bd40688c6728a60bac5cb40d184f214442299374803f006c00f80d11b2e03946ba8d570a221c34b128719061e34c4ca78417111a224c98b8859080615740c3814510524942068c01f01ca034400d44018c3a0ec413dc2e32231034637a96250e320c3cac386f511a62344448888331d618fa00fc0e500361fbcc49801f1aea624c698846b0d2a1cc42f7871534ca07bc63495db34a203445cc8c0905c609740328d9083df51244f8895e803f19d437a95db34a25fbc06881ef0c261d0446988cb269e007c13d99bd1dee2dfa13dcb732f9a34aa00fc8951716149c3af401b8036039400f8cbf1aea063c6cd8a551aae1cdcb1287191a62100c34a846b10d621bc4489383329e25446cb8b990d4a3adc3f780bd12ea63bc67e81c7038608acbba89d4803f006c0728401003e09ea25fc74111964d3c0c7859b0b32193c369880283b717ac28988b2803f19d437a96250e3260d44ba98ef038e0854116801f03b61d04469889130ce18fa200c6f50036039425f83a9194232f465686752972100225fc67f097d081e103897a8cff1bd4b12827b0cea07bc3a088d311964d3c4488719060e4e8cb12873712ea63bc10a98670c7e1a9475b87ef0456143c0e181c713aa19fc0c785988cff225469080bd19da149cbba875f171518fe33a86f50eb6354ca5c8d2c897f328465e8cad0cea1f2c200d62519250c7ec338207857a608200dc0e503620c7c13d81b101ca589420080e5306a58940d8801b0dea19d4d1d861311a2081c44197d52486146ca1b84bf0d961c3468a93eb1a890c7eb12827b063e10066ab8cbf18d235d4386851106021be40c7822f08050c7e37a867503de184c200831e8c27313462b94b9187d100637a9a3b1196496446887f311a6225444886970cea1c6418089e13192063c6a28a2d0eb6348438686a5017a184c1b7836d0a4e446435b80fb09c201cc40f8d6f0e1a234c9dd88d11986563428984008c271bd4d1d88d111061c9c293c6231add081e33a897f0dfa234c4658891269e081c18fcca10a4e324a103c2071a2a66e46a242078cea081ca5c8d7133ca35ba103d6591a4107be5f88bfb0f962f92072c0e5040e2c7c18f83bb03dd0c7e0728207063e2c7c1e281ee863f039455d8b1f16361a4c57f871116161d5428888df01ca2c7c57f8711159e0c0439787d5162d081e0728206851708bc2ce40e5851603942ec80e50c2658641458d59063e061c6bb85111b3e2e6c1d889ba8c270a2c6cf831f17361a0c6ac80e518d635dca1588cb269e66f4699863f3406184c6ce463f9aee367c5cd86832856232c9a785112b91184e6cf8b9b0d0650ac46987e1076228149f18d9288a74c94c6744039aae35d4c118d308783146ca3343bf9f6e1d3c7ce43978d4213da176c3c124e90a2e072876d072e0a2c6aa83bf2fba2364b0c9a451ae50a2e18f80e50eda0e5c1df97dd2c320664ae083bf2582096cb0c81872c1e236439798ff16ce100cc8e8a0d17e2338c17689d505c611a439c9a311d6e07d46a997870515100ec7f83bf2582096c5178bfb19da275417180b50e7268c475b81f51ae20a2c4569820872f0e5c072876d302631345bf83ab0776583cae095e31aa208441769a24872f) (ReplayFast.packedGroup 6 0x100c0098292863f07440e7815330a90bae6d8861d1b650a7e1d083a5169d0a4e14985af03d26554c7297f133b201f409289d914ce2672149c293053e167c27c85af03d217942bd831f05d6306460699ed18290bae1c58db11b560bac34e849507fa1044769438b831e4f641e694d911be23744419271071e1b1c39283419b46607218fcd8b180235f46c383cd2f9d0a7e14985af0d4e4ffc27d981f09f2133c14f42eb9ada36ac6d9870d12850a7e2128f870d550a4e227829318322fdc60093d717190a4e131844f03d20c7c0c782931b6635b46d88d110d2e19dc28885e905d50a4e9eb93d9079a063c131834125ee0dcc46e931724e2298c1c7838b0da60e74ca483e9056a34345b58293053e52dc682431f9b16361c6c1870919ea0c7c1e686770c3a0c641b98cdb05c20b8c42f444f889e30645fb8c01031e64743498c14889f155418f8341031e35b46888c7d0e1a144435a9aa5044d0d060c783cd0d421c24547898918a50c7e6c58d4d18be1c4454740db879a063c4e440138806589400940398dea1c92009c0390806039406d8cd30dea19d40728cb70e7e234444188d3112a32ac288870d139e272c2d781e9063e08841a0944712f66084c318bd30b060af40099154863f1bd433a873f11a64eec468872d0aaa30ac4038cc881b7036c18f442f8e3a138218fcca7135e32ca06dc0db04420c7c37a9586863f1c3c465924b26b1036e2aa80db183e1c241d7913711a2220c18f86231945036e2aa8711135e144c610959511a2220c06d831f8dea1a4c393836b089d036e3118cae81071c2c348861d30ce180c10a84110b9100e6072840301b603940f483a90b5e0d0404180391ad6359c5fc8d4f0dea1a4430e82632232244415e897a80730ea401c8daf1b121c4c37a8511031e533452d88d11a1e220c27c859f1b52179430c943c80730ea433a80390db6300a01cc6750752098c34b842f0dea1c34d1d88d311a2232c448889511064d3c92c84650072232418f832b9a16167c1958da488cb361430e87c3268510be34b82630cea0ea439686f50e1a68ec46988d111962254441934f24b2099423288c9060230e463b83c98b3e1874c3e42659b0a0f246304083981e09940418bf5085e352a041c3a90cea18944b3896917e62cd437a861d11a6234488c897b288e224444a8883046a020c4534265981e0ea45c682650dea13fa1a0c5af03d25fc4caa98e500fa04946db42658e2210d206dc2650aaa1c7427083a9068235ac5fc80db18a90d062aa83411b1231ec23cc6f50e1a0c04232947a8683155438e84e107520d045df8c030dea1c341808465226d0d0633a855503d20ea42d7869701b6318437a870d299a14440c788d311a2296c44a88831872167c638832b8c4661f206dc69704c619d435385af03d25fc437e83011006061c0e781cd01b6113c7c38355084a53ea132c5550e3a1384293826517ea3144133c709151d09962aa871d09c20ea433a86930c4a259c59a896917622fbc37a870911a20c040c787f31106200c325826104ce09941a085150a2e1dbc3e2844f06d61c9c19586230c560802227c71d0b5e07a4bf8844f08ee11e43078baf02a608ac4ec444f8d4e16bc0f497f1099a1aacc0f844e899b1a9cc3f84cd0c2a13648a046ab81b6038438e8429084a29345d782250121113e2aa86a703d216bc92b81cf09a6135c03e92a10bba175c22745558e3a16bc0f497f1060e63bcbc1814d045608942aa45278e221c74270861f0dea57bc2938bfe8c3f0ea433f455589fa054c4ec8a0889c341245334039875214440c7803907150a2e36786c90da20a2a217c6f504c60f344884415b4ce4ba4a66440381ca1da42018415085e35ac6b68cab144a28a468f8d6722460ea4256c5e90e5a19d437a861d0e1668ec88c88d311a2224444a888330ce180c35b98630e4a08d420984e7095a05bc3be889b0fae098c1328216885f1054201842f1a3a3594654936f11ae3532217c415080613841d4842f0aaa352c2aecc1b1a3515561d48508810765f404198628a131bd4aef9a3a89c3329c647990b193d10be6a48c1b1a3110562018509082a36c46a18a7919aa36cc6c584170d361c4c2f4851108d610bc43588691092224442a84b70962251c46085550aba1acc270861f2f62261c40e879704ce033a20ac509080610546a08cd307521f9231fd32511aa533220ac415193a088465b99bd10d62244cf28cc8882b0ea420a863f08a719d4229463f8cea1f2c6c244158cea448c3968d3d140627fc38986f50c3a44643a088d311a2224444a88830a9a619c30186b7082a618a284c63f0a1234fc34f8cd11b0e646c21745098c7e100c2848c9b0d560882284c4030c7e448c47286ab1b0610bc28495a091cb2e3469348d98602279a31fc4030c7e1bd4af78cb31a4a0ea434f84ff89fe35ea31fd12311b20884355863e91b319d41d4975e8c7f4c2446e877528aa3252201c0e508064f7c31f8d6b1ada32ac68f8d4f0cea1a541d4818f08d6533446988cb112a4d3c2ce86cf130e226cc618bf88c7f18fc6a68d1d1ad232a4ad088d791ba4c5ccdc463f8c7e352c6538d1b0752306a31fc6750c7e327c98e8c8e8c7f19d41d48625115a08b438e81e931de18fa456c67517c24c745f7440388060392449c6c7047d223e62f8a8f1801204646e87751669)))) (q (q (ReplayFast.packedGroup 6 0x201c4a78da30ebd01fe6a68d8718be30046c18b910df218741d5875f00fe2294369854c829b0cbc0a68c79182a1c2411286a125d905362d781e92fe20c3c38e814d032e185419795db042e314c5de8b4f323208ae981875e842f0cbcaed822b17ee2e1c384821684571c44c8c88df1106089637c8224842f1be410b407f85c61a5c33c86f90e1a56ec35c88a5114601fcc20422998fa1be46b6870d1b1614449ef8db3065e306434b95db0d662eb433c82e3042e0bac6d886b92b7617a445188a10f0601fe3ee831d00fd085e18785af03d25fc438e8225029a230c0cb88950c95081e07280130366085caed822928de1bd438494cd11a2220c112822b04ae57bc1038c5084af095c62e422981ca004c0d995db042e096c37a84533476234c4688895110609ec114822b040e2d145d88c4f0c3a1d7a114d5db08a61bd4d1d88d11106234c44a822884f7576c22986f518961c24112822b04ad096e00982172bb61c444d784ff086908ae2d781e92fe2096a10bc01301ca06cc2d781e92fe20c3caed8217085e1c740a681970c2a08ac5fc8d6b08a62e2434b827a8457004caed80e503661094a3786f50e1a08aca664217802603942d781e92fe2085c12dc37901c64bc43578db705ea495c23b84fd09a5081e607837b075e1bf4a3d95ef11a6234446588951106492caed870925ee081c1e78bf512ce2fcc4b488170cea25eca23861d30c6608411a914106de5ed2103d47b11a64eec1038d63170a63546ae4207a8f6234c44a8675040e2e0cbe68d5a84af303c38492f304b5085e072801303d216bc12b95db042e2efc63b8c7b16a21a742004217a8f6234c44a82171ad62fe46b38b890cea3c5210bd47b11a6225444888d10dfa0ebc39685110572305c4bc8c1312fa529433a986730421a4430e9447060608d410b91410b0a633215cd47b11a2220c46988950fc24eec37e82c305720cac5d598d51b510cae34e87130cea0f2215cc69d0bd22da415c8d0f1756097451c42b98d3a17a444a889130ce608415c82e314722db2161c6fd075e36bc5d386750d2e1c34c9b832a84af1cb46a78d891b0a318460186f50d2218741d7897f22322344171854d17260bfca534229845216bc0f497f1061e1c74112814d0e12065c5fc864b171108a62d781e92fe20de407182c32fd608a40cc825708523ca2212c0e50cea06cc00986f50e1a1cfc115c8d1110608962d781e92fe21a9c187871d029a065c30a872706d60d841b182250456182c0a984fd2119065e38e934930fe5c6c2898425044a065c0a98e228a271c74c3f971b085231ca0d9c0e50ed206ca229c3af07622d121c4c68325e9096e93b9137171d06ce00980e503d2576c229944928fa586412d81870366145428983b10a2e0e2433a873d175657bc5c24389a63a0e245c445178762149c4d78b7a8a2b512412d947d0a2a144e28b85131ad1145e9ef896f0a2e11ac2ae8b871ada2fdc33c95a111c223744a093173295157623585110b3a21ac992951b11c664646d545178b92347228ac515299a232c9a78517183666f46b545179a3622746a04515a8fa4f7c4b786752b2a232c9a7851508d6652c99445158cea51f44b7932316f62fb44c78d3883670edc28a855d03662e446c586ab1b0d06ce1d88b93171e2df437a81b327e91456a3e83b70a2e14545c88d8b0d5719e41988d7c8c9718543af45178a2e352a28ac96f0c961452301c6231a8d14565c98c0305c61e5488c44538026576c229851528de180c355846b0d2a1acca1685548d6731f41d58bac8d57311c1d58b788c070ec41d7867516a24c745a145158026576c22986030a2a35b46b48c53170e568447093bb07ee357a28ac5150d56306caca88d3277631545c486b187ee3582355d5951196492cad08d1e8c074f7c28886030d5636cc63c8d3f17521c3437c846b27ea238446f88911106369cd0999f10faa36b460a82ff2fbd1aae9ef86030d56350c358886b33791ac65d686790d2a31f43f08891112a653c6d886b30d623062359c8311b551aae28887113232238446f88dd27764c5ccde8c470cff201c69b46038c0653344d788cb1a824d3ccde46038a2219d4aca87cb11a6234446593bb24966464624870d100e34e2229c45309fe2e441d58c5e89ff0ec41d78b4688a7114c6258d4d1a26353c5be8d4b226e142433a869511a6352444a84ff0d6222b227fd7cd1a8d114e28b86031b1634a46308b9308a619d434a913709fe234c44a87950ebe1ac460146038d26180c9fa88e10fc2224444a867f1722317c33c994f09fe1aac60086b184e64dea355c8311af9192e33a975e8c071a4c69398db16e117267a68d428abb349c1d88b708aab314c1d58b868a4f34741d88b6e8a2f2e3c6c38d891a4a1c3437a8683106514562ae8d6a8a2734fc6d9869f323913fe6c28c5b34de360a27dc26130561f6c9a7925911910e3e2348b75074a0e3a270c6231991133e33c82e304ba0a32266c623225111962f48c2c889f508cc31401381ca1dac009440397b22e345eb438f8d860a2a149c70d19be33dc3588c388027100cb1280130526100c0728cd5071e60446458ca9196a14449c3932511c610bcd35438f80260a4c072840319aa2f443508ca90b5e07a465a85112612334446e9317270e322c27c859f198e17941c5c57b33d90a4e201962501ca) (q (ReplayFast.packedGroup 6 0x75c0ec85c110761f6c2de831b01b60adc1978693171a1e9a197cb4d184e26644ca8c3704c213ecce6942f1b410c6e3888511288a21cc2bf85c303ae076441d87db0776583cc53821106362d344cc8995186e13dc05a83c9339a1a84a178f78863767b46528c348573132c62e99ed18b109ee0a6826500fe109418d86f90afe1c44255837908fa09ec288832f051651144e089bd057109ee0a687110806100413d44038df215fc388991933da237c44187250c3a32bc6bc8a8f085e2ff21bcc14d04ca01fc212831b0df215fc38884ab01b60adc1bc8511065e51143ed88731176170c2e087250e5207640eb844b048a0a2c4e089bd16be3224a0283c885171c442bf8511288a22ec39288730b82112c30e828a86f31be41bc8401971e10bc1de936f11c24eecc6a8d7a86f315fc3889919194a237c44187250c3a10bc678431b8776583c10895c11bd21be42bf87110956629c18d8511288a1f6c41d88731176170c2e087250e5207541b583e905c20de420084890792279427944018c2a2554c4b93490a250de62bf87110a22511443985c111761c9422585c303aa22843e4934305150c6e18d8cf3171e1e8c6bd431bb3da329467742ed83fa0a3a175c3790a223332105c5c30e52068418d820a857321cc45d8e7a85171c44288944510e6170c0eb869332323d34a1698a311be062c23688550a6d09de1d48b3e80ff09940a684ab00fe11f421285d904ee268c4cf8c6116a230ac386857f334a28ac0c7826110a621d445e96572a1a170c2e0886f087a07640eb9383071a1b1c97e872909e618acb7d42778bb20a1c0a6870d0df209dc1178b6319a61be427092fd11864eec1fb8cc884ef05346c48b930df21e5497e88c327760fdc6bf426f90d221dc145407f84ca0534212826f0bb21be4143857f0e1a1cd406e85bd00fe09dc214822f1b1233dc15c84e91806370c3579883315226c47cb407f80fe08bc5b180b5191908be288822e84ef0bac2ec86f9050e1c342de82dd019610a44d8830105da373c130840104ee33da200c4e914850bb63a78fac85d71764175422f860208ba175c6f9050e15fc386842906020bac13b807e845f063c11742ebb15e032c11480890e9e1582145c4012cad0a1ecd28bde84db0eac1308301031e20141c64227831e089a132c26514ae09b2133cc9f04ce2fba13dccb3151e2ffa136c27b04ca11f40a684ab2bb66564145826d050e0ffc62942878df21c241438ca9151e2fda145c71105163f541768d0085171c44349828b05d626bc5c68c2885d7308430f82ea85176464471877711ba1dd446f888310aa1a4c388897f05d614447a68b8d285a54342bf99570df2628c2ac855703162714236843d0b861ca40b08cbb0a6d09ee1328a572bb605347ed995904f60a2c6d98d8918f611e4669428b9fb60a2c6158c7d18c20bd637a8675097d0a2e7ed828b0e1a0bd46c58511031e089cb2b42f58df251ec23c88d10f2a289a145ccd50cea138427a4265829a0994145995901b60bd4136cc510e1209b217ac23f05ea312c61783978606568217ac6930e122a3c5eb8bef0606567a11fc709193e3204181935881b70bd41cb823f18ba036c5dd423f8e220e841808a8f047e2ffa1cbccb319120e5c5e742f58b7a1a4cc8c88e30eee0bd42bf9957194a1e9c5c68c3085eb646446f888310aa1a4c388857f0df24bf465286150c3a0bd4547840285eb320c110950d082261fa176c2f5135e3172145d8131fb909b66538a8f17e909960a6826d084a65641328c551a9e35ac6758cab17f21be41d08301031e11a433b82630d2e0a2cb47426584ca09be6308c7b010230e2132c4290742099467b851104d7063c38682270b310996214830107420f1c34487350e020f6c1328c1704c6290a132c4290df215fc18083a101ba16f427486770102300c131869704ca1a9c13589b105ba14bc2998ed7302a47e483c8f9708fe068cb47426b948a03748ff8dbd04de09aa132c0810e663614132861d05d909ae353871d0cde6134135910284df12e4904426b84de09aca8c89d51f321bc40d192bd20f510a665b8cd301023232176c8a51b7509b613682ed084b3f740a64419a37245ec19290648803067c2e143c9b056191c27b43798c761de2197c301047d0cae2298554853f0c7414f8c28863b0eac1d083af16c10c0e47088dd10f2238a17ac71128f61bf446595ef24962ffcc698cb285d7223c65a407f80fe2e4a161c6b3123a0ebc5a842b99726362471f8cf684f732ac6b68c551a9e2fe46b582630cea0c0437e818f100509de0c78511045f08bcb2b425b8ce617ea12bc07d1c4a066c0a9894a84574db45fa42298192671c0654225a26243dc0cf8f88842f41c489f81a91f250536072876b0299081e0e6961b1279065e2d099a8829b017cb1281b280bf0394009805f061207a4a2483b7294e09dc1b99a3101674b7c1f4407f816a33da02fc0e50366004c10393df0452576c197814d27ae01fc02f8c791ad22ea46d6930911c24eecc6a8da680bf017c6298bbd18ea2d3cc8c861d0455017e9eb93d90956065c5108a1d17ee15545c38d650df219e412e82e30bd2187402f95bb114a228c1b6836f25c6220c3ee8899114e1c94267846d087e10640599760832f646447093bb032e304459d8d991819065e288991911be238444a93bb27b2) (ReplayFast.packedGroup 6 0x5ef443398910e2e676403e825730021faa117d1a31fcd08ae2de87a5292d089e29d84a2841705e4a0341f7a0be3e0c0d190f2830733cc26d8d24824745943a7914680ff138c2e2887510e64c5c5cf4065a88a3882030c06500c21dac00d406180ca16f403f80610ece57042d185bb078e0eec1ef83d902463ce4aa68a4720350186032807f00c21d9c0a685bd0b7616f428192350e9e480c0c181f70b8a21cc9259a6704d907de0d081ad035644347d790952a52021495041838bb231541d08caa829b053466b84e91a35053627194d480c301943b3814d0afe082c030807f030607dc11381f710ca3182105c0650ece082a113c4e31e15082e0a685bd00fe16ec03280610afe060c28181f70bb210a41d0829309b648d43a7920283ef1a7cd3181f6830705342de807f0b760194ae085a3078e0eec1ef923b02471a1c2dd82dd0306644c091811f2fee066a0fbc57f10c2208467941898d4a1c5405e406180c21d9c0324061829a01fc0308c490afe3104cf68c4480c301fc0a685bd00c216ec032870d0df206240fb828b041608bc64c41f78e1a144464e82650742089a0c4c6f90bb20eecc0995c1314e0a2c10583bf19ba02d45bb406180ca05342de807f0312168cae083df0afe16ec91d916d05ba060cb048061279906ce37f8f08831305342bf807f1a5233646528d2480cb01fc0d981f700ca062461d8c530456313c37a8c5104bf1874ac3930505b108ae37a8c5104563bacac3841111a6625444a82668313019403f81b30312311c63c826b18bd0626032807f0366062411599bd264a2354a2a826b18dd08ae2658ed918b9076e90185bf2299062603f806503ee0624622418ba5fa13d445e863d333506260d9818901b6310a0c4cc45187a1c3437a857f0cea1444ac384f511a2185442a94413129019603f81f70312062c0d981db1a9a01946b28d690e161a6c2358a1d09c618741cd8413045632a41d0818f145666e4536884510ea223445184b50b821714c3386bd0b12076429a422b8c3a138c385869b0bd211ac39886f92bb62e1c33c86b7114a228c45088ab25c6220c98b889910861ddcc3387272c52097c12e84b50b8a08dc4bb40659a9a11ac6b4869500ca32a418083a1031e66e4536886f170e4e0cc6098c917ed01966a687151ad21a543f786a508d61cc411595db34a22e1c5fb82e304ba01946af422b8bde288c1ce832b2c1e37a42428eb5030e33a413c962883b701fc0c4818b036609bc176947b11964d3cb1481873372076c1158ca685db0ebc37e86950cea25fc2718bcd2b6e233446591410da64d3cb148723094909be6a583af0d2a138c301914083b751ec77b88cb170a4d3cb1499b9030e1214653418b9a3a344c68d8675075e533446993bb0dfa12fc64795db16de0fdc68b418983ee01fc0c581890366076ccde886910aa220c137826b085a36b2137c6f92a1a67fc97e426b89c621920edcd87029235f20c4c07f036607dc0c5826f04d60c6ca3d88d311964964468934f337a23543bb888310aa1fcc3f386fd0e5a32cc51e83010e1a15fc01c81db0b82170c394861509be13940eb836d031255245ff426ba8f623543bb826a84df06cca3d88d111aa1ddc441885504de0bb418dd47b11964d3ccde88d311223604d098d7a85db1bf4386857f00721ca430a836b312a51d431c426f836609ae2719956831701fc0c58d270a2209bc64d83a104d509be69f81b31a4e15fc38685110e620c6c3ef886910ee09bc44596570b86193c31e8187034212145bc82ed1a6d0c6e416867e831707dc03f83af0dfa51ec465934f03160c6c692801f19310c6e0d9947b11a2232c9a7888310aa0ebc37e831b003e1c342bf80392a1a511c164c61508226254110418b836651ec46888cb269e21540c58d252cae061c386857f0e3249441879a0d1051062ea3d88d111964d3c44188550636595c0c5870d269e222c23686490a221bf439687830afe00e416487288637046c69142c9a88e18a41b7853685731bd4ce1427b88d628ea136d5a11a3507de03f8fdd036506264f087730f560c041d786fd0d46098cc648189031a06743b789a50fee07dc2ad81eb261e105c20d82c884cf185416c4265993a5964694425589b665ea06dc57f288d01feb12826500fe036c212423f8e5e1a8412e932a81b7053406d8c55168a314462595a111ba0c0c6179a2b183e0e9451540db81b608fc12a9a2b0e12099c1368ca72b4223849dd83f71945099e6a595a111c24eec1fb8d4684ab2df45c295a111ba57041ce83bb14562d5a11fc0db029a09ec12a870904ce09b411f8ca684cf352c1338ce1085e352430e884e84ab09ec1dd98a72c1e084415c831b19ce339412a95a086375f440fe83971ab90ae667087a31a8d09ee5be8b85072e2d9206dcb890bb235ac1438cab060209846a7818f071a20249dd86b080ff099403f80db029a09ec1ce871105721444a22857f10e6170c2e081a109b23d34c8e889d1fee266c35088692c1e37a45dd885513b2686c73042b9857209ee1d5827b04171c442889445117621cc397857f0df2082a13dcb8f0afe3dba06dc27b029a01fc212871109560ae4288944510e622ec2bf85c30b82036c23e9a2b0636309c4cc8995112613ca18dc57f0d2667b45c68c2481b7053403f871104ca109413d82b90a225114439857f0b86))) (q (ReplayFast.packedGroup 6 0x8a6050826500c249fc3b641f78156028413280a703ee1eec3b695c1335208a20fbc0a700c207dc1e39709085107de05581f683e34a741f440a7814202ac132876d014e66a405582650eda029c17e413186360182055c0610b5602842c685e4814f01841ec83908143029c050806101560c7409883e3040e07c403e831b82b21c7c3074131863a02ac05380a1040e07c418e80ab0e8e1d3c39a80a70142018403e99d906364a74bf881310a5e056438f9a2113d21fac4e18579069e585c05f868c82635fc40ac871f02610c7605587470e6a029c050806110ce0b2cb848159017e0734c2a871f02590c6e05380ab0e9e0fa217ed5c12fc90b2e0e881cf02aa615214fc053009a0c6c8008723200d09dea2c82fc815707c4055426f84de3d140cf903084df06a40ce8f608357172c74b81aa849315c402d871b04920732098da21026102ae03081590155095e14f831d04ed02b68a48413220502ae132876d0baa0284030857100b6029cd1081cd0e3e04c2053c0a104ca01841ef85db0eda029cae0972f32224932053c06110ce029cce582650bb61db43a383df03ce018405585192b82550c76485448157029c13285db0eda1d1c3a5873507be0f9c03080ab017e13bc38f984c8157029ccec82650bb61db43a582cb042215ec0da99cb0e6a0f7c1f383e503ce0284030871f25d6095c1af97070dda02ac05697950cb2570420892b30d1e0cb47fb826f0ef6642424a822084df0ccc13783ef13722d045a89139035e38aa199d00b07560e842748b52865b20e45ca89ad16990b2e1f280a100c2048e38f8122814f01840ac80a685570efc11542878af209e625e8278814f018405081e503ce0f941f383df04ca176c3b687350e96074c38f886725d60d7c09197070dda283c1a7822305560e6405384c283471c7c0d14249813e04c20f8c86700c106ae89e816702d641120d1c09f10ce04c6cec89eb02aa066a091c159018b53bc97540a180c216ac2da8131014206e420085a504563c0428187350e8e14640d18123013e54a4bf296ab010e3d9406281f0834701842d584010a3216943a3874b0e6a0284299929d059502860d184012e5e01842da85ab0a063c04098822b0b4a02840e4961b035502862d585a50e8e1d2c78083e507ce09242c780a0834704c403085b50b5610042d2822b1e02140c3a38333037a07940f383e507ce068c299832c8347068c5ae8bdb034a14920fbc2650ed904c603085ab0802169478087350e8e146409881b9038a07dc04f97e52d5621f4c0983e900fa10d20fbc131038607140dc80610b5610042d287470b6a140c780826503ee0a1c299858f0b22048c1cd870904ca0e6c1f180610a96219c1af88e917420efc1a7883707910a1e03085ab0b6a10042d28f010e8e04c40dc81c503ee0f8c28c874b0e6a0a1c165d2a1011a070c2da871f10ce0d7cb278433309a01f43068430850f01842d585b5037207140fb83e30a321cd4089854504e3070c2da871f10ce0d7c219984d0c1a18220fbc50304ca01841f4811106d64a74091839b0df21c240fb857b0b1e164439489d311760b549259a670eaa4d64a4241f78a060fa494e811100c214640fb85448247048c70788b483ef0dd41bb90e1086504c6030840102620f9c0fb972f085107de09883e707c601842d584010a3216943a587350b6a3c042e8961b0a6607dc0e4424fadb239720fbc2cb06be0cec219413180c216ac20085a50e963c04098972f03ee163c12780a18ace5aac1f4974729c25d3405092a906bd093e1f2827083ef1004098972f00c216ac2d287471e0207dc1f482498b6a0de20fbc3e5085104c603085ab080216943a3874b1e0216d413281310ace2994299858f0b2214bc2e881e707ca092205bc5d103aa140c3db81f703460e6c5d086f90e120dbc41b80b70e4a22ec462924b0eee170c12742498ba2075403085190e6a16d42d5826510ce0d7c712898112ca38741a78f05050e0922098c0610b5616d420085a51e021d1c28c813107d201842d585b50802169478087470a3204c41bcc1bd03ca079c196428787560e847fb828716aa2d6403f8b5a865b146438f84330f5e0de42a241318e6a140c132806106d60f94c9285d1066604c4a05839b006600ac6f486f90e122e841d08301065a1fc4925824f14fa270a21ac71f06ea270c3f5865d1f09104e0cf8f98880301842d5826508261d3c3b643bf87420eac2004293ae120bccb4e42498bbe1edc87583bf05260922214c159039110967bd9053064241aa20dc2c11fc1104e03082650b56100eae0876c88032d6c7fb84e316a9068e880907903463e5a1dfc4c5050243aa1bcc60913ee4382091d07906f2048a0d5c1ab077d0cce2008333034206b47af44019f2e44040cf812287931e7426281a9203a3efc5008788877f3ddc091414180fa10c422886090cd20504318439b947e3d1a0d5c39b034206ac817439ba1be0694821437983523e5a1b6c75108f61b7404f969a865f586c29985728637014c0268fec85db11243c04293864a253c2fa90768517583ccec422b845662d213cc4510a1509be62d849518b109b6005878c84cb018413282678b6e5894c48814f0ece1da4c4d866326ee056438b81e707ca0f7c79a92eb06be1ebcaa686dd0dde4aa484189a90a8e12a42d242658b6e5fc40ac9a21039a) (q (ReplayFast.packedGroup 6 0x8ec73a41a79d5e069a10bc2171cbe399a029c053009a37ba115c005088611147864229800a0ff408f85331c1658aa113d5111bf1064e0c98e66844b586cb27421782de05b472c41f39cda393c0cf8dd683c759c475341abad3e001402080270f023c5a0d3ce6702c6387a0c9cdd3035a3b720a6c9452d7638e40d28e0082635b641278dbf034e38e206ac33f07d102ee667800a816f4afc15a835f0e3a6282051c373056900761ef83dd014600742f7862f00160f0c1e2865d0cca199c2f883d90eda16e40e181c70b6e0b6c21b801b0176021c11890612a9a044c77781930686006414f8093015e032c23e80b714ea395c6e68de081771b843769424816f075c20396a481571b840f140a3803a1b84051401d87be0072014c719257d0076014801c81475e0c0054037ae123a52014c737049100760058037066e0f1400e800b0e0a04c200ec3dd015602ec005803706860cdc19e801d078a085c3828319324a1db43a987630ec216dc81c86f10036028c0e3852d00520d9c7c091cd091a3e2c73582c107a6206c3f6879905de3ccc06a84e3221500a628d90fd0bc200a425089d52a5668f4317829f173a089405b816b07a21104c6240a383925c2405141278dea097a055c00b078a02ac39b876c8157002c1e285a507ba02ec0058037042e1c1412487530ec240e42db85b90036140c8e68f81029a5c24064848d1cd6024c16080cf0aa21e6a051c22521fa02ac0b08a1f21c63d8c8768281102500de0058217078a1db41ec8226803b002c1e287050cd6007419b8131006d007610b801d289e198c335865b3106002c01b8499024e198c335865b2e1268cc1db83d903920c1c331866b0cb6513c03a9709014608ac3718228824f002c1db870530aa5504a85855f05b900de10b801d289e01d4331866b0cb6620c1b39709014619b400583c50e0a127c05d876d03921d847d898ef024e0fd40f980368177002c1e28264803b0f7400e866b00160f1438280bb066e04c629586f10ec21db205dc3d900160f1400e824904da0c1c2fc830d04821d842d2847d0b6e006c3a98835324a19b4335865b00161c1418c834b081a1bc411781310356407c29480930bc23d041b887f90ff6205c9cc83d305824f2c13782e301763c8c0ce8f2084df15fc2c38a19318909b6005826584ca1db200ec2490b6e006c2dc866d0cd6196c005870504ca007419b8761207214b42538503029b271c18e857f029909960e189748493002c1e2876c845f1d84115c66b0e0a0d2c70b86f0845319b4331866b0cb60c1c7d8835d06960b547c84227860e37f481542178786002a109c5a50d16089a0d7d6ad1b7e39740d78e00840f586c31c408b810e022cb3540c1818216920fbc049001902b60568f71035a06847b041f1b512044a0edc1db2351078e376882883b7022c3d741a39f0a0da20ccc395033200da050c0a1045d05566448d0f079a2f7209dc1590e3e219ccec803e826309bc3d9412b8a320cba090c60b341102dec468721129d02ae8568f51033e4282053c8b70b49028615e841a80c31824219403b83b64822005c03b001605e40a181211f560182046c03713d2109a01fc57100b627aa01dc0a70016028413280610eda079c1f283e707be056443392eb06be1b741a7875134a61a1c065803f007615ec3fe808d0b6a29940dc81bf091e0c2c11582ab016d023697586ef0e3e056413685788077029c1144033894260345ea981e80170284030800b006600ec046961b0156072410981e28157586c3ff810304f25eb4263850b0286115c29085750dae14fa046c03b0066002c050826500c21eec00e8109011a644c3b685b5078e60b2046c00b014200cc01d801d2c86150201dc033014201842d5803b22ea1eea019c00b04ca00cc04692a1014e100c6de40a7916e0182046c03300160284132806108f65ffc08480a7015602342da929b2aae644c26a807b0a3e14840959854811b018413280a10066002c23d97ff014e02ac7e1849302120234c89853902125ffcbf8812b30aa0b2c0aa8521050d04ae18a94a681571b5cd29876c814f16ac2ee808dafe2068a019c00b04ca018401d876d077600ccb0d92a1023e131c0cd85b5344100ce132803b0eda0eec3a4873500c2002c01983d907ba028409d82171f46090404680492c7a04c40e2855f0256066c0498dcd1c590236132803b0eda01843a480a128d100ee030800b07b217742d5812280673f0cbff83c70772615403e81550eda16ac2ee84f90a0215c412484308017028403081f1040e002c02187bb2c360724d2b82928017081c050800b2c1211ec0f8884d05460a5404f83e301560994030876d06da694c019802502aa00ea005c1f1040e02ac050826500c2029c23d961b25421db40468519335257043808e630a7e103c005807d0aea1b94a0441f1814207dc103847b03e2010a103c1f701560284132806105fa09c4413960902fa58f43b681430e6a04842af820684e30bf4b0d80ab01420994030876d07b21cd43a4874d0776146429f82710392695c18d431da2223ecc0cf916a86371c7c3d7835f086602141cc935b2a921822138c5190a7e1474b0d811f033609c4d1042fd83ee02ac050826500c2007417e88272c7a1db41ec87350e9a0eec03e85190a8e163c0988565309a55442074131803a01f409842fd8156) (ReplayFast.packedGroup 6 0x17cca74806f03e21bb41a6800507fa17bc04e97a125160534d6283e32d8e2af455f88f90c32018a04ec00700a602fc04e406f87ba00263338655255604bc09a82b1035e03cc00c81291b8a093c13780af04de3a3470d8dd929ce08ec004816500de3a120bcc94f0bde2a04548861929cd04d609783e9025e014c00386e10cba04d400c80bf03bd04d609792ab0dda04a41a68027026a0534b328ee91c363944a739744826b3bec04f81a2825f1d3c06bc00700a60276370865d03bd018e7748e6f1d9a3a3470d8e51004e099411e867080a7018c02981bd01ad014e04e92ab00c61bb40e581e300a602fcd42928b07c60d1cb328ee91d1a6af4d5f8dd880a7078c03181cb025e0274955817903566a14299813500a606aca8b8319042e3bfc00280412cca0bcc7378ecd2d96009c14196fa83570b840d541e3a556072c09a8eff00c6014c0978533013a001402086ed0be6002c18c8179068e085ca749a85026238a417996cb0506070c00a96fa839704bc04e80630dda072c05f9a8502f208920e5c12f013a018c00386650be605e40e594e904266a120e5c6ed044906ae37683472cca6af413c417987c6018a097c09d2556018c06e812f02f202fcd4285072516069e1f196c72cca2a047748e8d03270a146ec417980c6027406e82e10dda0f8c95683492d8e09e2097c063013a4aac09783e3069104be00283fd2782037437685ef069a0f8cb6388f9157a2afc77a8619004e099470d8e8d04e23b3206ec6ed0be6002c0d794e9069902761ee806380c61b8404e8179025d0306ae094e0813b027403192ab018202fc945874f0ece03741f480050bde0dacb538dc5049e09bc4a79ab7015e3a342fb8f7c8183001c031809d25561d3c299800507fa17bc06096cf0266044c714962d29e618c4d3f8ee914fa0a6c67d40c1ad4e04a40608133800a599475e8f131e325a94965816d122e456a097c1bd07ca1eba04ed513013902be2f7894f0c32188c5d2409d80c614cc04e83e92556027403180070cce19542f7836b2d4e0ab409480af026a4a2c3108dc52596093c137894f025e2a54548941728a904be3338655055a37141278129004e064c0d685a502da376423e8406815f018c00386670dda0e4c05781132cca3ba4b528132815f001cb1680ae8253199c32a82ad000a0ff412f4113ada65b84722411184422a441d38b2a81830dcc005409d800e027403140af8c62169204ec01d000a0ff42f7862f2cca3af473792cb07b23b340b5809d278204d477f409d804e0014020809d1c6e4d8c02681c71bf50276027936280c7018c05780bf0bde18bc00c809c815f1d3c031c0af0226018c47d80070dd61bb42f785f30c5e027400c878f037a06e409780c0815f0f7c03140198dda17cc00c821080c7018c1f48063255602aeb50809d8cce1bb432a834d055a002cb328ebd1dd23a34a73827f1501018e37086ed07b2018c0e1836280c7001c08992ab07b223ec77f801d00c61db4b32826d03ee386c75e8e6f1d9a3944118892902ce203a031c007003a044c376834b0eda59940fb964d1581001e2eb85d5000d006612492ac800f16842ed822b0dda02ac04e81110b8e044cb0d8019000e0bdc7928ee500c604a4b0d86ed0be602bc1a39a3703e502be115800705ee3c942de800500820ff4b5383552d3e4aac7398f171d1e6a3a031d61b032602bc1f18062815f1bb42f98347346e02ba031c5bd000a0ff4370865d2d4e0d543b2805f2556152c7398e8f02da018a094da8507c60d1a003c1312c361bb42f98129042e0d1cc5c9a37000d00662f782b30c5e5a9c10b80191dca07cc057c1931c5253ccb64401985665a9c2f7878f0c5e00643328667026202bcd648007850659940028f13000e3762088c09d01561b8437585ef0be2171c2b9822f055637b45db84372c6204441138aec8223171c11780ab013a078c15585bd2556254c2f885ef0dd61b842b98ded176e10dc00283fd08c658c40d3811106ca1bb40e58347065504466f68111045600141fe96a702f64ad473989d3046206aa155c5c702624aac0f941e383c60aca117c5c7013a02ac95581af03e7599478f41cb8c6200141fe85ef34fe0a1c774829b1a050276089962d0b8e02744a980ab022658b42e381cb0cce195415681e3ad4e593a0e5d7090395068e370865d0dd6199c37686e70caa1b64b4082ad118e5c2404381a28157171c165811301563074b0d81f307ba37b47928343183a085c11585bd000a01041fe86670caa0abc0f192ab1ce607843e0877f2f460134b3a8df50e4637ea0f9c0190dc2199433386ed015e07ccd64836080c7001402083fd0f020144155806283e7586c1a185bd045e4aac3338655055e00141fe8e7303c6586c18c81f32cca4d7c76642cb822658b42e380ab013b006404e81ce855739c475242a3852a3b9214fc24114b90a560028f1f1bae37c474542938cce195415796c3129d0a1e0028e790bea3ba2141c283048a08e474842839d9a08dc75242798bde2af455f8ac32c8a523c5604271847a45c2137c27f05063702132c16504c909b637086eb0dce17cc36c9a7d21a509960b58e0680a7014cd648e9a844b0d1c11241478232051a12fce531dea6a0c4a7424f800a372c73c8ddb1dd103ce0138e5701e636fa124c5f32a2908be0138e6501f6395a0f1c1e32ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x9be992877710b2595c2e185c10f164d72113c28704de09c45528aa10afe089a143c26f155e09e45568287078e09c455285192b820a2454e95cb155509e6551826f155e2a6cad295ef15420a4c1d1827885272a8c1378aaf2b4a57bc5508c1b0e862a7c46585b524962924ad44287850e2aaa144c26f155e1a7c34c8a9f093a2aa2143c26f155e5694ad088dd0eea0a1cac38aac850f09bc55795a111c24eec53f86790e122a9c1fb862315320f141838956850b15fc26642838e6a07ea137c2830b6e2a84b128a9f154656943b38aab04de2ab2141d5f704e22a9438c8aab0fde125c5548127153d09c613888b7154109e66678a9884e3566c55187112baa2a6cad2851127f22a741148a9f08d6699c46e93170b3a0e145558937154d09be33a94b88307060c27484e319b109b6377852b255909961b980b684bf269c4b5424f8d061d02124c695265108be384870d161108a611485bd0ed21dac54d805f0b3e13e42d3858d03d21792115d3b507ed08a62d7837b0b3e13e42de81e90bca1da42bd858d0026089e5578aa733da2aaa099c133202d089637a9600843b185430e821c814f16840534217814a5e5a105c519311d0016002820a84270014a034211800a240a0f7c00503dd083e0028fb084130014c414205800a3ad20ffc005322d07ee002862683e70014a9841f1800a26da0f1c00503f5077e002972a83970014d1641b7800a14b20d7c00512bd04b6002812c835b0014a5d41ab800a49ea0d3c0052939068e00283e083330014a714195800a4b220c9c0050de105ce33a997c814f167c053415790ce2c1a094ca9724ee2b1201fc157007d030e1f6841c814f1da405340c18cea1a0457340a7814e030c0b9817901821c240bc812911ba4d62060c693018105e65888b2f135e2c12094c77528e604a20b9cb0916662bac9fc8b14829b063c1c74135b0d64ce2094c12915bd04ce5588a8307462a02098cacb07462ada097d60f033104a657589af15b9030e3b480c281b71bd4ac388d11106234c44a8675288e25ec23a982130c6014411a84ed01b5044e1fb8b2681e7113c38580be81d73aec11040dd8dba1b94095908481b705bc17640d78c465b72061c5bd014e017a060cb1315d213dc58340bf8d22647a057c21512f502ae349869f15ed00ce27c803280070e8c001409d82b2574a047c3c30329022e97d8c9726b101be33b8ea280b7016cc51406381d63d7202dc6430c81014e389885680972ee44a640279c4a2eba00cc7630651005e21f841e802b1a0c31a4009847a3a1a003c23d14e500160048019000e4aac78e802707ce00540038eb9000a599200ac027000e005a002c005088e009c00380410dc219742f7876d06820f941ef8ecb0eca3b8447d81bd075e0054719966d22ad009e0038e69004e006437380070a3a68542a5964100b63bfc02b801500b2012c0038005008238cc7508f071e3a057c11c83ed0c0227443b9402780120064003800500820ff47348027018605f49558f1d088e014c7058d3b08ba07fc084962d0a960244726823100c638cc027815f280225ca031c0070ace3c6a029c0070012030c0be92ab1e3a39a400c805308ba0a24037800700a600249558f1d0032018c04580870689022e00380c30caa17cc2f8820f041a04fc1a189f280df009c003800507fa04247e196392e5e14f40488e4d095637dc13e823101160824a8183190c0a08147444063800e00141fe86050525014e00380090186001c78792ab1e3a39a400c80050bde01bc78d88fb00a6136c2408dd504525cbc03184af02e5014e00380531e3901be0038e451e39018e003801d1c19014e2f7829b1a06186468440198012001c2e68f1a801306dc003c009000e0f949ca4009800e01dc03a802300f6018c0478019017e00242c985a324de01bc2da850500a5002600c80bf000e018c0478075004649bc03780088033001c0318019011f590402d80570dc21bac2f79a5d342a58c45088a150c323c7a00cc08f000e008c00c96c100dd023e00385ef1266248449280090dea515438586190af657fa037c063000e01dc03a807900f6199c376801d02620e4c5c040099d86590402d80570bde243c49080091249006603180072c821bb400c853300a6002c00e92ad01ba02aa029c05500b612bcb2085ef1242249402989088033001c761806300ee01d402a805700f201ec333801900de002ca248b81039101be00385ef1266243c49280db1231018e2eb865d000e0154332805b0b8e135c37586e134ba590402b85ef0baa58c45088a1513da014e30c85ce80333b0cb20805b00ae17bc50d8a5f14d2002630c8632800f001c06b80bf350a04bc00486ed044a0f8c003c0d7017e001c37086ed07ca575c097800701ae014c05f92ab01820a8a003c0d70e9e02fc00c928b2556014c00385f3013a083404780870b46143200cc0192556002402980072d323914737812f1dd204cc08981ad2c5a376200cc533001300241f3800900a6018c06b80bf00de4aac00c809d9b8a0a54127406f817e1bb42f9977d07ca4ab410896c725560bc475e8ee91d1a386c728827f034a05e2031c3df0013002403181f100de06bc04e80bf350a141c0d3409d80c601bc0d7800903e21bb42f7809d06924ab4b6382b3157a2afc5408ac3050e18640c999ba813b0f8c00440638012) (q (ReplayFast.packedGroup 6 0x2f142bf870d12c225742e185c103ae076417288d111061ca497e824524d10b9e43a877505cb51545e54123979e02643b58bd1178a0b94173409982462f4c04c82a98ece2f42091c2a9179e048cd3388e117922254c248bca85530aa4091c0990ed62f42079c577082203cc1b5812285532f3c154837911c256821bcc61d1792152c9dd8891112a64ecad797032b1a2f2a154cbc30442146424e40eb8b66292204cc09917922f3c33a86f50a322f1c39f88d311a2232c44888951106492cad08bd305b22f0c2d980eb328e0aa216cc6f51dd6049c16482d881d71c5c2d9994701d502665e382e70b7a2f3c2a5895d01322f0498f8bc301b657b411040998b1a0b9c2d581e9053613643848bcf0cea08a45e58bc30c460264c6c42e78ed22f4a172c81132310a16288846481bb333c2dd40b794ae018603083e5078e0dcc39d800b06d201de03b8ae280c30a1403085bd0d120f1caed8197016e2a7456383cd2c46237c44183db15c619cc08d88f333da0de414583fd0af64bac2da80dc816f1a241e38197050a018439a800b011e07ec151991911be220c42a8711016e05142bf811b26ba33ba0cbc6af05e6658a030c285078e065caed86930e6a00146428ced171a01841514285850a1dac67f4285878e0b9468382b503ea1cd40fd8ceb0e1a0a12172c00b15d501be34b84e900de17042e282e705ca16242c3936284e31a5c1318270871b091c2a1438983f60a8a1c2c67306f3188c384830712ae56821bbd2fd29da4dba1bac71931dd0dc644a987c86db0564a60436995d21d9c575412d825a0c2a1b3c6a133d5069e19681a683171bd40c54023804610aa097c023025d0d960118650811b008c0464361804629020f7c02303dd0006011800086a3008c7c3431780460c5a1a6c02313b90d2e0118f28840b008c102434980463bc2074c02301d10d1601187ea8683008c4b6433d804626d219dc02313e90ce601189f08667008c9b243318046277a197c02313b50cb601189d68657008c4ea409180460242194c57f063f1c34137431d8b7a595c2cd846905150b7e39b800b2c4a1fbc3b48ccf0e3260d40d19241060e0dcc006801b31de543c52c80a306960f7c0db852b1e72140c24d80fd063d01ee6f388a48047008c03d800a84f71ce40fd4273abe21d12050c1e3255901ee1b98e2480f31a4c35d40758ea66464436405794f6170202acdc72c45009692a875480470094011805500ae066cc92405580aa24cc2ec83bb00ea061c48995c1120a24ac2348693147501de339833080eb0154a67893280b31a7c13d405787ca389202ac055127624ac349867500ae061c991891280af38941f2992480ab24acd3289250d221cec02c805500ae23d49c086ad05aa0b7c47882e104e63b1c22c405780f201ec18e89010cea01dc03a805900aa015c4ba8e2511ee0f8c1ec83a301424df218ec30f0e324e8a13cc6830c4a09e218dc69532fd0c2e71881cc857716042be8772835b0c1c0d64287924e064a0a8c80911c2541a05ec241048a1ae2002c30b2b822b840a88af101ca1d9c58f80cd000a0a1c56783cd16164d2c47088dd262e4dd436780bd130d05460728767163e03340028287159e098c1e6830b2b822b8428c8b0b08d2127458c924f017b19dc58d40058ece2c7c18580bd16321c3c15d8af1000a4d540c38b0b34826362002cacf05762c6c05e8b1901ca0c2c39a861d199e001438095c10a320c340ac871f0626054455d8e050a0615cc0a18de3222e48e215dc0e5123226d205ecb1b1232039415d8af10d521c6c3b38b1f06165684ae080bd11c10c5643588e124f90c3628c871f03250c2e072886701ca2b3c1ec8b1b000a012409142fd8a32068a17bc41700a50bd619c81b685e31b5c81042ef889205bc3be42ed8016089a16ec00b16610b6e22f8e1c859704b4c2a42b3897650da0a8c1510e3e16442b942b18f261f3c95280ce84af15fc6cd413384ae04ca0c4c72d071105fe2db80e481ff062446940cd90ce0392002c5ab0b6e0014158873503f605fa030c1fb0015001605d85ab0b6a333c57885ab15762c2c2359a6711c21a7c38482b10b5616d43998005044e0f341318837073a57045708e050a062c6c33b98e8800b16ac48c82b10b6a1c0428c87350e3e064c4c08159019a06fc07f800512b22904756858f00c1033618980cd151a0f1c17995c107d20d4402540cd92320c0423588dd24e223844248261073e0e340c381c9019a037c25b84112486277458c8ae10d0a2072158c5ab0b6a333c0058af10b56333c158837b056606c420a42b380162c72158cccf0b5616dc0bfc00b163d03fe354822d0c2253ec7da825908aa227c0bf89cd01fe0b52157c69108b10ab6288805a85470a8c14a8ce885571bd4384943a85471cec14585bd0ed2017c56e429b814e1792145cadd052a33a4670828b19020ea417a8ce685170a542d28add001633a4b0c83b728fa0a2ca298b650762482c0e18264852b1d9c675870919ce4d644708895052a2d9456e800b05363204a3e8bd70ebe188c672429b95ba1d9c675870919ce4d6446e829516ca0e945158ce0852b1d9c675870919ce4d6446e931711c24eec14a83c715ba604c6708c81031e5f1405185990c7a07d467286c530310a560058adc852707d40514289873e641a05ec0bd15c109c62f38623112d) (ReplayFast.packedGroup 6 0x17a40ad87cf04360576749835d0421056e03683191d7e019cd63406d9b6a077a033cdb500ce396c0b2816d02d6057c7048edb1d7e077c713406780da17b42f485e700ce3b6c0b4816302de38247138ebf06aa3a4c10d87d10f8e586c18c833f0415019e0b38e2702c23afc0ae8e0902b636d40338e9306ae0842033c06d0bda17a410d87d10fa61e5c0338deb037e3b8a033c7c702c23afc0ae8e0900da17b42f38067013602547208dc933964a4c18c820b840639da033c0672e263b3a0b3c06700da17b42f481b5037639047678deb0136059c749821b134e5c4a0b3c15b1b6a0d541ae8ebf02ce084470441b184363a4a0bfc6e5066e084a06dc005019b0bf40054005800a333c0724005819a2b3c1bc8b1b0cea00140d880db044e05fc3128b1e81b72aec1bc8b1b019a00140d880db226e234c44a88910572191c1058a8d04d219d49c0821530ce4dec58c40db84162a341bc8abb019a00140d88b1b163e44dc46598c12496036a15cc20b151a0de455d80cd000a06c458d8675226e234cc6080e516320e3c40e8b0a841703345678abb06f21bf400281b10bfa232c925817f163e09e4072802301b505fe066800503621c640668acf16360de448a891702fe089c34b80e52c4a5ef457884ad163105fe0bf948881ff1c540f740dba6de2c62061c367101a640205fc6950e7602fc0618fe3158a661c8a040c3817e2a5c23586950dea19d439d99870d6e228c98b877534766a2ca3e82271326586436799e0817f1a5437a8675017e1adc3ad88a2817f1bd430a86232d0e62542088eeb0ed22c5a02ac055073202fc06d80c300aa0e6405f80db01fe22849259a6681ff4c7c4c68b0c81b72ccc38498d911c222544c68b2481871bd4ac388d3112a263459340bf817e0e6406d805508ce1a541c886770dea03fc15c94732772049c4698587107e212444a84830962612406184c90b5103fe3b4817e81b716c40bf85b7160e020458940bf8fde03fc3b4839900aa0e442a580bf06f2245406d8b18817f146433b80bf0af6082c30e870b30b2229444180390e4a1bcc37c81f1060e2b0a105cb2b34da2c3a05fc4670d2a082c20880bf165651ccadc88d2817f1c2c05f40ff88fa1da4281805508ce0e4400687ef073603fc57f439b87ae48cc2bf8b18817f19dc30e80bf10a261621ccc76700f31dac1c880550e760de403c80550e760de40a498491142492cd338b090a3219dc233839110861a543118791096215ec208843280f3119c34a8677164e246c48f870934ce218459c88e100f2161c2c480f7107e212444a892f096256bc2d4862b284d0e56a18860934d101561c8839b15f60ebc5648055044e0f34abe8af280ab0154543839b15f60e6457c83910cee11f41d0997d114a4b8c1e382f331820eac025405587360ebc5648afb072a0e4433b8055044e0e84ae3997c80ab0f341718054875f0e640d58af887570854c338af487370e643b38af8872b0e6457c869307290e661c8839b15e251cc46a877707322bec1d599570b6e2bb21d5c39108ea2bd41cc87ef15f50e8630a861d2a922bd21cdc76915f60e660458aee872313741c88afb08fa1da4054439187221bd43dc93fc872b1d9c57d439189ba2be423e876b01510e3e19e8af086f3001458e436d9d6e5524921836d085e0fe4be9431d8dea0c74386857f162a1cfc19cc26f11a90c7633d8b2682632c140988aff00f61da4584413182622c1c37a867500f62c24b128aed15fa3bac093958708222c0c4699895112a667a0b9c6752b0e4fac46986cf130d04c60b9807b960a076457f831d00f604c218ec76b160d04c6349867502625d7a03dcacb0d260c7403d8b0715123fa41d3975e853f10bc11341738ece2c22097cde9025d01ee3a9822f07860c1c580867302e6188c03d4173863a2c1c33a83190d261d4c485890d045e188c4ad81730d7207d407d84cd127e112414f431d83b20c263b5800483b3568446e877511c207641138309160e0c7455b9137073a499c098431dab4223743ba88e103b2089c1848b0728fa2b2c18e8a89074e565218ed5a111c207641138309160e6304cac8b0315da665458041d9863a2b2c0d58b072b4223743ba831d1596238444a95db15121d7c93b8ab70e0a0edc0ec9686863b568446e8775063a2c1ca2a8b00863b0f34ad088e1112a1f9c18e8a890cf20b8c440875f0636608410a861515da54ec581431d94ae0a8cca68b0086130c24581861d112a224434995af114e0a8c2088a57151219e418e86b715da13642388e60863b19e4cdf430990921a4c57e842f24862bb420895e081ff2c143b38b07024e51cc07f8b02806716bc01942a980162b62124c73108d60922145c15934ad0916311911883af11b4237876e8397586c2b595528357072c12283bb2b821dac2ec876730261c2407281ab03ae1f2407282a905162bf46a3800b06120b9e311807b2b5d0aa603a857f11c267b444a82a883af55ec6a58d7b0dee18641bb41ab839609141dd8de9025e146c380876b24ce06ac0eb80e485cb002c58842a999de35bc6bc861d2b5d09161dd870103b349d438e83390355075e38385d9077657046078755299e23740c38123a62e0c7204cc22705da02645e28123179215fc0eb8bd1078a2f3c0ec8bd3194a57045e041d98552075e173812317921bd417683190132))) (q (ReplayFast.packedGroup 6 0x1437b837700f601242da80f2813f2ba402a8b2e812f07ec0094007a31a41f48ec8007220902568d691c3057e3fea010c3c30041024e1618fe281231b740bf4073860e0db2038c6f725a901b60d2829c80d711ccacc406981b60392033c31311b5013e38c81da808b1ccc46c401f8752007a01ec33d01d100de2128a6e806b3fdc801402785e60354cad402181460dcc05c401ba57a574200bc23703d60c8409e854880233f0432f865709f2167c00898330b4e5c24c0f40118cae167c9b3983325c200da007c1291665002600480a71dbd00260048e270042382408a80271db600d402287ad003617a400784ab002e3b5425d8ee2801f17ac2f680091c4e008470481150022013c3b8800f1da2006c22b8e811b92025476f8deb09225e3a01ac54b0036003c7688009006a389a008c00f1da200f400840358aa63b8c1598ed48037006c76d8027801e057200dc01b1cb63b5c0078ed1004e00460088e08804f003c76880091c4e013c01e81151dc600d42a58553004e3b546f5943701de12ac033809b03723902033c5ed0bd6500a01acee30012389c08a803d001e3b4402785ed0bd622a43d6877101263b7cba58dc9012a025c6f581c51c81006e76b844901f216fc0108e09006a152c0048e27022a5bac76f80a7003500d60048e2711521ed403388630b15009e0078ed10012389c2a585532dd23b52010c00f1da2004629d8ede801f17ac2f3800f002236e476d4011801e17ac2f38405004e3b5c22e80211cb6060408680910462004470484470876031c7738ed50fa20d94b9687c71d7e056c73b4021802238240138ed700420024a3c8e26804f003c2f585e71fa5004600785eb0bce004477384470809004600785eb0bce1014230817d0bda179c038806b088610ec76b8ed506763aa40088e5b018e04343e880912e5a1f1c73b820304020c6413e828105223722008c46100ce00446f58103097a01b43e787bd03c216f41f9401182fa0cec75484610012389c01383411c3a3afc0088e92804f17b42f481091b92009c74982bf04be0862013c60b2d71003e41588230fae1e4c007843900e21114221844708763b6c76b8ee71daa009c75480691c1201b408181091bd637244b59739056e0afc2558e932f5600d4090406d8bda17a40be8e1d0361009e00784471dce110c76b84451db6009c72d881f0f5200247138067067605f470480212a71003e0078edb00da38242998ede80db208c034c7ab001253ac713400f804e396c40f87a90012389c033800f1c12045409c806d13f1003e2f480091c4e208c41780f11daa010440f80271cb6039c72087ab0f2620ac3e6804f00ce027c042817b1d7e1c8c773806900e608f411b82411cee3a4c75481ed02420adc1668deb134a003c06740f18aa6278a034c5ed0bce01a407b80f11d523724bbd892304fa080473b409f9046009c72d80e71c82209442e87bf07fa041c6e4809f02165b0408080f91dad042e04f857b1d325e24195960d2e31040604f8e5b00ce5b040538ed70b7e0402083cedf004e029c0338e5b01e2209442e87bf0202002471388230f56019c2bf814a8203162c0ee854b0035039e3d580091c4e019c0a340c78bd21114221844708763b6c76b8ee71daa060408682db2e5a3a4c1198e7680db0c6400540278082208c77180091c4e013c2f685eb037206fc7208deb0232026c3b74021835206746e48e412f3a3b7a004c06700da3b6c0048e93004e05d4767811d1da205847048021046208e411a8ee71d520ccc19d810b0202041c76b8e5b1bd637242df81a9058a29aa010c1611c1200f408e8ed1004e0024749805100da3b6c03385ed0bd2086c3eb80c704a2039c75480211dae11243be80f901de396c0dd8dea8043115c087802081cf009c06382510bda17a40048e9304361f3c3de81611c1200f408e8ed100a201b476d80672f6a3b5c22b89fd0042396c08493e11b91031e2f685e900123a4c10d87d10f8e0474768802702ea01b476d85e71cee158c13e80e70892113476b8ee70676096475480c705023722073c5ed0bd20024749821b0fa21f1c2f38e770ac6009c0b087d910e21f5c704803d023a3b440ba805100ce1df407383491dce18b4174816482c30474768802706b20d4c6da81b6823b3b3c0048e9300da3b6c2f685eb0bd2179c222840510561f5c10f82c51bd6071c77140279d7e002474982370bda17a410d87d100da3b6c3918ee7023a3824a5687c702b639dcb2d8035005a179c00580271641056e2f685e7064a080a08ec06d1db63afc0048e93046e1c8c7738db5023a05c40ad8ed10286116c15a82f504a65d3a0adc5ed0bd20024749821b0fa220940368edb0bd6179c6dc40099b6a0d6c1ae800902b6249c0c9852b1dbd056e1aa800902e2047415a814280130d5475f806d1db63824a5680090ff61c8c773997527e639da004ce091d7e179c3d087c700120d3c73b406d82b636d40b1806d02c207ca036cebf00da05862988ede80db3b440b1816700da36d42f685e90a8e05840bb85eb0bce1f4441285a91fa6101476a8ed7088e15a42e986bf1dcd059e6da8237047a3a4c73b835b06ba0a1a0b2c3e31d51058e2918ede82c3086c749835b06ba064a0aeced102b714bc76f406d82b601b475f81771b6a08dc0ae415b82b6586a0afc35d03c5056e0bb8db50bda) (q (ReplayFast.packedGroup 6 0x41e1258247068d040e598805515d5040628c81f081ff002c05b40f386226372062c71f018903c6d389185064e4762077d09b064647b2069c241046e469201fd6872cc500c6053876c805700ac018871f007d033e0ac95d30015031e38f92e6817f2a4c067800501a62a1c34a84e3129e02fc1fe85e2817f2a1c00280c700c603bc05f8a9481df00140638a97001e1c04ae081f72862052454440d3818e033c07780d3152903be0638767152d034e4a7945511a2220c0028a9702365cf454440cf818e1da454b40c79526031c54a8fe90d26003c4a787092b4223cc31199ed01a65d7c1fe857b016e0e7474c8956818f003c4a780cf0dfe031a067c00f00c62a4c06787c9129e1c0434988ed11de11f4ad088f30c4667b466588e107fa05bc222889528621adc35c80bd15123f2407d8423300d033e1c5894e818f667405b40b995f20524597406380c62c4c05c87671629018e05c8b150e6e2c44545806315fa1c5c06388d3277606b405b83f71619031e93b81ad016d018e06380cf01de089a008c063110e0042067ca8b162202e458a80f1074e0eb40678acc81e30b8c1228b0c81df2a2c58880ef28fa02dc1d6913704562c32077cb110dea02e458a8a8b0cf22b341d3874111a2220c00880d18ed20012063cb110dea02e458a8a8b0d2e1a4434a8227161e2bbcc1a85ad000a004445e877524ee093c05b83a701fe2b3205ccb111516003c0638afd01a202e458940d18ed60014c8c94ed0021031e58880c716261c04ae0876b009250c41fe88f31619031e58887530e761db42c68b0d0c46035c05b870504f650c456683fd074e1ec205cc6f50d261c2433c87552b5a23844cb8b0c81371d7c113400f801e2a2c2d18b130b3e001437a948711a2220c469889501722c54588801115fa018cb9e8aee80c76124586401182362c32007c0b90022031c00780630b3e001439c81fb063a2c22031c0112fde003e05b80b90b46018c54b800f11a64eec0898b3080c7031c05b86fd002202e42cf800501a249dc46988cb11aa4eec424934f0eee03bc03183f701d22bccb9e8b0080c711ac2718ef7179a1a542cd84b50b8a026c0b6806281df49dc465934f0b3e00140748b052e7a2bdc2358ef7026a166a068c6fd1526561c46a80bf2e7a2a247e4831e817f2a1c27180be819f5fbc05b40c78b3e00142d1801101722ccc0678156802302e42cf80050b46004459980c70262033eb128af904d62cba063c5190b46004405c8b33019e168c00880b9018e2cca067c1a30265031e38b854b0e6e07ec1e585b702b204ac8658fef20fd004605c85a30022031c0679a8d152e2bec3418261299a56dc46586cf04922cc2067c0c70022167c00280cf074e034409894cd01d31c342bf833881a309841d386830a32624411385b70e2e1bd4a6688d311a22244d27888331361a3c3528af51d762bda067c0c700222a1c37a80d11512033c54940d18dea5264a5c40cf82e6624411340c7802202e45418ad91592167c00286f5290e234c44a82d915a9004605c80c700221bd4a4388d50b3e001406783290261033e05c973d15b100462cf80b9018e00141d39625299a0c744698b09277614642da99470022600c59394b103f602da063d625152d02e605c809d019e03a411380c70d064c7438486f5135e034443d8699030e4db4564885b0261031e0748227159a0c3c38486f5290e2344465888324965f7c06340e98d42034637a8eed2b3d033e5458a83135e219c54440b98b46027456b859f000a2c4c38480b9044e219c3508b072b3e15fc13788e28173168c59785a3013a2b5c54a95a111c24eec2d1947d016e0fdc592409d8b3e00142d180b916262a54130892d12620dec23e809d019e1d64530815111ba4c943bb87e124e203441c395ab03221b4c3668305016e165c0eb863d0f0e67dcb9f828d051e08ec667807b057609ba067c5a301722c4c04e8a9506f6033c57c869f08d6108c18a8131199e0f2c0049971165d033e1e682270b4602e4589837b0e5e0cf4217807b27b64f645958511164a1a649b7991d11be0e0c37b88b2813b168c05c8b1306f604cc1b980cf079a0dfc113809d00f6108cc8e8af90d3210bc08840cf8b460dec09980b90b3e00145898a61199e01ec388857f04dd02e605c80cf01720dec2d180e902660e9c667807b2bde1bec4a740e986f603a409880ef1196492c1b3936f044e0cf40118af481df5394aca8a9281d31c4417540cf95162bbc1d3827929ca232c925842f018f4dbc58740b98b461a7c05c8a8b074e09e4467870f0e222c3c0118afc81730dec2118c1b0262333c09940b7816e2b0c05c8ac0816f1dac05b8ac1000a2ad40678ac501aa2af205bc0cf158a2ae40748ab70a221c44a2288cb016e2b0ca2a8abc816f02dc55c80cf158a03a455b8469285a1a8434c80c681d316d40678ac50a32651c55f936f11be220c074857b00e22af2074c0cf158a1464ca38abf26de2384448871f0ade1044cfd8abc81cf2b040d58ac301731d740678ac526b2033c3848ac4816f2b0406780b715022acc56295a111c2225405c842f157a089c311875e81ab699c9819848819f1da400280cf156e15fc386876715862b0433a8ff50449033e3b3876915862b04002973d156a049cbde8abe818f0a7c55f40b9ab822af455f8ac10c2e1d9c1dd876b158a) (ReplayFast.packedGroup 6 0x15c011839480cf1dac0368045000a011c384873515ce07ec14a857f3232238c1378ade80af006c38f81590b6a04b402e40478ed606ac0228753008e01e423e80ab15ee2c8c56a8037009a119c2f3867d062a20fc424898732423bf2023c76b00ae06ac1e28005008a1cd40338047161a02040fd8b00808f19dc384804680cf011400287090ea61cd41838b2316221bdc0fd846900f615fca16826f0d421a6446282272fbe55ea02bc06f03562c8c2f3806f016e1dac00280451622015c09885b5067a056402e801b14921c7c033830a80af11a437c87090afe14442b6942d00ca09bc02b83010d42231453084eb11fe23f41e792fd0e5222fc7ab881880df01143b58005109601143b5800508fa247c48d81ab15a201fc4a783c70d12065c586822704c60f34643806e80ff02dc00280450512089c19e8b0d01020762023c30705cd01162ec80470ece2b64399808d016e024402280790cee2c9c03f8a970ed62c54002846909d209c4cac822680ff2c9ccc38301073e3c4403f8a4f0fea221408b836f026e1e7c40b83d28123011c3b38b30811b011c3b38b310ed61d9c02380050bb2011458a8735010202160fd8130808f011c2ec8735012e002a023c0450ece176439a80850d0a02d40468cd3074a0984048874b0e9e02546c49357031e053400587e31eb61a3c14781ff03ea047c02340958bb21d9c669804504fa11f439a82090d1e05346c44091810a17643b3808d19a60e9413e804508fa0244bf280c5220a063c6c44091810a17643b3808d19a60e9402280b5018a3e6a016c0cb0192021c016820c811b02ec042804509d202d404680910ece0252046c5d9008a1d9c042808d016213a405a847d014203161e2800a814309fc13e80a1019614f47de9204816313a405a868514e2228c41e87dd3356121c65b864f326902860fa827f137e3e6c7cf8fbd2e41023630a86230c3a36946bf8cc9012a52d4c2e814c810b01143b3808500160f1404686890506025414986230dee13a4048825b32be02c434b882d277622944618a7102360b84a508bf8812b35fc0408d60812319dc37b862304b6657c3228840811b1d9c0058045010a1cd45c9808103f62e22042c7671756002c3b38735010a15fc0fd8d6a810b01143b383c70bb266a46698d890e6a07eca578da91ad614ac35a8eb710d20ef44418070808b1d9c04280451a0d021602286870b46122c0058b26808b17640228767191a176403682a8808b1d9c39d804506d2002c0228cf70ed61cec02283691a1e1cd467f83892cb2504c08d4045808a01b416e40458d0e176439a86230e02168cae0876b07b6122c1ef83d9011a02440428044812300145cd878500fe31aa022c623008a15fc5848b8918aa063c03f40858e3e1464024819328d2586c04880c50aea0214c25929b1f4901162f3800b01fe2c241178511008902360058b1480ff0c041fb8261073e63ca036c5a33339017600d828a806f3cbc002401b83d207546678267003616d401b800b02060134002805d15ce2ce457b405d800a015403f8ada809b2b7c02a8b10806f294c13381e90ed9006e13381e907be100c667800b01fe0f941ef804107ce07940f3805d1492041438f8fff00360d8c36f8195011a29641888227006e0134036405d87ca01040f281e700ba023606280c71df2283a02ec267199e03fc00583e507be01040f481e503ce01740d58503000a031400d80c7141e0e3480580370152384c0aa405d83d216940f283df07ca333c07f80412416006c077404d81c20232020c1bb07ce010416a81bd009a0424113800b00ba0f7c051405d83760f9c02082d5009a06d40de8109044e002cb0c809900ba0d0c04a8ff906fe3f3a04ac0a1031a0252050d0f121f2441c11a80ec812b0dd41bf818f235646fc60182352f8e0e145fe405d808206ec1f382d5037a0134084822700ba002a036c06d05821062036cff31f8a0c947ef404187be01340dd81b5037a07a41f3815902a60d741ad925106aa02540368223045a03cc1b08439020e0d2c0698319255a0b3c08680a1036e083c2959013239e489c8f680412475043632f993e81a7587c10a8145001603fcb0d834f0262656c069850f0219034e069822115b22b2434c82f6821b20e4069813303f21cd40c94107845a0564072835506b60d7422898fb1f9a10dc1fc8193041e002c07f961b03f20d3c069c83906fe390a036c3e7037a06d40f4815901ca02541aa835b009a06ec03680d3056a4ab47e6876d25623adc344852b0915034e00580ff2c36089c1a785df10720b047f983211fbd01b61aa8a59056a002c07f961b044e177c16088391c863fcc0368fc4812b0d5492898350fde49043b38a592f320ad407f961b026620e2026c10d00160dcc0da810d001658641ef81bb037a0f9c026809505aa02647fd91c323be47d48d680d301db03b415883a50fd20b42026c10d00160c641ef81bb037a0f9c1838107255a0d8421c835d009901060768241008104360ac83df036a04349288130821b04341f283df037a477c8fa811506ba044a08ac3190646586c8434113837a3bcc08683e503d200141ef81bb07ce03fc18380a1255a486c2be804d9de63fec8e191df02be06dc02680ed0482486c908804180822972086c1bb037a0f9c16a8095044d042e2bf8ca482130a847f282bd1fd5)))) (q (q (ReplayFast.packedGroup 6 0x56406180590191026e2ff8083002e035406383010e661c2c30e86910bd21be4ade97ed30c6085445e88b10822034c28881310b6e4b92041c6f90cea020c1ea986281070e741b5808305c20fa4057804106bd020e30e869101e9013e8d4804f06be0e34126905a80a319d4385861d0d221d0402288d311a203ec44887f31106619cc2f803930c6014411a843d02de58ec4f088fc802f03140838017018e020c43380c88107005c063861d0d2628d41bb80c3000a16bc0699309050a238417f8891112a529c041809b0195041e37b807e802f005c03dc7530059005e00b867300fd00ae015830a802f0dec0f487030c3a1c2434992e31106619cc2f82150822202c05381311182030c3aa85af06e2238200ac37b0e1219d437a8015002e01ec3a088cb24961894113883315ea0cf4c8c813080f70e741d180b7060e00fc6f38b20802f19d437a837b002a1d4c46888df2ef21d04c8680b7073a041c113837305e604fa00ac7030c3a19d434987090dea20b4971888330ce617cac1803930c608dc21f816f00f6051c15580151f960e8c00b80fb2fb6246c52e41478dea220cc31836b25c6619c10a861d06f61a4c397835f02b204c42a6837d0a1101ee37a888330c60dac9719867042a187433a837b0e121a4c3978cdb22320df41af854d02b201ea09fc3e903d200b209ec4f7159904e6171827d0d2e04440588245164d04de36786cb265504d61b9897500820fa2099c0bb00bd04b613d81188257098c1e686a10ead04a638c950e82474c5c3ba8b4a82430484667822e82432cc40918227330e0f0c18c80b10cf61bec49c89350982256c1838b2d03ea379c34881208247661c1e18319016219ec37d8939126a1a5c4ad830703ea379c090c4cd127e096c452816f089232c204cc0b701622b6407997790f6223441fe888300723d9c2bd836b0e3a150474c9a2e81033224040809907fe323204cc0991905047e288937510d221540c5950d085a0b2204cc0810dea3224b12867518fe0264a5c82a28133020437a98910132019c3b48c84823b19dc311822481174c7c0458c990dea26bc9fe8ca7119657b4aee411980be045e2de802c822b262c5914113863a02c205cd5f900e5009601280b8806300940184111804a6a82086c0253519027e012809e8217009412b4109804a04ca083c0250221040e01281788127009404940f3804a6a9a078c0250c3503be012825480bf009402f40ed804a3f52070c0251fd10376012831681ab0094d5240d3804a2c4a065c025152903260128b06818f009456b40c5804a2caa061c02515f102d60128ae88167009459740b1804a2cca056c0251ad102960128d3e8143009460a409d804a36ca04bc02519a102560128d86812300946d6408d804a0f2a040c025191501fe0128b2480f3193431b83e880eb009405385a480e700942d2406f81e2211a036c46b24ee234c4659a470311019eac388d3112a212433a84e327d64a1c367894080cb2b6c02a8af6804b1dac0124061817e2a1202dc05b09e239aa02dcf731f6616fc14c40598a221c342f486d50859015ec088228809719d439f88d50eee234c44a84e30636662c5e685c5048611342c0996a808f19ec59140458cea09ca01ac6ad25dd00b6012876c804f009400785a4804b06ac012800b006900961e295c1006a011439a81fb004e3d640128c9f194e0e5c14a4025808a1c242bf8025005a32cc0858c82805b15fc02283c5014607d438487350a220194a2287db005a322427b86a10d3202640398220805b1d4c349991906063d34a168061033e0684327863d051e2d4a013c73503f6039439a81fb078a570401a8045008e00b403a802711ba063c091402d86e60f1405187350e3a3adc1368962804f15fc02283c5295e04fcae08705006a1c2403a88df11c621543bb802d34a614cc2e085c309b2060c0ea8021015a066c01380a5028a070ccb3855a805b0f1405195c1005a0f14a578373014600d402b80a306e60614020804b0085015e29985c303aa02b4025d9d90165011e022873503f60f14ae08035052a1d4c023818f08d2030c02c8a3b0d261a645fa8d1b085e0ef2023cd4b070a351a013c3c5295e04fc1b980a32b8201143a9978306be061438e8a590d120bcca509959004e1b04c2a80dd03a500965d080250d261a7c64c4035808e00d403680b6806b011cd158047008a00d411387090096676c41b404b808e57040228ad52b4223849dd83c715060fdc5684047808e2b9c025862315c5012e022804715ce00d4113870900962a14171867919b60f340d58ac6809701140238ae70ea601841848045008e2b9c56d80d515c500d60238045006a015c54283c70d126304179819700962b9456d821515ce187445c9a6680af011c01a9369158e019c05b839f0602011437c8ae715be1a4c13087092b42016c47088dd0b2a635a01ac1ab006a295c05f4035806a09f402b8067008a1cd456a809d0e0257041ee83d90c5e1c7492197fb2aee3ed40ca82752c3634d201ac27d00ae019c05b86f9008a1dac3a9954915aa00d4abd809d06021c0434c8b232b3e119428781b280af011452b8067016e1be438480bf00ae01bc46f88830e4a18541f5406fab42011202bc04514ae019c05b95a111c24eec1fb876b000a15fc098871f0af6019c022873515a20274380927f2c36) (q (ReplayFast.packedGroup 6 0x1d9427783e30d5a1fbc27782f9006100660e68159039e006401090a3007100860e687ef306a1c64b0d98ef14b2028a00cc7192821003e1f380010ed2589402b960f025e37a4017800f004201cc013832d069a146c20582fb294e081401f86dd0d4a12a4153876300323f1c05c402180ae37a4097960f000258943b48021065a00dc087954d007e1bbca048276806f015cb078de900420cb4097802f08166704bb9402180ae37a400096250ed2140c01b87192c1e07bc05b80212816081a010d201212612cc19396352331003e02b8de9025e583c000876900d258941f385b73122626c4d0851f029e0f8c33080b7028600fc0288f3927a60cc4bdd800f00410146039802700a20cc202bc0012c4a0f9c00485b7312229da000c00101360022000c02d00020f9c02b812f1bd2003c03a851b2c1e0f8c2c685ab053601641f892bb0ade15c496f83470395016628d8539331e0182007c02f2c22583c0078971065a102c02884a1094e589c32d858d065e0e4a000c057025e00bcb08800100b2003c20584a10bba00b202cc00100b215ec117806316622bac08e8b2680c708bc00080590af6040c0318adf023a2c32031c22f000201642bd83e700ee1bd408e93f71601016606480b3010202c2000cde92c1e015c1f183e70002029c9338e6325be0162030c2f10a8206bc0a1405980b2565c0f74059816e050c0374001804e000202bc02d262a22dc00440518a32108403540458dfa019a020c76901b500fe1fd9626807b006c00440398ba20022018c71f1c31008601b900a802b219c02f40118026002609880038022001c00180310012001c0088b31330e004400380b1006602dcbbc88d106021bd42a5822f0e66005434b854d165a02645934015800e004407980b701621bd4001827d044e63045968051055d00260908b26800f01143888033000e089c1e686a125ee23843f3800300120f0c047837304ca029c02083e905c20b1c10a98ef0e3a18bc01f921e80131c440198007044e0f3435092f711ba49c405b8837115e013c0594007808a000c019800732b202ac0f498c1001202dc180801507461bf40108b29050a2c42010c711052d005600b80b2801309a417983c300421342003c0030066656405581e905e6027c06098c12ebe00541ce8f9501d9000e00180450066001c00480b3007202d4031803d0846030a01ec07f00ae0f341719588807300240598059000500260228003000e00cc7588711001202ac1d388ce801307a411380e30b5e65540e8807d024a00f2003ca9300c21a4c27b8a8a800700445988011152e02c408886f5049e23444418139044e152c1178939126a00cc399800330062cb401c87270d220abc4bd85850b0608dc2a682e906025bea001c011152e02c408886f5049e2344441803304c21a0c022873309825524bef80b7011a185419a82ff0006029c00480390e4e061c459854f06d6001cb0d90c8808b00b4008c769000a0214b12801115ee19d437a80830e822344441811b15e50046b128769000a02140458045002215fc08a40458ed2001459480830d2a138cb43804481171da4002808500222c44386857f031667fc76040118ed20014008876904d60012042d6250ed2030c00280b309c621940694081816a016640080d2808f19d40234033818e00cc56380a915b2021404584d915aa1a4c0408045043a0164098408b811600140f480850b5e0a6c0198ac7018e1bd404580050b1a04c49fb8acc810b02a456c8033158e031c564931f159900ce045803301a22b62019c08b000a0214564859f00662b441fe88f315a9021604280c680e34f1ca0c807081530344045c0a90116589456c40a995922b340458ad9018e047c098808b15b2031c56a97bd024e0882045cad507fe031a042cacd32162b52041c083000a02145778737009e02dc3828307061a00440984085809e02dc04180050dea561c465808b0cea02a446888830e6e2bcc08d808481534d3c23593750b361b3c1c0824881171c141838ac9023e040409840838ed2020c088870901162b243ae98d8811702041d380be8107013c05b83070cea0e740458ac915f62bcc38484090105022e02780b704fa0e7405181f5060e1bd433a8695011623f447f8ad915a20ecc384862304b62054266893f1bce139c17788a50179022e02780b70dea19d40458b272bd6020a045c04f016e0e7405181f50c465f6c43f924b01060482040c04f016e0e7406286f50116015403280810d2a028c0fa8ae30c46096cbed80a910fe1da4925808315d5022eb1280c50dea013c05b80d52b0e232c92580eb018a013c05b8083158e022c56640eb821a256c5939987341d0356002804f016e031437a95871196492c075991901a903ae08980d5999e04c2062c09f2c4a013c05b8307018e03c41ce80b10e12005c2608227321a102403f4083802a6434260822680b31a4c09e404f80b20e8c027822101060354057c6f90769020e04197bd15921be4098867529722b32041c76901d60014098957f01d22b3202cc04f018a0164041809b916e00b2041c0c7009e031437c830100b202c438480c9055a034a02cc0d30ed20014bde80c92c4a09ac061404f863204241ce85ff0c3a020c00b80d501360dac1908323009e0bcc4839835037e0fa2027c0d30ed2001406383010e6617fc37c804f2c4a) (ReplayFast.packedGroup 5 0x1be40254001802200dc00d85bd0002005459840018022007c010800700622bdc07f80012bb60bb401c98e115250086008801b03d20edc1b9802e803f004401b801b0b7a0052000c011006e4bc41ee8000800f001c00d80110ed2007c5d5945305b9007e01d80312bb600e498e4011803616f445b8010800f007c00d800700621a0c010869f007e5d7c1d88226807f1a7c01886832ebe0ec41d383ad006651f407f40218ed21caa003c01b0b7a152c00387690041001e00f801b0d3e1d4c01d85110a9600c4341846b0b7a017cbaf9a67073a0eb446e93170b3a061c003948326aa2eea010c05f1661007e00f8021003500de3b4801a804316f43b4805f1662097435180310d0600ec235872d34ce1c24c6f8eb1026e08fc46e83ad0bce4c5c6378cc51466167200fc8b7003700ec018801f007e6244b12802100365fbc00580ff1526089c0368af68037006c39b803103f600dc00c4021807e007c010839d0036006201fc03f003e00c40238c7b008223743ba945518dd011e00f803f05ba00c401d8867008223743ba812328aa0e8c6624041807600c437a870910f6061cacf9a6726de1a84abd802300ba2fa201fcccf003d00e6a4c8030803f00b407280390012589402080310dea00ec01f863f003d010601d80310082329a01fd625007600c41d4803f0083047c64c4039805a1c640f7802d2c4a002c01c403f801600c41d483b1194e514c5c240218036008201dc0410a3200c40238d89007632cc13d81992bb635ec62e86f3171e1c241d6824f11a6232c9dd924b29626354c6c8615328100ee6678d89006231741d1803b1196492c0958bff004600fa023cb11019a01060188d4b05ca2c440208cb30752011c0d1876912ea143c6b981450e1a15fc01d88d110aa155a023c11916210106bf7812c807f4dbc6c0403b80624f1c6bd40398062011c0738b0515ee1bf458894b9006100de7dc83a3074e2d3200cd8910b6e5cf40ac9145039a627c10b808700320f6479a40218b6e0082018c031017602ca018c095006e02cc01880a10072027435080ad025a2e3404b4039815a1da404a870d0216589405280b3001666f44ba99f310d100c605980370982024401c80ad002600ec04e962512ea0dd40d180a5028a08542878030807716f403d4039a8fa00de00580b28063105c34d80528033480c020803b006200648a2857b0e2e5cf40e080fd09b6138c38b87650fde146484184a901de34240388d0280631da406d973d0e2e1d943568a772e7a00ec3f780792406453490580f90a6626b483f920f237e27ec121844b01763f62017c00f07d1008601087172e7a03f48a240218e2e))) (q (ReplayFast.packedGroup 4 0x6c00c822680370c04c8280b115f6011458a40198006002c004871f02b200540468001007a0044414800900461c7c0ac85ab009216d402a803d07ba09f436e86e90dde0c4418984330032006c04480d9086201f40e4401b8ca6002401182b70e3e05642d58049007a4a6c00d80df05a60d14082842106a1006e00485ab000a16d40e482cb028201cc02d401984d20b5c0d3821515d6181c572401580160024001803d02b20734d10813b0b1a01240004011873a0062001c0150022002c004800f007a000c002858d02b200aa00ac011001600242d58005001e000a008c0010016013c07f40038022002c0018009007a46fc8a680f722be05648654011801600242db8116801b089c17180ca800f1da400080070d5a4ceca3e989100160034008803501be07149aa848529920e7401386dd01ba0f0400a4007800e1c640f782ec802b0004b12800b3136013404f806501e201543e582a280230f7400797ef0015001eb1280070fde0004008812905c61da400595db00d2032c54381271521001e00080110ed25894bf785b700d2002c07f95db000d004600897ef0ed201a4b1280010cea1a5c00580ff0dfa55fc98388d3112a0c6c57780e90c3a2bb4bde8af4802358943b4806910ce5fbc00580c9004a01fa003c2e311de2a2406588ed150e) (q (ReplayFast.packedGroup 3 0x4005800507ce07a409a802c800b00142de876902650016000800b06e652bc05183e9000a00b40d1802906ea14ac0e181ed29d2010a002c0a3005a49041528374800300141ec80cf002616f4000801d05be00b2002c3b70016000e00080050012000ca3e83b72c32003cb07837304ca06d41f44005999e000e00195db016e00340018007000a2a5c06b8b26800b001400680e10c2500360028003000e02dc05880cb002e01fc0fe888905c25efc00640058006001c05b80052bb602bc04940058006001caed80930d26032c384807f132e23843aa4003801603fc004803300060e7401e8011002a16d42d580050002) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40027 : (runProg 6 (evenMask 217) (s40027,get4 s40027 0) p40027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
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
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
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
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h60 h64 h78 h79 h91 h95 h96 h106 h109 h114 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40027 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,Z7017,(R u1 Z4 1)⟩,⟨Z887,Z4550,(R Z7755 u46 46),Z887⟩,⟨(R Z1734 u42 42),(R Z5290 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,Z6110,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z166 68),Z3776,Z7135,(R u68 Z166 68)⟩,⟨Z1088,(R Z4752 u78 78),Z1088,Z1088⟩,⟨Z1937,Z5523,Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z6377,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3996 u78 78),Z7356,(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R Z4870 u78 78) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,(R Z5693 u114 114),Z2067,Z2067⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6622,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4266,Z7514,(R u68 Z590 68)⟩,⟨Z1455,(R Z5159 u114 114),Z1455,Z1455⟩,⟨Z2249,(R (R Z5828 u109 109) u120 120),Z2249,Z2249⟩,⟨Z3355,Z6804,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7049 u46 46),(R u65 Z23 65)⟩,⟨(R u91 Z945 91),Z4615,(R Z7799 u46 46),(R u91 Z945 91)⟩,⟨Z1793,(R Z5332 u109 109),Z1793,Z1793⟩,⟨(R u60 Z2675 60),Z6178,(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R Z7184 u46 46),(R u65 Z207 65)⟩,⟨Z1116,(R Z4775 u78 78),Z1116,Z1116⟩,⟨Z1972,Z5552,Z1972,Z1972⟩,⟨(R u53 Z2821 53),(R Z6434 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4028 u78 78) u114 114),(R Z7407 u46 46),(R u65 Z421 65)⟩,⟨Z1299,(R (R Z4889 u78 78) u114 114),Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R Z5725 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u60 Z3066 60),Z6713,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z655,Z4310,Z7567,Z655⟩,⟨Z1506,(R Z5181 u114 114),Z1506,Z1506⟩,⟨(R u106 Z2386 106),(R (R Z5853 u114 114) u120 120),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3413,(R Z6850 u95 95),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3677,(R Z7073 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z4642 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R Z5367 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z6253,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z264,Z3861,Z7243,Z264⟩,⟨Z1137,(R (R Z4795 u78 78) u120 120),Z1137,Z1137⟩,⟨Z2012,Z5571,Z2012,Z2012⟩,⟨(R u57 Z2914 57),Z6494,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4134,Z7442,(R u106 Z482 106)⟩,⟨Z1329,Z5076,Z1329,Z1329⟩,⟨(R u106 Z2184 106),(R Z5749 u120 120),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3180 u64 64),Z6740,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4407 u120 120),Z7650,(R u79 Z742 79)⟩,⟨Z1535,Z5223,Z1535,Z1535⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5974,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3471,Z6895,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3729,Z7112,(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R Z4686 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R Z5396 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),Z6318,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3884,Z7302,(R u79 Z322 79)⟩,⟨Z1182,(R Z4842 u78 78),Z1182,Z1182⟩,⟨Z2036,(R Z5672 u109 109),Z2036,Z2036⟩,⟨(R u121 Z2936 121),(R Z6554 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4199,(R Z7470 u46 46),(R u4 Z554 4)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5113,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2219,(R Z5806 u114 114),Z2219,Z2219⟩,⟨(R u128 Z3243 128),Z6774,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4497 u120 120),(R Z7703 u95 95),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),Z5259,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2499 128),Z6042,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3531,Z6961,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3594,(R Z7023 u46 46),(R u1 Z9 1)⟩,⟨Z901,Z4594,(R Z7760 u47 47),Z901⟩,⟨Z1739,Z5296,Z1739,Z1739⟩,⟨Z2646,Z6129,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z170 68),Z3783,(R Z7143 u95 95),(R u68 Z170 68)⟩,⟨Z1098,(R Z4759 u78 78),Z1098,Z1098⟩,⟨(R Z1949 u46 46),(R Z5528 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2788 117),(R Z6386 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4008 u78 78),Z7360,(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),(R Z4875 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2080 u120 120),(R Z5698 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6642 u47 47),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z605,Z4278,(R Z7522 u95 95),Z605⟩,⟨Z1470,Z5164,Z1470,Z1470⟩,⟨(R u60 Z2261 60),(R (R Z5834 u109 109) u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3373,(R Z6825 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,Z7057,(R u65 Z27 65)⟩,⟨Z956,Z4619,(R Z7815 u47 47),Z956⟩,⟨Z1803,Z5338,Z1803,Z1803⟩,⟨(R u60 Z2683 60),Z6194,(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,Z7191,(R u65 Z214 65)⟩,⟨Z1122,(R Z4779 u78 78),Z1122,Z1122⟩,⟨Z1976,Z5557,Z1976,Z1976⟩,⟨(R u117 Z2845 117),Z6453,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4035 u78 78) u120 120),Z7423,(R u65 Z428 65)⟩,⟨Z1308,(R (R Z4894 u78 78) u120 120),Z1308,Z1308⟩,⟨(R u106 Z2167 106),(R Z5731 u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6725,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z663,Z4380,Z7586,Z663⟩,⟨Z1510,(R Z5188 u120 120),Z1510,Z1510⟩,⟨Z2433,(R (R Z5859 u114 114) u120 120),Z2433,Z2433⟩,⟨Z3420,(R Z6865 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3684,(R Z7079 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4650 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z5372,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z6270,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3868,(R Z7253 u46 46),(R Z279 u78 78)⟩,⟨Z1152,(R Z4815 u78 78),Z1152,Z1152⟩,⟨Z2022,(R Z5576 u114 114),Z2022,Z2022⟩,⟨(R u57 Z2920 57),Z6514,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4158 u109 109),Z7448,(R Z515 u15 15)⟩,⟨Z1337,Z5081,Z1337,Z1337⟩,⟨(R u106 Z2188 106),(R Z5791 u109 109),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u128 Z3197 128),(R Z6745 u47 47),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4416,(R Z7675 u47 47),(R (R u79 Z752 79) u95 95)⟩,⟨Z1544,Z5228,Z1544,Z1544⟩,⟨Z2484,Z5989,Z2484,Z2484⟩,⟨Z3491,Z6902,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,Z7118,(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),(R Z4696 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),Z5401,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R Z6334 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3950 u114 114),Z7309,(R u4 Z335 4)⟩,⟨Z1198,(R Z4847 u78 78),Z1198,Z1198⟩,⟨Z2044,Z5678,Z2044,Z2044⟩,⟨(R u121 Z2941 121),Z6562,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4219,Z7477,(R u4 Z561 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5134 u120 120),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2224,(R Z5812 u120 120),Z2224,Z2224⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6782,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4510,Z7721,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5264 u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6058,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3545,Z6976,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3601,Z7029,(R u1 Z13 1)⟩,⟨(R Z915 u114 114),(R Z4600 u114 114),(R (R Z7773 u47 47) u95 95),(R Z915 u114 114)⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨Z2661,Z6145,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3789,Z7156,(R u68 Z174 68)⟩,⟨Z1102,(R Z4763 u78 78),Z1102,Z1102⟩,⟨Z1961,(R Z5534 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2807 53),Z6406,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z384,(R (R Z4018 u78 78) u109 109),(R Z7388 u46 46),Z384⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),Z5707,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),(R Z6662 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z618,(R Z4291 u114 114),Z7529,Z618⟩,⟨Z1479,(R Z5170 u109 109),Z1479,Z1479⟩,⟨(R u106 Z2272 106),(R Z5841 u114 114),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3380,Z6833,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7063,(R u65 Z31 65)⟩,⟨Z970,(R (R Z4626 u109 109) u114 114),(R Z7830 u47 47),Z970⟩,⟨Z1814,(R Z5355 u109 109),Z1814,Z1814⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6214,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z228,Z3835,Z7203,Z228⟩,⟨Z1126,(R Z4785 u78 78),Z1126,Z1126⟩,⟨(R Z1998 u47 47),(R Z5561 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2869,Z6469,Z2869,Z2869⟩⟩,⟨⟨Z440,(R Z4043 u78 78),(R Z7430 u46 46),Z440⟩,⟨Z1316,(R (R Z4900 u78 78) u120 120),Z1316,Z1316⟩,⟨(R u106 Z2174 106),Z5736,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6731,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4394,(R Z7615 u47 47),(R Z676 u46 46)⟩,⟨Z1520,Z5199,Z1520,Z1520⟩,⟨(R u79 Z2437 79),Z5868,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3427,Z6872,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3716,Z7085,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4659 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R Z5386 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),Z6286,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3876,(R Z7283 u46 46),(R Z303 u15 15)⟩,⟨Z1167,(R (R Z4820 u78 78) u114 114),Z1167,Z1167⟩,⟨Z2026,(R Z5582 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2927 57),Z6537,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4174 u120 120),(R Z7455 u95 95),(R u91 Z529 91)⟩,⟨(R u91 Z1369 91),Z5087,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2197,(R Z5796 u114 114),Z2197,Z2197⟩,⟨Z3209,(R Z6760 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4420,(R Z7683 u46 46),(R (R u79 Z756 79) u95 95)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5233,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u128 Z2490 128),Z6006,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3500,Z6930,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3756,(R Z7124 u46 46),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z4717 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),(R Z5407 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,Z6350,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),(R Z3980 u78 78),(R Z7329 u47 47),(R u4 Z345 4)⟩,⟨(R Z1208 u32 32),(R Z4852 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2052,(R Z5682 u109 109),Z2052,Z2052⟩,⟨(R u121 Z2945 121),(R Z6582 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4230 u114 114),Z7495,(R u68 Z574 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5140 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2237,(R Z5818 u109 109),Z2237,Z2237⟩,⟨Z3319,Z6788,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z845 65),Z4526,(R Z7730 u47 47),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5278,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6077,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,Z6987,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,Z7041,(R u1 Z18 1)⟩,⟨Z940,(R Z4607 u120 120),(R (R Z7787 u46 46) u95 95),Z940⟩,⟨Z1787,Z5312,Z1787,Z1787⟩,⟨(R u60 Z2668 60),(R Z6158 u47 47),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u1 Z181 1),Z3803,(R Z7163 u46 46),(R u1 Z181 1)⟩,⟨Z1110,(R Z4768 u78 78),Z1110,Z1110⟩,⟨Z1968,(R Z5538 u120 120),Z1968,Z1968⟩,⟨(R u53 Z2817 53),Z6418,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4024 u78 78),Z7399,(R u1 Z398 1)⟩,⟨Z1288,(R Z4884 u78 78),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5720,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6682,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4299 u120 120),(R Z7553 u46 46),(R u79 Z639 79)⟩,⟨Z1498,Z5176,Z1498,Z1498⟩,⟨(R (R Z2318 u46 46) u47 47),Z5846,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3386,Z6843,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7068,Z35⟩,⟨(R u4 Z980 4),(R (R Z4633 u109 109) u120 120),(R Z7840 u47 47),(R u4 Z980 4)⟩,⟨Z1818,Z5362,Z1818,Z1818⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6234,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z250,Z3854,Z7227,Z250⟩,⟨Z1130,(R (R Z4791 u78 78) u109 109),Z1130,Z1130⟩,⟨Z2005,(R Z5566 u114 114),Z2005,Z2005⟩,⟨(R Z2881 u64 64),(R Z6478 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4047 u78 78),Z7436,(R Z464 u42 42)⟩,⟨Z1322,(R Z5067 u114 114),Z1322,Z1322⟩,⟨(R u106 Z2178 106),(R Z5742 u114 114),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6736,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4402,(R Z7640 u47 47),(R u79 Z735 79)⟩,⟨(R u96 Z1528 96),Z5203,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u79 Z2447 79),Z5958,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3451,(R Z6879 u46 46),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R Z7091 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4674 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R (R Z5391 u109 109) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),Z6306,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3880,Z7296,(R u79 Z315 79)⟩,⟨Z1178,(R Z4825 u78 78),Z1178,Z1178⟩,⟨Z2030,(R Z5655 u109 109),Z2030,Z2030⟩,⟨(R u121 Z2932 121),Z6546,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4186,Z7462,(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1377 91),(R Z5107 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2213,Z5801,Z2213,Z2213⟩,⟨(R (R Z3234 u47 47) u64 64),Z6768,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z773,Z4486,(R Z7693 u46 46),Z773⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5250 u109 109),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2495,Z6022,Z2495,Z2495⟩,⟨Z3506,Z6944,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3761,Z7131,(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z4729,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),(R Z5413 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2757 53),Z6362,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3987 u78 78),(R Z7340 u47 47),(R u4 Z352 4)⟩,⟨(R u96 Z1219 96),(R Z4857 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2058,(R Z5687 u114 114),Z2058,Z2058⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6606,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u68 Z583 68),Z4249,(R Z7508 u46 46),(R u68 Z583 68)⟩,⟨(R u96 Z1431 96),Z5146,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2241,(R (R Z5823 u109 109) u114 114),Z2241,Z2241⟩,⟨Z3341,Z6796,Z3341,Z3341⟩⟩,⟨⟨Z877,(R Z4538 u120 120),Z7742,Z877⟩,⟨(R u65 Z1700 65),Z5284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,(R Z6090 u47 47),Z2581,Z2581⟩,⟨Z3581,(R Z6998 u47 47),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7018 u46 46),(R u1 Z5 1)⟩,⟨Z888,Z4551,(R Z7756 u47 47),Z888⟩,⟨Z1735,(R Z5291 u109 109),Z1735,Z1735⟩,⟨Z2634,Z6114,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z167 68),Z3778,(R Z7139 u95 95),(R u68 Z167 68)⟩,⟨Z1090,(R Z4754 u78 78),Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R Z5524 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2762 53),Z6378,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4002 u78 78),Z7357,(R u68 Z367 68)⟩,⟨(R u57 Z1244 57),(R Z4871 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2077 u120 120),(R (R Z5694 u114 114) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2979 121),Z6630,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4270,Z7516,(R u68 Z592 68)⟩,⟨Z1459,Z5160,Z1459,Z1459⟩,⟨(R u60 Z2250 60),(R Z5830 u109 109),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3357,Z6819,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3632,Z7051,(R u65 Z24 65)⟩,⟨(R u91 Z948 91),Z4616,(R Z7800 u47 47),(R u91 Z948 91)⟩,⟨Z1796,Z5333,Z1796,Z1796⟩,⟨(R u60 Z2677 60),Z6182,(R u60 Z2677 60),(R u60 Z2677 60)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,Z7186,(R u65 Z208 65)⟩,⟨Z1118,(R (R Z4776 u78 78) u109 109),Z1118,Z1118⟩,⟨Z1973,(R Z5553 u114 114),Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z6438 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4031 u78 78),Z7409,(R u65 Z422 65)⟩,⟨Z1300,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1300,Z1300⟩,⟨(R u106 Z2163 106),(R (R Z5726 u109 109) u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u60 Z3072 60),Z6715,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z657,Z4311,Z7568,Z657⟩,⟨Z1507,(R Z5182 u114 114),Z1507,Z1507⟩,⟨(R u106 Z2391 106),(R Z5855 u114 114),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3415,(R (R Z6852 u46 46) u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3680,Z7076,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4646 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5368,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2727 53),Z6254,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3862,(R Z7244 u46 46),(R Z275 u78 78)⟩,⟨Z1143,(R Z4797 u78 78),Z1143,Z1143⟩,⟨Z2016,(R Z5572 u114 114),Z2016,Z2016⟩,⟨(R u57 Z2916 57),Z6502,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4142,(R Z7444 u95 95),(R Z487 u78 78)⟩,⟨Z1331,Z5077,Z1331,Z1331⟩,⟨(R u106 Z2185 106),Z5752,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6742,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4408 u120 120),(R (R Z7657 u47 47) u95 95),(R u79 Z744 79)⟩,⟨(R u96 Z1537 96),Z5224,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5978,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3472,(R Z6897 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,(R Z7114 u46 46),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),(R Z4690 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1865,(R Z5397 u114 114),Z1865,Z1865⟩,⟨(R u117 Z2745 117),Z6322,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u79 Z327 79),Z3885,(R Z7303 u46 46),(R u79 Z327 79)⟩,⟨Z1186,(R (R Z4843 u78 78) u114 114),Z1186,Z1186⟩,⟨Z2038,Z5673,Z2038,Z2038⟩,⟨(R u121 Z2937 121),(R Z6557 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4206,Z7472,(R u4 Z555 4)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5114,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2220,(R Z5807 u120 120),Z2220,Z2220⟩,⟨(R u128 Z3245 128),(R Z6775 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4498 u120 120),Z7706,(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5260 u109 109),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2500 128),Z6046,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3533,Z6965,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3595,(R Z7024 u47 47),(R u1 Z10 1)⟩,⟨Z911,Z4595,(R (R Z7763 u46 46) u47 47),Z911⟩,⟨(R u106 Z1743 106),Z5297,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,Z6130,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z171 68),Z3784,Z7146,(R u68 Z171 68)⟩,⟨Z1099,(R (R Z4760 u78 78) u109 109),Z1099,Z1099⟩,⟨Z1954,Z5530,Z1954,Z1954⟩,⟨(R u117 Z2789 117),(R Z6390 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4013 u78 78),(R Z7384 u46 46),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R (R Z4876 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u120 120),Z5701,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6646,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z606,(R Z4282 u109 109),Z7525,Z606⟩,⟨Z1471,(R Z5165 u109 109),Z1471,Z1471⟩,⟨(R Z2264 u42 42),(R Z5837 u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3375,(R Z6826 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,Z7058,(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R Z4622 u109 109),(R Z7819 u46 46),(R u91 Z958 91)⟩,⟨Z1805,Z5339,Z1805,Z1805⟩,⟨(R u60 Z2684 60),Z6202,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u65 Z218 65),Z3831,Z7196,(R u65 Z218 65)⟩,⟨Z1123,(R (R Z4780 u78 78) u120 120),Z1123,Z1123⟩,⟨Z1977,Z5558,Z1977,Z1977⟩,⟨(R u117 Z2846 117),Z6454,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4036 u78 78) u120 120),Z7426,(R u65 Z430 65)⟩,⟨Z1310,(R Z4896 u78 78),Z1310,Z1310⟩,⟨(R u106 Z2169 106),(R Z5732 u114 114),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u60 Z3076 60),Z6726,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z664,Z4388,(R Z7594 u47 47),Z664⟩,⟨Z1517,(R Z5189 u120 120),Z1517,Z1517⟩,⟨(R u79 Z2434 79),(R Z5862 u114 114),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3422,Z6869,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7080,Z88⟩,⟨(R u68 Z1004 68),(R Z4652 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),(R Z5382 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z6274,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3873,(R Z7254 u47 47),(R Z280 u78 78)⟩,⟨Z1158,(R Z4817 u78 78),Z1158,Z1158⟩,⟨Z2023,(R Z5577 u120 120),Z2023,Z2023⟩,⟨(R u57 Z2921 57),(R Z6518 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4162,(R Z7449 u46 46),(R (R Z518 u15 15) u27 27)⟩,⟨Z1338,(R Z5082 u114 114),Z1338,Z1338⟩,⟨Z2189,(R (R Z5792 u109 109) u120 120),Z2189,Z2189⟩,⟨(R u128 Z3198 128),Z6746,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4417,Z7676,(R u79 Z753 79)⟩,⟨(R Z1551 u78 78),(R Z5229 u114 114),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2485,Z5990,Z2485,Z2485⟩,⟨Z3493,Z6910,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3738,(R Z7119 u95 95),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),Z4702,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5402,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),(R Z6336 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3954,Z7310,(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),(R Z4848 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2045,Z5679,Z2045,Z2045⟩,⟨(R u121 Z2942 121),(R Z6570 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4222 u109 109),(R Z7479 u46 46),(R u4 Z563 4)⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨Z2225,(R Z5813 u120 120),Z2225,Z2225⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6783,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4518,(R Z7723 u46 46),(R u1 Z814 1)⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6061,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3546,(R Z6979 u47 47),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3602,(R (R Z7031 u46 46) u47 47),(R u1 Z14 1)⟩,⟨(R Z916 u114 114),Z4602,(R Z7774 u95 95),(R Z916 u114 114)⟩,⟨Z1771,Z5306,Z1771,Z1771⟩,⟨Z2665,Z6146,Z2665,Z2665⟩⟩,⟨⟨Z175,Z3791,(R Z7159 u46 46),Z175⟩,⟨Z1103,(R (R Z4764 u78 78) u120 120),Z1103,Z1103⟩,⟨Z1963,Z5535,Z1963,Z1963⟩,⟨(R u53 Z2808 53),Z6409,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,(R (R Z4020 u78 78) u109 109),(R (R Z7392 u46 46) u47 47),Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4881 u78 78) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2097 57),(R Z5717 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3013 57),Z6666,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z619,Z4296,(R Z7533 u95 95),Z619⟩,⟨(R Z1495 u95 95),(R Z5171 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2293 u124 124),(R Z5842 u114 114),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3382,(R Z6835 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R Z7064 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R Z4628 u109 109) u114 114),(R Z7834 u47 47),(R u4 Z973 4)⟩,⟨Z1815,Z5356,Z1815,Z1815⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z6218 u46 46),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z242,Z3837,Z7204,Z242⟩,⟨Z1127,(R Z4787 u78 78),Z1127,Z1127⟩,⟨Z2000,(R (R Z5562 u109 109) u120 120),Z2000,Z2000⟩,⟨Z2871,Z6470,Z2871,Z2871⟩⟩,⟨⟨Z452,(R Z4044 u78 78),(R Z7431 u47 47),Z452⟩,⟨Z1317,(R Z4903 u78 78),Z1317,Z1317⟩,⟨(R u106 Z2175 106),Z5737,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6732,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4396,Z7621,(R Z677 u46 46)⟩,⟨(R Z1521 u32 32),(R Z5200 u109 109),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2444,(R Z5871 u120 120),Z2444,Z2444⟩,⟨Z3428,(R Z6874 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R Z7086 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z4666,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5388,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),Z6294,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z304,Z3877,(R Z7288 u46 46),Z304⟩,⟨Z1174,(R Z4821 u78 78),Z1174,Z1174⟩,⟨Z2027,(R Z5583 u120 120),Z2027,Z2027⟩,⟨(R u57 Z2928 57),Z6538,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4175 u120 120),(R (R Z7457 u46 46) u95 95),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1370 91),Z5103,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2198,Z5797,Z2198,Z2198⟩,⟨Z3211,Z6762,Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4470,(R Z7685 u47 47),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5234,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2491,Z6010,Z2491,Z2491⟩,⟨Z3501,Z6934,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,Z7126,(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z4718 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z5408 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),Z6354,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3982 u78 78),Z7333,(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R (R Z4853 u78 78) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2053,(R (R Z5683 u109 109) u120 120),Z2053,Z2053⟩,⟨Z2946,(R (R Z6592 u47 47) u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),Z4234,Z7501,(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5141,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2238,(R (R Z5819 u109 109) u120 120),Z2238,Z2238⟩,⟨Z3321,(R Z6789 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z849 65),(R Z4529 u114 114),(R Z7735 u95 95),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5280,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6078,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R Z6989 u47 47),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,Z7042,(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z4608 u120 120),(R (R Z7788 u47 47) u95 95),(R Z941 u27 27)⟩,⟨Z1788,Z5328,Z1788,Z1788⟩,⟨Z2670,Z6162,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z186 1),Z3806,(R (R Z7167 u46 46) u47 47),(R u1 Z186 1)⟩,⟨Z1113,(R Z4770 u78 78),Z1113,Z1113⟩,⟨Z1969,Z5540,Z1969,Z1969⟩,⟨(R u53 Z2818 53),Z6422,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4025 u78 78) u114 114),Z7400,(R u1 Z401 1)⟩,⟨Z1289,(R (R Z4885 u78 78) u120 120),Z1289,Z1289⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5721 u120 120),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3039 121),(R (R Z6690 u46 46) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4300 u120 120),(R Z7554 u47 47),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1499 u95 95),Z5177,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5848 u120 120),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3388,(R Z6844 u46 46),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3671,Z7070,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4634 u109 109) u120 120),(R (R Z7843 u46 46) u47 47),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z5364,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z6238,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3858,Z7238,Z251⟩,⟨Z1132,(R Z4792 u78 78),Z1132,Z1132⟩,⟨Z2008,Z5567,Z2008,Z2008⟩,⟨(R Z2883 u64 64),(R Z6482 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4048 u78 78),Z7438,(R Z466 u42 42)⟩,⟨Z1325,Z5071,Z1325,Z1325⟩,⟨(R u106 Z2180 106),(R Z5743 u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3158,Z6737,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z736 79),Z4404,Z7641,(R u79 Z736 79)⟩,⟨(R u96 Z1530 96),(R Z5204 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2448 u109 109),Z5962,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3456,(R Z6881 u47 47),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,Z7093,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R Z4676 u114 114),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5392 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),Z6309,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3881,Z7297,(R u79 Z316 79)⟩,⟨(R Z1179 u95 95),(R Z4838 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2032,(R Z5657 u114 114),Z2032,Z2032⟩,⟨(R u121 Z2933 121),Z6549,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,Z4190,(R Z7464 u46 46),Z546⟩,⟨(R u91 Z1381 91),Z5108,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2214 u47 47),(R Z5802 u114 114),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6769,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4489 u114 114),(R Z7694 u47 47),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1646 96),Z5251,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2496 128),Z6030,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3527,Z6951,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3762,Z7132,(R u68 Z163 68)⟩,⟨Z1070,Z4730,Z1070,Z1070⟩,⟨(R Z1919 u109 109),(R Z5414 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2758 53),(R Z6366 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3988 u78 78),Z7343,(R u4 Z353 4)⟩,⟨(R u96 Z1222 96),(R Z4858 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2060,(R Z5689 u120 120),Z2060,Z2060⟩,⟨(R u57 Z2951 57),Z6610,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4250,(R Z7509 u47 47),(R u68 Z586 68)⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨Z2242,(R (R (R Z5824 u109 109) u114 114) u120 120),Z2242,Z2242⟩,⟨Z3351,Z6798,Z3351,Z3351⟩⟩,⟨⟨Z879,(R Z4539 u120 120),Z7746,Z879⟩,⟨Z1706,(R Z5285 u109 109),Z1706,Z1706⟩,⟨Z2582,Z6094,Z2582,Z2582⟩,⟨Z3582,(R (R Z7006 u47 47) u95 95),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7019 u47 47),(R u1 Z7 1)⟩,⟨Z890,(R Z4592 u109 109),Z7757,Z890⟩,⟨(R Z1736 u42 42),(R Z5292 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,Z6118,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z168 68),Z3780,(R (R Z7141 u46 46) u95 95),(R u68 Z168 68)⟩,⟨Z1093,(R Z4756 u78 78),Z1093,Z1093⟩,⟨(R Z1946 u46 46),Z5525,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2763 53),Z6379,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4004 u78 78),(R Z7358 u46 46),(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),(R (R Z4872 u78 78) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,(R Z5696 u114 114),Z2078,Z2078⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6634,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z595,Z4271,(R Z7518 u46 46),Z595⟩,⟨Z1464,(R Z5161 u120 120),Z1464,Z1464⟩,⟨(R u60 Z2252 60),(R Z5831 u109 109),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3359,Z6823,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,Z7053,(R u65 Z25 65)⟩,⟨(R u91 Z952 91),Z4617,(R Z7805 u47 47),(R u91 Z952 91)⟩,⟨Z1797,(R Z5334 u114 114),Z1797,Z1797⟩,⟨(R u60 Z2680 60),Z6190,(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,Z7188,(R u65 Z212 65)⟩,⟨Z1119,(R Z4777 u78 78),Z1119,Z1119⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨(R u117 Z2843 117),Z6442,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4032 u78 78),(R Z7419 u46 46),(R u65 Z424 65)⟩,⟨Z1302,(R (R Z4892 u78 78) u114 114),Z1302,Z1302⟩,⟨(R u106 Z2164 106),(R (R Z5728 u109 109) u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6716,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z658,Z4374,(R Z7575 u47 47),Z658⟩,⟨Z1508,(R Z5183 u120 120),Z1508,Z1508⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5856 u114 114),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3417,(R (R Z6853 u47 47) u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3682,Z7077,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R Z4648 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z5369 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z6262,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3863,Z7246,(R Z276 u78 78)⟩,⟨Z1146,(R Z4798 u78 78),Z1146,Z1146⟩,⟨Z2018,(R (R Z5573 u114 114) u120 120),Z2018,Z2018⟩,⟨(R u57 Z2917 57),Z6506,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,Z4147,Z7445,Z493⟩,⟨Z1335,Z5079,Z1335,Z1335⟩,⟨(R u106 Z2186 106),(R Z5789 u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6743,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4413,(R Z7663 u46 46),(R u79 Z746 79)⟩,⟨(R u96 Z1539 96),Z5226,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5982,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3488,(R Z6898 u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3733,(R Z7115 u47 47),(R u4 Z150 4)⟩,⟨(R u53 Z1041 53),(R Z4692 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,Z5398,Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z6326,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z330,Z3886,(R Z7304 u47 47),Z330⟩,⟨Z1189,(R Z4844 u78 78),Z1189,Z1189⟩,⟨Z2039,(R Z5674 u114 114),Z2039,Z2039⟩,⟨(R u121 Z2938 121),(R Z6558 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4210,(R Z7475 u46 46),(R u4 Z557 4)⟩,⟨(R u91 Z1391 91),Z5129,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2221,Z5809,Z2221,Z2221⟩,⟨(R Z3263 u95 95),Z6777,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4499 u120 120),Z7710,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5261,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2502,Z6050,Z2502,Z2502⟩,⟨Z3534,(R Z6968 u47 47),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,Z7025,(R u1 Z11 1)⟩,⟨(R Z913 u114 114),Z4596,(R Z7764 u46 46),(R Z913 u114 114)⟩,⟨(R u106 Z1749 106),(R Z5301 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2658,Z6138,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z172 68),Z3786,Z7150,(R u68 Z172 68)⟩,⟨Z1100,(R Z4761 u78 78),Z1100,Z1100⟩,⟨Z1957,Z5531,Z1957,Z1957⟩,⟨(R (R Z2805 u114 114) u120 120),Z6394,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4015 u78 78),(R Z7385 u47 47),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4877 u78 78) u109 109) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u120 120),(R Z5703 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6654,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z607,Z4286,(R Z7527 u46 46),Z607⟩,⟨Z1472,(R (R Z5166 u109 109) u114 114),Z1472,Z1472⟩,⟨(R u106 Z2269 106),(R Z5838 u114 114),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3376,Z6827,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7059 u95 95),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R Z4623 u109 109),(R (R Z7827 u46 46) u47 47),(R u91 Z961 91)⟩,⟨Z1808,Z5352,Z1808,Z1808⟩,⟨Z2689,Z6206,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z219 65),Z3832,(R Z7198 u46 46),(R u65 Z219 65)⟩,⟨Z1124,(R Z4782 u78 78),Z1124,Z1124⟩,⟨Z1978,(R Z5559 u109 109),Z1978,Z1978⟩,⟨(R u117 Z2847 117),Z6462,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4041 u78 78),Z7427,(R u65 Z431 65)⟩,⟨Z1311,(R Z4897 u78 78),Z1311,Z1311⟩,⟨(R u106 Z2171 106),Z5733,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6727 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z666,(R Z4390 u109 109),(R (R Z7602 u47 47) u95 95),Z666⟩,⟨Z1518,Z5192,Z1518,Z1518⟩,⟨Z2435,(R Z5864 u120 120),Z2435,Z2435⟩,⟨Z3424,(R Z6870 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,Z7083,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4654,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5383,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2734 53),(R Z6278 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z281,Z3874,Z7255,Z281⟩,⟨Z1161,(R (R Z4818 u78 78) u109 109),Z1161,Z1161⟩,⟨Z2024,Z5579,Z2024,Z2024⟩,⟨(R u57 Z2922 57),Z6526,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4166 u114 114),(R Z7450 u47 47),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1339,(R Z5084 u120 120),Z1339,Z1339⟩,⟨Z2191,(R Z5794 u109 109),Z2191,Z2191⟩,⟨(R u128 Z3199 128),Z6757,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4418,(R Z7678 u46 46),(R (R u79 Z754 79) u95 95)⟩,⟨Z1568,Z5230,Z1568,Z1568⟩,⟨(R u128 Z2486 128),Z5998,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3495,Z6917,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3739,Z7122,(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),Z4706,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R Z5403 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),(R Z6338 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3977 u78 78),(R Z7316 u46 46),(R u4 Z340 4)⟩,⟨Z1205,(R Z4850 u78 78),Z1205,Z1205⟩,⟨Z2046,(R Z5680 u109 109),Z2046,Z2046⟩,⟨(R u121 Z2943 121),(R Z6577 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4224 u109 109),(R (R Z7483 u46 46) u47 47),(R u4 Z564 4)⟩,⟨(R u60 Z1409 60),Z5137,(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2233,Z5816,Z2233,Z2233⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z6784 u95 95),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4520,(R (R Z7727 u46 46) u47 47),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5267,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6070,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3548,Z6985,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R Z7032 u46 46),(R u1 Z15 1)⟩,⟨Z917,Z4604,(R (R Z7783 u46 46) u95 95),Z917⟩,⟨Z1773,(R Z5308 u120 120),Z1773,Z1773⟩,⟨Z2666,Z6150,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),Z3800,(R Z7160 u47 47),(R u1 Z176 1)⟩,⟨Z1105,(R Z4766 u78 78),Z1105,Z1105⟩,⟨Z1965,(R Z5536 u114 114),Z1965,Z1965⟩,⟨(R u53 Z2809 53),Z6410,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4021 u78 78),(R Z7393 u46 46),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z4882 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5718,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3036 121),(R Z6674 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4297 u120 120),(R Z7537 u95 95),(R Z620 u15 15)⟩,⟨(R Z1496 u95 95),(R Z5172 u114 114),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2313,(R Z5843 u120 120),Z2313,Z2313⟩,⟨Z3384,(R Z6839 u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,(R Z7065 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4630 u109 109),(R (R Z7837 u46 46) u47 47),(R u4 Z976 4)⟩,⟨Z1816,(R Z5357 u114 114),Z1816,Z1816⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6222 u47 47),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z248,Z3839,Z7205,Z248⟩,⟨Z1128,(R Z4788 u78 78),Z1128,Z1128⟩,⟨(R Z2001 u47 47),(R Z5564 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,Z6471,Z2878,Z2878⟩⟩,⟨⟨Z461,(R Z4045 u78 78),Z7432,Z461⟩,⟨Z1319,(R Z5065 u109 109),Z1319,Z1319⟩,⟨(R u106 Z2176 106),(R Z5738 u114 114),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6733,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4398 u114 114),Z7633,(R u79 Z732 79)⟩,⟨(R Z1526 u32 32),Z5201,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u79 Z2445 79),Z5914,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3430,Z6876,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,Z7087,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4668,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5389,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),Z6298,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3878,(R Z7290 u47 47),(R Z306 u15 15)⟩,⟨(R Z1176 u95 95),(R (R Z4822 u78 78) u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2028,Z5586,Z2028,Z2028⟩,⟨(R u57 Z2929 57),Z6541,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4176 u120 120),(R (R Z7458 u47 47) u95 95),(R u79 Z532 79)⟩,⟨(R u91 Z1375 91),Z5104,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2210 u47 47),(R Z5798 u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6764,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z758,Z4478,(R Z7688 u95 95),Z758⟩,⟨(R u96 Z1643 96),Z5247,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2492 128),(R Z6014 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3503,Z6940,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3759,(R Z7128 u95 95),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z4719 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),Z5410,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z6358,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3984 u78 78),Z7337,(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),(R Z4854 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2055,(R Z5685 u109 109),Z2055,Z2055⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6594 u95 95),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4238 u120 120),Z7502,(R u68 Z580 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5142 u114 114),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2239,(R Z5821 u109 109),Z2239,Z2239⟩,⟨Z3331,(R Z6790 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z864,(R Z4530 u114 114),(R (R Z7738 u47 47) u95 95),Z864⟩,⟨(R u65 Z1694 65),(R Z5281 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6082,Z2576,Z2576⟩,⟨Z3568,Z6990,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,Z7043,(R u65 Z21 65)⟩,⟨(R Z942 u27 27),Z4613,(R Z7789 u95 95),(R Z942 u27 27)⟩,⟨Z1789,Z5329,Z1789,Z1789⟩,⟨(R u60 Z2671 60),Z6170,(R u60 Z2671 60),(R u60 Z2671 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3809,(R Z7168 u46 46),(R u65 Z202 65)⟩,⟨Z1114,(R Z4772 u78 78),Z1114,Z1114⟩,⟨Z1970,Z5541,Z1970,Z1970⟩,⟨(R u53 Z2819 53),Z6426,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4026 u78 78) u114 114),Z7401,(R u65 Z415 65)⟩,⟨Z1290,(R Z4887 u78 78),Z1290,Z1290⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5723,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6694 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z653,Z4306,Z7555,Z653⟩,⟨Z1500,(R Z5178 u114 114),Z1500,Z1500⟩,⟨(R Z2320 u46 46),(R Z5849 u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3390,(R Z6845 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3672,Z7071,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4635 u109 109) u120 120),(R Z7844 u46 46),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5365 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z6242,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z254,Z3859,Z7241,Z254⟩,⟨Z1134,(R (R Z4793 u78 78) u114 114),Z1134,Z1134⟩,⟨Z2010,(R Z5568 u120 120),Z2010,Z2010⟩,⟨(R Z2884 u64 64),Z6486,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u106 Z470 106),Z4122,Z7439,(R u106 Z470 106)⟩,⟨Z1326,Z5072,Z1326,Z1326⟩,⟨(R u106 Z2182 106),Z5746,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3176,Z6738,Z3176,Z3176⟩⟩,⟨⟨(R u79 Z738 79),(R Z4405 u120 120),Z7644,(R u79 Z738 79)⟩,⟨Z1531,Z5206,Z1531,Z1531⟩,⟨Z2454,Z5966,Z2454,Z2454⟩,⟨Z3469,Z6886,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3726,Z7107,(R u4 Z143 4)⟩,⟨(R u53 Z1027 53),(R (R Z4678 u114 114) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R (R Z5393 u109 109) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),Z6310,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z317,Z3882,(R Z7298 u95 95),Z317⟩,⟨(R Z1180 u95 95),(R Z4840 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2033,(R Z5659 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2934 121),Z6550,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4197,Z7466,(R u4 Z548 4)⟩,⟨(R u91 Z1387 91),(R Z5109 u114 114),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2215 u47 47),(R (R Z5803 u114 114) u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3237 u47 47),(R Z6770 u95 95),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4490 u114 114),Z7695,(R Z780 u15 15)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5254 u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u128 Z2497 128),Z6034,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3528,Z6953,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3763,(R Z7133 u46 46),(R u68 Z164 68)⟩,⟨Z1076,Z4732,Z1076,Z1076⟩,⟨Z1924,Z5417,Z1924,Z1924⟩,⟨(R u53 Z2759 53),Z6370,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3993 u78 78),(R Z7349 u46 46),(R u68 Z361 68)⟩,⟨(R Z1231 u120 120),(R (R Z4868 u78 78) u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2061,Z5691,Z2061,Z2061⟩,⟨(R u57 Z2953 57),(R Z6614 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4251,Z7510,(R u68 Z587 68)⟩,⟨Z1448,(R Z5157 u109 109),Z1448,Z1448⟩,⟨Z2247,(R (R Z5826 u109 109) u114 114),Z2247,Z2247⟩,⟨Z3352,Z6800,Z3352,Z3352⟩⟩,⟨⟨Z882,Z4546,Z7752,Z882⟩,⟨Z1712,(R (R Z5286 u109 109) u114 114),Z1712,Z1712⟩,⟨Z2585,Z6102,Z2585,Z2585⟩,⟨Z3583,(R Z7012 u46 46),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z7020,(R u1 Z8 1)⟩,⟨Z895,Z4593,(R Z7759 u46 46),Z895⟩,⟨(R Z1738 u42 42),(R Z5294 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2639,Z6126,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z169 68),Z3782,(R (R Z7142 u47 47) u95 95),(R u68 Z169 68)⟩,⟨Z1097,(R Z4757 u78 78),Z1097,Z1097⟩,⟨(R Z1948 u46 46),Z5527,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2787 117),Z6382,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4006 u78 78),(R Z7359 u47 47),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4874 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2079 u120 120),(R Z5697 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2999,(R Z6638 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z599,Z4272,Z7520,Z599⟩,⟨Z1469,Z5163,Z1469,Z1469⟩,⟨(R u60 Z2259 60),(R (R Z5833 u109 109) u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3372,Z6824,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,Z7056,(R u65 Z26 65)⟩,⟨(R u91 Z954 91),Z4618,(R (R Z7812 u46 46) u47 47),(R u91 Z954 91)⟩,⟨Z1802,(R Z5336 u120 120),Z1802,Z1802⟩,⟨(R u60 Z2681 60),Z6193,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,Z7190,(R u65 Z213 65)⟩,⟨Z1120,(R (R Z4778 u78 78) u114 114),Z1120,Z1120⟩,⟨Z1975,(R Z5555 u120 120),Z1975,Z1975⟩,⟨(R u117 Z2844 117),Z6450,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4034 u78 78) u120 120),Z7421,(R u65 Z427 65)⟩,⟨Z1305,(R (R Z4893 u78 78) u114 114),Z1305,Z1305⟩,⟨(R u106 Z2166 106),(R Z5730 u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6719,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z660,Z4376,Z7576,Z660⟩,⟨Z1509,Z5186,Z1509,Z1509⟩,⟨Z2432,(R (R Z5858 u114 114) u120 120),Z2432,Z2432⟩,⟨Z3418,(R Z6859 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3683,(R Z7078 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4649 u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5371,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z6266,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z277,Z3866,Z7249,Z277⟩,⟨Z1151,(R Z4814 u78 78),Z1151,Z1151⟩,⟨Z2021,(R Z5575 u114 114),Z2021,Z2021⟩,⟨(R u57 Z2918 57),Z6510,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4154,Z7447,(R (R Z514 u15 15) u27 27)⟩,⟨Z1336,(R Z5080 u109 109),Z1336,Z1336⟩,⟨(R u106 Z2187 106),(R (R Z5790 u109 109) u114 114),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u128 Z3196 128),(R Z6744 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4414,(R Z7674 u46 46),(R u79 Z749 79)⟩,⟨(R u96 Z1541 96),(R Z5227 u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u128 Z2483 128),Z5986,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3489,Z6899,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,Z7116,(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R Z4694 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),(R Z5399 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),Z6330,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z334,(R Z3943 u109 109),Z7305,Z334⟩,⟨Z1192,(R (R Z4845 u78 78) u120 120),Z1192,Z1192⟩,⟨Z2040,(R Z5676 u120 120),Z2040,Z2040⟩,⟨(R u121 Z2939 121),Z6561,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4217,(R Z7476 u47 47),(R u4 Z560 4)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5131,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2222,Z5810,Z2222,Z2222⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6781,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4506,(R Z7719 u46 46),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5263,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6054,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,Z6972,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3599,(R Z7027 u46 46),(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R Z4598 u114 114),(R Z7766 u47 47),(R Z914 u114 114)⟩,⟨(R Z1761 u114 114),(R Z5303 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2660,Z6142,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),Z3787,(R Z7154 u46 46),(R u68 Z173 68)⟩,⟨Z1101,(R (R Z4762 u78 78) u114 114),Z1101,Z1101⟩,⟨Z1959,Z5533,Z1959,Z1959⟩,⟨Z2806,Z6402,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z379 68),(R Z4016 u78 78),Z7386,(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4878 u78 78) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,(R Z5704 u120 120),Z2083,Z2083⟩,⟨(R u57 Z3010 57),(R Z6658 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z609,(R Z4290 u114 114),(R Z7528 u47 47),Z609⟩,⟨Z1473,(R (R Z5168 u109 109) u120 120),Z1473,Z1473⟩,⟨(R u106 Z2270 106),(R (R Z5839 u114 114) u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3378,Z6829,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7062,(R u65 Z30 65)⟩,⟨Z966,(R Z4624 u109 109),(R Z7828 u46 46),Z966⟩,⟨Z1813,Z5354,Z1813,Z1813⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6210,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z225,Z3833,Z7200,Z225⟩,⟨Z1125,(R Z4783 u78 78),Z1125,Z1125⟩,⟨Z1984,(R (R Z5560 u109 109) u114 114),Z1984,Z1984⟩,⟨(R u117 Z2848 117),Z6466,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z436,(R Z4042 u78 78),Z7428,Z436⟩,⟨Z1313,(R (R Z4899 u78 78) u120 120),Z1313,Z1313⟩,⟨(R u106 Z2173 106),(R Z5734 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6728 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z669,(R Z4392 u109 109),(R Z7603 u95 95),Z669⟩,⟨Z1519,Z5197,Z1519,Z1519⟩,⟨(R u79 Z2436 79),(R Z5865 u120 120),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3425,(R Z6871 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,Z7084,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4658 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z5385,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z6282 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3875,(R Z7279 u46 46),(R Z302 u15 15)⟩,⟨Z1162,(R Z4819 u78 78),Z1162,Z1162⟩,⟨Z2025,Z5580,Z2025,Z2025⟩,⟨(R u57 Z2926 57),(R Z6533 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4168 u114 114),Z7451,(R u79 Z526 79)⟩,⟨Z1340,Z5086,Z1340,Z1340⟩,⟨Z2193,(R Z5795 u109 109),Z2193,Z2193⟩,⟨(R u128 Z3200 128),Z6759,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4419,(R (R Z7682 u46 46) u47 47),(R (R u79 Z755 79) u95 95)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5231 u120 120),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2487,Z6002,Z2487,Z2487⟩,⟨Z3498,(R Z6929 u47 47),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3741,Z7123,(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z4714 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),(R (R Z5404 u114 114) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2752 117),Z6342,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3979 u78 78),(R Z7317 u47 47),(R u4 Z341 4)⟩,⟨(R Z1207 u32 32),(R (R Z4851 u78 78) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2050,(R (R Z5681 u109 109) u114 114),Z2050,Z2050⟩,⟨(R u121 Z2944 121),(R Z6578 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4226,(R Z7484 u46 46),(R u4 Z566 4)⟩,⟨(R u60 Z1410 60),Z5139,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2236,(R (R Z5817 u109 109) u114 114),Z2236,Z2236⟩,⟨Z3317,Z6787,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z843 65),(R Z4522 u109 109),(R Z7728 u46 46),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5277 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6074,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,Z6986,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3606,Z7038,(R u1 Z16 1)⟩,⟨(R Z938 u27 27),(R Z4606 u120 120),(R Z7785 u95 95),(R Z938 u27 27)⟩,⟨Z1782,(R Z5309 u120 120),Z1782,Z1782⟩,⟨Z2667,(R Z6154 u46 46),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z180 1),Z3801,Z7161,(R u1 Z180 1)⟩,⟨Z1107,(R Z4767 u78 78),Z1107,Z1107⟩,⟨Z1966,Z5537,Z1966,Z1966⟩,⟨(R u53 Z2810 53),(R Z6414 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4023 u78 78),Z7398,(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R Z4883 u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),(R Z5719 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3037 121),(R Z6678 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4298 u120 120),Z7540,(R u79 Z637 79)⟩,⟨(R Z1497 u95 95),(R Z5174 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5845,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3385,Z6842,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7066,(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z4632 u109 109),(R Z7838 u46 46),(R u4 Z978 4)⟩,⟨Z1817,(R Z5359 u120 120),Z1817,Z1817⟩,⟨(R (R Z2717 u120 120) u124 124),Z6226,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z249,Z3840,Z7213,Z249⟩,⟨Z1129,(R Z4790 u78 78),Z1129,Z1129⟩,⟨(R Z2003 u47 47),(R Z5565 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2880 u64 64),Z6474,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4046 u78 78),Z7434,(R Z462 u42 42)⟩,⟨Z1320,Z5066,Z1320,Z1320⟩,⟨(R u106 Z2177 106),(R Z5741 u114 114),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6734,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4400 u114 114),(R Z7639 u46 46),(R u79 Z733 79)⟩,⟨(R u96 Z1527 96),(R Z5202 u114 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2446 79),Z5954,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3443,(R (R Z6878 u46 46) u47 47),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,Z7089,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z4670,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R Z5390 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),Z6302,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z310,Z3879,Z7295,Z310⟩,⟨(R Z1177 u95 95),(R Z4824 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2029,Z5654,Z2029,Z2029⟩,⟨(R u121 Z2930 121),Z6545,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4182,(R Z7459 u95 95),(R u91 Z535 91)⟩,⟨(R u91 Z1376 91),Z5106,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2212 u47 47),Z5800,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3233 u64 64),Z6767,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z771,(R Z4482 u109 109),Z7691,Z771⟩,⟨(R u96 Z1644 96),Z5249,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2494 128),(R Z6018 u47 47),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3505,(R Z6942 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3760,Z7129,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z4720 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z5411,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z6361,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3986 u78 78),(R Z7339 u46 46),(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),(R (R Z4855 u78 78) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,(R Z5686 u109 109),Z2056,Z2056⟩,⟨(R u60 (R u57 Z2948 57) 60),Z6602,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z581 68),Z4246,Z7506,(R u68 Z581 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5144 u120 120),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2240,(R Z5822 u109 109),Z2240,Z2240⟩,⟨Z3337,Z6791,Z3337,Z3337⟩⟩,⟨⟨Z869,(R Z4531 u114 114),(R Z7739 u95 95),Z869⟩,⟨(R u65 Z1698 65),Z5283,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2580,(R Z6086 u46 46),Z2580,Z2580⟩,⟨Z3570,Z6995,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7047,(R u65 Z22 65)⟩,⟨(R Z943 u27 27),Z4614,(R (R Z7792 u46 46) u95 95),(R Z943 u27 27)⟩,⟨Z1790,Z5331,Z1790,Z1790⟩,⟨Z2673,Z6174,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z206 65),Z3823,(R Z7170 u47 47),(R u65 Z206 65)⟩,⟨Z1115,(R Z4773 u78 78),Z1115,Z1115⟩,⟨Z1971,(R Z5551 u109 109),Z1971,Z1971⟩,⟨(R u53 Z2820 53),Z6430,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4027 u78 78) u114 114),Z7405,(R u65 Z418 65)⟩,⟨Z1296,(R Z4888 u78 78),Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z5724,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6702 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z654,Z4309,(R Z7562 u46 46),Z654⟩,⟨Z1505,(R (R Z5179 u114 114) u120 120),Z1505,Z1505⟩,⟨(R u106 Z2385 106),Z5852,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3412,Z6846,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,Z7072,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4636 u109 109) u120 120),(R (R Z7849 u46 46) u47 47),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5366,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6250,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z257,Z3860,Z7242,Z257⟩,⟨Z1135,(R Z4794 u78 78),Z1135,Z1135⟩,⟨Z2011,Z5570,Z2011,Z2011⟩,⟨(R Z2885 u64 64),Z6493,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u106 Z476 106),Z4126,(R Z7440 u46 46),(R u106 Z476 106)⟩,⟨Z1328,Z5074,Z1328,Z1328⟩,⟨(R u106 Z2183 106),(R Z5748 u120 120),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6739 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4406 u120 120),(R Z7649 u47 47),(R u79 Z740 79)⟩,⟨Z1533,Z5207,Z1533,Z1533⟩,⟨Z2472,Z5970,Z2472,Z2472⟩,⟨Z3470,Z6891,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,Z7108,(R u4 Z144 4)⟩,⟨(R u53 Z1030 53),(R (R Z4680 u114 114) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1863 68),(R Z5395 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),(R Z6314 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3883,Z7301,(R u79 Z321 79)⟩,⟨(R Z1181 u95 95),(R (R Z4841 u78 78) u109 109),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2035,Z5662,Z2035,Z2035⟩,⟨(R u121 Z2935 121),(R Z6553 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4198,Z7468,(R u4 Z551 4)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5111 u120 120),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2216,(R Z5805 u114 114),Z2216,Z2216⟩,⟨(R u128 Z3242 128),Z6773,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4494,(R (R Z7702 u47 47) u95 95),(R (R Z781 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5257,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2498,Z6038,Z2498,Z2498⟩,⟨Z3530,(R Z6956 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3775,(R Z7134 u47 47),(R u68 Z165 68)⟩,⟨Z1087,(R Z4751 u78 78),Z1087,Z1087⟩,⟨Z1931,Z5521,Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6374,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3995 u78 78),(R Z7350 u47 47),(R u68 Z365 68)⟩,⟨Z1235,(R Z4869 u78 78),Z1235,Z1235⟩,⟨Z2065,Z5692,Z2065,Z2065⟩,⟨(R u57 Z2955 57),(R Z6618 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4258,(R Z7513 u95 95),(R u68 Z589 68)⟩,⟨Z1450,Z5158,Z1450,Z1450⟩,⟨(R u60 Z2248 60),(R (R Z5827 u109 109) u114 114),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3353,(R Z6803 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z885,Z4549,Z7754,Z885⟩,⟨Z1718,(R (R Z5288 u109 109) u120 120),Z1718,Z1718⟩,⟨Z2613,Z6106,Z2613,Z2613⟩,⟨Z3585,(R Z7013 u47 47),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40027 ok40027)

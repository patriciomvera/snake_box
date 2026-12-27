import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s31264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539301) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 138552156323916) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784583) (lf 122052435230752) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419314385) (lf 140747554947094) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1812045835) (lf 12482723847) (lf 1812045835) (lf 1812045835)) (node (lf 1080961229026328744) (lf 117654455763022) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098997070629994644) (lf 140749300523056) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16577781975) (lf 127556502716448) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295441557) (lf 819750794927980590) (lf 14295441557) (lf 14295441557)) (node (lf 12416630936) (lf 747674510601535500) (lf 12416630936) (lf 12416630936)) (node (lf 1567320846287716428) (lf 127558584156230) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3326217) (lf 8191201146618365050936) (lf 3326217) (lf 3326217))) (node (node (lf 8338730055520019054755) (lf 9371783759039157452854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 82470016073750) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 909411) (lf 7969669057857863204878) (lf 909411) (lf 909411)) (lf 3227961))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 14228062292) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 1022424878559035428) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974931) (lf 7010609507207108591638) (lf 974931) (lf 974931))) (node (node (lf 13758472331) (lf 15435874311) (lf 13758472331) (lf 13758472331)) (node (lf 837769598262853778) (lf 9371909876321398472788) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441649815) (lf 101163324899384) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 1044936279626022948) (lf 2072701) (lf 2072701))) (node (node (lf 2214797335) (lf 1035923578652573742) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486450858) (lf 127558583681036) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17114587355) (lf 17181769827) (lf 17114587355) (lf 17114587355)) (node (lf 3277077) (lf 972878680756518968) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120682653817520134) (lf 963870381587415094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 1022424877619511318) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 8191183109130111352846) (lf 1859755) (lf 1859755)) (lf 3293509))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 105015240155307) (lf 15435874404) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430150867) (lf 1022418281623388198) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 846777889042399258) (lf 2056371) (lf 2056371))) (node (node (lf 3288473615) (lf 1144034161046044762) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 1144034160576069722) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691760790363645214744) (lf 124807186972732) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902398014) (lf 1153024869840420902) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707979) (lf 981886979388424244) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216672815) (lf 1022431474152505358) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 999876089398689804) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 1153043563014766652) (lf 3277089) (lf 3277089))) (node (node (lf 3825541159) (lf 12482887738) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 103360737280026) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 127553281146900) (lf 16175177933) (lf 16175177933)) (lf 3342673))) (node (node (node (lf 598041) (lf 1144008871808172039) (lf 598041) (lf 598041)) (node (lf 8781505959783715618958) (lf 7896161338824648720460) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 855780692867924016) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549845) (lf 828759092217905184) (lf 16980549845) (lf 16980549845))) (node (node (lf 1812111379) (lf 112161729380396) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 138001863434308) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 1022425980218163268) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249050865) (lf 1153029268558086192) (lf 17249050865) (lf 17249050865))) (node (node (lf 14899396750) (lf 1144026463994478644) (lf 14899396750) (lf 14899396750)) (node (lf 13356277955) (lf 1022413882368851988) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 7305739392490930634764) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522861) (lf 1153040265822011472) (lf 3522861) (lf 3522861))) (node (node (lf 3154485291) (lf 981886980059775034) (lf 3154485291) (lf 3154485291)) (node (lf 51132458639373) (lf 124805710135328) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 1153029266679037972) (lf 17114734831) (lf 17114734831)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 90673421238059478307651620) (lf 14630469710) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435743043599) (lf 17180680224) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464107210014928) (lf 1044931880639922198) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13624254603) (lf 13691314252) (lf 13624254603) (lf 13624254603)) (node (lf 1080961228892078224) (lf 1035947767908483150) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 1130506872911527992) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528440164409) (lf 114355383959584) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10256777027746147745798) (lf 11677581358) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399003) (lf 1022418279878557708) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451415) (lf 127558584238160) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 1044939579503132728) (lf 3260685) (lf 3260685))) (node (node (lf 88253503491431971867082756) (lf 117659958689846) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 738672808904917014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 828740400520101902) (lf 811083) (lf 811083)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 14362116182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948557) (lf 972867686110003236) (lf 16174948557) (lf 16174948557)) (node (lf 111830139851395718072385586) (lf 1153030366324899862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046280383705464964) (lf 1106040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286613) (lf 1135023662652391508) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 127558584041528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020088513050675216444) (lf 1153030367264423972) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825410069) (lf 963865985822670894) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860085) (lf 1022399588314824718) (lf 68723570860085) (lf 68723570860085)) (node (lf 17248805073) (lf 1152999579327774732) (lf 17248805073) (lf 17248805073)) (node (lf 3211543) (lf 999900278654992440) (lf 3211543) (lf 3211543))) (node (node (lf 100617059360931) (lf 8486466144289054965814) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286981) (lf 972859989528608790) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 855762000700489742) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 131403519221927) (lf 17046683748) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 882796793074057254) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 101161244229658) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 1144040758115811430) (lf 5435957261) (lf 5435957261)) (node (lf 93696104703966975552176150) (lf 9372081016405773746266) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384981) (lf 127558584074300) (lf 14564384981) (lf 14564384981)) (node (lf 141304358953183) (lf 1153030367398641702) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1270064576834265098) (lf 14227767348) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 140200551866551) (lf 127552879091726) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134604257418382426148) (lf 7674584201973245181964) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227941) (lf 1153030369411907652) (lf 3227941) (lf 3227941))) (node (node (lf 11342766245) (lf 12483067962) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 124807723647002) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 7231862348601457147924) (lf 15906480301) (lf 15906480301)) (lf 3408215))) (node (node (node (lf 1253511) (lf 1035923580867362862) (lf 1253511) (lf 1253511)) (node (lf 62125695672361) (lf 954875279242330188) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 891809489886953520) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147495) (lf 846777889042399264) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 119858310889516) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 639588119544446988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584816600607743361050) (lf 107758784053316) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227907) (lf 1153035865627951152) (lf 3227907) (lf 3227907))) (node (node (lf 158331889188880) (lf 1144030862041055284) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161600707) (lf 1022420479438716948) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 1153022669072302092) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211569) (lf 140753059315792) (lf 3211569) (lf 3211569))) (node (node (lf 3959775267) (lf 102262635266106) (lf 3959775267) (lf 3959775267)) (node (lf 114912724082885) (lf 124806918242336) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718383) (lf 127553281687572) (lf 17114718383) (lf 17114718383)) (lf 3342685)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 103915728511147) (lf 983118) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644899552838074382) (lf 792723701014855716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464106941382832) (lf 7231952421693516349462) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1155085) (lf 14228185172) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 8053882958) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470487) (lf 891813887933464632) (lf 52232641470487) (lf 52232641470487)) (node (lf 1024123) (lf 140751984590880) (lf 1024123) (lf 1024123))) (node (node (lf 14429659287) (lf 11677761582) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 1022424876948422668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1576329145188302926) (lf 127557845147736) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3211535) (lf 1153029269094957112) (lf 3211535) (lf 3211535))) (node (node (lf 92370051022980) (lf 131953610063926) (lf 92370051022980) (lf 92370051022980)) (node (lf 127008023060679) (lf 1022413882503069718) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941731) (lf 747675609643401230) (lf 1941731) (lf 1941731)) (lf 3309887))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 1022439172210409508) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 101158828113946) (lf 2007251) (lf 2007251))) (node (node (lf 9961593105863934074886) (lf 17046683653) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025198314593337364) (lf 117655798054998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 882808887701962812) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975724) (lf 792724800056721446) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5973155865) (lf 1135002771931463726) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021037) (lf 738668410858405902) (lf 139100906021037) (lf 139100906021037)) (node (lf 17181688024) (lf 76967961640972) (lf 17181688024) (lf 17181688024)) (node (lf 3326231) (lf 140753059119160) (lf 3326231) (lf 3326231))) (node (node (lf 6715398561535624495238) (lf 981884782378696758) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270279) (lf 127558583762966) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 1153030365788028942) (lf 7584194605) (lf 7584194605)) (lf 3490125))) (node (node (node (lf 335879) (lf 3408255) (lf 335879) (lf 335879)) (node (lf 96218744414351) (lf 139653412798566) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 972868785621631014) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 140750105313306) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731956877) (lf 1144052852273938439) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091735) (lf 137998239555598) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368537) (lf 1022424880303865918) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099734106334) (lf 1153022671488221232) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1540244) (lf 15435874356) (lf 1540244) (lf 1540244)) (node (lf 12819292335) (lf 124804502077460) (lf 12819292335) (lf 12819292335)) (node (lf 13208400242012121219110) (lf 7231916387398939181068) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162407) (lf 1153040265016705092) (lf 3162407) (lf 3162407))) (node (node (lf 11879653541) (lf 138550948364346) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 6644531226) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 7674674278363839266836) (lf 7584211023) (lf 7584211023)) (lf 3178841))) (node (node (node (lf 1384593) (lf 1105972) (lf 1384593) (lf 1384593)) (node (lf 11216124826914795094032) (lf 1035940071327170636) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134704738771141) (lf 1022435874480783408) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800663) (lf 936849882931986464) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 11543707692) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 675616916563476492) (lf 31339772813353) (lf 31339772813353)) (node (lf 137453853434058) (lf 127556502970436) (lf 137453853434058) (lf 137453853434058)) (node (lf 3416479) (lf 1153043562209460272) (lf 3416479) (lf 3416479))) (node (node (lf 158331889188880) (lf 131948912345140) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042086981) (lf 1022425976996937748) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541313192) (lf 1153029266142167052) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375413) (lf 140752387293276) (lf 3375413) (lf 3375413))) (node (node (lf 11611234443) (lf 1144016568390189114) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 108858295500832) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510795824) (lf 828744798566563862) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3277151)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 119860995244116) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 846766896543399972) (lf 62127843434513) (lf 62127843434513)) (node (lf 958547) (lf 828744800982728726) (lf 958547) (lf 958547))) (node (node (lf 81000834017446539126980612) (lf 14630469639) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 139646433427534) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038389123694614) (lf 972878681226281016) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 140752387293216) (lf 2072827) (lf 2072827))) (node (node (lf 14429905047) (lf 138550143057966) (lf 14429905047) (lf 14429905047)) (node (lf 105016045559987) (lf 972854491970469900) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827035) (lf 15571116124) (lf 1827035) (lf 1827035)) (node (lf 3326223) (lf 936849883737489464) (lf 3326223) (lf 3326223))) (node (node (lf 30239724199971) (lf 918834384776822838) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466154191170060422) (lf 1022420479572934678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 1153018271159943182) (lf 1958115) (lf 1958115)) (lf 3178821))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 25841409253391) (lf 131956025983066) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107603027) (lf 140752723410980) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 936838887815544858) (lf 2023635) (lf 2023635))) (node (node (lf 783705509597364358) (lf 954875276826345479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772796967) (lf 9372081014206750490710) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 1022431477239513148) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 7674674288259443916838) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 1144014369366392884) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 828740403405979662) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 882782497342226444) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 1153035866433257532) (lf 3277083) (lf 3277083))) (node (node (lf 8486322024707295297670) (lf 9372026953419035902006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 91266109194266) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 1153043559927758862) (lf 8389501005) (lf 8389501005)) (lf 3178833))) (node (node (node (lf 204817) (lf 3539327) (lf 204817) (lf 204817)) (node (lf 7010555477762724118670) (lf 16912449656) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369429) (lf 127558583894054) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566517) (lf 17180622874) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026940557) (lf 100067101294636) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 137999850168358) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189259) (lf 1022435875420307518) (lf 52233044189259) (lf 52233044189259)) (node (lf 9408965512754617893054) (lf 7674728336952530599984) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966513807) (lf 17046683700) (lf 14966513807) (lf 14966513807)) (node (lf 1144019321196298414) (lf 1022407285298987028) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108608413863) (lf 1153018271025725452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 1153040265150922822) (lf 3309863) (lf 3309863))) (node (node (lf 15637815465) (lf 102262635085882) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140421) (lf 17180680218) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735119) (lf 1044936278552281108) (lf 8523735119) (lf 8523735119)) (lf 3359067))) (node (node (node (lf 1646761) (lf 963870384875814966) (lf 1646761) (lf 1646761)) (node (lf 132503030849681) (lf 1135019264605880396) (lf 132503030849681) (lf 132503030849681)) (node (lf 1098997070630109380) (lf 127555160793136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986667575) (lf 127555697311776) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 981879282807193644) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 76972457984012) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605909) (lf 108858295681094) (lf 68725718605909) (lf 68725718605909)) (node (lf 3211529) (lf 7305757431078695960632) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 102266795671606) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 124804502618132) (lf 117111747289283) (lf 117111747289283)) (node (lf 893027) (lf 1153043559793541132) (lf 893027) (lf 893027)) (lf 3408183)) (node (node (lf 12550758563) (lf 119860458373196) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697804) (lf 118753900298272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191877809) (lf 891795194289324054) (lf 132507191877809) (lf 132507191877809)) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 139651667968076) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 124809468690464) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419314353) (lf 6936723451720333836310) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812062219) (lf 12483354682) (lf 1812062219) (lf 1812062219)) (node (lf 8855234388183685070992) (lf 1080981565829988430) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1761367) (lf 140754334122032) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 140750642249760) (lf 16577781943) (lf 16577781943))) (node (node (lf 954846693886673028) (lf 102266258800686) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717040758936) (lf 792710506875322380) (lf 101717040758936) (lf 101717040758936)) (node (lf 1567320846287667276) (lf 140750776721478) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3178765) (lf 1153024871048380472) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 954875284611965060) (lf 124804636295190) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1007727) (lf 1153003977508569102) (lf 1007727) (lf 1007727)) (lf 3277113))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 138552693194836) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716465226405969936) (lf 891802892817186852) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974899) (lf 1153024868766679062) (lf 974899) (lf 974899))) (node (node (lf 11611021453) (lf 15436144742) (lf 11611021453) (lf 11611021453)) (node (lf 31339638579237) (lf 9371927890719907987540) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 999900278990553144) (lf 135804250415255) (lf 135804250415255)) (node (lf 68726792364093) (lf 1153024869706203172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3825410071) (lf 95665565319214) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078634) (lf 666610816820346894) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114587351) (lf 17181769955) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 8191327247407931654200) (lf 3293461) (lf 3293461))) (node (node (lf 88859811120685952419553286) (lf 981884780365332534) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 891795196235792406) (lf 5436416071) (lf 5436416071)) (node (lf 2056363) (lf 1044936278149627918) (lf 2056363) (lf 2056363)) (lf 3342661))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 16107044964) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698586323) (lf 846767996055027750) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 855785088431357978) (lf 1859795) (lf 1859795))) (node (node (lf 5435957263) (lf 126452897726564) (lf 5435957263) (lf 5435957263)) (node (lf 34638307581975) (lf 1035947769116541018) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601495457816) (lf 999902478013808700) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 14093884496544365527102) (lf 855775194840023078) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1270046982567772170) (lf 1144016568389681204) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1432179320012849198) (lf 972855591482097678) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1859747) (lf 127552744325132) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 140753059151932) (lf 3326241) (lf 3326241))) (node (node (lf 3288670245) (lf 116560715481146) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 124807186710554) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 828743699054985236) (lf 16175177901) (lf 16175177901)) (lf 3424597))) (node (node (node (lf 598057) (lf 11677319173) (lf 598057) (lf 598057)) (node (lf 8781505959233624260750) (lf 954875277900152908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 1022421580829409328) (lf 51132995510293) (lf 51132995510293)) (node (lf 16913440980) (lf 936845484885409824) (lf 16913440980) (lf 16913440980))) (node (node (lf 1812127763) (lf 11543363628) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 138003205611608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033349713947) (lf 1022431477776384068) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304291885296) (lf 1153030368069730352) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 14899724438) (lf 138546787237940) (lf 14899724438) (lf 14899724438)) (node (lf 13624713411) (lf 828743701940862996) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 7674674273965792755724) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359023) (lf 127557308219472) (lf 3359023) (lf 3359023))) (node (node (lf 3020251171) (lf 8855419042361449857082) (lf 3020251171) (lf 3020251171)) (node (lf 100344827939109294114947140) (lf 96763667415072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 1153030366190682132) (lf 16175194287) (lf 16175194287)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3359083) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651596) (lf 819278) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 17181728800) (lf 52232104501263) (lf 52232104501263)) (node (lf 9445818464107210014896) (lf 1153018271696814102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11476787339) (lf 1105998) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1080983764853276750) (lf 1466419) (lf 1466419)) (node (lf 65427317923927) (lf 1022421581366280248) (lf 65427317923927) (lf 65427317923927)) (node (lf 1693419988264583256) (lf 999913472794427424) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84023517546404981246148614) (lf 116559910174766) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064422427) (lf 846753702403866636) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825364451407) (lf 118753900331096) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293453) (lf 7969876246530466807864) (lf 3293453) (lf 3293453))) (node (node (lf 88255274378863047984037892) (lf 119858981978166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1022407285433204758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 127552878542862) (lf 811051) (lf 811051)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 126458199326806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432081) (lf 1022435873675477028) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 7969930271034297679894) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 16912449541) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8855419057754612645974) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 140749837197368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020088513050138345532) (lf 1044949473765752868) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972893717) (lf 8855419035764380090414) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 78071969562638) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248755921) (lf 675616912067182604) (lf 17248755921) (lf 17248755921)) (node (lf 3227927) (lf 127555697606712) (lf 3227927) (lf 3227927))) (node (node (lf 127005338427555) (lf 963870383869182006) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 1022435872735952918) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 1153025967741452302) (lf 7584194661) (lf 7584194661)) (lf 3342663))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 131956831289446) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 1022424878693253158) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 999900278654697498) (lf 2007157) (lf 2007157))) (node (node (lf 3288604689) (lf 1144046255204073479) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730988573316399126) (lf 1135033558256894052) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 140750105632828) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953151) (lf 1153035864956862502) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12684796045) (lf 14362001460) (lf 12684796045) (lf 12684796045)) (node (lf 12819325103) (lf 127558583697422) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 7674593209172499939340) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 1044949475913236548) (lf 3260709) (lf 3260709))) (node (node (lf 11879653543) (lf 126456320278586) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 124807857881114) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 6789149498030877360148) (lf 1957999) (lf 1957999)) (lf 3424599))) (node (node (node (lf 1384583) (lf 1144009971790233646) (lf 1384583) (lf 1384583)) (node (lf 62125695672337) (lf 9298113888429124780108) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530437) (lf 1022425978875985968) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 855785088431357984) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 11543543852) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1022395190134030348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 124807723843652) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 1044953872617635888) (lf 3260675) (lf 3260675))) (node (node (lf 158331889188880) (lf 117655797940276) (lf 158331889188880) (lf 158331889188880)) (node (lf 8338874188302428700867) (lf 882786897469407252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131957033582792) (lf 1153024868095590412) (lf 131957033582792) (lf 131957033582792)) (node (lf 3244337) (lf 999917870841036888) (lf 3244337) (lf 3244337))) (node (node (lf 11745468587) (lf 1144016568390025274) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 103360737280032) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 140747421220884) (lf 1974385) (lf 1974385)) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460059301) (lf 16912449614) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1022413883442593828) (lf 1712209) (lf 1712209)) (node (lf 9445818463007429755056) (lf 7305739397988488773654) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 42334217707533) (lf 14362001413) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959873587) (lf 139646433263694) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1022425979412856888) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 15570010144) (lf 1040507) (lf 1040507))) (node (node (lf 12282159251) (lf 126455514972206) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 891789698677653516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1576329145188270158) (lf 127558584303704) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3244303) (lf 7969885253729721565240) (lf 3244303) (lf 3244303))) (node (node (lf 94569074278532) (lf 12214796342) (lf 94569074278532) (lf 94569074278532)) (node (lf 127008023044291) (lf 828744801452490774) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 1153012773601722382) (lf 2056429) (lf 2056429)) (lf 3350935))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (node (lf 34637904994343) (lf 139652339056726) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080978823225868432) (lf 127554355486756) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007219) (lf 107756703186970) (lf 2007219) (lf 2007219))) (node (node (lf 9731956875) (lf 17046741118) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025196665124454420) (lf 1144031961552814166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 1022424880169648188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 1044931881713664038) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268893333) (lf 12214255668) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 747675610113163278) (lf 16980091067) (lf 16980091067)) (node (lf 17181688016) (lf 127552744275980) (lf 17181688016) (lf 17181688016)) (node (lf 3162395) (lf 1153025970828460092) (lf 3162395) (lf 3162395))) (node (node (lf 8486285992611741450374) (lf 1144014369366769718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 6644039706) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 1153035863346249742) (lf 8389501029) (lf 8389501029)) (lf 3440975))) (node (node (node (lf 139269) (lf 3441023) (lf 139269) (lf 139269)) (node (lf 105015105904783) (lf 16107110512) (lf 105015105904783) (lf 105015105904783)) (node (lf 1744981) (lf 1022435873809694758) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 127556100014106) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456911) (lf 95669054717996) (lf 11879456911) (lf 11879456911)) (node (lf 101717107859607) (lf 137998642208788) (lf 101717107859607) (lf 101717107859607)) (node (lf 977398781112287384) (lf 1022425979815510078) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099734106302) (lf 1153024870511509552) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1540236) (lf 16107044916) (lf 1540236) (lf 1540236)) (node (lf 140200551833775) (lf 81370504495124) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563297027211302) (lf 7674638245168773726220) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211559) (lf 140750642446404) (lf 3211559) (lf 3211559))) (node (node (lf 12416524453) (lf 139650460008506) (lf 12416524453) (lf 12416524453)) (node (lf 981896882577490058) (lf 15234465818) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584210991) (lf 7969822183543728963604) (lf 7584210991) (lf 7584210991)) (lf 3227993))) (node (node (node (lf 1646737) (lf 138547525812276) (lf 1646737) (lf 1646737)) (node (lf 11216124826914660876304) (lf 1135019264605716556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311307415701) (lf 96763667775536) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800631) (lf 972878680487821344) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122323) (lf 138550008840236) (lf 46732801122323) (lf 46732801122323)) (node (lf 66524279136309) (lf 1022399588180606988) (lf 66524279136309) (lf 66524279136309)) (node (lf 137453652033738) (lf 127558584139844) (lf 137453652033738) (lf 137453652033738)) (node (lf 3514795) (lf 140753059053616) (lf 3514795) (lf 3514795))) (node (node (lf 158331889188880) (lf 8053882932) (lf 158331889188880) (lf 158331889188880)) (node (lf 97926090784102505085681668) (lf 1022431474555158548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110232232) (lf 1044949472155140108) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424565) (lf 17181769820) (lf 3424565) (lf 3424565))) (node (node (lf 11745452195) (lf 13690847308) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 124807857881120) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419363561) (lf 936831191234068502) (lf 141303419363561) (lf 141303419363561)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 14227898452) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 1022420480512458788) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 8191183113528157863958) (lf 958515) (lf 958515))) (node (node (lf 9887797121270128132100) (lf 14630838362) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 1144052852273938510) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748119) (lf 1022435875017654328) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 17181769760) (lf 2089211) (lf 2089211))) (node (node (lf 7896026202252887867526) (lf 139649654702126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 1022435872064864268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587351) (lf 17180680284) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 8191291218610912624696) (lf 3178773) (lf 3178773))) (node (node (lf 56628540203047) (lf 8043699250522946633782) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789254) (lf 855766399216762902) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958091) (lf 6936804512115580141582) (lf 1958091) (lf 1958091)) (lf 3195205))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 34637770711055) (lf 14630715482) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 792724800526483494) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 936839987327189018) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 138547525812302) (lf 1187857) (lf 1187857)) (node (lf 31339772796951) (lf 1035947767908565082) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426865737) (lf 972880880249536572) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826975227999) (lf 1044936279760240678) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14563877013) (lf 12482723892) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 846754801915494414) (lf 34638576148527) (lf 34638576148527)) (node (lf 811075) (lf 891789696731185164) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 1153040264479834172) (lf 3178785) (lf 3178785))) (node (node (lf 1384489) (lf 1135007169977974838) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 96763667415066) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 140753058775054) (lf 8389500973) (lf 8389500973)) (lf 3211601))) (node (node (node (lf 335889) (lf 100064618266629) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 17046683768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995625029) (lf 828759095103651888) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 127554354970656) (lf 7852564565) (lf 7852564565))) (node (node (lf 14027202705) (lf 102266124582956) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 138000521257008) (lf 100617327796375) (lf 100617327796375)) (node (lf 52233044189211) (lf 127556100317246) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304359002353) (lf 882802290162434096) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14966841495) (lf 112156897542196) (lf 14966841495) (lf 14966841495)) (node (lf 1597507) (lf 747678908648046612) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 6936804511016068513804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375405) (lf 140750776664134) (lf 3375405) (lf 3375405))) (node (node (lf 15637881001) (lf 954865382295502906) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 90166597550112) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 1153022669609173012) (lf 8523735087) (lf 8523735087)) (lf 3391835))) (node (node (node (lf 7379454317793767374980) (lf 100064618643510) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030833321) (lf 1144026463994839116) (lf 132503030833321) (lf 132503030833321)) (node (lf 972894631594852500) (lf 127558583975984) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783975) (lf 140749836845088) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645284720644) (lf 11677368366) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511025036863824265240) (lf 124803965255692) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 124807858061382) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227913) (lf 7674692312553558081592) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 837769591484006454) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 127553281744916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007725) (lf 6789068429939049660430) (lf 1007725) (lf 1007725)) (lf 3424567)) (node (node (lf 12550758539) (lf 13691027532) (lf 12550758539) (lf 12550758539)) (node (lf 1062962225558880396) (lf 124809065988128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057856721) (lf 936831191234117654) (lf 132507057856721) (lf 132507057856721)) (lf 3424613))))) (node (node (node (node (node (lf 90119) (lf 3408231) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 14227767374) (lf 33538393350157) (lf 33538393350157)) (node (lf 61029271347279) (lf 15570067488) (lf 61029271347279) (lf 61029271347279)) (node (lf 132506789224625) (lf 7305658333195195957270) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9597722763) (lf 1144016568860000314) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026328720) (lf 117655797940302) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106587207) (lf 846777891659677752) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 127556636950560) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 7896044228741662457902) (lf 1237015) (lf 1237015)) (node (lf 12416516248) (lf 1022413881831981068) (lf 12416516248) (lf 12416516248)) (node (lf 1826911) (lf 124808529150032) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 7674701319752812838968) (lf 3195149) (lf 3195149))) (node (node (lf 55528894308389) (lf 12214452278) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 82470016122902) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 140747018027022) (lf 909387) (lf 909387)) (lf 3309881))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 139652204838996) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432137) (lf 1022425978070679588) (lf 14027432137) (lf 14027432137)) (node (lf 811091) (lf 7969885235038023893014) (lf 811091) (lf 811091))) (node (node (lf 13758505101) (lf 16107044871) (lf 13758505101) (lf 13758505101)) (node (lf 31339638579221) (lf 116556286427220) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976533143) (lf 1022439173552586808) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675347548) (lf 855774095328395300) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5972893719) (lf 1135002771931119662) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 1022398488803180558) (lf 1548349) (lf 1548349)) (node (lf 14967054545) (lf 639588115048153100) (lf 14967054545) (lf 14967054545)) (node (lf 3326229) (lf 1044953873154506808) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120685952352403462) (lf 1035927976699084854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286983) (lf 1022425977131155478) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 1153022669206519822) (lf 1663147) (lf 1663147)) (lf 3162439))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 983140) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916739) (lf 855775195309785126) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 936849882931986458) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 138547525812324) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 1135026961187274842) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495359512) (lf 1022439173821022268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 115457101795695841518534718) (lf 1153025969352065062) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1270064574753816586) (lf 13690830900) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 105015911309487) (lf 78071970103310) (lf 105015911309487) (lf 105015911309487)) (node (lf 64328745918533) (lf 140746883858444) (lf 64328745918533) (lf 64328745918533)) (node (lf 3178789) (lf 140753059168318) (lf 3178789) (lf 3178789))) (node (node (lf 3825541157) (lf 117660227125306) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 104460248924186) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 972858889278324756) (lf 16980484301) (lf 16980484301)) (lf 3473749))) (node (node (node (lf 79791760605869320014184452) (lf 11677319175) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 8486457149184428113996) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 882802290632196144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 127555160375328) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 16845135964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 972885278296047684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162371) (lf 936845485690978352) (lf 3162371) (lf 3162371))) (node (node (lf 14899724430) (lf 116554944118836) (lf 14899724430) (lf 14899724430)) (node (lf 14161584323) (lf 1022418280415428628) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 8191183108030599725068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 140751447752784) (lf 3457327) (lf 3457327))) (node (node (lf 3959791659) (lf 981886981401952314) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947084) (lf 124806381305888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718439) (lf 1044949472692011028) (lf 17114718439) (lf 17114718439)) (lf 3178845)))) (node (node (node (node (lf 548875) (lf 3391851) (lf 548875) (lf 548875)) (node (lf 90673421238057828838834188) (lf 15435874382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 747687704741068836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8892402629997261095088) (lf 6936804516513626652694) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13624270987) (lf 14227767301) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 119854821228622) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 882806688678707256) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264583224) (lf 127557308121120) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10256777044238889312262) (lf 117659421818926) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638576115739) (lf 855760901658624012) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364418639) (lf 124809066020952) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 882806688208945208) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414891845003001860) (lf 12214632502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 747680008159674390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 140747018076174) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 131955757547606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579089) (lf 90166598008868) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056437) (lf 1153035863883120662) (lf 2056437) (lf 2056437))) (node (node (lf 9961448974183116652550) (lf 16912449543) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538661720085) (lf 981902374564741206) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 140749837393976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852565098911132447113276) (lf 1153035864822644772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825475609) (lf 981880384332185646) (lf 3825475609) (lf 3825475609)) (node (lf 68723570810925) (lf 78071969611790) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752388292816) (lf 6789077436038792790028) (lf 140752388292816) (lf 140752388292816)) (node (lf 3277079) (lf 140749837140024) (lf 3277079) (lf 3277079))) (node (node (lf 127005875298467) (lf 9371909859828724056118) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 124804636835862) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 1153029266276384782) (lf 8389533805) (lf 8389533805)) (lf 3375437))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 131404458762415) (lf 15436021862) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1022425978204897318) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 127555697311770) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436088337) (lf 139646433427463) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 1135033558257041510) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 140754334220348) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887615) (lf 140748629180454) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12617678988) (lf 14630469684) (lf 12617678988) (lf 12617678988)) (node (lf 140200551866543) (lf 675621314609987604) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 1044926382410612748) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 1153035866970128452) (lf 3309861) (lf 3309861))) (node (node (lf 12416524455) (lf 131953878499386) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 124808529051674) (lf 13758980235) (lf 13758980235)) (node (lf 7584211047) (lf 1153018271562596372) (lf 7584211047) (lf 7584211047)) (lf 3473751))) (node (node (node (lf 1646727) (lf 425989) (lf 1646727) (lf 1646727)) (node (lf 11215841098488869093392) (lf 9371900864724097204300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530389) (lf 1022431476434206768) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 882806686598234144) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 126455380754476) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 666609717308719116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 999906876060319812) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293443) (lf 1153040263674527792) (lf 3293443) (lf 3293443))) (node (node (lf 19327623192) (lf 1135024762163740724) (lf 19327623192) (lf 19327623192)) (node (lf 1613893) (lf 1022424877485293588) (lf 1613893) (lf 1613893)) (node (lf 131957033582760) (lf 1044939576550342668) (lf 131957033582760) (lf 131957033582760)) (node (lf 3260721) (lf 127557845090392) (lf 3260721) (lf 3260721))) (node (node (lf 11611234467) (lf 9372026955618059157562) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 107758783856672) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657386792662171728) (lf 1044957169273520148) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3211615)))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 1138821) (lf 1138821)) (node (lf 103915460059277) (lf 17046683726) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 828752498033885220) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 7674674279463350894614) (lf 974965) (lf 974965))) (node (node (lf 9887652990688889487364) (lf 14362001415) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405347) (lf 126451891093582) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151174) (lf 936849884207251512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 17180622880) (lf 1007707) (lf 1007707))) (node (node (lf 14429642899) (lf 131953073193006) (lf 14429642899) (lf 14429642899)) (node (lf 94905178115550791936065562) (lf 1022425976460066828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070935) (lf 140751984681048) (lf 14967070935) (lf 14967070935)) (node (lf 3260687) (lf 8191246182614638837816) (lf 3260687) (lf 3260687))) (node (node (lf 94569275629700) (lf 138550679928886) (lf 94569275629700) (lf 94569275629700)) (node (lf 963880284776317062) (lf 1022418280549646358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941707) (lf 7674638246268285353998) (lf 1941707) (lf 1941707)) (lf 3547567))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 14630551642) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 127558583877668) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 114354578259994) (lf 2056439) (lf 2056439))) (node (node (lf 11745239183) (lf 17046683655) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593222676) (lf 9372026971011221946454) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 891816086956720188) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 1153018272770555942) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12416393367) (lf 963870381587218484) (lf 12416393367) (lf 12416393367)) (node (lf 16980091053) (lf 792711606386950158) (lf 16980091053) (lf 16980091053)) (node (lf 17181638864) (lf 792710503452639244) (lf 17181638864) (lf 17181638864)) (node (lf 3195163) (lf 1153029269363392572) (lf 3195163) (lf 3195163))) (node (node (lf 8486322021408760414342) (lf 8855473083357955145782) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 15233974298) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 1153040261392826382) (lf 7315693645) (lf 7315693645)) (lf 3457359))) (node (node (node (lf 335877) (lf 3473791) (lf 335877) (lf 335877)) (node (lf 105015105872015) (lf 138554572243056) (lf 105015105872015) (lf 105015105872015)) (node (lf 51133264076883) (lf 124805710577702) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389566565) (lf 127556502716442) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 11543150636) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 16845135904) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 1022431477373730878) (lf 1794139) (lf 1794139)) (node (lf 9445881521099733975230) (lf 855780692398161968) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12617678988) (lf 983092) (lf 12617678988) (lf 12617678988)) (node (lf 17114325175) (lf 124804502126612) (lf 17114325175) (lf 17114325175)) (node (lf 131407277777095) (lf 792710506405560332) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227943) (lf 1044949476047454278) (lf 3227943) (lf 3227943))) (node (node (lf 15637749925) (lf 9371864826031473524794) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 15570067482) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 828743701471100948) (lf 8523735143) (lf 8523735143)) (lf 3277145))) (node (node (node (lf 1384601) (lf 139646903238708) (lf 1384601) (lf 1384601)) (node (lf 132503030849709) (lf 1144026463994675276) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704738771093) (lf 124806381666352) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986798679) (lf 101161244229664) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836929063844724740) (lf 139649520484396) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136297) (lf 76972457934860) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967331868874) (lf 140752723673156) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3383707) (lf 7010609525898806263864) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 139646433263668) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 972858890016981012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131957033337000) (lf 1153035863212032012) (lf 131957033337000) (lf 131957033337000)) (lf 3473717)) (node (node (lf 12550791339) (lf 116561923440716) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697860) (lf 114355853721632) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192074449) (lf 747680004065984534) (lf 132507192074449) (lf 132507192074449)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 126458065109076) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418129) (lf 855774095798157348) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007735) (lf 1044936278686498838) (lf 1007735) (lf 1007735))) (node (node (lf 9887797121270329483268) (lf 1106020) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550824099) (lf 8043744303011894837332) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 101161714286648) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056411) (lf 1044931881579446308) (lf 2056411) (lf 2056411))) (node (node (lf 1253401) (lf 963865983540903982) (lf 1253401) (lf 1253401)) (node (lf 1126004373065261234) (lf 999876089734742028) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1827031) (lf 17181728860) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 1044949475107930168) (lf 3195157) (lf 3195157))) (node (node (lf 88858040197222780681601030) (lf 918834387595395126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 1022421579084578838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 7674674275065304383502) (lf 1958059) (lf 1958059)) (lf 3227973))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 138553095848026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839151171) (lf 1022413883576811558) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 882802288551657498) (lf 2056419) (lf 2056419))) (node (node (lf 1140973581) (lf 1135024762902249558) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930791) (lf 1080983764853358682) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865689) (lf 1022435875286089788) (lf 66526426865689) (lf 66526426865689)) (node (lf 14093884496544902529118) (lf 1153022670817132582) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139161) (lf 954865381221548084) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 882783598934523918) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 936825693675978764) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 127555966042172) (lf 3211553) (lf 3211553))) (node (node (lf 2751782949) (lf 1144014369366933558) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 124806381305882) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 675621310113693716) (lf 7315497005) (lf 7315497005)) (lf 3244369))) (node (node (node (lf 598033) (lf 11543830572) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 139654889193596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076869) (lf 846773493613166640) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564533) (lf 828753594659684384) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 7822257251347178405932) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 138001058127928) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398278171) (lf 127558584090686) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249067261) (lf 8191237171017337569328) (lf 17249067261) (lf 17249067261))) (node (node (lf 14966841487) (lf 1035940071326974004) (lf 14966841487) (lf 14966841487)) (node (lf 4765294659) (lf 1022408384810631188) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 7010591487311040937996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 1153043563685855302) (lf 3440941) (lf 3440941))) (node (node (lf 8560118009301034123428) (lf 963872582892437562) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59929625501773) (lf 124805575901216) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449731119) (lf 1153024868632461332) (lf 7449731119) (lf 7449731119)) (lf 3440987))) (node (node (node (lf 1138699) (lf 1035927978913873974) (lf 1138699) (lf 1138699)) (node (lf 132503030833297) (lf 981901273039798350) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109332) (lf 140749300326448) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783959) (lf 140750105313312) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108257235091) (lf 963865983540690990) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717040758936) (lf 738667311346778124) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725718556749) (lf 1022439174492110918) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260681) (lf 7969840217733447778360) (lf 3260681) (lf 3260681))) (node (node (lf 11476983971) (lf 8043618185729653817398) (lf 11476983971) (lf 11476983971)) (node (lf 918844288368394372) (lf 127558583746580) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893003) (lf 1044916486940033038) (lf 893003) (lf 893003)) (lf 3473719)) (node (node (lf 1417261) (lf 131955086458956) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 6644531232) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419347153) (lf 972859988789952534) (lf 141303419347153) (lf 141303419347153)) (lf 3457381))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 14362001486) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784527) (lf 15571116064) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419117745) (lf 7231916392896497319958) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11476770955) (lf 13690830855) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026295952) (lf 1135024762163740750) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587159) (lf 1022420481854636088) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144050110474928310) (lf 140750776483872) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10256632912558071889926) (lf 112161863598126) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1531963) (lf 828739303894351884) (lf 1531963) (lf 1531963)) (node (lf 52232909938767) (lf 1022439175163199568) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244301) (lf 855785090444673080) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 116560447045686) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 124804636344342) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 792711602964267022) (lf 909355) (lf 909355)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 119861129461846) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178579145) (lf 1022431475628900388) (lf 132505178579145) (lf 132505178579145)) (node (lf 811059) (lf 1044943975268007958) (lf 811059) (lf 811059))) (node (node (lf 13758734477) (lf 16107233392) (lf 13758734477) (lf 13758734477)) (node (lf 33538930286629) (lf 9372026969911710318676) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 127555697664056) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347516) (lf 882795693092667428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214797333) (lf 1144009971320078382) (lf 2214797333) (lf 2214797333)) (node (lf 33539064504365) (lf 675618016075104270) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248805081) (lf 6493893502061884063756) (lf 17248805081) (lf 17248805081)) (node (lf 3162391) (lf 1153040264211398712) (lf 3162391) (lf 3162391))) (node (node (lf 100617059377319) (lf 100063611830326) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416069) (lf 1022431474689376278) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1153024868229808142) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3211591))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 16912449636) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 1022421580158320678) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 972878680487821338) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1135033558995271782) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 1144034160576233562) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601361141784) (lf 127555966099516) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 141304358953199) (lf 1044943976341749798) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1270064576834265106) (lf 639028) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12819325111) (lf 124804099964942) (lf 12819325111) (lf 12819325111)) (node (lf 13134604257418382426180) (lf 7231862344203410636812) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195173) (lf 1044943978355015748) (lf 3195173) (lf 3195173))) (node (node (lf 3825606697) (lf 119859250413626) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 107758783856666) (lf 6107553867) (lf 6107553867)) (node (lf 16980484269) (lf 127553281196052) (lf 16980484269) (lf 16980484269)) (lf 3490133))) (node (node (node (lf 1187975) (lf 11678048302) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 8855392030659290234956) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632852) (lf 1022424879364341808) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 140749299908640) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 16846225507) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 1022435875822960708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 1044949474571059248) (lf 3195139) (lf 3195139))) (node (node (lf 122058542596238) (lf 116556286296116) (lf 122058542596238) (lf 122058542596238)) (node (lf 13624729795) (lf 846758100450377748) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404873) (lf 1044936278015410188) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178801) (lf 1153043564356943952) (lf 3178801) (lf 3178801))) (node (node (lf 3959808043) (lf 9298140900131284402234) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 101161713991712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911023) (lf 1153040261795479572) (lf 16040911023) (lf 16040911023)) (lf 3244381)))) (node (node (node (node (lf 286739) (lf 3441003) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 16107044942) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1022408385884373028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107209818288) (lf 7010591492808599076886) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 909820592747806859) (lf 14227767303) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3959857203) (lf 1135026961187029070) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1022424879901212728) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466033208) (lf 140751447654432) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12282175639) (lf 119858445107246) (lf 12282175639) (lf 12282175639)) (node (lf 34638576050203) (lf 882782499422896140) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102422495310) (lf 999917871176597592) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3162383) (lf 1044942878038065208) (lf 3162383) (lf 3162383))) (node (node (lf 774711505958748292) (lf 126456051843126) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768159698950) (lf 792716004433461270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958125) (lf 1153011674090078222) (lf 1958125) (lf 1958125)) (lf 3522875))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 8707709974640019669132) (lf 14362280022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948553) (lf 124805576359972) (lf 16174948553) (lf 16174948553)) (node (lf 2007267) (lf 140747555438614) (lf 2007267) (lf 2007267))) (node (node (lf 9961593089371192508422) (lf 16912539772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025198314593337380) (lf 9298140915524447191126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 855787289937690684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224653501) (lf 140753058955300) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972959257) (lf 9298140893534214635566) (lf 5972959257) (lf 5972959257)) (node (lf 12685107373) (lf 124804099473422) (lf 12685107373) (lf 12685107373)) (node (lf 14899937488) (lf 7674521151578461880332) (lf 14899937488) (lf 14899937488)) (node (lf 3293463) (lf 1153043562746331192) (lf 3293463) (lf 3293463))) (node (node (lf 127005875364007) (lf 981884781036519478) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 127553415962646) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 1044943974731137038) (lf 7584194637) (lf 7584194637)) (lf 3457357))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 131403519221903) (lf 138553901154406) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569923) (lf 1022431475763118118) (lf 14698569923) (lf 14698569923)) (node (lf 8121131109) (lf 140749836845082) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436219409) (lf 1144052852743716988) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 137998105337868) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 882809987213590590) (lf 14564368585) (lf 14564368585)) (node (lf 141304358756543) (lf 1044936280431329328) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1212556) (lf 819252) (lf 1212556) (lf 1212556)) (node (lf 17114325179) (lf 81370504445972) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219142) (lf 6789194529629104635916) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3326245) (lf 1044953873959813188) (lf 3326245) (lf 3326245))) (node (node (lf 15637749927) (lf 12483231802) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 118753900298266) (lf 14698504387) (lf 14698504387)) (node (lf 8523751535) (lf 7231952420594004721684) (lf 8523751535) (lf 8523751535)) (lf 3490135))) (node (node (node (lf 1253521) (lf 425991) (lf 1253521) (lf 1253521)) (node (lf 11216124826914795126800) (lf 981896877006602316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 972874283179769904) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 891813885987192864) (lf 8523800679) (lf 8523800679))) (node (node (lf 945853788350218387) (lf 131952938975276) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1515577) (lf 1022398488668962828) (lf 1515577) (lf 1515577)) (node (lf 137453853434066) (lf 1022439174357893188) (lf 137453853434066) (lf 137453853434066)) (node (lf 3326211) (lf 140749300269104) (lf 3326211) (lf 3326211))) (node (node (lf 19327623184) (lf 1144031961552699444) (lf 19327623184) (lf 19327623184)) (node (lf 55530505183301) (lf 891794096724164628) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080992019110232232) (lf 1044942875085275148) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309873) (lf 140751984623704) (lf 3309873) (lf 3309873))) (node (node (lf 12550774955) (lf 1135009369001230394) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 124807723647008) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662171696) (lf 140753058824212) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 117661971955796) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434569) (lf 1022418281489170468) (lf 62127843434569) (lf 62127843434569)) (node (lf 958563) (lf 7969822184643240591382) (lf 958563) (lf 958563))) (node (node (lf 9887797105876965343236) (lf 14362402902) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550856883) (lf 1144046255204073550) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 1022431476971077688) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 127558247759904) (lf 1007675) (lf 1007675))) (node (node (lf 118209782145171) (lf 11677925422) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124557991190806554) (lf 1022431474018287628) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587355) (lf 124809468690524) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 1153030368606601272) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 846759199962005526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 792711605917188110) (lf 1941675) (lf 1941675)) (lf 3490115))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 34637904994319) (lf 126458467762266) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 140748495020068) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 15569518618) (lf 2023651) (lf 2023651))) (node (node (lf 11745222795) (lf 17046757502) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 1144031961552978006) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 936852083230507068) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139548161054703804) (lf 6936804525309719674918) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563877015) (lf 981884780365135924) (lf 14563877015) (lf 14563877015)) (node (lf 138551150198956) (lf 1022413881966198798) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 828739301008474124) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 1153030368875036732) (lf 3244315) (lf 3244315))) (node (node (lf 8486322024707362447494) (lf 1035927977907241014) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270277) (lf 90166597550106) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 140747018567694) (lf 7315693613) (lf 7315693613)) (lf 3490127))) (node (node (node (lf 598021) (lf 3506559) (lf 598021) (lf 598021)) (node (lf 131404458745999) (lf 139654083887216) (lf 131404458745999) (lf 131404458745999)) (node (lf 48933972369477) (lf 127554489704486) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 127557308121114) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456909) (lf 918828887084269612) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 137999715950628) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189267) (lf 972881979761164350) (lf 52233044189267) (lf 52233044189267)) (node (lf 9445881521099197104318) (lf 1153025970023153712) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819030159) (lf 16912449588) (lf 12819030159) (lf 12819030159)) (node (lf 17114325167) (lf 738671709393289236) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 1044931879968833548) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260711) (lf 1153035867104346182) (lf 3260711) (lf 3260711))) (node (node (lf 12416589993) (lf 963872580610670650) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140427) (lf 15571116058) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449927759) (lf 8191183112428646236180) (lf 7449927759) (lf 7449927759)) (lf 3342681))) (node (node (node (lf 1646745) (lf 12214919222) (lf 1646745) (lf 1646745)) (node (lf 132503030849705) (lf 9372026965513663807564) (lf 132503030849705) (lf 132503030849705)) (node (lf 134704470204565) (lf 1022439173015715888) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798647) (lf 999900278654697504) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 954857684640317484) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 124803965206540) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294605) (lf 1022431477910601798) (lf 51133398294605) (lf 51133398294605)) (node (lf 3178761) (lf 7231970454783723536440) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1135033558256894004) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1022435872601735188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 140746884349964) (lf 909421) (lf 909421)) (lf 3522869)) (node (node (lf 11745452171) (lf 117661435084876) (lf 11745452171) (lf 11745452171)) (node (lf 936861435992506508) (lf 124808529051680) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363537) (lf 828744798566613014) (lf 141303419363537) (lf 141303419363537)) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 131955623329876) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396576851988690042896) (lf 882795693562429476) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 1153022669743390742) (lf 974947) (lf 974947))) (node (node (lf 11610988683) (lf 15435874309) (lf 11610988683) (lf 11610988683)) (node (lf 12550824083) (lf 9298122900026426048596) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 124806918537272) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056379) (lf 1153018272636338212) (lf 2056379) (lf 2056379))) (node (node (lf 1677910037) (lf 981880382318821422) (lf 1677910037) (lf 1677910037)) (node (lf 1126004373065261226) (lf 127552744873996) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2089183) (lf 127558584352862) (lf 2089183) (lf 2089183)) (node (lf 3227925) (lf 1153035866164822072) (lf 3227925) (lf 3227925))) (node (node (lf 88859811084653856798556166) (lf 9371864823832450269238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 882787996981035030) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 828740402936217614) (lf 1859787) (lf 1859787)) (lf 3260741))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122137102) (lf 139652607492186) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5839151123) (lf 828753597545512998) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 140749299908634) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 1144031962022789206) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930775) (lf 119854821310554) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900403601495457864) (lf 103360737542204) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 14093884496544902529086) (lf 7010609516003201613862) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707987) (lf 963872580610506804) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705583) (lf 1022424877082640398) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 76971988221964) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 140750105575484) (lf 3244321) (lf 3244321))) (node (node (lf 3288670247) (lf 112162668904506) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 101161713991706) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 6789077440436839301140) (lf 16980517101) (lf 16980517101)) (lf 3260753))) (node (node (node (lf 335897) (lf 1035922481355735084) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 981896874993238092) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 1022420481317765168) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852433461) (lf 140748628738080) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 8855274919476792344620) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 138001326563388) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398212635) (lf 891820485003231300) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249067249) (lf 1044942877501194288) (lf 17249067249) (lf 17249067249))) (node (node (lf 12751913102) (lf 1135019264605519924) (lf 12751913102) (lf 12751913102)) (node (lf 97322144410151951708749891) (lf 792714904921833492) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394278) (lf 7231952416195958210572) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 140753059233862) (lf 3457325) (lf 3457325))) (node (node (lf 1400875) (lf 9371909862027747311674) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 91266109194272) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 855765299235373076) (lf 16175194343) (lf 16175194343)) (lf 3473755))) (node (node (node (lf 1006739467) (lf 1135007170716205110) (lf 1006739467) (lf 1006739467)) (node (lf 797232803100295312) (lf 1144030862041055310) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1098995421161226388) (lf 140752723509296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783927) (lf 107758314094624) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295408787) (lf 100067235512366) (lf 14295408787) (lf 14295408787)) (node (lf 12416630952) (lf 1022407284762116108) (lf 12416630952) (lf 12416630952)) (node (lf 1567303803656110156) (lf 127556637188166) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3293449) (lf 846777891189915704) (lf 3293449) (lf 3293449))) (node (node (lf 12013854883) (lf 837769594302578742) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 140747421278228) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 892971) (lf 1153002877996924942) (lf 892971) (lf 892971)) (lf 3211577)) (node (node (lf 26941055131685) (lf 13691191372) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523139599) (lf 15234465824) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057660081) (lf 127553415413782) (lf 132507057660081) (lf 132507057660081)) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p31264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9435f47b590421ed23c3c5090d791bd637a8786a1830a8432450bf8d2e079c19d83108ffb0abc3bac7fd10421dd285ec7fb106e1d7285dc59d0c1d209e41b8435104d3e9e7d38628a173061c60d50b7837a316284cd09900c942d60329099013942ce2ef855ea163148c8224807900e20dc3d950af90421ff2856c5d50a9d1bee41786fb00c942ae3e0816b0f261d0a840c42121020192854c7fb106e2112853c73b01d1429609a807aa14709140d950a18fa21c9e41d8726904b210c4128628a13f427446d832911a94276195832d12751bf637e8064a10f05ac843872a8e3b20f438e509b8752131a84cca8f0df1425e39f8172a12b1dbc3f987169fa7037c08447059fa61c12849c43100f5424652e833f123142168428a5c8ef720dc3bd508f8cba423641b8827904e18a23e9c82f0fa5422e39d870f90761c3a844c16b0fa6421e417873ea10b274419e8994955f1eec547c83d0e092a1e5478509150d2a3e557850d151d2a06284850b1501420e032818b0e8e1be237ec6fd01ee205c3904fdd80ca3f743ea50818df620bc3de507f824e05aa3a4c82f0e9141f606a807aa0f704f403d4a878a162a1a83cc5bb11d541de2f1825ea0eb3e1432b857d0d493e0634c8f80890311241b4839488f711ec3188480a0cb1a7427884ef0b364192839c36906c211e27c4c32f1f1141c614f829d20293f9e34e8fe6a0931a647f346d3a0921b4a3e5c8370f9541be22184eca0db1fd43db506b8b9e142433890209fd7036c03d478f8f2a1e3a404c8211011213634b833d1fd51afe42687870d261afc3118310a0d33e9441f50678bde099412d50658c721b622c9c5930b1e0d547ba4ff38a723fca831c66f0baa1af2830c59f0c8613ca82fc3870a9d41760eb8304a0b70ee403d50598796110c27950198d3e3dec1908f7d053a0a7c80c50578286415639d873390761cca829c16b074a41463a0904f9fba01927bdc69f0b4a07e40fd8f7a8f031cfc4178780a09b07542b947858fe61e1281cc4c92071412e2ac8570a09318ec18d50478b9e1af2408c8110b1941162f086d0a087178c12d50178cfa1b4227ac69f0c8e0a7414f901709e9410634f84ef0c8e0c8a420c65712cd1bc63788840a07f0a5c7fc4fff8d2a0f142dc8ffe8deb1bd441f86a6a07b07d42d3503b8d3e07d41a685e90db218ec1915039888212b281bc6330c8e11f2818c5c9206140d625a847ca06707bc1979031814e08b23ecc84f0fb11b0e34986c2a05f1984359502d8bb21b0a7cec69f1f3940ae2f086d69fdf198423e44b18d3e0a5c7f7431d8d3e0a5c1a3831c888f1114223802c850b1a7c1a786d885030a140388280895712c431c84aaa053176c349867306821afa813c6930cde175435f45538a72154a812c4c90a5d1b6e36d86d2a04714fc2a181b2a043203435e480b8dea202c2c647e18b1a20fc427880a8de71bcc3f0501f8b7213ec80ec50b0d26406c352883f0dea1f644268f96a037142c1e385d90d26185430c86bd1f4613923edc8430fb540661e89017879e00b280ac3cd079200b2809c6bd1f473e8c3ed50119fea214a807c5410a8600b2806c6710a1a1af2805c8470f5f20843d7500990aa1af2803c5c50d6940162f790039082210c40d47639f06206211ec5b1047a17bc3b1884f1031400621c84f709c93ffe42886f10fb6213437a883f09f61a9430c84e49ffb173c7fdc6930d7d3fe6342811905cd3fde3b2884c9feb20dc403423d83c2099c11e4301860216327f9c3870aa53fc606b82869fdf0d1c18d4fed814e08ba7f5c29306211af634986bc9fd3104c2f64fe78cc21ac27f2c4e507ca1eb63ec884f0f593f8e09e83049fc31f643b2c84f107d08fe34986c5047e1d9441088549fbf0394081478380ca1e0c7eec8170df9155e1b08396849301342ab824903653f6e01d81c902ee06427ecc2d105f93f5e09380e101ea05b47eac71d1fa720f439e4149889213ba0a3c1490012051a074c0c502d1039e07480e70c913dde3418f769fa30ebc2194fcf9cca071c73c4fcd807204e403d4fb98ab20ecc7dc4fc3809e3f0a7e5c54106f93f260e581c904513f1e74083a71d193f165f983a317ed3f0e1b383949f8304f41df8fbc9f7f0034000846306e5089601b822507e602a27dcc04d1f713ef602681cd00f53eee0f585c90796169a7dcc1b500560e627dbc04f076601ea74dc21d05113a5e74b86cf1d353ed629f869b0cf619227d9c3bd0c0215ca3a3c83d0e8d1e9641d87a49f63109403d4faf8a3e14c27d6c3bd00f53eae7d486ad107e1bd43c388230622162c3144fa98af215fc31483111f4f209c41b878a9f4b213c3c34fa38de221427bccf7909e93e3629b865d0b6e3e327d0c11909593e7e0b1824b02c13e7618e831f0c66165c35b4f9b8e5620bc3894f998d0a19227cbc6930bb20f1c35e862109c93e5632c85bb065a1a9a7c9c6930d821b0c30a85770d4d3e46428878990861e227c7c28f06213e360c3854a9f171a4c3ec87db0dea1bc441f88510d4a15dc35e4f8983de0c7a7c3c6930bb6078435f880d8b1a2144180c84310190bfe180807505fd3e1634a843909f213927c1c84f10993e0633086b69eff1bcc42b4f7d89e6191c1904f7b89e63de6227845100593dde29f85e7035e15927bac67f0db115b60378075051115ae2b580790ad9) (ReplayFast.packedGroup 6 0x45061e59128a27f07941478314a27b171c89dc3350d6d44e642886f10d4944de2d986550d493e761998f9ca26b07e4899c1fb088d44c621c9122a25f0f2c2764fe7a0de16547f3512d86ca0dea895c67b0bca1b42894c5c9014e0fe27c5cf8b09ca15f42c286a51fee1af2893c65f2119448e32b84f9107a3e2c2728851224544967c184e52247161435e51219e2e123c70f511f9fee1a9a88ec17b031d446e1b08394a2330dc423283e30f8b1ebc3e251178bca19ec1d883bf0ab944562f2867b0aca15740e78574a22713e42d9901ca223110423c4e879d1e3a1c2018d8ca21f073c0d8510d8fb61392885c3730f460192884c4b70929441e3278546a20b20dc34591038f7e20c2880c7f30d153a467488e87091e380287fc82510a143f63798812a1f71bc441950f98c9e1a3287bc1ef064143d60eb82fca1e712543e587dca1e31dbc37c431b83ea0c6a273d0eb09cd43be37c876f04e13f4e2da8fd2a1db21443ed8802a1d73f84356483d8fb61bc441e50e98dce1c42873c3330d6543962ca86b0a16b17a480b50b18a8e42b623290a38f8e1ffa83ac5b90d4941ae326905f8b7213ec7f68fe10d4940062e286b09fdb10ec27d83c509c93f9621c8fd9878e13927e9c3710a8d3eae2d986ac9f5307642b947b38f663e5e3e584949f1f07844084f7d86c20e627bcc4b70d15200e1e288029d8b00bc85a4e9b8d2641aa427c6951fc9210e3488faa907b1a4483a423d84ce08f211fc5db047d20ee34e8f788af715ec7d448378cea417a369c69b0da520d634f8f7c905f142c7cb482d8d0a3b12415c6971f1d20a60218fd2904714e485648218d3642c240fc04d2145205e09a8fd8902b17247f646db8d361b6a401c69520011fe606b8e9a8a8f14dc2a340f5806203d22a7c5390a9d062e019818a831b00cc0c64189806606221bac03506e90dce01a837286ef00d41bb4099805e026204dc02f013502560178094812f00bc04b409d805e0272085c043021504260218108821b010c08641078086041a07cc03101f102b602080ac815f010405740b1808202c20cfc045033d068602281a0833b01140ce41a5808a069207dc03101f5068e02281a281ef00c407b438b808e0e2a1c6c04707190e260238388871f011c1c746c18d261b023fac8430ff11e5e42787968f7f213c40146eb902e1baa3cfc8170f3d1d5e40b87568e97205c3a54709902e1c223b6c8170ed91c5640b87148f53205c3df46e9905e1ba23cec82f0f391d5641787548e5720bc395471f905e1c7a3cac82f0f511dde3ca87768ec31e543b0435f8fea0d7a3e7c7f50f9d1f1e3fa87c68f631fd43d84811904220423fdc821103d1fce41b88348ee720dc3b947c3906e1f0a3f4c8370ff51e4e3c987e88f471e4c3d147d78f261f5a3e0c7930f811eae3c987aa8f231fcc3c8476f8fe61dba3acc7f30eb11d363f9874c8dcf20f4373479b907a1e6a39ac83d0e691b9641d86e48fd720ec3f5475190761d42314c82d0c51204e4158628901f20a43144797904618a22c6c8150b191c06409858c8dff203c2c6435f8f2e0d7a032c70100c91be637f80648def1be403246ef8dee0192009c6ef00251bae37580128ddb1bb400946e98dd2004a373c6e70025438e0c1854aa1c3216436250df8b9a154629c8550a05b1a4c81643118d2e0c4218bc697062d0c4e34b8312862b1a5c18a46a58d221a92356c6910d591aae34886aa8d8b1a4c36244e78d2a139a275c69509d5139634a84e489d31a5427445498a6e15222a5c5370a95434e02790d2a16714fc85950338b9240ca240c04f09013e2634f8f88a0571a6c81550458d36411280bc69b202d09260e58248a05f1a648174fdf80723f7a2abc04f0aad401e34c9006a01b176480641498d3a05227dcc1cf1f71089606c82249f67076c7d941b1809a06c20d9c04d036506d602681b4837301340dc4399809e0e621cec04f07390e5e0278396872b013c1ca439b809e0e6a36ac69b0da91b5e34d86d68da31a6c36846d98d361b627bac69b1ee906de02681b689e31a7427844ef8d3a13ba191c69f064513b634e84ec89e71a74279506f8d3a41ba359c6990d6506062a1818086d715041b540b9809202e22b2c53f0ac9046e025811a815300dc05441038072040a2b1c53f0ac5158629f85608abf14fc2af455d8a7e15720c7c03b031d065601d8194832300ec0c841938076064a1bec03d06f90dee01e837a870300f41c0437f807a0dfa1c1c03d07050c6e34f831a863f1a7c18f43218d3e0c827cac6911f291ade34c86b68d6b1a6435a46b18d321ac24f3c69113cd2b263488ac8a0b31a7482c50cd80764332830c69d20c1408e02690229f9700f47e546e58dca004a86ec0cb019e39c286dc08d0b4d436652a891904ce23ca1b4c3990a820da4324444d8b4207ec0fc86490897112c226802ca1af16842cf808f201d4356172815b05d13dfe014802107a51ede34985d9081e1b147bf87b6a1a70d9c1cb49e78d2a1a5c4f34fa18b6e061c1044ac98d2a1a4c5644ec58a3a3e826d5cdab046a3b12868c13d05f9433e527838714614336035801d03211bd634886f4a1973e0c3fb46bf8d221afa864c6550b661a9e34886a68ebf20843af50c79d4637741558f02a18b0f1c7c246a98d221aa27c7c1e71f1d430e10885a68ecb177c30546bf8d4e)) (q (ReplayFast.packedGroup 6 0x20c05652df891e2ec2643c04b009a4722154c2a9182e321c1568b64968302fc5a052dd96aa04ac5fd513b8b8e18bc89d52db823e4b6606f8106a5af33cc1d38d08a16f42dc61a52d5855a465a969c6030ad54b46097812716ed4b3e39080f6a59b00ec01b822ea5970314964c08101292da62a191c085530aa45b482a716b10aa615482ab18352c5e06280cd162d4b1e04280b8a58b31ec0df8c58a5530ec495452c390221e3418a52c180e201bc18252bf80ee01e418252278b56489a95ec125091a428608490a109814aee38780aca57303140408095256f1c140b552b58a7e076c2b8807706094a762a1929ca567048408452b1808e010c5d252af8c6e190c29f8541072e12ba956c543255707540c850b18b6a0dc485852a98a7e150424e8398a54f2a3c04a52a5876a0df2951c4f314754a8661a8b7d055632a2878d0f104d94a7e3a886eea53b074c0c8529b97d22f741558b54a53309d4305529783b60bf294ac3871a014a4e2e786671ff53f767ee84c0a523163c2cb825ea51f04dc250811aa0971c943eb84c08fab1f540238db1008a364c6dd81cf20951f560238db1076636ea3cfc79f0fa94a3609b84a125170ec4269528982e21cf438e80f4a50f07340da4fdf82663f7a942c177031d4a0e3309000a21f1594887855ca503172411745f98bfe17e42d3483b89ea20ea93fc3cb09e120ee41d832289eb191c27a483b8b4a07e40fd883aa4fb0d247ba527b86e24922891c4390a16448a93cc6731ff548ae9158830a4ef074c0ca52758e2a1ce2939c8310d1d455e7f684fb22ad184e88f86bc8c23184c2c78610a4e317042148608906f14e441b526f8d4a3f847ec526d8d4a43ec345526b851a19e43cb52698a9e1a2c1c284b50951499e01381b0a4cb0ebc1cd51058ba214e488252638f7e20fa930c8470ff617b227ac4ed07a213d23c3c6710f0d497e37886a6a4bb0a9c2a4525ba202214a28ac78f10b23fea0a4c515029149669188548a4af14548974769818e09b404a8a8f0ed14956918868aa4a73fec2c3831088b31dcc3f9908d05621164347480f830e203c8578548a4a32044407524fa3323fea926d0af0fbd492e3d883e6a493151c1f187b18f621ffa923c5170da149160ea8194a4870ee41c15241851a1e5a91fc3b906f948f63709000a47707941885239878a3a6a913c5cf0cce489c7fd51338c8e48748998320a46f48b442a52358fea206a8dcd1b910a548ce2a4868d24631fd4419522f9f063fea916c7fb0bdd48ae7c186bca453196419486a6a1c70db487152278ec617b2912c6570d49488e1aa811aa44308ec0ce521f817e05a20c4c2ab031103b608d80eb81da03ac32447ab8f561c6290ac5e704b50ff690a86ee87ef0ff42ca83f6a1570334855841ea43b0a740fc8320a4370e841ae80f723ee0dca90cc0cd212d485e09a81cd05a60c0a90ac727020d484e1f7837c8aab15541cb52118b2e16941fc520f8bf617d42d35089a1121302906c3bf0ae1482e1d98559072d1cc63d58730a4130d741b952078bca1b62902c3730f461c328c3c075230d480e083800f0339480622184eea3ff0ecc1cd506f879641ba8fec62b0c7211f28fdc5e906ae1b5a8fcc58f0b360fe28e5c4db239547de3d18724a3eb1d1c0c550058b5a40128f9c079050d47c634185e7035e157a175c3eb07e6169a171c2eb0c760b8a8f7c46b08e219220b3c04b0092059a8f6c809101d47ae06891baa3d3037c07b51e782f606428f2c2b70341478e250911aa3c30b541668648a3bf062c3a6c74d0e1547763a487070129476e07080f68fe31c543f851d980ba018c11a807f033e02645478752a3af1ca438e80f6a3ab037c07b871b0e4e20a28e9c74d0e45474616081750341473603f91cca39f2a3c38851cd815e4734388473781c60514084872b0e6d47365478096a397020404a81450e661c0a8e4c6450c6e0ba28e3c61f0c4e47167fd91c39f220c428e0c1d10321401680286a4a37f074c0c7505b807a416a8ded09f12ae23cc19389d0a377021405451b98fe61a324b3c65b0cba193c4b351b78aee3fea8dac797106146ce8548546a363188c18851af81c6041a8d6c0c1017e398a8d5c139060946a604180aea34f03340618d869b9300c401a80331b9146961d58d08a347117c07b51a1a1f61aa28cfc44b0959467633790272022208a8cdc0ef00593df61d68f7ca3331fcc429519782ea062210cc219031d46561c28498a32718cc1905185852e46128c8c5db0d89463e3b982b0a31b165c190518b8c9a1aa22a5c5b50a9546263848720a30f01bc1435185868a07d41915183878a0f9a8c0c6670d811b4e1a686d2a2ff06bc176517d851a0b1a8bdc59d064545e60c182b4a2ef077c1905175877e15d28b9c1870cba15228b8c537211945be31186c4a2db0ca4415516b8bb61b0a8b4c6570d51459e334908ca2cb07ac12f5163818a02728b0c187055d152e1b8854aa2bf0f1c2ee8410a2bb1a947fb86c0a2b7162427251558cb216ec8aa51598cb241d224bc4b7092d455e2dc90eaa2ab0cb435651538a7219dc8464f8f8bba3e3a8a8c797107d453e0669051a0a205a287ec43b21fa3fb28a6c5a504591b4e2f481f50da5452e2c086bca29310cc297514786fa11ea8a2c4730a5d450e1bc8478a1ef0cbc87b42238446169a884c4372211) (ReplayFast.packedGroup 6 0x118478653ff887213a2820c0db05112b1e28c8ab7a08216942784a99958e2a642838ab6956b141c55a51058b3a3dd2881c6690b9a1544881868c90771a5421c88249027194488247cf8a3220ea2a9c6790a720e1c2a9881305861f3c24c53fd852e0d1c19153fb83ea0d2c191510d8f0e10ec284910d10a14fe60ed83b30ae94fde2e1860ea16b146c85a53f5814e054a9f9c2750b8608a40c193eca7e307cc0d48180a7df161c7fd53ed8b6619542a453eb8a324fa622784ef09e211441e8802ca7cf06b40c0444f889e0f3c27653e58796029c2e483faa1c710a4053921107ee438c40a4fb188563ec29f1c5ab215e1fec95d83d90bd94f868dc9292a5871a5c96152378b9e16ac91b9292a7bf07847d050678bce06bc83353dd8bc607ac13a85c304b63f6c11453b9907e161c9dc53db83d6170c2d352819eee4d3c8f852578cba4f52224c44924ad47062e49281238208b2273c3c509f6139a918c5b70cba4f549189172a23f447c7fd5093885e424a9ecc5ad0cb2199c949885510a6214485787f30de2152434682a70d4d4f5e914906922d948ee147832724754f56179866d0d19154e29c8552a7a70edc269480d8d26203289cc5ad22714e36093938c8f3f0ea43cf4785838a1e12992c0c926494c661d093189fab049c7ea444d8d3e11321b4c04f06d1213e1e2884e8a2b19cc28a538b817a4e2a9a2c0e3268914460418510a6df199c9b7532f818a4cba9e8c12102d5471e2c091c6847b174c11e4fd780623f5a93cc5cf24f14e8609a93a0a71f04a49c75385877e4e1297fc12925fd4c260619308a5fb031c97e531181864c42981c12526054b560de92d4a79f048495c52e581a64b929e6c12701ed473605e91cc831307140c4483d89f220f21afc53b06bd4ece33d93b2a75304dc9d453cb83aa4e8a909c3bd242546ee06891baa663034499852f983aa4be29e4c1db21a14d5e0e79356a32f06f48cb52bb8b56441a8d6c139020515561d98554906f175c41b421983a208628d3c0c3235920a606791a69047047c41448218cde208a40fc67d10411fe60e5881e8db7178436d476783ae1fe2138c0c104e24aec3b353c78dc20982973c0d325cd1f5602087d4a58f034496352078cf6481a9e2c5c51f014f0e1d790d28aaf0eb42ab4515867a1454426480d8a7220348135139a27249e29e0d07106414efe21d866b21194ef619a86b4a7771e3c42586a8a7733e9418853b78aee15fc8e253b58d0615929d9c523240d41ee0eb907aa7630df401280a8a75f07440c753ad877a18149d5c1d90ae94ea6251811a898720943bc82c4897f12fc03084c2a74f0eac06786eea74b0eec26953a3877215c29d0c2d506054e7e23784770c914e7602181250df54e6e03c807304fe178c144539982ea062a9cbc0d301724b9c86d51a381c204ac8d1539582621bea9c9c5c30c19001e01a879d0df6001c1b953918002000c0a247058e0a03a29c7c2ab01f54e362318fd4a7170f848e65389846a4b8288ad1150ad54e1e3b68740a70b18042ba538381aa02e29b4c0d926d13eb60ec8faca703036c0ec860505054dfe015818e8f3f1e7c1b943e387860f8a801d0030be14df62a0853f0c8618dc254937b875e0e5a130c5bf20910966130859d04b118762f485e51241163630f861d0b194de629c85cd10154dde2cb86b6a6eb2164361431b852e0c6a9b9c54106fd441633a84b722094dc62d69228a6df1934309536d8bbe15728ebc0df23ad47a608f91e8a64b4c842009324a6d72a3c9a4536987e202a29b3c07f017a025a1c4c40107114d960ba819ca6c700d41d3904e802f006c00b813b077601ea9b0d2b7012d4d7e1d8807aa613020c984535d805e0334090931ca6b71d040b55359805212841ca410b82161cc41c6479f8f3e13023d3c38d0f4e0dda9abc55903694d561d78394a6a704f49955351827a0efc269534f87660e523f8c361075a0dea288c0c3080e136c05787f10a214d3606483db012d4d2e1ef93498102025a9a3c12726694c963de87bb0f2a2a3c992838987460e229a2c121210e04229a1c1db00f54b6622184f2a3af047c8eb92d8a683073417e533f817a02ba99ec3a7265e4cda99dc71d266d0b6616c82df0c914ce61d88394a66f1cf40b9533581be3f52999c3d906e512c60f784b0a6630d2c963532f951e1e6c993532d8cfe1b52995c1db06094ca68f0811aa64f0f841b99325801a025a991c17b0541005600a801900f54c861d18401083d0046008800907c2481404b531f87c2025a98ec04320a14c6e1b1837c8aa720944028552a633011c1ae910aa62f076c2b85315808e00d41d09050a627049c8ed4087810e02242d35311880e02ba987c0cd01863622986c3b906fd4c2e11d80aca50b07249425309880602ba37ec0310df94c1e018812b07561bf28ddc3f323751e9e3cd87a6849f193435342438486093c2d3530581c2118c90d5303891e0422980c0d907d6022405452ff81c20aac07a52fd8406026297dc5590ae54be61dc8574a5ef117c84452f5808a4bce37c87858f0a0bea978c12101c6421c083504b81c204ac22f904b01ed4bbe1cd839d00e64bb601280b8a3ab047c8ea52eb81964142974c5c107f54b9e045824301713f560b58fd501ed446e1d6911a9f5b036c7d652e5848e06cc01180b8a5c700d41d4904ea5c3))) (q (q (ReplayFast.packedGroup 6 0x447aa89c4392a25213641f85871f4a21328e3d1c70d6154767fb9136aa370a4c18b54b38ca252caa86c01b2a19546629d853d02de2ff2a8bc73b02d954562e1860aaa2713e48db5505820601d40c8522faa0a30228dbd1b70af2160491786a488af16b434886510d4a45444238845215e1fcc22b55118ee60abaa87c5ad0d4954360348102aa17061c919550983ae3f328a8c53722a244daa83c04b0092057a8c7d18f10890f9604883e4aa0b04fc0a0816ea9af535c94951c78c6213b222cc2f3067a0a4c33386972846471c22c54dda9ba4a4aa81c1e50a2905be375816ea2b7211441f908d0fb2456a0b7c74102db05b402c816e8aa7175c2a9550189fa41d47fb900ca9ff04d408d51398b9e44e222bc65108ad53f622d9255a4aa4aea18fc1f506660c7a64ac415192953ee34b81e528330f0ca0c54f98ca23f4aa7bc19b0aa153d61798f2ca36f1a44412908d10a221148db54f38bb21af2a78c667208d53be7d18786a9db173c3c347018b6e1c02a5ec6950d7a214ca5e8850a92f194421b9496a9d714fc2b58d22a9d316ac133917329cf42f47d054e5867e4a4a3bac18722e61dd415954e3851e199c8e2c33f0bb6079c8e254e18b56199c328885510a6537485787f305471524151868ca9bf42343ee84e4a9bb14dc33386930ca2215442990af0fe6513e22b908c901f199c3498537101d492e34985390baa4942851c5af078a10e4851944f249548562e992150bdd536e0558262a9b33e943fb54d790a21e2491d546b878e51aa7cbcf9710a553562ed936ea9a7170c11551b7a36e1a92a68d2c702c9494e7c18fa524a5511629c9444a7770ca49dd54cf851e454491454cd8b562042972c1cb25c90a0e0e58282a88313f483a538981824e229f9c17b0c914b3614c944087a307ac9f943cf8b4a0f3c1e892cd0059532e3c4947d0601434e25983b121a5532687686c0a98f212483a54c58de241d2a61d013100550f694990cb287953069218383076a18226f5cdeb1ede11847a954bf8a163f92a5ed08d0fb6456a314c6930c5152ee199831ca9730e147bb54a38d2e1e24a5154b78a1244c2a5ac5db1ff552ce95d845d0d1548be917883ea8471e2ca114629a38e18a4846878f2847214c9295027a04e508c42851c78b16471aa58c42d1f7952be41d8850a7774eec415503d8bc640f2a56cf3b1e6a11846ee409980fe02f404c53db8bc64f6aa55d2c702c152a60e5827ea3e701cc8f954a78b8a529619986b4a94751f441254a18a4249faa4fc1eb206152761aa8f74a9370ed41c1549982be1b3c0b052418cda4902a4bc66b236a3de2a4ac3b70705460e8c18108a91719f42f485232915524e2e985f0a92319f425450ad8ca20dc4856943ca91f0d3c7c4548d8bd2522e1ab86d899430a34650548988524502a26c51909de18e4323947306a2059ca2682e4892f10dc24b5487908a1fcca0351678a72459a425c09102a51dde3bb884a889b1a14226548587f2109621283faa8df3e94a3e54678526195ca3347cf868e1f3a833c35120cd3e7e0788fdf05663e7ca375483825a5152a40c529225151fe21b9426a8fb162c3138310a8cf10dca33547b882614baa3cc077086551de28390c4a8eb1e6c3dd5473806e00e40a753ff89f24ffa1f1c37107c551c60fa834b063d51be0c1822aa89314bc0a884b5289151b61e18810a8d7177440854698802153aa33c67910851d5e3ab874088af1a2c22b92baa8cb01340278564a8c716941155461833a1d5c396545f8b9a17ba8fad1f50e79517639a814288b319b422c545b878a0f9222cc28d08b12abe557841ea8b30cbc80c45518b9a19a42a85457815e422e845816aa8ab02040629360a51303840939288a4fb00c401a8468a2f719a43464349852e0d248bd927ca8a717442f754278a72509a9f8c29927e14306014802b2181514620a83e2a89f03c4048814ca89b06a49f5544b86a23c4aa24c0f108cd3fe61a88ff8a3071bac39647b18f62460aa23c51909dd51162eb880aa30713dc8c154438a3a04640b15441853600b27bcc6511ef1158e3418562a80f1944a0354238ca2508aa1fc5d1286550f61b892baa8770dfc1fb5439835e0b929fcd1f127f23dda12fc2cf04bd3de63358f78a86f03349a2524b86e2492c95d54358b62061c91985490c461ff23c8c7910e5d428e32883712576428c2345433882a17b2a18c5d10b560dc420a942fa57650b691a85eca857146493f5429a3d6053a939cca124e5509e33a908ca84b1fa437f54238a7219a441d52198bca19ec2af44598ca21162785c3b706f513a627b84e89bab1bec90c4dcf9e16373c6ea50658a2e4192a10c1f3035606021a9c5e906a63dd224bc66b092d1096212837e94e716bc2d58a72a83f1a04859541d80ea01bc13f541b81ae02a2a0cc5bd1021505e0eb827e87a70d8c1e94f0b9baa117c2318f0a9b9f373c22e8dd2a207066c88154158ff617c2274c43909d148ce2d5923289d30f142744efd8a4e3bf2a09c5ab257648d42f754118f2e1fdaa07c58f281b166c1fa540b86da4aea9bbd37706410c6e1a2831aa8130d8c1bd54078cd612dc34754058276040aa01c04f072600b2a00c07909a5441628f910527f9485691a9172a2ff1efc40c4f23835e4852789c68322fd32866508c9d0f2d3c367918e1709263c4a6eacf211baa) (ReplayFast.packedGroup 6 0x162427c894d144e440451c45898f8a1b7415b82ff0332194433682930d2e3dcc51e8957086e0bcca0388330a3e20942c48ca2a2030bcca4393708f8b066432882f70cda0a4c34b8a3312b210dc179940710664f54412445b897a066433682930d2e3dcc36f86dd096e295422d8a468b13141c509445580ee115225ec589086e10e40cc8a270f8a10d425e86510a2e44bc4fb9441108e28a485794f88f8b162421b84bd03321f147b9c6dd1461207e36e86df14a9162632885890cda1a5c14991510332207c42286a5145215e4a4b481f8ca2207c3369100903f19442c482930cda066425b881e9bc3147c903481f8d2e454451447c5856e0bfca7a894a8b13194425e85890f8a1a5c149866d2aa6291a3e2c66d05261a5c36e8d1b104a55722c4c4b7097a0664328866d05261a5c51886dd1a3628a4412883324ae252a25ec2f7033212f421b8a3287cf1f141f344bd85ee066414986510cda0adc51982ff12b212dc939445988ba378222bc5950d6d11560378432833305240cc42cba0d242fa0ccc459052a116416584570a360664328866d05261a5c51c85ad097a243c2e98a350a6e116c22a91b5246912f6a45845888b71944a7e955288af11640cc8a3d08b2066451c82cb0ca219b4ab2845508b6495451a42cb88b2066451c851b059628f422c81990cda0a4c22b8a3485971b74895856b1ee506660cc82958dbe207a0ccc6510cda10e434b82932ab613e48a89569108a20fc84687d90b124ffc0a0813f0ca219b434b829322a255a441f8295108a454c84687f30ef61f0c42387fb148606648d084671fae2ff20ccd48b0b0214ec2bc865124fa19b41498483097a06649d98339059654620ccc66d0526244c450833b0dca066417a952eaad31a942d68a42aab710e432895652ab62952ab3c1e50b624942aadc51b0cda0a4ca4589190ba6556aab2c51b0cfa19b414986dd0da21b542c783390d6a3ebc19284b529465576419955caac7241c13388e0aac3254c47d826711a9557e17988faaabb19b434782f32a8a253aaadca470ca214dc2d5883b103620cca9251a18cda0bcc19491a10d1d42fe14990beaab313e452e527385e649caaa9c537236a551222cc2f7147e194417b866d05261164419883b27ab14dc52444598ca20bdc336895905e61a3218bc1e706210bde18b84592aae0cf433682f71ff617649498a0ea30728149e38a0ea2e316547c0451584ea4e4a18bc33d0cda0bdc7fd85d91426251c194851485ef0c5c17b88510f122154857885308b20cf43368293230645c49ea94dd2aa6555e2df86e10d69460e33086971f0216fc9ea91832aa723bc91d8952a7ab23ac91d894ea2e3239491d8948862f0bdc2e38459062e192c35b4317aaa6135418b88530fe619b414986972aae4f548b855578fe6555aaa9c31705ee171c22c833d0526554c50c86b5146a1b84a6e8a38aaaf252492b8a1aaaa70bdc2e384590d6e0d963189446862f0bdc2e384591f010bde18395530a2a427c17b95530a2a0ca432688510de20cf433682931292544ca20894d06ca251217bd5532aae0a4c336833d0c9a0c5c22985150652214c3bd82cb10aa42bc22c894f10da25142d982f721c6254aaabd5530a2a0ca4a9f894caaab0d841be555392ae550442952998b86178c94c53e58b9e17b29c3c5d928313eee34e853f0bce3eea91bd38702d10d961e5914127ca0ed41bf836509e5428609290a08597011402182ca85ef0cf494988530fe62154857866d05261a5c29b864f246e4f8491392bb2a8a423406782f705ea0ea421d8fdcaaa311f423f84cf06f9553e0bb92aa923f176448f546d8b7251b28aec5370b6a553a18bc5b909f6457483a91b709c220fc7c18fa5062d460e3f99182aa9f1a5c2ed81e710215536327829305e6061c91d83272a221e2a8c1c5370c9e209caa341998cda0b14163868f033204948c1554b8c4a138caa4c69703ca16c44085547a57655141b684b508f15516327868aa81b170421483bf076e503493850eda1da1b12aa1c04b0222424aa98c51902924804a98542386da11fa22cc32508b214544ab8325067a0a4c33694232a831fcca9ec65327a954ee0f585e304ea096a81ac4ad0d02155a314c4c90a611456336864d1099116628a84590ca654f228ac4590ca60c94a9d4459864a0cf4149866d28461fcc3b98629086a1164330851505e640d415845158a2a54f2a9fc51924011456a9f832503ca14542ec85cf141d54fe9e38458aa7b0cd446a4459aa7a11644a450358d1e03c481a553d864a19b419e829328461fcc9ea55358d6216fc5214459aa7a0c94328953508b2255aa9ec32508b20cd419288d52a77079428a85d9128d45c64a6894f087245c2a9cc50d144d54de2ec850b0d8954d6336884ca1cb13bc278863121c954ce2ec850d0d8924962ed8924909b0a4c19e93b70d4e2134a8f425d83d60972a98c519043614c409d8150a7df01c40378302843714c49d28532841f083c10d85a6924b17644924317a7de0c5aa97c5ef0bda4e9c345552d8bbe15821c8c5670d02177c1c8855caa5710a429955299fbe0582a24c0b702c948d632894b3246a54921f2d44902a6104c1f242958a7a0a543cb55278142054aa92c68b0bda51ee25a947aaa4702841e683f8aa4304cc08d517d85e645f2a27c7f30ca214dca27551fa76e)) (q (ReplayFast.packedGroup 6 0x56962da8655269f13ec35647018a6e1a5c0f287008abf15942af8367269d568e0ea818e853b0a740fc83229fe7175c7f9551f887642329dcc50b0c254ede33886129f1710ec28486711f15498e9db951f27721a9a0a6c14d132d263e931898eab4306644e0559fab3e2642aced59d1389567e0cc89ccab3b06644c4559b93a206644ca55998a3e5232acbc5df221d56561d98396a36314dc8d855938a9207fc2f752698cd249a2ac6ca032b1a3f4a4f6c5a507e926e64dc819913d944263359108a00b174c1339004ab230cfc1a08978a51b0d44946558f8a162702ac6d0a927cd547633384f92a3a3feaac5c8392a49082610680c7041156260e293ecaad720b45134e8b9d1614ac74c51258fb244927d1cfa32ae9421e090908702194f8e25a882c934b0bdc4d2529fa7c644328d8c5b71f1d4666ab594f0a2bb12d420985348f0304b40b9878105f50f0e1e1915c8d87199ca7891992a89068e94f81a28d833fdc36145878d861b042c391b0ab0f079ca3555858c564112ac1c4f909f629a2ac0c4290a69411636f851f208955fe2b8861088d310e41b884f708d145be34985d9078620443c6885522de0c42abed3f91499402e2d584fd06e2402c9f354b78ce252daabdc5cf0d8549be21c84f924dd514606d8432a017402ca28557989fa3f4c85486aca7f34fe4a1c51378d2214dc27c946b108e44daa34d4690bd92136339884caaef13a47f0cfe127cd50e6319862b28714a36789928d1eed49b687d93e6a07b170481e52638332272a352c6690b5a49b22a8c5ad0aa2498c35255758bb2142c35e555b878e556aab9c51f265955ae42a8853215e1fccab5556f8b5655baab8c667237253c2ab7c5ef2826207422e87f32a8955b6a7094f0aad7199ca59454b900649342a5556987620e62ab2c36d08f15576080847aa6870ef49a1555b8bb24432aa6c5cf221954ce3389046a65b0d5499655198a0e417aa85c50920bd53f633386bca98b3fdc9f3520389921104416472b8e561d5490153b380fe02b287ec21725093e161db803d0092034c83d4f7b865e51c2650c0d705111ec62e084290c191de67e983710f61053691a89d3029a2974199866d1492193c3bc83211f0a256431986b70b7e171c52b950b11e91de60a68a5d246a274c1998a490c9e19b42cb81ef0d6a23d47c28959030e48cc266c6e114ad115e7bd8456829b48d44e9814d147e53f4501864d099a0c940a48a3321fa20fc3bc93b3194143f62dc864d0d5a1de627e953f1449133645b88b3203105360a68959051a3e1415b82ff29fa280c27d864d0d2219b464e8f290a3a43f4519414da46a274c50a9519123625641468f85056e0bfca7e8a0309f6193433685050a0e28cca9988f5065e43dc7c4863b0c8e0a7c19c814d020a0b1ca628778829b0584256933109921334081814caa6713ec1e185b90d2245544238c9d1f1d54664ac828d1f0a53f450184fb0c9a48d44e99519065e23d4a7c8a48aa5f1bac39c8142aa3348d4a3889d2aa2317049fd864520e240f2a7ed4fd11ea19347c28959051a0cb47ca88450ee60abc0c38a48994319b415b82ff1f0a32844ac54fda46a274c40ac32f03de40c440a81d123ce43daa7cd155065a061ca888844a98f1bcca634fd98876141c7ec54f5a7da42a489b549786da03c423f5487a142000c7ee541d8a0e455a2c4c5c10b114e4e23d844506f948d617b8a4905ee256491a940b272643229d9c43528393f2e7e593b2a46b48d417b8199144a4f1c52e523585ee48d44ac8a5728834dc49c9d541108948d617b923527262922a0ec43b288e28fa9c9c2f71f0a19b43279393246623d40c38958a46b48d417b925514b9502e1948958a07b1a7c81e5105868e44129ffc6712a65152e32d854aa7cf195ca2053d58b424ff27e9c65b1fa529ce2d68a72a2e70a649f3515b8b6e45ca41ac6dd22b5115e19983210c66115c41a43fd808a0ff297ac03325e94ef628e8628a7674c6c9ed539385ee295a939c0710ae91ff62db9173030e1ff292ac3350b8e3e0291ac19905ee28928e3d0af281546d62e085e3014e09d40f5822b07ee4f2c9c951a1824e1bf28adc51722b61ac48e3862b0b36491a8adc5170b1e165492391538c7213b280bc58f202d454628f91faa203146c80b50e5a2a61bfa559c33920552a4e549850715653e1617989589ee7146487247e38b8e4ef23eec43909f2456c35685790afa42343ee8f848f8b10a41fc83f723f20f2498692708db710a493886110bc650722c4c4290c1d12f63ee87e3211a1e3c2c5831488b7147ca954199833210dc22d86510cda0a4c34b82b705fe16247b94199833212f422d86db12960bcc15b87c508a60bfc4fb84f7144e28a428b8371089e0e0478846db8db610dc22d86510cda0a4c34b82b722020bcca038833104a0bfc65551018db60a4c34b8f73929e14dca4b46db8f8a12f40cc86db09f2528451346db8f8a116c0cc865112960bcc518900720020c9419a8a290c56239ca1a954d145a0ce436d4c958af248a22c4c2f3280e32ac8da445b833212f42c48c951ee61b7c22d84fd128a44044fe445b88b632527b9c9f709fa3dca64ac2b705fe162425e81990ca20bdc33682930d2e280c519895909fa10dc25b82f314ba501c370883314ae209464c8a150a5632522c4c7c529421f1436f84bd0332) (q (ReplayFast.packedGroup 6 0x12941ce403babce0b44668813500960adc0228753007630840ba922102b22cfa01dc1db0a8600ec03d95b9073e338c37b80c9019e2c4410c8c66abd306fc63395c3ab8633caaf3c0730a7e579698b8cf2abbf0adc39495deabc7120c29f8541091a124c673956919c1578616982b72bbf4b6c5d055dd808a010c62582d31741572e143827f0dbe0cbc1ac55c38a7e4b4c67a55c187ea47aaacac12d01d156360ec86030add1fe63fc81fd01294cfe03f853f0a824c4499f8ce308164dec670557981ba2f2407080e316da2e8401c94d98096435aa13c5a10b22572aa0bc12d2817032c91b826ca7ab32a461a82a719912cde05f80cb166d29b601c8a6ca75f073cadc53a3972203945b052b599520af462c52958c8a4fea943c15701dd472629f8543039e06d28d2c0bf2337422c05650d5a1164b8285cc73b02d12e765ce82c11915306eae28a56954746946894a7b874a344a536caa11fbd275629f8543250d045e08b814c933f075c820414d829a296a43ac65b10e9233e4cf8a6d14f606644ea48c9a2b6536491d48b38756108a435c3bf10d522160ed95b890d70764a2d47f98a864eba3c1cb1107be338a08bc1170b2218bc35881170dc21e0a08bca5d0a7e045c3fc81db0b3e190c2c8862f0ae256e445f83bf08f20fd4ac647f994ba1fe408b8a4911ea4a7455147f98c8a43dc5eb89d32816301c4358b7d01c2332408b929d149219542d988b3116e07f415b812711922ec43fc91d7020e2214abc872916422a3c8b148c98a7e29442a0811914660e7494a8a1490d721ac08b929d186a29244ac81872b8223d2435c8c9029621aa464c5a10c8a332419088c194ba502c4e948bf8a7e076c9d1488581ae087419b9185282d21d62d9957890d7045c15b85a10b224a7495a92bf10d608ac0eb905d235604f409a8b7d1a262ec48eb845308c2570a435c33714ba427c664460b96422ec49e78bd685532bec5f2820317b908be0e781b2822f22cc305822f0552321c08b93d50ff3190c2d086450b22150c2a0822b0296027c8cd411792b229743488a490caa22cc29f8a510c1608bc1548325190e16842c885430a821fe411580a7065e027c50189d320c200b41478a3f022e5694519942710891fe64ac8a5d149223d48ad87e9108a3e52154ca4921722972117c60b190e16842c887f910d6292452e88b312b20aa4072900f10ea306c0c388f5013e08ba43ac9590c8a502c19689d321ee23d2435d3d5065e191431b878327aa182c10e959505ca0ce413a87f90b3e190c29f91c9119e21d4464886b110a435408c86910cb245b414784ed117e1e2ca1388c0a7ab4f5419b55db82ae0b92aecc323066d5636512958d1491575e0e281c71825182e3c18b69255a16642c885411952182c3068c7b0f6210bc0e3837d0a56292445a88b1140633cc6038d1306de04bc97555d5838e032c13950b98b4216441148959217223d2ae9c3f106f9574629f854109420e62ae7d02305c9572623995cca393321c31b864504ea09ec10e90232b920b9285cc32d21711fe631b86450a7e150c17387f92391572631b86452b2a0ba408995c6ab2b16842c8822b04ea09ec811556f986a080c5904fe98ff63fa2ab2c033038a414289dc5910c5e1ac286fc0d100f51e0e3c1913b21bd4bd652883871429437e4ac929d149214fc47a81870ad630d2551c959030e30d23c1c53f0ad61e0a3dfc53f0a8256523c1d4eb14ae572489d82b70c8614fc3178aa3149232a461a8d132aca31ec68c87bf144a11e41b68131038a00cc2d58a51116a23d452d85cd04d6061ca1782fb07561e0a3dfc131038a16ac32d845d14a223d452d85470cd209ac0c384bb0fee4bd43df90deaacb099429f8a5715462924321862f1a32294452d85cd0cd255bca09956514492a8e89d95c9056e14ac29395cf1546342468f8b4b080e2852ae7cc07149232a461a8d0918f6071c06688f5030e1e02ae6c3b726e5571648d826711e9570e9b98cf29547570c1404aa181fe052c86b4a7f954229fc2838aa2a27744ecae255cb829608aaae4c6370c8a3f6c17481130a86064c01d8c87201e027c01d8c870c6e19147ed82e905ca571e0ab90d6ab8b1b8ca7555c38c6e1914125824705c9570632290f6ab7f00249e655bd8a7e15aaaddc28d058953a60f094e8ab730ef4a2d55b7818a41faadac1fb27f956ce1e283c713e556c628e84aaa0fb0eec83e501d8b5a4072ad7c90f04ce23a281fc347207e0a5c08c92c127f60c8c0fd80b902bd3e669668f98ab5b36cc2058f568d4b19343524f5d9ece3d742018db8a9fb1764a7e55ab8bca19eca3247778eee0acaad4c995067624629acc3b126b24a3a874c0f9001e0632259c04b009e12ca057d0e9015d4ca609d80e51fbe127c2368475265154de16081a0a6bf013c9af46b78b8e1adaa6dc19729b51afe35f8854a99b3ddc8399280a84f10eca13461b8bb6186a8c9c34b063d0cc62e3833103de464c35b507589f641d282fc65920bd51be1d783989fe719d47f941ad835a4ed2893d23b1f224ffa421c439224d1f8629b94cc8deb1a5c3538847107e51bcac346278a6e16cc3f090c88c4b1bd418a458d8b1a54da30bc6250c2e187c3138842a8b714fc2b851c38b7213eca2d46bfa15e456a30dc6bf2b52186c8e155a99ff6185435f5279867a49e2ad3c5ad0d4d) (ReplayFast.packedGroup 6 0x4b7c680423f810a054c31b864505d2190c257807900e6168439183230a5e262428280ab047e02dc8f98929120a1b7c91a423f84ca08c48f986df022e19cc1a08b9d047d1c8e12595ca87fb01242a08543007200f407f802d061601e403b880d02b218dc32186450952046c0ab94492b9d0c2e01e86430b221504317937306fa11f4a9180ff201d0aa60dc81dc81fb038c85040f9981621e401c86430a8218bc5978c0707724c3407e82a9117e03e45d0847c855314fcac640f98072302c43c8b2f01fa301c1dc945b17d22f940e38bf7019e2d5409480310a824c3422983b906fa012401e859f0b22150c0e781d517c22f7494d804505522fec1fc8085005a037407c87210e46413c3c28fc5058257445c342a9896a0c2a07ec541180e0ee41be930d009200f42cf85910a8657245fd82a917ee0fe41d580d1010a00b406e80e501fa2e1c82d92ad024a06ec0ed81cf03b22f745f48be117ca00cc16080cf07f90aa62a08c072b922fec1dc837d07aa14fc1eb86010aae3ecc5b68afb0ade2fcc5f48be5055206ec02383a5026232ca671c24b258d3386024803d0b3e16442a083b7027a0df486f83f89967031c7624c6783b63f325d0c3d7076a2db41548afb17ca031c2a0837d07aa4dcc22995c9110a2d545f48129013a1c1c38f80fb255a4a6a154c54303fa568c154487980722e8443c4bef8b5650ba5e4cd0908063402138c07f04e12e8629f855717e6100c5fb8541076a0df41ea83d715f64d9c383814f07ae2bec05e802f076a4dcc01e95c917f60e945d08b87273a06eca2d8c06974303fc05594d890f300e429f88790aae2fca43cc03910f22e8238bc7590e2d1cde26d84930e6d2db629f8b6c976b0e949ca4ba18a822fdc1da83d706fa2bec1ea91cc96db18147d44b3f9a1a123c5d64b1186561ab243cc03910f22ed21c0c6430a8218bc1c0837d076e11f243cc54110f20f541be83b9180d21e61d180c3083e1ee43879308901b14fc2ab4783858221e21ebc541076a574a185c6430a8218bc23e930c8077473c04a40399792319c5d08c6719ce33ac01c8b3f19de136c3c186430b3e13cc041803b16da164429f8ce307ea4c4420385110e22297c54485d50e6a05940a583dd07ae051c19c8cb3061620323c1cceb162200e4abc8b3f01061e0c67784db267e49d40a24783962200e459f8c6719d614949548ce30f06338420191cc8073319c01c8cef1743149c67a4039a50e338caf980391742578c5e4934517dd00e69438ce3009200ec5b68c6719d600e40728159201e33bc03e808516221e0c06480970e1a1f049908ce128df0ec4ae8528798ce339e2958cf498cf339c5f7812f28de2f246338ba101c64a1c0848c8f8e4e545a633c03b16da323ca378039009603948078085167e57045f780bf1792339c097816b0e761c3c8d4946f19de4df42058c66991f2fbc01d8b6d00722c4406295c317420394a6c946f17de2c4406295c3174205646478530ab872f24a378bef19ce4a1c9a255c18a5233d2a37cbc917de338c066852f19ce04bc29f854102d61cec387851d073a33849848b3f02b22e842479344a50f120c2478c66a44303149a250ef8096013c25749dd939627741c389d899e703948074cd182b212ba647c53f19e618042b54c6799c2312e29f854128dd308611081928e2b072c123902280772f24070803b191e04a438a80f50e3a1cf45f795c318ce275606581688ff3020406380948e2b00ec64782ab18424ab4679426f90661a2a01dccf5007614fc7d98cf2831f01fc04a403b81e200c432186450a861504137818f18960114af8803b18ce06fc5f781270ff233444ea8235167e012438a8037010a4a1c01649d5abd609bc87747f9837e011411995eb21dd00ee5f789d5167e4884588807f0076063c62595f1008a09bc5478031024e1fe461081bd20a148864ea8b3f03ae063c62595f1008a09bc01885430432035c61081bd2442087413f8bc90462020c5f781270df61c4c05652218a860864610803b0e3a32cc1568bc901c2488407a49d580761c74024929d18422fbc0938715006e021480780dd0f7e32cc15680f48f7f167c2c8821d2b811c56018818f189657c494e8c21037a09bc0228bef024e1bec39f80e91621063e1378ce3039a408c0c780cf0186319c1238b3e84df0e7caef418f831e27541698ba1023e577415b8031209e1cb496d418f839a408c11895e10e5e1cb43b78715031e319c1238b3f0162100c67087bf19e5063e0e69023046214fc2a181c3184233cc0c7856b03fa17ac137403b8e5200ecaf0d5e113a900ee0188c4b008a00ec5d0811f2bd257b437b95ef2be357cc67155ef80762e8406f95ef0e520eec1d795f119cd57ce0668beeabdf00ec5d0872901be18dc322863d0a7e18bcaf78ce7255e0da4af8d30319c157be01d8ba10e52208caf1852519dd57b61cf95df110a33caaefc53f2bd900eeaef803b18cd579605e93b2abbf577c62581bf18960114018853f24421bdc1cf95e4abdb4c5c96b55eb8a7e17ac2b58cf2abbf032c5f7403b826a00ec87a491d8a7e15049bd403b9896577c168803b123a33caaf3c0cd02d524766778cd10c6e166467a8c4b0c86168429f8fb3262e4b4c67183b3077e319c12d8ce10952339c11984890802247201dc03b2443049c5f7403b806257a401d8cf2894b))))) (q (q (q (ReplayFast.packedGroup 6 0xe403b95c904be0f5c01e8afb07fa049c1c083d52b9a114c442871f96421c6699b8557951e1c74adf809684bf00f4391855704be342463d8719038e32a212fc5570e461c7c12f87198e32011c1d1880c84bf00f403b80390b32168429f854303764b1467081b504be06ca406c0f907fa049c01c80772b9a114c3858bd68e330ff401c80772b9a114c1db80f91a02574438c471f9a12155e01c88bf0e4603e41fe8127006200e403b95cd08a60edc29f93cb0ae206ec0e785571682203438f86fb15de0e8c64b938f184d2bbe1fe803900ee57342298c25271e324a406c73f0e4603e483f83fc8e4700f407c80cd019631b21fec0390a7e155c01c80772b920e041ea80f9007a2d840658b7107fa2dcc1d1872308461f043a1816c8e4700e403b95c90a7e17ac2b58b7c87fb03e401e803900ee57245b080cb07020f542a183d715de2df44428b65025a05cc39e8a8f013a07f410195a316b100f601c80772b920e041db859f0b2200f41fc8b6d16fa00e403b83b70b2257241c0859f007a0fe45b683d52b9a114c07c8b2107fa2f5a38cd34717610ff6062931323124d2201ec03907ae01dcae4838107aa573422980f9007a190c32283fd019a1e146828b73179a01240429313201e1c94077879309fe136c0ac8d0687fb00e41eb80772b920e041ea80f90e462dcc5a883fd164a2bcc38c870f0f821cec0b58061083e20342018b7095e700e403b95c90a7e4c242ab8b7087fb150c10c803900ee57243918b5907ae2dcc1fe83b701f200f432186450092021438a8f85201e2d745b280ef008a06f409695d116e22bae1d18dd48e4700e403b95cd08a603e401e87230092021480780dd1fa91c8e01c83d700ee573422980f90e462bac5518b83007201dc06b803d076e04dc03d81d917ad2a8e0708fd48e4703e4093803900ee5734229804b009e2a8c9a3803900ee57241c083d501f22e9459483a30e452bae07c8127007201dcae6845326692a8e07c8785007201dcae68453268e2e9a550c3a3209d29ee6718cd494db1c74494c73d02d91dd699d80fa8edf4dac37b470b81c21bf22b7c1db20b50c2e0258cf284e719743ba4077807201dc1dc827307ae2cbca2d427380ee190c2a08039261a4ab4317847d01fe04041dc837d01f2167c2c883f912522db457d8a6d04e631c4609812f061647242b781bd18790c2e01c88bf061515be1dc8b6d18e215049868453007a14fc8e48af3187a4abc5c880451efa29ec635430b80720ee42c8854106fa167c1fc8b6d01f22bec98680ff07aa00f42a18c87005a01f49b0427394da03e403b8039077216442a0837d0b3e0fe45b68afb0c864c34956862f08fa03fc1ea8101007a150c2b7830b009600b403e80970e161dbc95695bd04e618041018c3884e756f42f58272861700e401e8077077215041be86430c5e4c3423e8101255a16442cf83f90ade29b407c8b6d15f624a41ea84530a7e4abc1858f7d154630ac1018aa08adf2db429f81bb2bae070c0df856f182e52c46074aa3a5622a841018b8b14f63092550d2b7013929b603b8039077216442a0837d0b3e0fe45368b1a94f70e940584a6d80720ee45b68b05255a2bfc0e1892901f204bc01c83b916da2bec29f8557162a011c829407781f200e401e86370c8619143178077076a0f5c9b9847d020203fc550804b14da2bcc53d80bb0196031403d8aeb160a1c540eb95da94f703e453d812f1a2529ee01c803d00ee0f5c321862f076a4dcc23e810101fe2a845798aa30a8200e401e804b076a0df41ea83d701f214fc86b80d50aae01ec53d81bb15ee3f6c4949051008e2f2ca2a8b1495ef18dc32282e5253a24a45a0905095e7012c08d90d702b24df2551c04b00720ed49b980ff07ae00f4ae34a6d807201dc1da93730c8618bc23e80ff0a82150c01e8aa1009600b41be80ab14da549a550c03900ee0ed49b986430c5e11f42a0837d07ae00f42d08543154602ac5798193219a2a848e04af381f214fc01c83b5255e3df453d830b25620f5c590803907ae24a407c80bf0a820ed41be83d500fe4d9c38387030df61c3c43c823101592a8e01c8077076a4dcc321862f08fa040401c83d7076a4dcc229853f255e3df453d8af3169603e4062802f0a7e00e41da92af1efa4ac401e804901aa01ec0dd8aa295e72c6c5798b15091e03f457b4afb819603145824aa38616414253dca7b1a010c2e0978121175502c62478fdc80ef03e403b878500722cbc57d8aa31696344c61a8041025e00cc0b5873b0e7e1c3c37d90b710f20134118830b01620eb45e44b41808e01146264b3f9a120f7c5904905967e33ea11fc51f022d01de11f803900920c2c03b8b2f060908fe01c8b2f15f6241411f8534965f01e4035830a95f7150c0c84905969603e43c28afb154624145eb4afb825e04b464d4929806600bc57f4905808203e401c853f21aa05ac118873b0e821c3c2ab8879209e00cc6139309184921e60dd9023216d1e160668b408e47100c85543fd806200cc5ac423f847e0ff4305c1590a5d0ff60248039007a16441c09523201e191432180ee847f00e440680f9047e3f7c5eb8d0917621c8ca1b423f807201241858079101a00f407c86370c8a14fc2a1854101fe00b41fe823f036606d412a82e6847f02142a18079032208fc305956f18f508fe11f87239a26) (ReplayFast.packedGroup 6 0x1842808c83720224032851c33922d9039e07394049b2f0d046cb50a1851e09ca84cc43924f9424e28b906ea11f26fc1948944a0fb08dc66c507b818e06fc84c87f88f674b54156874b0e4203d21cbc1b7037201e40158396881b19d41c385d70a0e0f1c21d87b3081941c6a39907ca04751cc9af4f99a8e63e6280cd4732a21115ea398456a02b51ccaa1500fa8e64b32226d47308993faea3994588f9f51cc3e74fe1a8e6500a7d8d4731f613f5ea3993e89f8b51cc9f54fc1a8e6424a7ded47327813edea39907a9f6751cc80c4fada8e63eb27d5d47322693ea6a39913289eb51cc27a4f85a8e6467a225d47308953df6a3990709e8f51cc80a4447a8e6111a76cd4731f793b0ea398fc09aab51cc7db402da8e600b25b0cd5516c23b941ed8eda96c30f845b04d559aaa354c1ec8d509b2f066c6cb4dd58c86508c01c4da98caa3eaa63bd53d18ee20c26cbcff320224ffa6c8c5370cba0a3441246c18d82569a0d9c5e90bca06ca67ad47307763faa679c07907e20e0a61ec5b3226d1f7634887dc901f16dc4074aa1808e2a82421c69510851c560e18c3c8ab71c542ad43d781820f5a677c0c527a12ed60238bb48c4f1a4431343e38b6a0f8a675c5ab287d339e34a958699c71964a7c4ce18cae49ba139c5b704e523760f288dc962316ec588455f8b36157a234c65b08d11de62da87788aa319342a840f5823e03d2141c247050533760de936499b302fc9704cd588ea46b2407c653101d334e27b90a28f8b17043e24cc98cae544a65cc66f249532ce3299434993703149934c8b8d2251b2643c693270d1ff632e87fc98ff19649dd43cf8b2a0f3a63dc69528d531de329924098e3193c9194c6d8cce4f82635c0352631318e1b0935488b71b7c22d4c5fa1164c4262cc1c725d503d606f80f497070f6c0038707012e00140068b82954303345504c538de21e2414792290afe0c4224cc43b0932457c3da87cc8d031a04a324c4f88c6037c08f921a895f18ac31884ae989b200c9268fd28aaf05d42ab4c4b825e05ca3b2c5690ec9311ea3993429883124c9a24c3d84064bf4005818a98730edc8f1476f805e1dba551c0bf154530d605f90d485f704a415582fa98570d741d08376984f0e9c01a80cd025a1bda3c8c47302764f4a1a1c1070f220d0a612c6830d0a18e43158f7d07360ec423c48078cd617441c3854f100e103260bd4731f5a18142b64ac38cce19bc56148418c9a19644204c13818a4d22607c3a71e8d2fee28686c297bb17443fd9432979710cc5e4c3b508f52ef609880cf1fb92ec611b82351d852eae6cb8d91046636a25d2c28d05e62d925d0c12502112e766c48e5d046a39825c8d47300964292212c025079a1094a914b8b8ace18225c1c03507b60e9c8854b7384ce4f7a5b8c66b0d152db619d93d696cb19748b049db8b6e276a5b0c3df1db12d7614791c496b30ca430d4b558cce447a30dc33f03ce186a5a8c33f22d92cde7f08802965f13e432b85b921d6200a594c37109fa2c6a592c5cf0bdd2c6e8aa90a91f192c5e2e785ad0c252c562ec94c2961314248ab4b05878a13ec8864aff830e53d257dc5d90c252bde29b908e95e716b435544e78b72139a577c3db26cd11fe323847e94f718ac31c847e94db04b46e9403b80fe02f401d93b293b714dc405875b1f4124f632d90b091bb456c19394e680f751cc03d48bfa4da3de2406c3711f191efe02680490b4a166c131428381a60a0a3c2c0d51fa11d9e06a84328e47073c1d992fa875b0eb4aaa429f853e4fea38fc0d5075e4bb41cb455b848e4b942ad93968aaf06241fed1d325fd0f5e11a826c87033f7c23684750c910c2e2e785b30cce411c42a936f2ae242bc92e425f882614b210cd42522b503ee2da927a80b34ab4603403d8b3e16441fd403787620e5a00bc0c5007a005c58b80fb1641005e01e80cd00720db42a180370432005c3c287bf184e021465c8bcd00b20c2c5b982ad1fad01660668017174e323c0668017007a1e140248037010a403c06e8715189e016408382c314f5005e01e80bf01f62d2c01e8085017602e41258231002e012401b900f01ba1c5407d85430432016402d8bb118b230d466e830b16fa348c303825f01ea1c6c39087510e964d948cb92b503fa267a12fcb7d0a86086461a82ad25421d9c66440fb877a2db200bc085017602e401e8085009200dc80786430c8a0414077824b191e037401e87150092016405d92b3020e120c625801705860b046698c8b2606075c09c907d19b1005e06e8c47189a0afc9818c4118a6075c00b40f9a8c2041a01ec0cb18ea032c0668c6d007200f422e8c710a5631fa01ecafb166e012401b8085201e00e41b686430c5e00f407f847e807b032c57d8b37019a31b405d803d020a012401b8085201e03742cc86430b42191407c8c7702ba2ef4077832318c602e412d85a10b22052c62f8fdb0612304c114893d13b6061c46e40f982da1cec39392b30906124c6258c6a807b012401b8085201e4e8c5de803d00ef29b4989403d809200dc042900f274600e42318c74807303e401c825f07ae00f457d83fd024e1c8c38f933701f200e403b95c9007a2bec1fe812707020f54ae684530e3a155c07d8b0905564ab457f471f81f200e403b95c904be0f5c01e8afb07fa049c1c083d52b9a114c38f472381f2)) (q (ReplayFast.packedGroup 6 0x19224f6c59713d9396e2f5856b1cb639e296fc121025a3852953c08328ad43062a090c0a49b19fc71d514f8bd6526436e914ea3370334021812126c64d6a71dc0d1010a493271cce3b23a238e28a7c0d1010a02e436495988fcb038c26d87e4a21703340b5873f0e821bec5508c0e9c0b010c7024edf819603347734d958196365276ec0cd017e36726dfc1271b7d3b6e1b68039044e085498d85a69bf30cdc0a84d3b8dba0cdc635c69b0d960c64324400d86e60d6c1ae83951bf1001e01a8043024631ac885800706b600343838097072a34ea750c1c3038e4b547504e3d80fe03a48cd873d04ce4a9a6a8cd511db638f47298edc9c13010c7044d539dbe3b9a3b7c12d16c21dbc01a800722161c1c006914f012e354a8a7c035229d1dbe6a8876f1c793a7696a8e9c9c4f011c0218e26832705ec0c985430c914b567ed8eb29dbf0e9c76f4e9d838a3a72702c047008a38128a7c12d229d38ce69c934b1c65396e0e28e5a96d32da40e893f303214b360918dfe9cff34fc5c18e7ea57b01340e5807a994308741408ca1066e17a40e581f5069a098a536d1c114d9475e03f9310a34f03348d350f18252049c08f8df69ebf01248784015802a02a2731c12d1705361e16191d69a6b3da41d18f5e9a4f349c06280cd1aa5349e69a80c91cc502f66938d87017a34d227fc4db09fd1b2637186cb0d92058a6dfc12d024236fa95ac04901a201ea8d3c0bf1b6536568d388291b294ac628f8161250e0592920c3b52481349e06280bf1a4d4abe88d8ee2a31346240a6524181b249028d9d0c90caa46ca954c51f0a654a86133891690cf219c133885c909f0e5488a40f981f2238420a88e281f317ac133884f01f14a7e1f8923ea53b038c95e529b8042046a943c69b24461b2c0754eab9cae35cc20c8eaaa4fb04d4169811aa4f7080c04e4d258182031c6925275804202a2937c0bb02d149b623d844525494936a4680b8a493032c924524b91d6099c488524981823632920c01526d148ce06580c71a6d1dd60938774a437032c9784e5381c6472a6b6cd6d0ff2394a902c3d9260945b61ae916c85bf0b7c9d44ebb846a00ea759ceb3240a06fc75d52059d9e3ace0e081c71d653d9675e81bf1da13d3616894fe9aeb0bac0544c2ba3ee30aa4b7c12d2ac924fe0e581b091fb24fc4b7833f11f9113614b844c858b0bcc0cd82c4801708d40054d7182521bf21edcd7507b635dc1ec8d7087b70f6c1ef8f529aeb3d346ba83e11ec947ce6cc84031dc5478e7ae8407080236c26f1cd7f0806378a8e6c379005943ce21d90f31fb1434e8698f84a0e301248384fbf83a2085c14447e787b20e9c064841f0f7a1eec3ce8a8f1f7e4c7a3f2c4ff0fce1f943ce873306e600340a251c98c66191c23c51c786ba4cca8e0c12b025e04c46e150e982520aac874519fa6fe48fa844c12f2111463606d8605077a10ca124c247272d083e0bb8249009a0ee4942820f1e8e4c6a557c0c528aa304c0308aae9d4b1a44a674ddf9d4a3c1c1558dde92fb05fc0da436986d225f41cc4939851e0a4c49c49a98ce619bc33889a8a1e3034c03d50ad80960134171506f809a073c03d4fe7825a31620bdc17b03253b960f2951a9243174c2e885cd1241351e32d865f12e9260601a8033005e351a162c673058925f6014802b054125064a0828d12f9250e4c0828d128533ae32c83291099314e19f8c7e97f714742984aa5838e4142290c5212401259e324847906da00e2242c66b1fea1fcc8b3854f090a1a2a489c2f30cda1a3a3efc6b30d6a18cc8c64769851e2bda2a3c96712e6197c55244498892286427d89f4889313e427e89f8888708cc3b4441984064b2a12fc0c525e108661f8837a84030ca462941ff8b56193c29b886510c624242e8820112361a4c3338219121e0f1caba850b10aa1b0cab890af0ff6204409885470a924f9459283a9038607fc20c90f08433080448d86671212097c4858661088608644838ceb103a1fa43f995468433097c48582190402246c48484490b8a0f2c837890d0a5240341fa91c710a9097e100891b121250c44838449121a12dc5fd42198402246c4848fe72506141448394f10ec633aa100c6dd106a243c10089070b561a5448483c70ba223ec8038537294e0cd448188d303ca0862100c9110b561a5429b83c5040213dc27d890b12324954817833311f6234c481915b03ca1fdc40585d112110806488864f0402246483a88470ff633ac48442019222097c48585ab0bd6193c82485c711a60a04489850504021f7c427c41512111f7e33083c524920db423c843509ca1f7c857915b11f5080628283c50b561a5429b85250992243421d84e512121f7c2e8841528323b94100884e9227244412f890b078a14c4264890d2322246c89589091226141c20a880684bf0f142d5864f087231341b890ad0a0a492425a825ea3230f142e78787253e21522c2c5850b02537a8c4d59111fe0cf4481516da69a0f6c902472b81c6051207cc9fd04ce241a005c1bf0e561c4c0568009001603e28b0c0e3091a04228afc0bd2116579289bc33f232144d62c786d0a26704c497950eba8ba1c4286fc087015142f685e820ca1af0f1488650d58baa1e1a85bc0d9086542c61da8432a153074c17e5099886214d21f3c02f006a13dc1e285af07ce4262852c43104fa) (ReplayFast.packedGroup 6 0xaa43f28e3b29310046008876f1dbe05ac39f8e270df51dbe0088dc71d1a3a4c3b78e808553149c154406f80e601bc26941b38dba001c33181b28ae70efc2b9897380ea134a0d9c0070366149c365814f1fbe058a0d9c0070d3606ca4b6c13d280243420d9c0e7029d05de0bb81b292c7087c861488183b23d7a43ccbb1175521bea4e811a909f16548a6426f8ca6209413740119b7e0042414c3b10735088e10982228fcb04dc94347818d9a1a6ca4c8357017207c486d45119696347c5eb8d190a2234223b7c3d91d0a4c1471b476d83ca4b0a2f7c5ef11e11b662d5864f24b25512363c1ff122117be46c923511b517a695088f088ff10544ff441d865a23821a9c933065a236219dce0d1dea0b0c75b426d8b2a518a116ca411452282c2068a3480b3102c9c5400780b2001c34d852705fe0b3433f82d11eea16641c0814f249a05920eec02d088e0daa02cc52700b105ee093812d1bb103ae093812d1ba10166003813700b207740758059069e1b740a7815104420cda02cc4c90bd603ac9038059083a11cc7ed80ff08da11d4003804b0d36548415b867f06a63dd42c982e516d216742cd91e702f64b5403c81fd24aa0e6c1b5900f00fa027c11683fb064a14ac19d892108a609b47468ee708fe1e0420d8f5505af433c509426d85ae0cec2f485ef0ede05b439e8741151e1db43fc8d6d04da08cc6a645ef94e61f942f745e99d0a350c8b68e8088ff3ae478284431ac5107620e8a7b0db217a4a68814e883b13240758007026e107408d814f02a2009c610441d9baa1324003813708e210720eec0ff0992488a075c1dd077e03ac00381370bd613249118029109d07760758007026e114c2f584c90a561b7491180dd01fe053c0a881dd02ae11fc7468d951faa379223fc6b9105211fc7ea8de91b8237b42888d7c88ff1ae474b8e931c6e14446c541dd82ae3282075c5eb240e15ac23f80ff08da11d40759207000e04dc025869b099214ac26786dd023619fc1a98f750b2616742cd859907ea0e6c9fe836b0c9229cc80782db25624934059815300f60c9419b81dd03fa09942f787e51e3a3a3472b8d73025a4ae22f7c9210bde207440d8ff50de21b1c4b18977106e25b23f2ca73124217bc40d86f1001a280420a8a128edf38dc72a8d331cc6393223fc0eb14f61b642f4859d08fe1b743b787e52bb205423f2c6d90b3a163c154822a8edf17ac1408417829e08740a840eb8dba03aa154ce3b02c903ae2f58007082e481c2b585eb000e105c90383b708e604dc075948f029e05941a4829d20760a0415492b481d713240038471076e11cc09b81510e160db401c80eb066d1c2e0a780a71bf103ae20e80ea8d8f43241278972883b19fc0a78e3b256103ae1b680390d36046c075814f0d8e3b6a20dc5ad24c2003220bc36d007211c409b84c9250d0da6093870a801b1964ad34007800e003409e819383a60c12006c527001a058a02cc3bf209900368a781530d36001c3658e3908ea11b48a7800d01fe14ac0c981fd07ee1b745398fdb0672114c10b832f06aa1a6c02c93230c9200e495692d7258a00d443783690fca325a19dcd270675001e293800685af303c7aa83a11e9500468788dbd0246370a003c163000e0d5417f4007800e058a006d14f08e6053a003c4cf0a56453c71c847508da11cc0068011000d05fe75084171d9d004669386dd07ee29cc4c080ff0672114c2f5815302fe15d42b591150e4606ec29f854d1a7631ac0fe801125be05ac39d875105ae358c95c8e4485af37cc95c8d2f1a9247446a540119a4e0b5c0308121025a34b470d8e191be200443b742d79a4e0fdc20e83a708360b5ca0589bf128a4f5c500441d9a4e10743b78b83233634b23b7ce1126ba357a20ecd2707ee10745b088870edd0b5e6a88e0682ff349c0bf8f1d25be05ac39e8a8f082e0d3c1fb8a7313020ce419b81fd05ae0da220bcea11d390b5e7558d5282ff349c437817f069a31ac01c92d710f22e0c590417f90de0fdc53989810d960ce434d833702fe07f4a138649082e1f940dd8eb305ae25f220bc3a7082e106c6b78aaf1ca921be090812d1c391f9669383691e1e2e0c6b343699a4e0da420ed40b20a2220443793d711590da66938e090edd001e00683691c7211cc2368475099e13248a7845302a631ac00343698bd614fc2b58c06800f14ac19d86cb0dba17ac19b81fd06d2001c2ba911500e2526434d8395004a43041a980b8800f0cec7e3800686d33a2c71a8e891a7a394c6fd40079f9e260473c8dff259a010c003400da29e14ac71c847301fe11b423a86dd099e134426485eb275610740bf800d0bd64eac4c0845302a60cdc0fe836925be35cc95c8e5686d30da40dd8f5f29310da606685eb27561b2c34d949901a64af41aa8369181e38148858121025a38446968e1b1c3237c4008c011239510761a68281065e054a006ce3908ea11b42f584cf275603fc0bf914f0a5611cc26884c908a63a3472d85eb27563f1c4c0841d2932034c95e8e79259a001c02280431be9001e73f86f7151e1e6c71983d9170600340038d36883b10740648d391a5634fc6a087e51a6138e68a7814e9a4f032c693433b9a4e033c0638d3c8543245c19d89ce82ff48647da817f05ae0a82607c3a3181d37563178dd488ff18cc23f4df39c7237ca02cd32300b2))) (q (q (ReplayFast.packedGroup 6 0x432483c86a69ca710dc8f64e3d8cb23a926b9cd730c1d35262f1827527ed20ae19f8d4910550aa606082a89c7707040e38eb482f305e49554e3982020bf271bd3931fdd259e31786450c86259a71aca31138a0ca44a54e33876a44b2713c3b52811387688d8fc325d1385e2df86b49a9b17046a64e11877241ba704c3ab1ec5381e9ed8de89283165c2ce860c91671ea44594937926e25026f3c4631bcd381609281311bed213e09681211c2d190631a864105cd1c16382916287f718e423c41ed8b92213c81883fb03e207b48e64e01a2e24b624dcc9b914a501ce03992729bfb048c6fe4d418b7635026ffc66724561a326fdc5cf29de13aa6fcc5370d2e0a3ca088f8c9beb23ac1b888e08ed31a5c3b44de98bee37a26f9c0bf254d37b607190ea9bd317f46f2c0d921bd37562ec86550c2537264a6832d11d1371e2db81e5030e42f47c64d7d8a6e16ac74d4aa78bee35f24dcc9b9154d370e2ca859b0c1d37066d48a529b7f294c4c882f312a536f60a689c713160bdc51d4dababaa032c91b4d738bbe35ca2b9c0ef053a15cc1914d739ae655fa01ec03906da029c01e4da9ab3e287a6cac8530ee6215485781871b173e34a4b82b29b0f04f482e4d7d8bfa169a54cc1eb2532178c54c46258b7607943124d73877e0eec3084b69876e2da26b7c9cd246a26426b6c98505e6251a6b3ca1f14860dc44fe427d8f1e4dd213cc27704f201ea13dc27b04fa01ea6b1c33d1321354e27c882e9aa31a4c33790ff20c502d62f180b522c935368fc860c9a9736a42d98ce7108d20be80d86a9107e1f647c1882e926f0a4c147893684e308dc1384d499f2244da6a1c28f0cde0cfc89b8f91062d35062d988ea9a7f17642de81e5247645bc3c7861f21c134f680b86b09a7334e41fc4d3ba6ce473caf24417882e50a269cc3c9287528ae515814e849b50140a74241848209342d34d339b5608cc11b8d929a633e6caf246c181061b02697c7a50719317e07192b2836b06d41fb46c1819a317a212c5cf0d8102860508424850f072c1434a6d824e29b2695c0c724f5250e2d991b2927324e44a14d27825e458217dc1c505f50f5e0df83d69a4b07548cf4219876a08620e4c1bd273105de0e481769953174c9164ca1824a521a64bc64f2aa52b063f4944e8617194c1854abf8b4a3ef2556d283066a47aa54cd06f04b52a4e32695a695233b5c70582bf1da10e5e2ac83968017399c6c680c100151cae041872a836b0edc0da9494950b50b42a44a8186a24a424f0ca9913c2142c2848a8493c32a342868aac935f2a445498a8113c20bdc4d74a9395262b02558cffd0ec62c92548ca911562141c55f4c6b825a048470d42df82ca0b7c0b04bd78b5616c44754bab9d2a35141f08e8294f73a4c74083e11a850f3699687e48023004428f8a7b02760f3410d4973a3f652aa3c0c6b30d6a18ac89a43cd879a29ec28f801123f64cb496387e502c10f36008851f079a163c36b834f0f0217142e489728f03004428f932d14f61f942f58bab0ece05821e6ca7b0022147c8fd84730bd603fc3c08bab01aa1d9c05c83cd07f51d9e1dd87669763048471e4a7b97ae04dc008851f17564e940a78bb107e229ec36a9283069e1c2a610c90f09f62462607d1e32b5a3d725ebc0110a3e47eca55814e9763004428f814f1762303c2f58bd69763004428f814f181e17ac2678bb0981f0364299498f8cb2263a5ebc21b28f214ca5d8c4330a652eae00892a8955f2abc764498f8b5a400cad340bd931e02f25c1c127025a376a5b4c3bb07ed2d2e6a28e9507be3a3a59fc0bf018a34a2590c2351d992abe1608e2894e73b5c7058eb51b0e3732005ce671b1a29cc700800b1cbd29ce73d8e010582397a0dac3f70b8a06d41fc47dd8cae1f72515c47307ed263e0658d2492fb030400549778fc649d4081496d8656272a43cc65922ad11262248a23140213dc51e47e79dde37342318ee08d9741540a24543a58e053a1a4c8791756150c76a401192da149c00887e70d9638ec0b080e50f010046008800700de149c36e834912e70cdc0a9496d800e01bc29380110dba0d246fc481392762524499819912a90aa609182a88f0305843c0816486930d3c1a4903b02ca058c05c813725351b362c8859f07e91b267a391cd03b915ce0fd802c8a8708ec7584511ab36288a0c8c98f1439004600385270a2215cc3f386cd002252744b64011800e1b2c09d84d3222e1b7433180110d3604ec26983bf0366039c364854303224f523f3c16502c649343f2c0e52a411e0609b92228d9325444a386c912a91dbe335866914551b264a58813129115ce00881508a2300440a942a98582002a143c245050d004600386b90bd6004429f86370ae60aa4293852b1c761442154c011000e0aa429581b32356301c5908d19167e2f5ca418ca885530044293853f0a8255a401c852b16fa347c5908d191a12340420087e6836b0f241bf41b380f225ca0bdc06d00d2134a008c0110366089c00383bf09a604dc2f5857300de149c3c09206802306cc05381b30442087436e852b000e17ac0a59495055219ec33f896d02fe004409b86c880233724269928b00f20e7c008811b004e06d43b78edf0fca05ec82847e5808e0114763476f9b8e3a4c7468e791d0238dc7428129240900466e480108553001c36e86630a4e) (ReplayFast.packedGroup 6 0x8fc5cc84a5864216642c8803d0a4e1824a75436986d21ef43ce92091a010c8611f803906da1b3401e80350b32167c32185910a7e21ac2b583bf0c1e16842f586df262e516c29381170376073c276832117ee300c5f083a707b20da402287bd0f2a1bec5c3946f17e60d7420083890a12297a190c59f0c8600f42cc853f0ad61644435860f0a4e13b411f803906da1b342a083212ad213242244321807a0efca2d81cf0376166429f856b0b2221ac30786df022e149c98b85eb0b4208fc01c803517862d041908453099212941ec83690f7a1e7437d8373025a0d7464944a58b3e190c276841f9db6341a190c59f0c8613b401c836d0d9a112211fc03d17fe346401c8d05074e00d429f886b077e31d498b945b193e073c62a80451fcd00f62cf86430c7a259c5f2803d047e0c84294842916ed0da61ec8422864308fc31e89671ec908fe5f2803d0dbe045c2cf8643047e14a42768d1726fa3b6a11fcbff0a7e1504297823f064212945d64321802e14fc2a0839d09060c8211fcbff0c7a259c11f8fdf002e2eb44828321a68a2f4a11fc03906da1b346868be5007a16642c88b7908c208fc3068b7917fe2f4c20b8aa3168d08fe686803916f2118467d8047075214fc9698c7516f22ffc00b8bd3255a0da40e18c2e807b107c48e8be5083e14a47db823f0c7a259c2cf85910a8212a4a42803d02960c82254c53f0ad600e4689845d0951107e7db853f0ad618f44b3803906da1b3496b841f070a301c6898d09002e11741ec8a6b14c6299453388b914d2193433485cd0a9e201440487f510724fb44b7917a883f00e47db853f0ad6301c6898d091a02107c22e812f07b20d74241879e883f00e41b692d70d9a18f44b3853f180e344c6848d01002e11741ec835d14ca29841b983870f361eec20f423f8a7e15ac5f2803917d23edc3228d13047e14a468f891d1a0212a41ae848907aa1e7a254cd1f0b3e190c2768d130c7a259c31b84a91a0212245308a9d09f62a7a11fc53f0ad618f44b38fb70c8a2df4603801700720db4366852f1a1214141ec8a6b14c629a4533823f06161dd25f2c53520c253ac214863d12ce2f927dbc53f198b15ac68c4cc181b60eec7db4cbd83b646aa322c64500712f962248d1c978700e41d083a719ed2e662cf864316ef13b4224464588ba118c5bb45a1802e2fdc0678be48643168432283210c7a259c01c8fdf237a32f45e18b99198a33041d4845d2539406628e87e49fdf220c4388329115d3d9601c836d0b3e16441fa8f649f1b117484d4f65a0c211225f4d2d125b92e5611091be970f2e545f48123170d2e56090812d172939cead08a10894f129c3f24e3ba706057a702ce3b1ec937f6113808707a5213e702884f1bfa39ca174c68505d11a3e333924f0d1d3cc6820807928a13abe7f7814c9bdf3cc46f782ab1d5d3afe7c689449c430fc43f843ed94b2255c179899486770fb419d8e2105823afa3b5c1bf046a0f5c0cf87550ed5405e6998ed71d6a08ec6cc4ff79fee06c2801c59721753fde3b281b89feb0e941d48f489c070eac79243ed86760afc15e8e02845f156411743d387da0f4a138c1c704e13df690883f91efa0c8a7f7c6670ce6264a7dac6670ce63ed27e7c139252d089e10a82270b4d17a62f48a529f0b12ac0278f849f8f18ac31884ac880f030c20391a89edb28144fa8a251432407c5114e099c123db27dec8ff2abe245a7dac66f136d32860218ca099a333442544f4f9d7235b4285814c9b5f011c0208dae94db080c0c5441f883e0eac7a7412994da47040944e05825e38126e2c9c1142248d44c241299ce604a40968dc49e9f0e9c7a74f9b928e2564285894c9f23273c17989789f1b27fc17989829eeb0eac7ee4d6d9ada28427b1c1870b6e0832749ce93297d3d760358069060a42b254cca9910a936560f2869728890c5e32e8d9484fb0cfc13e83169d6f20a475b4ea59d4a2972489c65312253d5634985db03c240827a5c50529e13c76ad78a38950b16ac5424dfb887637ea789c94914420bcc4c34f0f941210544fc4ec79d8e241a773d4f11dce28ea555c26712152a0e555850b0a122a0a555ca8b0a1a2aaa773d4ed29e228ba76dcedb0a1614245034edf8bd24aec9254edbaa72282276ac2ed05ce4afc76c4ec794060d044c1439980560e6275cc94d13160bcc51d49ab8ce226aa4b5c64d0cb225aa75bd07307393ac62e894689d57282441b8a369d4b24641a089949d4316ec7c744118bae0e1c3da88090822536c7f94e9d8b7223824d5c6731355285e50b959d145d3a6e4c58a19033228ea74bc6c712293a56133890c8d8f1b1c48b4e938de6215ca7e4a8d8b62193cac98d7c93472a340cc89a29d1f16fc37086b09aa314e46a84e8da30e3eb2745c5090d853a264fa819913053a16326868a9d0704d407649ab8cce26aa740c6710cea294272bcf771cae3c4a73fc33d131514462888a58952b53148064927a9fa3fdc8c549238cce52d2480c92712460bdc480426f851e09ba4d2c9a5152939e62f381ab0ac90a8e3f986530b560a8c57b4d4b8a6e352a21ec53b087a4232731d17f0bd912f625e84ea8f7f4a541a5903d0f7e4062273c65909cd397e22291429cb70bfc93b93f09caf04148ca4bdd8cb23e2a54cc5af17b912f634b84bc816b0d4413a80b51531259e31b89669cab)) (q (ReplayFast.packedGroup 6 0x5152240c48109dd2a9e071808302852a7e07182c3020d242e11b91a491bb146c29848a581be118c07b47ad8d223a8217cc2f91ee90f8e3d683e2910f16bca1f45d78bae14e41e386970b7607943b68d9524a220fc26e8b10901f1adc47546c38dba4542137c9f7101e221c4ff84b7086e19c434986c30dc2385c4a289fb066614dc13789be910f14344f946c393fa203c4fb89ff096e1b0a407c8a5297627d49e389fd128a27dc4ff925511c2221c4df89fb087f0a3c19386530b9e19c40c388dd1966203c13986d9150a071c135843e914b27dc35c89ff1112260c91a89bf08ae27e428488a513ea12dc48589fd0d871b0c4fd490b93fe260c35c9235137e23fe1999556914b27fc92a88e113f648c44a247778a7219d472988368d9f335c3678d0e894f0b84253475d8cb23e54196918e8e2f4dc41478776833b08d40ce836f8e2e5792159c5bb0d4d07fe15993c706de19842648a2d227a23bc0ff8527096a480451c89530876294c52185b70a6e199c349875d04de27323aec50906664f144fe83c51eaa51c448a436f856607fc2938661227a132425a920106de23a447388f11d1623aa1b7c1ff0a4e480415984c906de25545178a4514761afca76436f8566199c25a836f10a61fccaa2894f0b07194c345436f85661324a78953f1db50ace0ff86dd0cc244f426484b511ea28cc52d866b12b2194c3458839215e456c52442af8ce21e1c284843b1f2d07fe33086b10b2a4b640ff42098ba2202a0ffc6610d660ccc941913d278e13242298209002207fc4df89c71392273c4e2919113a507fe2648453278e198489e92830d660ccc10480110d6216a434b81ff14b623c44aa89ff145e28ec52285cf03ca0a3c1e28671087614dc47f41ff8992114c9e38661227a4a0c3598333041200440ff894b12b225144a69191129d07fe2648453278e198489e92830d660ccc1048011246a1a5c35885a90b2e0c9425a81ff146a2924514898d0cce173c5ae843b29da3a5c2c18855121629020ffc4c908a64f1c330913d25061acc1998209002207fc47088e911ea464447341ff88a613249e38661227a4a0c359833304120a3c3588325119253a446e8273067207fc13280f125222ab40a742098d6216a4359832514a6254c4fe89cd2a6a23bc51c8a2d114a0a3c32986970a6e07940c3843b0cd613343b4879706de1d743c587711f42082418a82af0566071c09f8d7092171fec83348ff8cba4942316c62d0c7e11f2216c8ff121501ce2168072953b0fbc1f485a694d705840b1835701711236247848d1e2929a62dd8e9c870f4ce479b403d870e00f2533c329129906460c88a4c94c7298c46a4a659cfe271a531c94711f646c44a74a6193f223a44a68b291469297e74d89c691ff240c47f8199122d27ae29c90e493670c9c69f496f867e243a4b3c50719c119b6336917c90af200c37988572af524fe49f89be92c716bc2de88ee92b73ff4a5a8914927f3a244ff423f870e08fa48ec441292124164f592351365005e00b920e9173005c6fe4227802e089a442c0171d050b6600b82d890eb005c703486f802e3792435c017154d201600b8de88483005c12047f5802e258a076c01701d9088e00b82228f7b005c6ba4249802e0922107c017041d1eee00b90de81cf005c073479f802e47821c0c01707011dd600b93288da3005c7cc46cd802e4f6a352c017273d192600b9396810f005c0434243802e090a2fcc0170bf1191600b91ee85d7005c17545a7802e169a31bc0170c9117363348eb08aa3142c74944bb8a163e8c7f242b98fe616b432b85cd28be1544352917b22ce06fc02284bb0bda0ae431b46439ce6261231eca23297e284a31bc0cf226518be1ae838c887f10fc983460f878e201a28ac5e30a290d0648783411315168609a8ed88b3f0ca443a459993f6407c505459194b2265491a89d08b13196432a895a8b0b1964a0e45838a7209ba2a7d1f11395150674a88e68a7f199c34644ed927e3fda272c5091bf509f62ed827c899b19746fc42c5851a0b12259c4131c1112a636e84cc87a71814746408981120f4a252c3e91c4d126627d8fff208e18541e28621298e1392221c4b321a5107e017907a86d30da4a5e42c586820b121b4c5830b090c860df8442847f141c24c4117838e505a01ec50721e500e60e290e8806f34bc37740178a7e18bc01e913b1d1e15ac01b85290a563edc01c8c071a26117448e80391a260ea400b8d1f1a0212248444037807a44ec3178e8f022e149c11f853f0ad600e41b686cd1a1214fc2a0803700720f6429f856b1a3e340420089f2847f14fc3178e8f1989045e01c836d0d9a00f429f862f1d1e15ac31e89671f6e344c684845d07b227d201ec117007a08fc2958d22822f00f411f852b181608fc9d7853f0ad600f4295886b123a2d04adc81d50b32162444283210c6e149436881170b3e190c2768b9909923b6c00b803919fa30c465283a112dd0c8601e823f0a56347211fc03d0a7e150401b8321180e0c8411f803906da1b3401e859f0c8615043178017094a14cc27684a908a61324aa884d10a9e17ac36f811706d20f6420f436980720db496b8d0906d200e22a7c453002e00e42cc854f07b2341c67b8bcd18822e9c07f886f0dc5153e01c836d25ae342401c8d011a3e0d74990947506e512a601c836d0d9a) (q (ReplayFast.packedGroup 6 0x399c09080431dde1494776845d075209446cc80bf268e05ac84490511b9a1cf439f848f03761b3c3e98ee31ab2426c02783af01b23f3471f8ed105ea4bc2128c0e90a4a3bb473381051906035471f84a701fa3564241848f010a4b1c771815d24ca0ebc2f38fc304ae0544539822704a21ef212bced70462038c090810502963b4ca3883090686270c54882c302023b6475a40e98a6203a429941759c7e399c7778ee90a66141406692f102ea137c26e8257019a4d1497886790906038c09095e70e7a1e6c39d87330e1e12d46408c7d2612020c61a91a91dc612540a185dd03ce0ec488d83950f9a1f241498ee106b6204441283d9074e15141ba42579b320adc299810502ba3b5c54882c3027a4d0475a41759cce04840748ee92bce1cec3998e3f019a4bc43a085330086041439593911b32127482781bb056e05748688a9081d338fc0718e671dde149477884db01d2356467780810d9503a62928105190603a40b18161258e094c12b82ea81d3399c71f8eef0a4a3bc43a780d9024203a4054802500fa4ce439b8ee281d33bbc7338e3f0776149477890b709b61d3c06c8121020a03a40ba816b18824bc439d8ee30e66408c88d839b0902051c09d84d10fce44ac53f82f713c105d60fe8e3f1cce02fc35a8d99027604f49638dcd02a23b440b1825504423ad42ab8e9e81d3149471f8e67020a058c2928ef10b861d944148ee31882124c05f817513ee366407495148e9f120c6478c5e8deb1bd46ac83f11c7e446c77183a5091e03f4229949a8deb38fc253ceef025e03140b5873d0d9e3b8438e873b0e4e468c04094551b9a0f542538e0b01c64d149818483255d129e80c812f02d61cec3878c8302b63b5c0ac8d9926163ad425382db0d4a490c77946cf8752117499746b5819a02fc77490711b31126e9d4849a8cef00ac955449d87560e8c1d38eed1dc63b8424e911a8cb702fc260c1591b31126e24d863682eb02fc6cc8257258d03a61ea81d903b63b440ea8e9f039e3ad40748ee107c235640ba81898e8e24a20bad1eb03fa05d432d81891b9903a60ec83d500f213041c1845301d211cc77681d903b63b4409681d51d3e00cc0e78eb5008a06ec32d8d59018a414c1d68ee28cb747ac0a581fd1da60a9c8cb40e987aa07640ed8ed1025a075474f81cf1d6a05d46e684c1271e062438e81fd0e7a47ac0748d588983073c0ec8eb5008a076c76881d51d3e06ec03c874b0e421d3c3eb812d00660e0c1d684531dc64e3c6e684730cb63bb402e84c1091e122470581591de1196e23990531dd912e61ea9454891b36dc6d68db3074e471a15cc48d1e19099e1338ca8849b0c3415c865b0dc619dc32d84b910e214cc29883bb0d6a25347eb942b004e42dc12646b58572256432d8953061a255c25c894909f240744a346778572256425c8949061a255c28e8519129652dc4a642b98a3e196c4a9830d12ae12e442089490d2221b44aa867720ca481c4a68951087213e4a878847108a1fec15c4677869e0d54409465b8cee256436f865a8cef12e44a4830d12ae25543338947224625340a4942b12962a544a2465b8972147cab9902b069e204a25cc65b0882252c25c89592a7e2534284867712a2418c42a8809106e251a33bc6b50cee23ea35ac65b0882252c25c84450c8e4a0449993fb127648d44aa46778cb611044a584b912b254fc4a6830d12ae08c42ed8787160a215442889450de254fc4a68947078e0c344ab8691129e298c864832527e9196e18689570cb6256428f86770dbe25544a985ad000e14bc20984b91296522c41688fb12661b3c4a886b5240d1b3e2e98e6329ed1ad64a3865b12b2147c33b86df12a6001c29784b9129652441d7948b11f60c344ab85ad12aa1934a9f894d06720d3c49d86f5064a46f40a993f5216d12e628f86770dbe254c003852f08260c344ab85ad12aa1934a9f894d0d2210ec33589470ba20f1c2839519100e25144a8920706720d3c1aa8357127624cc47d829303ce1bd4928909d237a1b3c60080a709721c1458e46778a3e54fc4a6912b1f5e18a42998951096a252c209840d128d196e4aa953f129a199c32d9575128d196e32d8953061a255c326953f129a21c442a8851215e1bc483a89450b8210a4a91894f219216cc19290e3213e48740a88abf01fe47341fa465b861a255c32686670d7254fc4a685eb0b5a173c371865b10aa214c3fd87f30bda4574345465ba08e53b4282862912950c3618693c703fe2ddc32d852f082625544ac895324aa23542d88b4720b24f944a38f9b0ec5196e4aa830d278e254c0ff8b7712b2173c92a88d50a0a147428c94f11296251c4a68855078e42bc3fd8a8d129d0c363508949061a1b7441a851f0d861e048959573129e253447d83251682254449985370cb61a5421c893b0cee42fc1498fa6861b256418681491ee650ac4a586e1128a254c4a38a9920190c364ac869312921a844a6843916fa16fc3708e8f0d6a1f8c4aa864b128e3e6c5a0894f11aa199c2ec83c7127614dc2db870103ca1bcc408925109d6215418686c496fb25644aa894912a625344a38f9b0aa246644a74b47928e25144a785ab0ba21054a1889490cc207fc5a3894b16f225649f2850d0ec71d8ca7e4b7983fe2dde36e8fae968f253c888836d17dd2d061998956962313f450c4aad87be) (ReplayFast.packedGroup 6 0x1a4c0248015009e01340258d352a5a227c4618537219216ccac4832503463d5c7168ecb08120b04180887d047221a41e883450575068e0248015009e013401f804b0186100c1ff8e291d922abc18081230472068a24bc01900920054035806d0a9a15c424b919c895f208424bc4031ed1110619c902d10a61fcc2ec88a90cce11043268dfe888343e446242fd9e3e100c78b42e9888243ba15dc96d10bd006600c8497114e1b844574019892e196c15d830d0a0a418c42987f30a4e01a403588a90ac60c1400c90111115006634c8871009e013400c801f009654f444b8877095e0ba432382fc8ac7418c42987f310aa2024026804b117621cc41b86532a7a22f4ab8887f05de0ba4342864721dd125e44582bb061a4044454865b05760c3424b850520c6214441e865b05760c34282906310aa42bc293804f0096224444b8441095e11e444e836d0b66441a24bc51911350c3632d851f116d0aee445830d1146196c4548505092e0aec035806d009e01342ba8562892f56ac43b88b70a0a53f442987f32a7a21c215dd5ab0dc2155c2ef88b7115e21dc75786810d26176435e864d113a225c42988511bfe14dc3f982bb0d16121c412430d8cb6149c282804f009a1b0418686e10dbe228c2ef86810aca199445b8897115e22a444e85d90d7a12dc2d98855112242bc00e836d220d0c3632d830d0a3a225a186c8a90cb61ad4282830d092d1b060278049009638ac6c084031c49125e45b900d10a61f2c24b8890861b1ad43719255116e541c19c830d201a214c3bd866b22fa21dc42e94bb224e220a35ad5ab1145196e024804b02c1155e027804d0bbe4ed22a2c2811836003a272c0d901510b2e16586a889bf4f5c12644c18bd212ae140800e894f48a487d8912893b252c4c482f3145d0f3e32f947e8147145c27884ef0b3618e4923409fa37a0c9428c94472a7e0524227815302a218e422884f1013e028ca868fdf020650141e783c102c6058453581390a5e0ce405592c726aa104ca268e79029a26a46e287b70a1a38d224ac439078a4462246c4d12ab90f2e1e59481225d12062558fc7088240d4888437da78a0df21fdca45129e0bcc4c642fd8d0a43bc36842ad86664dda0bdc3c509c902c607291ac803b18ac1fd40159b0a0054694817b1b4a012c6c1806900d6363412f82b705f900560588da702f636940278db1009a364c0258d8300d2019c00e806b00da1f540a58b951afe36146c78d8d1b6e00c408f81bd055a00541ea8c4f1b5a49046d991a715d50ab610e82fd001e0adc90d40b181623632103cc2b01ed02c6240804b1b0604840278db1009a364c034806b006606f424a8dad0162081c6bf87b3055a07f43909241154236ca103c04f1b62012c6c1950d08a612342398d851b6a123c07e40b1892a36b40268d93037a00cc0258d830242013c6d887d51a522cfc10387b31afe5434229848d08e602c46da4495809a364c0de804b1b0604840278db10faa0e8424a8d29167e081c76283e11b6d12560268d93037a012c6c18495233636ca24ac04b092a35fc6c2950d009e36c41d0804d1b2606f40198d83024205ec6d2806b0faa38e415b82eb0e5e1cb43ac904f19ba032c1188dbb001e18147f84495809a364c0258d83009e36c4034806700d601b43d981fd002a0f546278db6891b0e841d28dad08e636d20bdc87102f612068668d8e82f705ec0258d8305560a9c6bf8da70296363459f93451b0905ee0258d83009e36c42498db9091e36d429284811b5a012c6c1804f1b62123c6da8483009a364c0e087d51b6605ec229848d1b1a1e6c61344818096360c0278db1092636e42478db50a4a012c6c1804f1b62123c6da8483009a364c0e087d51b660e8c0bd845308e635fc6c680df234e4682156c2ad01e911b63988c5e87772a3c494439981be4f321a1c73b243d0d0616082ea861304b40b442eb824246ba12bc3b3045e15641cc414589b60512074c341147d003e00780e91dda04bc73340e9801e03a47058e67025a049c7688dcd01ca095c0078e67025a3b440748e0b024e37340728cd5023a320c08d879f08da4d447794257899246b2007c00f1c7d086e76d8a3f0a0e28ca007ce6704ae3bb417585251de2003c6f98d991dde136c0748e0b0436120c26481490232143c53e87ed13461cd40a3400f9dde095c77682eb0a4a3bc426d80e91c1604dc025800f01aa086c0a481190612311c77943099d723b4210dc0e91c16095c77682eb0a4a3bc477784db026e012c10d811b004e00847eb938322a20c2210dc2571dda0bac292932d1dde095c77682eb0a4a3bc426d80e91c1604dc10d920106133b6c51f400f9dde095c77682eb0a4a3bc426d8e6701d2382c6cc81650106487c205873b1dc61ccc3a884a110524d640a2854d056e0b74168800f1d6a38140d042eb9cce095c77680e91c163ba429980cd2bce127c39d870f05d6056c0ac8ed71b3247cc9709339046208ec0158eb5045e3bca175ce671dd2579c39d870f019a14cc0748e0b2352130212bce6701d2382c25a853104ae373429a813302b6056471f8ed71b32129c61a8d590476036475a8ef305870ef48374257896a3bbc0748e0b08be399c298865b1faa038471f4251860e0cda0bac1270d8103a673380e902ea14941288eed1dc2147437a417582ea14d2128c03501d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a407987790fee1f64274808106e213dc21c8c4d127a0f1432e80fb0756032401785b50a6e1a5402881e30e72061496487070e1a1f0421084050802050c405835f03d21ba20c2c6950a6e10e41e283710b6a1de462685730cba13dc07d8fd30fee1ffc49e83ab0f8e1f64274808108d203cc02881e30e7206140dd87e9108a104c0fe9155032a15d4328880b0b963a9c9218a9b0ade2a5a328c4e903ca050a2bac7d909d20f1434a857483c7032401787a90e12108404a84050802202c1af81e30dd515ce4b08969078a13dc6a384390ae6141449e947b01f515d6202814303ca202a232c43909ee0dc4234812b08c915ce62689688adf12a42df86088acb15942df8f81078515961e58333063a3e741a7814c87970ccca38831d0aca15bc1e18915278a26444fe8a39039a19cc1e2896314860f2c47745658aca15be19c8f9c8acb0c74a38921d078601ac33093770c763e042c781cd17ae4f1433081ff08f20db41d6910f1f6a3ff442a90af0ff63b7c59243cb8a6e3e1a1e1c3c311fe287a1e1c1cd14360f0c51286dd07960ccc36943cb8dba17ac140800f155623921e1c5ab1432288432783c3164a20743f485491292061c47243c39442223444788e504d209ac4a4864f0cce173c0c3915b18e21b6454287f702620eac7c194ed1fb90d9632886530c9e259219ac6590c9a25520d5c1ab0abd0cc627c922485cf10ec2848d50839b0cc4173836514b60b9c1b283350786073451f8a49227a1f8c50a863128620f2c50143c3a4aa289219ac36505ce4954512833506ca0b9c52d433586ca0b9c0e683350786334c52443c386ca0b9c19a93f514050d9636e87e285cf0b9c4e782e712aa0a3c1b283350d6e192c0e685eb24aa28ec510843907860ce419f833d0d8e264c2b18d512af90f0e1e185638a1628421e1c85727ea27fa173c2e706cb0d9489e42e7839a49541738a190786199c4e1888f111a252427a9575140913d632785ab0cce215442990af0ff61fcc3b492bb0a924f94592954521f210ec1d4818517790f0e173925514350b9e0e682e70786271c14784f513f228d4a188a0889eb199c0e68693066a28d4a6e8ac10b5625bc40e8b2504ca527a1e1c94d05cf0934173958f039a0bb6ab689c885cf199c0e685cf066a1adc31882e7298655b49fa89fa85cf142c3338693051e10e43218edb14164f8c64b41cda4aa155c19a87e309520cc450f86b70dba4fd40a881531fbe15940a981510c62511c319862b0dba294c2b1851d09ea15bc1e182e705da07348d543c38cce0ce41a891812992215455e89e312560f0c545456f9ade294a2b1c56314a5159652985050ac705840b192c706a235ba2abc3352aad15364c389c3246a2882286c26f140513d61378a7688ab115429a44af8bbe10bc5c544978232512a24ac3471f11115e42095a6889b04dc1be444b88263e0c7a5852c802b00546604447802a3df21e9c01507a5110600a950883db00540f64279802a09e2204c0150ae509ee00a827a83bb00540ee43ff802a1b221e8c0150add0df600a8cf4868b005460b430d802a311a185c01518cd0c1600a8456860700548074301802a1132174c0151fd50aee00a87ce84c300547d84259802a3f5a11cc0151f89068e00a8fc082cf00547d9407b802a3eb2036c0151f5501ae00a8fa880d3005427a4067802a416a027c0150895013600a8f46809700542234049802a3f32016c0150059006603d8015802a225c28e865a802b006432d8529061a222c28685d90ce20054024804b201a21443ed88910a32057c44d8339218a43b445788890fc6529c214806d1105007e272814e802b0c3400f80150032222c2148889115e407ca9f889a802b007c1868015060e22bc45385ad0b9e068c4388fef19d6013443b88970d0a1324174404d8ce2447c30983390a0a059a00ac01f061a1ae40348067009a012403586e3115e22a4453864d0b5a199c2e7830510e20054144804f001e447c433833904b1005618685cf1106006420990f71f120a5c19c887725260bcc42a941500920054026804b1c9e387c75e80830471007e0ff801f11064f1c92a81ff003e09847ae8339061a01b6454887110ba535c453401f8cc2007c036833326ee0df48e44261861a21dc44182f7115108e66f69388837b0fb478984f91d71013e196885c807f3b041608f02803716d424a40198032006c01f8871114e22740de88af116e013c024888b181e141418588a8837b012400a804f0fc621c4866885d113a061c7548ead0806222a0d1c65910e1006ea83801900361414299401b803622dc01fc88b00320124027851f181d006e0d1888b00320984866806d003e0dfc00d80690206012400a804f009a00fc02582390186100c6f18e291d923d24754811f01be0e9c0de86fd08c63d6a11cc23900920054034804f00d601b42ab85df0d020c0c26982fd05763d8211cc06b00da15c47b441a38032012400a8339009a012c035806d111640b442a885310a220243f984411152068c11c84031c5a3b2c160887f0aae15c425788c68473013c026804b155e208443f8557118d068e33390af0bb21a4c00c8049002a0ce4027804d009601ac0368497047215c474285570bbe1a0415d84030756340c7648aaf038221ec42d85b303450aee027804d00963d5c7168ecb091e1e0a11cc6f10bb2) (ReplayFast.packedGroup 6 0x1f945b3803107fa2cec020820f01ba2f0404183d0841f0ff459d804100721f945b3803117d632dc1c48cbb075603341688c850726425c1c98adf0df6331c0e281c11832083c62143fd8712182a1f1c53d0a76046c06e83d18dca42e21c4ccb700720e4c29e853b026e0edc66381d91102019c59d80d700822c2c017807f0712046c3f280dd16ce032422984d2871314ec241849f0942330c65a91d70f560e221dcc3fd05550ece88d8cb485a304d401c90f481373f7c229908880730e4c01c8c43013604d41688caf076632c41dc81bb037e331c62e806701a6035c5f58b3b161608ec8af43b987722d9c01883b31962026c01c8c43008a0f8c65d82b7072614f429c81a10eb20f440e9840518ba122c65b83ab09521be2245c3b501b62e42202c09b07a2074c15b853d0a7200e462181a10ea21cec1dc8b6700620ecc658804507c632ec1c993a7196e0ed45c88beb01b256dc58543d1856e14f429c8039188606843a98747076632c404d813507c632ec29b8c19039207f41e883ab196e331c03d81db18ba49041018b0a87cf1d1c54785371c421fc458583d50e290f4615b853d0a7200e462181a101360ee43ac8b6700620ecc6588135008a0e4c37c80bb07a2331a1dcc3b31962026c16a82cd15be1a947ef43b381360b4465781350072310c1f18cbb056e14f429d85390a6e0ea41dc8b6701ca10140df8cc718ba46b422983770f421e643ac87a5034a08ec59d8881076632d41c6848902b2330a1dcc3e319760ea41c9846108421e8c39283e6813700e462183e319760adc29e8539190a07040d087530f36122c5b3809b19620ea4210409b990a00e462181c1056e14f429c81a10ea61d1c2458b6705563064663871d151e0e4c1dc9245255607f4015837f247e114c1ea80a701ee2c2c004809a855714f429b82ab0319122e64282b70a7a14e401c8c430382068466387510e7604cc2028cb117d60e4c4ea817318ba02ec0ec8066880b0adc29e85390072310c0d087530f360f8c65d853b0a6e0bee1d4837708ba32fa01ccfdb07c632ec1698c8505f6114c29b853b05b60b8456f80390d4a32c41d48377198e1e6c39e8133072630640e28beb24de073c6aa82c3196a32dc0238c2680730bec1698c85056e2d9c01c877f091500e65b38453190a14dc38e874700721012210c53b0a6e11841bb42fb88420b4c64282b70a7a14dc7ed8fdf18322d9c155818d0e8e1dfc17d44a9819a2faa210c2d3084232121f1c3e302a1122e17d840488d3118c65f4465819a032c65b8c5d0397072c1be44218382071462184059fb630621fac71d26262f021f3d1db17810f8e1f183f517d50f8e1f18c8515be07041f38c4287eb0adc1c98adf0a7a14ec29c85371fbe114c2398cb107ce310c0d087530ea21e6c39d837700ba05a21f3c2db05c20e021f1cadf07c50e4e56f8beb024e04bc096812116ce32ec6428b9707260f8e16682d507010e4e5f58121172e049c5b380e5025a32140978cbb00c214ec29c85370fca02c4947848308a611cc65a87a719610d7e2e785d114290c0e27b83e3297d0a9635885c711d506be2f381af1eee125c1318393016e0c0a148c45f23d107a60c38a848143170c26884cf0a5609ec306405183d2014407d84290b822894152829107ea503c0508a5d09f2256457f88f481430f2405285c1014210a42f586e1247a401c2b78dc30c6218cc0a581d9248a14d413f940d241a09e4a10813701de00b2148c051054a02440f480fb0b8228941b682910dc2401ca52832512b223d46e389d28523556414842a583d2014407d84290bd628943e283f7095229741b684f9052107a602880fb144a073440a80a714ba28544e9814d118213e46a581e912350a464ac8a5d163623d2104c27503d6534a0f4c27503d60d44a698fdb2a7503ee10481e901f601444e986e3102a1512104c1e912b2295c2d581cd1d2e306c90a88f483d303ec4e981e3a30a053207dc0fb12b1061634a83c7041103ee14780fb144a10e46a385370d2a23d452d814d22b623243fb83390f2e19aca218a3281f7073452e8959144a16cc1948d4709f21ab442380fb0b6614dc48d8ce7142903ee5128d470b6613e419486ad107e1f644228773051e014405381cd0b920c1c0f58a15218a14147cf870a81e743dc14b814c81931bac9674051940601442b9865d0a6e1a541e28a2508720f9c1b884f70ef231347e9893d0fee1ffc3ec87c709d211a404080f3019212dc244848b06be1e5c1478291119a54ba064c57300a228943bc8c4d09ee19741e280fb01923f4c3fb87d909d210540f192c9030a1c0a0f1ca250ef23f4c3ff87c708d203c404881e3064a05520f1ca2509ee10e42b98fd30ffe1f1c49e805103c61fdc34a846903d2197429b87fd0d121e5a0f4c1870c460a9463841e38872313427b893d0cba0f1407d83ab1fa61ffc3e38465082a13143e881858fd6144a028ca25140615cc7e987ff0f8e11a407987790fee1f64274808106e213dc21c865d08ca1fa44228c4d127a0f1407d8413075612d428280c9005e16d429b869500a206148aa81e911a2078c84087390ae907a6254852c830b3f4c3ff87c708d203cc3bc87f70fb213a404084f708721974232893d078a03ec1d580c9005e4b2438387030df61ccc46588610aae23442cf814280a315cc7e987ff0f8e)) (q (ReplayFast.packedGroup 6 0x1465d8291197d014e39d93d0802b0054002c0050135005665d801500a62c2a00ac055015a026c00a8cb100022e5c7108cb517d62f041d2846d00c9014e02a8053183200546588063198e4c34015950480c7015400a8cb100524c346634053802a32c404d83b500a6070c0e28c5d190a015e06d844080a7331c02b8c8517d602b4029809b002a32c40008b9700860e4c56f80c5006e421c65a82b7058205f4621405780aa02b402980151962026c1da8001172e010c1c98139061601ec5f580bb18ba00dc0b58cb507ce1cf202ac453015a00045cb8bc117d64d1402e80fc80a7026c00a8cb100022e5c018802f00aa015c0298b67161602bc65d810908a6018c6504109802a32c404d802f16160fc49218cc6815f03641da813b08e633cc00c409b802a32c40008b97196e026c65d83b717d60334057803116ce04ec2398bc1020f04249a240af996e00045cb8bc101c6041c59d8083015d041e5f58001172e2f0465b80cd002a32c4086808116164d149788483076632dc5f58393056e033400a8cb1013632ec1db8001172e010c57581bb020e4ad462e92c7027a092c123833a821b00045cb80e3008614f429d86e70e7a2fac0008b97196e03349e841098906134a04dc09b17d502be0618015196200045cb8043072614f429d86e7015e1ca42018109071e32d2057c53d0a7602ba056c015196200040318b96813732dc06683ab002a32c40008b97072605ac39d87a500ca32d488d8483268a2f02032c53b0a72123c1c640638906123c1d9401580c632ec29b853b002a0bea031cbeb00022e5c0318b6701be005429d8537197e118c9c6805d06ed018e663813b006a018c0328cb700f6317404d8c8517d600045cb80430726316204dc065196e14ec29b801500c60dd409d830d01b232fc1f08b0a80cb14dc29d801500c60dd41ec8cbe80c7018c02e83a7074232dc65a8beb077e0e4c0328b3b01aa02b404d4065827601ec62e83bf00022e5c032830b20de32141548c4280cb14f429c80d916160194621823506de067a032c0d9161600045cb83930ab2482c414802b09064d5c11782b7046234c408640158f421e643cd87590e1e1cf45f58015073e018c02e83a9074e0e8465d8cb7198e32d40328c5d20fe2d9c04d80d501b22cec58595e5046208d462180cfa41600ac117409b80022e5c29e853902760c2c8378c852a6e310a032c015198e0e9c65b83a919761e8c3928001172e0e4c03d813b03a22d9a00acbeb0f321c9c0008b97019e32ec1038b670276019406580cd08ca317465b8c43178200541a08c8480cb00d43d180cf197600045cb8043072601940dd809b18ba071c7f18c84813700045cb804307261e8c01a80650376033c65d820716ce04ec1be8cb701362cec7af83bf198d026e0678cbb040e2d9c09d879d0e0e1e643d28035041e32d404d80d715de2c2a107c53b0a72100c1c542078f461c940008b97072607464528cbe820f071c64293c9198d033e01a879917d62f043938001172e010c1c9853d0a76317c0718d270906123c08386e5198632d415b8083167605746578a9f18863ee4663409b8f4600045cb804307260ec481181bb00ca030c0678b3b18ba220466340398102038c37240019782000465881d119760ea45f5803916ce118421091f7262500e65f580390196033462e82d1196d00e601c87e50906000465881d119760ea404d8bea83a304dc01c81d10fca2d9c08d80dd000232c410783930a6e11a410341d1800232c429c8483093e12846618cb5074218bc3ca87ef1782074428784db197d074665a8401196e00162958cca8003074462e8001196e033c1c98bc1000a330c0ac815b17d62cec657908b20f90e3e241911a800b000400283898a0a14ba002cbc1071200c45f583b7026e074462e8001196e033c1c9838f000a020c0408b3b16164ad40dd9051074630e465a438f81c22fac0188001196e00e41c9853d0a76579c39d86e5008e083e9ac8cb480032fac0008cbb041e0e265b3823388e63f7a107c233196a011c0e88c5d0196000465d813700720e4c018816b0e761e943a8838908a61494661820f02360f8c0148bc104320204585420f826e14ec29c8483071a0e3c66380630816083c59d8c43039e41c21c4c39302d60fd439e4233800232ec2508c62806f14ec29c83a5006d00066638beb03a2317401c8adf04660004621817d196a0e241dc81c32a9e30621c4c033071219dc60c43b9808e032c01c83930a7614e482786ef0e821e941c684830fca41fc5b34389805e4a7c585417d86c21554909817c800306fc000423383a231745f580cb00720e4c56f8063074a32d41b08555242605f462180ad041d05f69ab855902fa4f0c2d3420f8a7a14e40cf8233046a32bc0ab8b3a8003032c1c9853d0a72000459d8157195e08cc0cf80ad8eae05c2000c0450a7a14e411a819f0ea21d543778713000202b20e8cbeb041e0f44642803907121f945b383fd197611340dd81d117820ee460c43fd841e00e41c487e516ce0e4c65f845f07fa0f541f88b0b018a1c621fec20f01b6332c30390b08557071415591d3271d0f460eb848a8713083c663811100f50b46099807b198d083e1c4820f09062fac65b8cbb0756033401c82d1203214ba168ccbb17d60e4c5b392f7197d083e5f58cb7019a00e41c9853d0a76) (ReplayFast.packedGroup 6 0x2bc67f40c182d61cec5ea8039808600bc29e853b007102be6888c0502622f54a2a83d5075902b602a80db163e33c46888ca7005e0ed409880af015a031460240af838a070461990fd18ad02b61d280470a7a14e437c803700fa1d642418baf02661f9495e82b70342315a02ac0db08820ed4678400996d6002402a8b7b24862daa04bc12d038e016e063853d0a6e080c0c58747266d01560048aed00aa2d7c02d8b5280fb010c247803680b70f5402d8a8f0e7a2dec04b8b6303b601f204bc0c7061101f66778b4d026a098202dd1631a5607f45ab8b7b03aa4dfc98640558012129402d8aed16a603141f783d5025e4adc5699367012e2c8c03e8243270500265768009015a2dbc02a837907d20f5456980c116be2dec2aa8a9d02f202ba060cad316f61554302807b0fea15b202ac37901822d8c0e38b7b16be036c02a40c196f60fa45698555153a03045af86050422267a060cad3038606fc5ab8b5b04464a12057c01516ad02b60048aed16a62dec05680af16c604b40628047005e03045ba83a5154a4eb45af40c187aa4eb45af81c7002a2d5c0ea938516fd02be3d283b516f601cc0ed830d172204f45a68b75074a0192056c3d50e06304c5a74061846a067a00ac53d0a6e005202ac1c7038a2d7c5ab86051f7d0056101818b0e921c1c695400995da0ed40048b5f28a2181c5bf400996f600245a98ad30a7a14dc00a8b57038606240c54015876a349497c85c304264c6c2fa85a6801307f41018d2516ad001600080050012015406c83f102962b4c1da80610b1e165400a406182960fc403080d9076a4ec2030cb4f15a602b45918083008214f429d853703fa08741108b5f16ae01840e1803316ea062c238846b0e8a1b9406e80e3169a04dc2648525015e046a056c0d907e202148f580b9216254fc2f188b88137167410a87ba80c3030402080d907e20ed429e853716ae070c030818b03fa4ec2030cb5700660fc43a392a506c22dbc1d28b53025e1bda004c05502962d4c004805b96ea14ac5bf405582962daa004c12f0a7a14dc10c8e21004a4da40fe821d0442052c5af8b5716de032c01981c3008e0e948414005800200142298009076a0fc425282191c4200949b481fd043a088410a805500b6117c5718d1510d642da02dc0310a7a14dc6858c73185a33e45fe812b074a032c0e180472105015600483f101b2114c10c802526d2129402d80e10062026c5fe8ae5024e015411380611689026e0048453043200949b481cd07e20742030c7670bc602e202dcbd108be2f3c2958bd880132f1c674845f19ca043401880e117da01540048b3c80ab14f429d804101061b941a140098a7a14dc5f6805503fa08741108c65183e00240e191f480ab2fb40428ae101b24c048dd805b0e86002402a8c6480b72fb48dd8ce923d60f54980808501b21e4c02d8c6500121cec399852519da136c28081470d42094202dcae100ab090c05c4009819641fa002c001000a120c004805b00aa33940868061178e038407b87250f26026c59e91eb07aa13fc2928cec81370384018853d0a76072202dc483006214f429d8539025601845e380e101ee1c6c38e87510e7a026c0568c49008a032403e8083167a4e0c5f682311896016c0cf40ad815a337c2418fb919e102b6070812b006214f429d8047091e12240648b9f19da020c0ac8b3c813704ac5e380e101ee1c6c3a88727056e02b4624809b191a0aac9428c1e815b14f429c81a1034a06fc1188c65270233c204dc2b705a64b6c5cf40618a7a14e429b81fd043a08846328c1f03860aac0c58c8d0e8a1d2c3a8872123d203dc5cf80dd026a49f408d91e518910026000800509060fc4030812b0136002425282191c6600942799369039a1122004c4b507e20ed4078862d001202148f590b7270654fc04486cc801304ac06c83b50a7a14dc084936903fa087411080ad0556081c00480f70e421d2c0c581c31776020c59a4207840e00c429e853b041e032406e80df01c22ecc5958b8117763d344858bc482130fc4084420f806214f429d8207177e03840644207808a010c0208b2716721684599406181b20fc41da93b10002001402a83f10906073403081d1894a38cc279844880c30fc41da931b00024b640308ae707e2036420980010a6e089c85885df0459018606c83f1042a08840308017216101865718ad726a60aac56e4005800200140308bed00ee2f1a0e4c04101060322086c12717d901861f880610213009495240af85b20592056cbb716622a8c5ed406181b20fc49b4821d044201840568bb7179e0aac5df813d061a2f52030c1fd0a7a14ec29c853700be01840938bdb03161d141d687a5071a2fc2056c0e103fa03dc390871d0e961cf40568c1113aa2f6a056c53d0a6e0aac0c581c9038630ec62d8c791d8631ba02ac53d0a6e33a45fe8bd1024e0152002c00102560014674809b8a7a14dc5e88bfd00ab038498987210e9601549b481fd043a08846398c2d00c7070c0c54055806214f429d807d010a03240208b44800b00145f68bc701c2412c02e8fd4800b0ed41f8838307e20ed425a80f1000a42dc06c800107e24b6431683b50a7214dc9e380150bbe29c456584fb1575005611393b0800b0fc41da8363228d00060008b97002a2d9c06f8005197602b45d0872900022e5c00a8b670e3a))) (q (q (ReplayFast.packedGroup 6 0x4c401b8bdb0406062c3a687f8806f0ef429e853903aa4aacaa79245003200ac5ef81fd01aa48fc022841f165a0f548ec4029825a00a4578813300f62c0c0e380cb00ba00dc580954f1c222bf406a803315d2010402d870f00fa1cfc37d8fdf08e62bd458c907d19b20e94586823116260b741cb407d826601ec581812d13a901763a8805b8e76275201bc1c70a7a14e40d0819f057a08d4586815715d100a609683bd0a7a14e429b802f018a00a402d805d026601ec03e8c3b038200dc6348361177605ac95c94550e761cf439f81fd07aa1d443a387d31a4a0dec0d08c1108a60adc0c687e505e6120c25f407d825a275439d873d0ea22a3c3a3807d17724ae420c8c1303fa30341ea8d2480fb071c29e85390a6e06840cf82bd046a03048b1818b07aa01f433b923e818307f4101924500fb30740ab8b30806f011429e8539074a00dc37c84830eb247943f2405d80522e340e0805d171e070425a802f025a14f429c89d5021a1cec5d1875106c206840cf82bd046a2e6c593935502ba12040648b8080bb14f429b834503fa017410b818b1711017629e85390e8a1d440cf823107a5016e01480c5025a14f429b954f00b601745c4807d171e05cc39e8747031607f41a2407daa9e2e2402d853d0a6e080c0c587490e0e4b2c5c0405d818a00bc096853d0a6e04cc03d8e1101aa017403e820303161d2438392cb012f063c595407d966a010482883a5021631a202ec1331c22035403d954f18222cc403f8ad7018a00bc096959512161cfc60e8bb505ba05f4611405b838a01f45c4813300f500a601481bb038a070404b954f00fa2e242268c2880530174014954f018211cc02d40c1818a14f429b8ba9185204cc03d8e1118de03541018b43031601fc8ee405d8a7a14e402d8473175204cc03d8c6f179e020402e81d5248a019c0fe80d50ed62d0a02ecc6f01ee30a40ab82030642335a02dc05b1fbe2e0202dc12d28aa0f549214029971a08cc62840038212051c001805d018a016c5dc80290611025e0e281c7181a30ec032c2172489016e084800300ba016c091954f00ca01f406080c502d61cf43a3853d0a6e083c5dd406581b61814143405baa9e000c02e80c500b601ec708807d01aa019404b8c1d16622ec413840978a7a14dc101818b0e8e1cf40e8406598c20afc0e4405baa9e01740018065012e01f402d810b86c2482a03ec1c5038e304202dc0c5005e048c03e8c6900b6308a04bc13b18de025c61440658276553c001805d00ca335c15f825f179d019606280650e8e1cf4091817080cb048c0328039031207145db40658246429a02ec1470006048c5ef954f17b60714085813b17f201945f1805d0e8a0622032d54f17b614f429b80648217553c5ed853d0a6e01ec5f180658406062c3a2805d80722eca001caf9028e2c040e7810500062c6409d90710a4a0582001c1471602553c57e81c500662b3c091810b1606036c3028287161a0afc001805d017e2ba4141821f0256156c3a28b130f4a0192085cacf0246032c03e800316260adc0be40038a7614e40d28b13074a01f42478003021506961b0855926f5051e09181470ea21cec0d281d313aa2be20e9c1470eb2074c1038bb2841f29b45db4207805e010c29e853b0102038c37641d3828e1d4439d81d1824627520d2c1a5028e1d4439d8b032b2a2f8a0e4c0c525e22eea0d2c1470ea61d1c0e0853d0a6e01ec09d81a5068a07f410b818b185106960a387530e8e07040918189868a04ae30280db0a7a14dc0fe8211042e062c57e8bdb15ae00bc062807d18460d847e885551539042629e8537161e00bc0848c8d0256319403d8133173e2fb40628189189207040a387530e8e0d140fe82170316307a0c4c07b02662e7c09d8ce5023a181464690fd183e071403e872319bd051e0e0814682572fb40848c8d02562e7c5e380292b29051e29e85392a6d04ae0998bc702123234aca873b0e7a1d445478109191a071c06383bd0a7a14e420c92c9183e07f40ea92850032312406a819f046a2cf2084c3bd02720c2c0ed8bc700f602ec06a8bed18ca2cf40848b9f274204ac387907d102e333a095cae10e761c0c62584192592339460f81fd223a0e02084c121018300e48534015802a33c202ac4c90fc900560028b1f0002001402a8009018200540958109193214ac65541099fbe11dc237847315c60422095c133194e3f7c23b846f15ce31e46028bd50f3e04bc4ea873d151e10648548c3282131e7c17f4015802a04245d78bd5018e00e439d8c4b180904265f18bbb171e0314625802980721cea00ac109002a316c5c98be7177e048401c873b018e05aa00ac52b08e604eca0280291e160f5413081bb03a6003c00a8c36821331bc5d48bf9018e051a060c001000a01540848c05018a04ac09880c1175d05e633e903880b704b402d412b980a04ac0628ba9028f2f3c029c03900a504ae062852b06122f6439d8039175d04260848c04815f02bc5fc410d808e0e947f34109821231e409680c502e61cf45478bd508324ae461981fd2509042662b82ef1d663014062812d0a7a14e463c81730e761d440d0819f057a08d466d8157169103de29e853918de30a45a182030ed5015600480550a563482064cba309721fc2057c52b181102b61b0935509064d145df4055815a015458f8cf1194e) (ReplayFast.packedGroup 6 0x39f400280311faa05ac229873b0e7a1c9c38e882325b603d424182f100563c0a018ce7d000a002471180151bba037c08f803100663ce42928f411e7e05ac9c6873b1e6a1c9c41184830926318c79b40339cfa00140048e23002a377406f811f07463cdc7a18fd502d6114c39d872710464b6c2418036806339f400280091c4600546ee811f00624c7200ac03908a600cc0048e231cfa04840028f3f002a35ac01a84730a4a3cd499e8f38806b3cfc73e80050012388c0908f3b1ca24d14a2a8483091e0f8479b911b1e69005673e80050072114c0048e2302423cfc00a8f390a6a11cc2648f3507b200d41ad835d070d00d61d383730f364cda00ace7d000a002471180150066149479d80d90012388c241848f1e6e446c1d78f35006a0ea47288e7d000a00e422980091c4604840218c4b20a24bc439f81bb0fa6012426382f51e0500e60048e231cfa048402180391e763944002934525e205ac241848f0e7a1cfc3a08f37151e1e6c3e98f3f0a6a446c1d78f35075211747c68c9b25c60bd46b581bb1e060364024403980723cd41db8e7d000a04ec0048e23020e394201cce7d000a002471180390906005201cc0330a4a3ce479f83d9074e39f409d80091c4604840a990ab233606ec01f8f37080601046d340339cfa00140048e2300664bc472840338a6200cc2418f410012388c24980391e6d00fe09d928a80730adc0048e231e863ee49e4803e806f0adc0048e2326a23ee401f40338012388c73e8005002b4d14728400980120052014c0051cf9002601b80331cfa00243f28ddd00ee3942004c137006639f401c84d3000a002417082d51d823c0c0e0812d02da011c6ee84731e6a4c546128f36801339f40198005005200247a0804502d6011c6ee83cd2a62014e76d8a14808f1cf438e80371cfa4c4c72840459cfa333409681271e0637741668380806f002401b853280834ad401cc3bf1e8500de01b8f3b026e114c01993a4800b03340028f38806f002425a8530805f00bc6ee4033806600242994033801214c473e800509923cfc24180331cfa04b40938f0301623772019c0291cfa00247a0816b0e761fac28784db1ca100a60148150805f117c79f40299fbe00540048f4109920f34a9f821a802b00242984005999a032c06280bf1da635ac6d38005258e0fac1f98242801339f466680151e6e00a40ad8e511e6600240ac8da7005e049c3ba8ddc805f30d411d8ec105a64d62004ce7d0a3a00a4728815b1e66002479d812f02d61cec38781591b4e020c61a907d261608c47698ec103ae0b4c933927c8053056400a8f371cfa3c0c096851d1b4e056c7998e51186a08c411d8ec104ae3d0a00ac02f1e06005472880291bba39f40938031026e011c004928902d6431c39d870f0a4a3d0c79c83bf03aa0e8c9848019154a369c0698ed2805f005472880291bba038473e851d00123f54229802a8053394409b8ccd02b605647998da70eea00a2015d3511e8500a60418e7d1e0604b46f991a51216100c11d8ed31e72072c76040159cfa002479d812f002a04cc0ad81591e6639440b58da70e7630d4387823726123b4c79c807b1e85005679d8e7d025e00246ee8e5102d61cf438e91a31e7d002605f81591b4d001604280d1017200248f585c30f0a3cdc002800f010a089475181c301a242c43b380291e6900268f581eb046200140688ccd0452002400a8f4280533cec73e80cb025e4c5200ac005001e47ac0fe83bd03aa4ad473e811d0196045c0b58f030e7a04f409c81350e3a3774a5683991c4500261da8fcb216100168c68f42800700140008009002a0424001802b026601ec0148c5b15b6076c9d08fdf0d4a0b3494b4029805600bc5838be7026600cc59c80d500ce075460a8029177d00ce01980c70a7a14e403f80950e0e1d243aa8037182a553c0228c3e806f14f429b8062806707f41019245182900be1de830b03b63f7c05d80d508e600bc40b8033178a2bd45958bcf00fe04bc4854033806e017c0e181bf006605a439d870f20fa2cc4aa78b328067076c40b8033188900de7ef846f08ee04cc90b92970a7a0adc3cf8ad1159e067456c403382660b4c94b402f9fbe11bc23b8ad50f3e3f3a015c3bd0a7a14ec29b8037008600ac0198be706162ecc06a8af9010200e40718b2d005e1ba43a2871327122f7caa78bdb038629b2019cbe7027201ec5f1402b806e0ef401580530066010462d80651829010609c807b1776304402081fd2489014e5818057160d00ce0198043077a14f429d805302720c2c03d8bbb0102038c375872d05d60adc9f74053818a316c03d813b193202b4648848f24422efa015c53d0a6e032c01580330386014c101802903161d243838bbf077a0c2c06a809680a7010c1de853d0a762c1c09c830b15ea03540718ae901061b9c388872927120bac58082b7268100ae1de8053160e2bf418592ab005601cc91f40538196016c0fe8053248a2eda02dc3bd00822efc5db805b06164aac3a980d500562a3c595923f07aa026202dc3bd0a7a14e45df8bb70616553c06a8bb9165601160df8060808300e438192ca806f0ef45c98af102720c2c5c0807b01aa2e145c78b2700522e24aa79245171a07f475d40298a7a14dc0e1820323be1062001c109000600a45c2813300f62f8c099853d0a6e071c57c80af1766)) (q (ReplayFast.packedGroup 6 0x3a5a03ec11500fa041c003814d1d5e0c1442987f310a21a4c08b92570499045e4aa8a2f147610ec6c84115800e053437089910b9e01f44c48993020e1a4c7578933131a0c144c58787087600c4429410b946a28eca70894c80fb041c28e833328e201f401c4109829a273c4c98a530b9e540c0864107800e05343708107139e264c5228a53067a49e429b85cf10aa21443c48109021604360e688f0821710d4aa48ee50782138c9514109800e053408389cf0dc2294c4c9927910a6291414986931d5e2bdc4aa4107800e03dc0838dc508a61b840038d6f286224fc757814d285636f412694e12ae9041e00381cd0bde03dc757814d0a9a3714a9f8dbd049a1afcaba40f7939248d44c6403d8cea00f207ac0070dc5037e0f283c70d2648eca65878f10a2163206dc64f0ca6253a068c5eb01a2454474b40d18cc20734a7488e511b60664ab988d88167073447881e103ca245c8c989ce807f010c007403982a2054c7ef94aa80530a3c329908c800f02cc06086df0dba034406d80070a22370428f85ad0c9a270c4c3824d1e264dc45b68845085a1fcc1ab917b240e2872003c6dd0166001c4ca80c113a21a5c06d881f0a3e284c2e8953f147a0f1c1f6824d05fe00a407a8a30805309344e88697132a522c01489192b5204140f3866d0efa1f8452340078dbe00e406d80070182273428f824d007e037c19482930c9a48a45b684a7108a245425a8773291a0ac407891fc8073001c06d80b301820934a20824d05e60bfc072851f0d222704290852f138e104c01c89c501eb10ec2838ca318ed00e629089c71382174412682f30b5a1934a4580291206041408a91031396378419c866d2a821df440e884504ce17c4ad3907511b609941928039211d03962648010800f1b7c0598991130a17442d680c112f2147c1269371000e211c7f4852e81bf16b42d98a4281b7147c06086dd0166264c36f80db13fe294c52c85ad139e037c48b82a109bd037e508948b291a28bc31c9447066a546451d40db94221b7452c86910182273c05989930526034451090931476036c19c82a1240e522c5268a2f0a0e10ec19a855281b71b7c05986dd14b203044e780d11442294c2d6800709be14bc3858917085603fc08083572916512408d8a6a81a302cc06086430166030436e86df01b6114c2888dc10b5a338452f8517013e115c41f8fa501be052406840df9326273c85f906506ae10b2068c4531b82004450b85110b5a338452f84b71ed613f406840db818202cc36e84530a221b7c6e085ad0cae141432180db14be13e421c8507078e543c50b8847108a20fca4587af0f863e94216900501be03944bc9541102503960f38199187a263206fc4530a22195c4c989cf11e242fc19293f507ca24fa06dd065018202cc36e84530a22190c36f8dc101b6528449f900b1391036e22980c101661b742888357085a0ce436f8dc10b5a4f5c40940d1a94224fa064c53700621bfa044c151029e052c044847a81670d54832851f293a172c2ce867f2b32164c36e8de1018205940b19443015649340828153029e0c9407883371fbe02cc132822b03060324003852f08260934068865301b6272c38b8a4e81b7106c51e8a131462141c30740d1949a28ec5088a2f122e19d411f40c98dbe294c51c8a4b141e28b448a876f047d02ce36f86dd06aa378428f949d0b26059492680c102a619fc832944302c6053c19b80c91fbe0c9408789e70b960934059905d05ca0a2c0688a531486194c29b881f21922114516866b2a3e28e2068c6dd000e14bc8e4841306da263c52c9413148d02ce36e80c10a3e0d540b2924d02a652740b18337021e16742c9822b0326147ca4e859d0dba03041aa8165249a054c36f867f2b32510c0b18113029e0cdc2c9822b1bc203240fe8fdf25de166c17286470532034401680b301b614ac8e492ab21620f547758ecf1cca355c098870481b714bc1fc80110f222d844fe40d1804a0dac9c19144819316740bb92e504550306882834f1bc2147c0b2816320764b1c0a78fdf0fca132448e871f204901060208f0d1c36122470940898112089a05fcd870a5d02ee072849b0fc902c60f2954b062902be2e7865322b6061c3fb844b150902b60f2828f0a6e194c33386930eda494440884e12011026e0f2828f064e456c139880101e21d840aa80911ec502663bd82c8812f146c69e40958a6e0dc41e285b503ca10e434b880d030e13343fb854b0d76202a042cf9511d5020689480a704d901fe48d89090bb23fec333891680fb114c700856480f707ec016407791a6236447a88e31b2e23b2039c5a503f607e40ee4035806a125c7bb81f303ee0a6c7f0406785fe3cb2032c6670ca616c4173945f22f64f94345826b04d20be2031d2831c6d018627e84fb1431017e11a8cd9212a0f5a02ecdeb08be116202dc27b2a29015e338843b224a20fc35585770afa4432027c337237a0012024c9cd1ac6295a023d24329361842022cff51ea20e847ac40438a8228b200dc4f70035010608282b8807f0adc6df4039814e07b201bc597013500d61a881ae80670d942a340318fd20a8a017c04f088500ae0968daa8053146c0bc4015931626142858996801318d431f84ac800b00a473e80050012388c00a93471bb900160028f3b002a00ba002c0091c4600546ee80df023e) (q (ReplayFast.packedGroup 6 0x11600186b10b8e3a3c8008f31000607fc298850508a62fec022833900061acc19983250d62171c747900108261434126804b001e023c540814d0212489c07b408f8a8a1304913924a8097295c4e688ef1366460a022c0030d62171c74790010d6607fc2988597023e01c40ca8bfb02961654047869902be4a4480c850d1d2e405c05e82db05c218dc3528445009626049aa91730ad636bc0bf8a7b024601148284123825a04bc792411fa57e4b04219405180a2292208bc5bf1ae501e66b48f2d07c23c42038c07900e210ca08ac13b08a902be0018f73147e02bc07cc00301b70ccc3ef40af849a036c4e38a0901b607344748a35000628ec6de80f903fe4f1c0578a3881f328d40e688e9147604543498003143203e451b8035021a3b6c747956d147104563338327051e4714487410d8c660d448f8928d289650e49fc85352132043c18640f98cba0a3c8ad87770fee289c7d2806481b7000c7b94047a9820e0c9cd804681670a0478e800e816318843ec84ea8137193c329897080fb153c481400380fa036c08a8003013602c40e68bd701f252ec064866708a600cc126810b146a272414783270002210c3c588530165042e33385cf22b655b43f490af0a0a2074ac540f981b6000c08a81cd08a600cc04d807d147623c4522843901f252ec4e740f9947625542e7828f064e1afc3c38a2f01661e3407c875f16e6245a058c0b1021a026c05880db000604540e680c991aa23a4064956d11d5032628588e28163026c08a80b102160ccc4e3958f0191042e19989ce8193026c06d80b100060ccc176893a816303243c788590f161fcc3c687fb01b616c404d85cf00060454126865f016228ec33394f10a0a5492058c24d051e000c32f80c90f1e21643c6832501b6026c08a807d087202c407c810b0a16045ca728908822f1d7c192891716e62912085d4f101f709f448b40f98f1e21643c5803501f253c46a88a4c81f31a4c285856322ce2832064c0db0136093491d833f0d8e045404d824d00fa036c00180b300ca042c4298edb019228bca708a288193197c14784391aa21f2c3388769148a2904a5c91088167093403280b19db63b9a04dc00308a604543708007147e03ec5244065a476004e19c9442800701f408a80030786198414b82ac8007045406d807d000e004c00189d3139e271c4df89c3240627148c889c88007001c03e80db022a004c01881cd00061abc032809b147627fc4788a45078a07946be9203145d026e126800701b6073400186af00ca16a403e8115002600c4330809b11d2203c47091912406239a04dc1e5064e026c00089fb146a48e49018a2880cb256447a809b1491000e0e6800700fa036c08a8013006219840ff86e11f020c940328a5b12b2280c47a8a3f0ca60a3c2d781e5240628cc335843b016214bc001841306720d44a518c1b1236206ca4940b1878a16bc00388b511621a5c2828529097a0d7c50a813f0282494420a853b0a7a05bc5fa4003a40628cc21d8a5b0cd6280c1e288f503ca0c9434b852f082602c40b291eb029e03c40018f77142a141c08b40038b5e0a0460d891b0ba64944581800307c231ca058c52f240641cc9aa40658dc23e0419281cd0cc207fc08a80db00fa001c901850d00ca28ec0598a2f078a35f45224065a406093403288e91132289c21f8a3480cb09343338b5d0ca616bc14792030b9e0f1403280b1299a290405688ec81630f142d785cf0d2e0a04486886510c6234c3c3843b0a1205ec0f28853027e0504928843d0a7a1ba439f816d18022f8c29480f917e90196329828f0b9e1a5c29c82e7112a224c47381e52a924de441c881900c900c650c89f5144a28844a485af078a173c0e688e5064e02b450d401380fa001c06d81150026274c4e789c71276270c34985cf0cce480c4e287870876214c01889c88027001c06d8115023e1a5c03e8007039a0934901801311ea079408a8007147e28cc21d8a5b0cd6036c0e688f50b620d7c50a83c701922922009c07d2406093406d81cd022a173c0098a3b145e23c43c386bf1489004e126828f00fa480c9e28325039a0454333865316ba048c00988e911ce0b9c4764013849a4f14192866716ba194c147807d24060f5408a80db0d423b6ca78885510a6214440487890246004c7558a268027079418a85cf0d2e02c409f81411aa242341b488a1113e14ec29e85030f26004a091c6610dc207fc72f807d25023a5a08fca19144a28844a4888d111e199c502957509ea286a08ac149022a001ca15850c822b146408a411794b628cc52888071429045603e86e104b20a6490083d5039a036c003814909e2045c08f81a9022a0ce4083411f8b4a06540c0411780f201c40d99148822b07340cb8e97047a23c447a88eb287a2392083c16302ca3f7c2a140db8dc2001c52b8a530cce041c51c80db2aea283a06dc07d0dc2001c52b80db139a294c33381cd11de254c193828f238a24540838a3906a2214ca218a2d08761da452141078dc2001c52b80db139a294c33381cd11de254c193828f238a245403e944d1cb608e206dd4bb00fb1b84003814d1d5e041c08a807d14a6290c327853712a60a3419983051f3a51c451c83cb067252bc4ad407d800e3abc08b885300fa1fcc52283fb01b61a3208bc007029a04540838eaf0dc23ff48148339063e) (ReplayFast.packedGroup 6 0x626001870a82ff000c492417d800643620bdc00313cd05e60018ac882ef000c54340f5800603d20b9c003148d05c600188aa82df000c4794169800628020aac0031159051e00189948283000c497413f8006246209ec00314f104d600189ee8267000c56241318006293a096c003159904ae00189ba8247000c498411f8006274208bc003142504560018ab8821b000c52e410b80062a6a084c00314a903e6001833681ef000c4ab40ef8006257a076c0031551037e0018a2281b7000c33140d98006059c04f40d5800628f2068c00314b102f60039150815f204c21b865f015e19ac05e80c9851e1a444298851211a1bc464a40bd817a0534057881306520a3c3358199017a032406884371c7a160429c8483238a4dbc806850504b213bc2788901134a18e40d540d18aee16e42dd85ad11b2034435e900d0a0a49fc4cc40d1919e52244dc40c9817a02bc3358813051e0ca434884370cbe03242bc857b211a211435484f90111032605e80af0cd6204c1478329086e48a471e883f0b163e941888089296e053205ec0af033212dc3358813086e120c00380c90a3e02f2064c0031026120c32f8437015e19ac25b819901920ca414786910af24234412884510661aa40de94068193001c14783290a2e02f42bd83390dae1b542cd9152817b44ac1478329245238f441f858b0a7234547d2831100220ce481589b4815f204c1478329086e197c0578007017a145c89580c90cf2034471e8539032103462d6857b1566294a064c437136e14e433a8e3d0b7216b44ce952b14a502f619480bd136213e48b4883f0fb251dc4d340bd800e28ec33c828f06521a4432f84f90fba45a4a3382cb0a0a141c42283390dae0f3c30e40af902602f405789bd296e26c205ec8130cbe02f44de942b133a54044d340bd902602be675814c8147001c05140ad80064212027c003009d02ae00185908137000c518407780ee239a01fc281007d025e97a8a32812704dc076406980d24fea03dc29d00f60c8a044ca65147d021e2f280072201018e316808880b7177c00c856900b5012e6438a0880931a4c7c1914b0f2d010e0c387e90ee6362a019c53710a6209c18b401b92de271a001c01b000655cc019808714a6000c021858f209252946d440438006021c01980430092036c6e0404980920364043800303fe40bc941814b1795010e001801b010e00cc02491010096003c0e688350126010c8c98dc103fe2f24031404385fe36fc65680b3008610ec529866b2ac20bfc04d89911b7e0a346558d690f2e23bc5218771040a2e92049c01b0092024c5bb809582764e92049cb790035021e043801a811f387c73d92f11c9d012e00d804b010f5614747405da2423c9a025c01b039a1b0c14040498036000c95440479e5a3c7c1ef8d68808b3c9c796845f1bb500ce00d8b77003617ac00181cd002242d428d809705021e0400783250666492c2f480d12ac100c603785348037012c001803307aa073400d80310a6a52541ed8533008a052c126851d036606547f1805c808b00cc1ea81cd0062006c00185bf008e0f6c29a8533009214740d940338036000c29a8003003614cc01980450a3a09ba022c003003614cc0e68031200e06d40a5824d0a3a06cc0ca8fe3008a01768ba8dee808b07340188003003614cc28e81b3032a401c0da814b200218cc318862b0b8a1a64a06811709a604dc022404d9e5e393c26d8f2c8097555c00190070062006c29a853302a614740378151022a25da024c6990b7e045ca0d80d7010e178c13f4045836601bc144827f281a01142f18571009650842af82410091012e13f82450492057a024c0ef02be01341214045a81a1b6c26940318036000c0184033803602bc0018051006307fc29a401b81f2073400d8661015e014400d8661082602bc0188033138627244e68429137e0c0c4e040338062006c32584130b9e272449d81e911b500c600d8661006228140228bd7006600c400d864b049a282c0858a10808b00cc01880af2306283c2148a0b13e602544a3403391c600c600d8661015e00c447888eb0826135447280c9060623bc21488e0806309340f285d9015e0f1c285801b0cc2104c34a828f064e00c419f833d0066011429b81870e0202b440586f320da28843ad8803081e34ec10640458036198432580af0006263450d89110872043465c8a40806716dc2d885bd13f610a45214031864e1764285923b00621e3c2db88590d8a199c52240318bb2037a00dc0310036000c80080452936000c35986b10b8e16a47479001015e3f7c0788033064a01440a5804900960f1427b8bab1ea635dc7178e591ace37d4049954d268901264a489c31436428447240318006439a00dc04500063a3c80080af09aa006c1e180308037012425a80450066000c35885c70b521acc7479001082602bc34a84390666014402583c509ee006c68d894f148a0a94a9a89c90cce173c1479566809727ec4ff894513fa042c470404980064004022949b000602bc26a804900960f0a024c0030092012e02e8deb1bce3d42024c0031d1e400405784d50063270c0188a1e808b000c80081ff008a49b423e404583fe000c3598e8f2002104c05784d5066604042988505008a02ac06a90b1222200748e4815d02b23b540a68eaf1b8a56cc2ec87b7081e01243da88551dcd))))) (q (q (q (ReplayFast.packedGroup 6 0xb86801803e85b713b401f42d9a6da00fa05ac0b5007d0b5e70e803e85ab21d401f42d39a9a00fa168c941007d0b366e1803e859741dc01f42c990d600fa160c805007d09e613c803e84f709ec01f42bfa7ee00fa15ec5eb28a10ae62f590b6855b17ac3b342aba14a00fa154c391007d0a96acb803e85474a6401f42a18f6200fa14dd581007d0a66822803e852b1b6c01f4291852a00fa144d1b5007d0a1e22d803e850b405401f4283a83e00fa140d53b007d09dea06803e84eb438c01f42738d9a00fa138d271007d068e0d1803e84df4f7401f426d8bf200fa135d0b3007d03d62f580f484d315a401f42678ace00fa131c603007d0986300803e84bf17fc01f42578bfa00fa128c5fb007d093e2fb803e849717d401f42498be600fa123c5e3007d09162f0803e8487177c01f42418b8600fa11fc5c1007d08f62f58280846b09d401f4233885200fa117c431007d08a6213803e844b10bc01f42198c1200fa102c49d049a088c0d58659040a205475f950b291e0532102c1ab065a23c417981c2807b0304111803d052a086424e403d8446073419c81ab09f600f430b85b9007e0814579948b108e35b46738fbc807b001c0d584fb0a3e35b4115912b096a272c01e849d04023e444094223835609341948f90843306ac6b683352839081601f8011802208aa0dfc0c1037e0ce403f88510de204fc1268f9511a60ba440a81b0837f04fc7c488d3045a16ec56380c1049a246c48b890f1212196433385d9277106c648d890f1212407c483410983620d22064c659019100b68c2802c806f168c01b40858de21a446c88084807f00fc507409d8d223e54935883e807f089450f80f5007e4ef404e851f0212295c0df881511dd042604e851f14ae08a4084901f13f9027607a93bd0452042404e82051ee213ec4fe409d807e03d447793bd013a081611485071459027605383d51d3235e406283bb013906fe1148109203e088c42886f1037e237c10c8204844717641148787145906fe4fe810927ea0c948648a42807f06fc01f800714ad00fe0df803f122a454452b41bf8452142c2ec8a53021216ec116936e807f06fc51681bf045e08a426a803f044604242dd83c70ce23d5429b8a42845f295c01fc23103fa08a4003851f225600fc7d78533096a104c2068a4a837f089450f84c9037d08b6196824c8457001c7d74229947254fc50f8225844a295c0848a0f045228b40a48a392226290a114ca57021208a4a5b8a388453283c52b81090cae50aca8089fc844b0304003957308a63702111ca83156a2a5a10fc0072ae5087628c8164841b05fc36241f58cce19c451741d18cbe03b2088c52527060592081c0f902a50266a94814e8087014451f4033822e556c06a402d86964fec31d8f7b0c8e18cc3df829d053e00cc28e811102ca51248f5802d020613248398cd0806708741a581cd008651c47bd93fb051618cc192809902f2045c08680df01ee05bc0b980d501a23abcaba8653006502661a581cd0086026c10e87bf029a19c40bb811702d22c5406a40438132074410e94711ef61efc9fd8647051618cc1928043146a19546a0898b141219cc57d40439a821664021824d064a07d44f988e309f635b467141f58ce63752021c655064a23644c18933165e569402189868133074410e8f7b0f7e4fec145821f013207d428586b913e6238c27d8f4f19c507d62858a0a8133087451a834b043e074410e94711ef61efc9fd8647051618cc19281f50446083482181970ce61ae476d8a6111d2120c7a78098841b0d2c28287bf1ef609dc76d8a61041a286480a90248447196446c899b1652432450c80438086211210fc21d129a0744285894683a307442f193fb0c761414142814c83a351c43df821d044620fc10f81d1064a28fc864897510f229d210fcf7b28e2350410f8325049e296a111c7d90f7e087411181d1147e3fb45014223829a087e7bd947127f6350431d828b064a52342918a2f12d6127435388450ee6087c46c893516ca263210fc94b11ce2e94514421d86962b1a088c11102c5067e0cf811e84330cac47742178d061572097c12f02d622cc3a04215a85650a2109c50b29f908461958624841f10a4ac0827f00de0294515420d8a3a058a103c8ed12a20cb40984205a19223aa101c51909e2166c2d2944708a208e4a9f927f289a06a41a8904304c646b420b4201800e07fe28d862883f727944f8850b13b107b69f39075143107a648691851311015e284805683bb080442883290b0e41a47c941db804256d408d41d792aa03440e38265206627fc32c832f09623e24a4789930672053489c81d589f6059c51d41d383fa071e2f581c683a30d340e6c0bd0399073e19585d6839b001c28f86d52ae614c429981652706058c01093a88207040c0a741cb887638f20e4c00711b9071e07a84c081330a347ca875d108a475404c403f81ea00fa0e2c4b50d1d00762ef941f2166158488d801c83870d4c0a3417d82fa12aa0e0c5d1215e1fec2a485ed28a6060c2098265010106fe07a8bfa837b560c5888a6e824b04944be41b58d3e024c0b04003800606f20d7c0031181027e001809e8357000c1f641a5800618f20d0c0031ed9067e0019090833b000c7524199800614420cac0031c69064e00191bc831f000c16b418d800630820c5c0030891) (ReplayFast.packedGroup 6 0x17640388351137e05a419a81d51aa627d490189f70ce210ec8068b170c26215406482470b76257420881eb11ad01c60388982810f009c0c54071937e0bdc4ff40118022016200ec193063a021c0a8801d0672059402fd01902bd00760c9831d00e2021c02f815302a206fc04c80d9007a09340a68eaf03860a342ed8ffb10a621443bd86f12b760b1c0cb819b020a081c0b0852701660cd46e4822d20ea332447088e5014a040400c801c81671fcca9e80d08133064c18e8071010e00f417f81bf1c9e369473d8083007a064c183824d029a3abc0e1816d051a176c7fd873b10a61ccc3bd814301c60b1a02fc0d902f200f417f8193037e071c11e80f505d605f40598e4f1956199c6d28e7b001e0cd4116824d0386017c11b9139051a13742614087810e0262051c945083a05a204cd2c702a5021ea38819280e303040c9406fa77a007c008406983ea53ca01fc3350d4d00ee4e9891b27ae256201cc10d1466280c45f8a5a804f146400fc149003e009c12c802300724e0c0b04039804e0964011801f0a5e54fc01d8160804f09640f98027089e007c34e953f0146511c03484f102c6058431886470c720d4412a855f03020e7401c91ad01ce06ac0208a168073053c0a882210429007e34e801f00d254fc93f94470c6218e401c806f0a5e00fc049406fa88e18e4318953f017a1a74719852b007e1f94442803d1b9e153201fc0f5007d00e62998531026e4e9200fc01f2a7e08e4011852f0072087401dc06f017100e6a2386390d3a007c297863101260aec11c84f10b3616942ca864724fe54fc0ab82dd030200e407c815300de1eea01cc0390442026200fc01f026e54fc9d2401f847214c40119383043a13c42d284ef0c8e49fc9008239000e008c00f82dd03023f7c0a781510442139200fc3590fca096401182e924fe007a008c0112916021c490852300760304003821f039212d40cc85ad032219a474288391fd214ca01dca3b01a200ec00885ad018201c432b833109f210e442287c3000e072402784b508ce03c4053814e80e307242648a208077004405d80bd1242074c10f851f000e034406082010392560c2658a11078e00ec23f80c4807701c415c82bd055a35dc0db800f1b6e2c8401d40c58b5a05ec7b38a4d026610b45108993139e13840f38657052627aa05dc087002102a619a86a880b30a4414c867b000e03040e6822b105218ec31582870a3e02f41aa82450d3614cc11280a901761e4409d81a3037600f417f8973018a09ec12f80f90326075c3248f011b363bdc77c80591ab503160f680c51a5a353c6af8d61024248cc98a40c59c3e3c5c0628121262a3c420f6ce771bee39d47378e6d1a6e124c1f089f68153053c28f80070a6608bc14c822b050e02f405182450d364b1c05482df02a23dfc11340a98152008416f41d7807a0bfc0c98efe803309a4133801883ab0ca41264103a3d6040a0dec23504b9022e046938301160b2209ec0f902a104966e28a5f029a20bc05540538436014a046c08d270503ae73880eb243d03ce26784d104f501aea47806b066a03cc09e866701de12547c48167007a0ce48dc892280d707bc9fe80f3027a199c09280ef065e205401e814701ee194c0168167033a05fc87b921d00d652d434786330c76214c25a84790ef60b141d682a50261059e01681be827b034417480f3102a27fc51d901f1421049624a8124826727fc51095771475049607982e9024a034419a881501da288451d84391f1243dc19c828b1d5e46da092c815024a05a4077802d024a03cc174849521ee0a2c0ce80d502fe0bfc01e866706ca3fec42880df09ee327441d412581e6199c1b282e9065e049409e81ed107e3e0c0998923037d04f61b281ed108a1fcc18d812b807a1a32092c2e9102a27d440a80f30266199c87b828b199227e2077c0c101e6049419a881501de04cc197849513fe075489c899281df04cc077824d065e049419a93d925262144378907502ce28d2092c1ef27fa06f409581250ce6205409e85af1f123dec19c81d7156106f6092824d0ca600f40de412581820432077c815024a193432980ee824b07bc9fe803d024a06f6636813386723e22092c0c1102a280a076c1bd026604f427b80ec819738bc7b78ecd024a36da063c0c70196351202dc24105da016a111c17d230a013a102c9c709f2270a050c0f50141080e024883083ff28fc4e38ceb131500f60d5800304063ae2001c0030356001c0ff803d1d7e004414341ab829a06ac1118eb9040a3afc80f8d6c840b05341118eb9000606ac19a82f5093a08144d5850907f616cc30985d91ad90bd69de851d01ea08cc8124223aa7e000a101c521000502be2dc934e8007080c051800303560cd410180c104461aa441f8fa5102602bc7c8849d29163ef485181cc815f3c4c0d58813015e3e42101c2f504063c4c0a68d6d12aa06ac0a4849d135610dc80680c910a21bc47ca89cf05d223c217aceaf0406053478981ab066a35b40a4849d201a12dc92d40d9864a0362101c14d1e2606ac75c8eaf1e9e44c201fc203007d00b6016803e841f083c01f401d803a00fa0bec5eb02f90bce3df803e85e3145401f405b80b600fa038c5eb00e102ce2f580b285db12bc01f40a1814200fa104c209007d0bae2f5854485cf352401f4017802e00fa172cd73007d)) (q (ReplayFast.packedGroup 6 0x1660bb89c5020a06545ae890c8037006c0d1401180b2004201cc0590071014e02c8052824b0164092403b80b200ea0d4c0590361069e02c81fe833f01640cf404380b2010a0d2c05903f5068e02c8a3e80ef016403b409780b2025a056c0590159022602c808880a30164028407f80b201fa0d0c0590435067602c8904833701640d740ab80b202aa0ccc0590341064602c8dc481d30164074418580b206720c0c0591d0105f602c8dbc82f701644d7417980b246220bbc05911f905c602c8938829b01640a6416d80b248d20b4c05902f1055602c8a5082870164343413380b2277a08ac05906b1043602c8a5a821701644e9410580b228ca07ac059135903be02c810c81cf016447a40e580b22922060d47100d6007205ec97b29fa25fa05dc059142902ce02c891a8163091c0de40a3800600b202cc00300b1013606a804d14ce01ac4e3409991f213e447b406f829e11cc1fb806e810b446c16b822907ed01be1ed8070809b372406a401587be01c2008c177021604542838a3e800f06fc4814003804e001c001809911d225347ca8847215e456c51a400d9db6184a003c0ef004e03d40038003147e173c00680990b5a28ec6de801506522d64914804f26de243c42381eb10121fec8338010802b000c4a64011946e17345044007813216b4006801100062534914884714120054003804e802b0264001894d0cb200542d681c114690046a508014801b000c01389c680070044001800d13a6028c04c80110006270c00689d31382001c2d6896719c22714282806e801b003404c85cf0022000c05880150b5a01344e286710c260c949fa8192809b0044001851d001a026400a84d501ea0bd41028f70801b0044ac78003801a03d40428505207e000c17f804c810b003481f80f5001a000c17f851d1e5d0036060801501321a441af800d142a0f1c40a88f512b20cb4042891b2b8a07844ed8a48810b03040f1800d8166093404c80c106be1e1c42886f110aa10ec3388015102a1a447ca800d11c60c941e3808511d623643f0829722ed02ce00a88150132030426a8053140e239c4a583c70cb23e541968847162e187c33987ad03d102c604c865912750046008809903aa039405980b1013202ec2d6861b121207ac1af8691109a569c4c28847108a20fc3fd8f8320ce53b45068a070a7219bc9018a051422093421c80288163026405d835f0b5a0f1c28580bd01620394ad38425162e20fc187861f0309039619a8098816302c430c8615202613aa058d5a7162e02c441f40bd83aa026205dc307035e005404c8a15016616b452d864d1526211c0e08a4881670c1c07a804e8147039411540158022009c05181a1013202f400a802700e202ec47484fb078a553405988e68177026405e802700e202cc1268f95107e3e0c05d80530931019e01e8066817b01c40138a3f0146289400a80e7017a28ca073c09911ea25641968659020900560138071013201ac00a8a3f13a607544ac865901ce28cc082d41d1429039e00a80a3144a02f6901814c802b01ac01380990b5a00544a689c703fe2d6448781eb013216b4914883f1f0621143f988470ff620245ac890f0cb2173c8338a370a7219bc8318e3d0a0a10d4029868524d228ea00ac0990b9e01c480f8b05140e026401380a300d601c40d0901f093227044a3920319d60052051c071013216b427e9225108e028c3fd835f0bd902ee51380532a65028e0138f0f00e2105450a8071013216b427e9225166e141420a8413108a1fcc29784b51422199c742409981461ae404c40a3814602cc05e40a381a203dc329810d0cce173c34980f502e2055404d80bb10aa214c3fd87f30d1a06ac111806b023e0a3c242813101ce028c06a80d9022e20ac443813f1f7601c2051c6670d2610ec051802881cf1414284801f01a902f6068810d0cce02f4a788505003e0354062d575022d02f605e809b10a21f6c42987f310aa42bc06f814901aa03440868667034a52cc0b940bd821a037c0688f7910623e0c05dd00d022d02ce07a93bc814714f429d922f17b102660868011804e08ac072801080e301c450180c10456087c02c80e5127d01c6038809910a21bc40358169066a028a04cc07101320d1c19c80b3005a06fc49190291339026603880b3005a1ae404c80bd1d8e141481f8ab701750266062809900e202cc01694b5037d026603886730ce202644c140c582d22144378858900e23e24051c16901460acc47040bd82d201c47c480a3016600b40df85db0d723b1c4a28a69207e19649db89f6816702f406283392af6214437880b2818b01c405e81690b1216b42e78f8901464dbc30986730ce227dc81f899c817b01c4282869f00d603d429880bd06960a7c9fd816502c618cc31d91eb055a461475f82ff01264a3c6b48f1f09064c9478b40bd847a558c00740b382d216b4038806b014600fa04cd03f13ed01c603880b313ee480c4fa8027013226fc0b489f9120e27fc2ed833f2a3a27ea059c0270ce202644df816913f2241c284913710a21e245a8824c81330264282801f016602ee4fb850913f102ce0388351288500be34282810352069c7c2802f1fc6190413940998132009c4fc409993e601c41a88099006a3ddc4fb911b087619c47bb83850bb205a4a5b900d055e27d442984b50f96472472b4099878e) (ReplayFast.packedGroup 6 0x8cc03880d1142228ec2c28a2e802f058c083811109924a6a008c92313c9002e0058011020a05240a6920300850046005800f0022281c0098027144d004e001809b0ca6084c80f885510a201c485786f11f2a28a447385b321920c9413a40118022052401a40118292002c00786670ca6005c0268011138e05f4147801280230524333865300d6004447440178016003c3338653002e006403588e300233e5442287f300221a3200cc9c103220a3c0ea80138026498a00bc6670d26194c2ec82132246407c285885510a621440388dff215e1e240088017124e184c2bf857905ea270c147802909ba0c5200bc329054e4fb44e44011a07e00f2007c003021a1a4c51780d11422052432c85d914760f1c80f850b00e2003c03588f10b760cb47ca8613108e187c7c782f3122d003e0a48a3b01a2273c67581d51326354c9018a208017000c008802700e20204241801700d6002c29a82e7001e03cc0c58199009e00e42ed90d70066314c4e3400f8006120c008802700a60204005853526a612d400b82e700d607f403882bf001e090c8ff81810056194c3458019106620c43788f83036210ec83a80488057000c018802b1e3e3cb478b818d07ba025c0c78b5913b900c65a592c71d0e2842005c011004e005c03580710906002c02980198156417c0be400b810200448c6800f002e07f40138483001614c49a9805300063a640158f2e8017000c00c918d001e089411781fd004e00c4995906f001605640ad8d33009f06a409f400b8006149415b822f109e03140ae800a8063000c2928505056e4634007824b03fa009c038811d021e00c40ae800b05de0b3c09c80cb00c6018407680ef02fe051c6ff400b8006003c924808f0056002c0678e908063000c087822f0482057c96380b9011a053c0f885a70272190200cc003231a089405a81eb06a201d47918570802f000c2418081009e004401380310d3e08bc128824b0f76005c8c6800f018e05a40a781af00323f7c02e803d00ce32ac793808f1c3e03b42438c7680bb000c01683472b6a38ea00cc003044a08bc0b3802d090603fc080906f003247fc02e83472b6a4e0c80b405d890600f408d805c802f000c117802d0d3e14940a78095027611d423980ff00323adc039801727fa02340a181b48063000c027802d0a6a4d4c04281d904fe00c406b806e810b000c013804f0182001403882e1001e4ff401e8f1f1e5a39ec72790dd008e0f648f5814b1e2236946ed911b05fa03847ea84f7141100460018081090602140278027025e04ac25a80ef002219c4016817f0d7a214c3f9858301a104ae001865901020214027823f0466120c09784b5025600b40b781b3041e0b920b7c003009e00b400e812f096a08cc03784d11caa029400c884503021fcc7428a10825f000c14d412b8cb202140958f95108a20fc3f98f83201a2dc4086412b8906039c47880530ce2496c0344085800608cc0409129014e0f24166829b07ee03cc98640818102000c130848300e2009c01a86590b7204ac338950b010a271c0ea805315f62822095c027006a01c4241810d0346014c835408580d616e4241950b1b9205bc01f84b5107e0e247c180691411020600182610906009c01a8659010220540168167003a021433885db00a606ec30985bb11c5021640a8027006a196408680e702e619ac7ca836d108a27b43f993fd025502060138035090604bc08681a3033619ac21d808101f2039c00085bb1c7a042a040c0030336043413182610492020405383f7010a0db495593cb128606b40ce412f800606f4013803504c609841248483037e0204053903107ee0214192836d25564f2c4a181ad007a26340bd812f19d627a20dfc671006a120c0c980f90002014c0dd89c111c628242dd81ca837b000c013803504c2120c2d289ed22520db40c981731286014c50581bb8ce2120c034885510a6214485787f30de23e5432c88f10d1a23ac72a8d4124b905ce073832d128603920b7c06b03463724338803f108a1fcc7428a3a82db13ec0d1414786ca07444aa409f813e0352099c00303ee02dc165413183aa271a019c033013503d6099816d01e9030619280c0825f193429f8dff106615dc92f40f7800602b40168184818b0c3416182e28147000c066812e803b0c9400e4035800603dc06880d50ca6028c06f80c5013600d401e8147031608cc00180ab01a203bc016851d02ce14bc0c285db038900d6062809b01ee00d4147903f023d00d6062809b207e000c062809b01aa028c06f843901de034407b865302d2047c0a3818b046605cc01a8131051235448b3819302de136c3c5913e82e7000c11f811f01be03bc07b813f033e538c81381930262029c1548d38828f03440778551022d031606a80a301be10e407780d10cce03dc3298509096e05cc0a3804910623de2024c0ef0a123e0c02480c5051e047a0b9c6670ca60a341018912818b03bc28486bd0bb6461409f40a381aa05a4062806b02de045c07780d10cce0f1caba8855014604fc8d88172818b03dc05580c52406026a062c11f051e03bc06886670876031457b8172818b03bc068866710a603120dbc9d702da26820d8c0030346172c123801b1ff506be65e814e835717642ea8a88832b000c119823f04320a5405391f8816309040f58fc9016105de0be84fb0155))) (q (q (ReplayFast.packedGroup 6 0x271c51d804d29c500460138011000d003e0358027006a003c009819b015220fc3ec801900433f6405d401986720014a2181048027003c19c806b004e00d432c8f8b002600560fa80588027510c002400f80d6005401380350cb23e2c002800f0cce005c28580130976077490189c2802f003c33386590032281a00ac027006a02cc63f810a8013009c00389230349001600a8005004600240a992c700be0542004c003004600140108ac700d60054004803d05fe002c00b80e9030a00ac038823f2a460094052814b053a3cac27c8167017200cc0188d9d1ba22a8c72240339b1208dc11d8e6129523972018c00300e208fc05180311af6374c11d852705b6372a018c0cd01463f549a3851d01ba03846f8811b026e391a015c023000a00845638017030a03a401e82ff001613ec7954017800a00f417f8016804b000c11f84468047000c01680218006001400a8009007a0bfc0058021048e0bc40c980f91dea3bfc77d80ad004e39a404484fb00e2028c77e8270804300f417f800502f2005e0058f08800b000c004800b000a0bc40358114800b0ce400a8009007a0bfc0058017022a00740ad851d02ba008400183d50d3e0c1c011852704e2065413b80050486503c269831902861912011c84f004639c47228e151b3a3b740b580e30106415a011c003109e4c3c70184230f721f0439987432bce36247188aa71bed00860018167004e00542828009007a0bfc00580710042149c01a86590062455c27d84e7166e3c6470c8f21096603f2010c071001200f417f8e4f000a3cb40238e1f1b4a3c7c73d80870296038c06184531faa376a00bc0170182064a00bc01502ba000c17f803d002a08c400b81670045005e7208d9b02b600ac73440158006005419c8009007a0bfc00580210a5e005c019811500460bc40c980248067000c00f80350cb205a40358167005a0074012814b006200cc78d8f291c9639dc6b28c6b155900ce0058e4d0cb2138426d8f19193a39d43548e19019a20fc9a2926b25e100c60d188e90bb616ec5aa8a3a804b007c01a86591c8239a47068f011dfe000477d80cd268a4bc426d8491013a23a2010c021002a05440a793310047000c004800b022a0bc407c4021803e002401e82ff001605842978035002e008478d8f291c96368473b8dd70106049c55180e12bce13e436540219c9a368c6ec808301c2008478c80eb09b61b2a010c0e10106101c0ba87111cea1cd40a2401780aa3f7a00ac1650006008400b801f0012058c29780150d3e0c8c01686330c76041c2648092802b000c004803d05fe002c01192c702f20b4c7838f05002a3572011c003001200f417f800b048e0bc415080f9032601c40bb8efe8043000c004816501a6002c0b1852f026e008405c82f1005a09e408184cb0fca0622010c52f02c604dc01080b70236409408340178006002400582d125ce0592004c003046601c401e8017004e00240a9814f064a03c401a86590b721a9c422877305620ad41468183131a061c46c806b04120452004c0030012005c01e82ff00160094018851d17f64ef40b093591fbe128c16c8023022a0a8c09e4023800608bc1198151006e1a7c0358167005a4c04272826d004606e45ce8da51c9e3cbc78b8b83081637ca018c003004a005c119803100d61394019815b03b604dc2984033804a00c40608009007a0bfc0b08525000a052c6d28e4f1cf601145518dda8063000c0048017007a0bfc005811504620a8c07c8193027a39047348d9b0fca00ae61a81211c1900960018009004e005c1198071007a0bfc01a824f0a5214ac0b0802b022a009411887e5025204f403180611cea392461a8d9e8057000c119869f00d60b02012c003001214a40b0828504ae093c119803d05fe009407c8193191221ba012c003002e0454004823300e2009c01a852b049e02c4192814b00c6018409240098006009c00b83390466002c0ae8157004a4cc48f592c704a60a8c12a852b005656c4004828327860b22015c0030a5600d41128233007a0bfc005802b00820e6c1ca826b06ce18d416a402b800608cc03885b90cb228bc07a81b70bb2407c0268b54804b00ac0a7801702ae057401e82ff004a14c47278e7b1c3e35a43c8848324410096001814f01e2054c1928027002e08cc038803d004900ae001814f01e2054c1928017004e08cc038803d05fe01e4012c035005619642dc86a7022a040c42282090ee645e200bc003004a007c1198071007a059400b80350cb216e4015810300620c943538845107e1dcc7c18033029e03c4158828d051e24dc0b8897b0a1602f2019c003046601c4012801f002e00d42dc865902ca00ac0818031064a1a9c42387af082602448e181a68063000c0a9826f258d00ae001869f005a022a00bc00302ca058c119800b0a6204dc00b82a3005a040a012c003046601c411785290a4a009480c8151029e00dc0ac802717f600ac09e930109ca1a7c0b3802d053a0c8c13681db206e01d40c581088057000c0a7815105fe002c151806b044205e40bb8dde804b000c294803d05fe002c0af802503fa0a8c0358179258e390c6ae8e0f279e39aa012c00302be14942948bfb004e14141198071001647ac0a9832501f2059c016829d27060094010935500f618ec152814d00ee176c2de802b1e8a4dbc07b402b8006) (ReplayFast.packedGroup 5 0x4035819f0cce1a4c147882b28fa00a418984dd004e0502006c19f09f6006a003c003001608cc8fc82708003009c0048035000203e400384fb00e20034001823f0466548c0028297207e4ff41a381f913da4844036911b06f2052c1ff811308110036000803501f2001c002865901b6350472a8051108e20fc3af8f8327fa000c00484fb00e208cc002800b03be48441688301012209940fa820b2aea0262003c0030cb200140d188e90b7640fc0b381f50bb60032000c005063a000401a8009000a004427c800701ce236c47888e50cce35049018e3d0876239a003c009006a000432c81690b763e5441f8fa5000e0434085828f042248ec26e80190cd638f2003c0031f2a20fc7c18845001213ec038823300021964002800b000e08c412382a104ca003c03e866f20c64354aba850509ae423414580bf1ff2275a003cf95107e3e947c18847001219640028007051e2d44108806509b601a448440078b76002400385db03c2204463d84d929aa2762008c035034623a47ca883f1f063e94009801b0021004e7ca8847034600040098071138e079402540138006002c12382a104ca271c007cf95108e1d7c2dd81e51096082a004c003001200b40078235032603e40058f3c801f000c0058009048e008c038802d000a0d448f8802702d2008401280130cb24564423883f1012003c4e38a37141206ac14785390cde322ca7d879703be23a421a825b05460bc40cb852b1fe655aa007c013001e407c0018009005a005a007c659001e2c22009c02701aa045c7ec8012804b000c0058009048e008c03880270de621248ac80348047000c1504021800600240028351026600b41238027001603bc0d1819b0042196415086f300e221240574021800603bc32c802703460024016800506a2002c8f8810d021602ec0aa828f1fb219a40e7810501ce147408c802e8027001404d8117240603442a880de801f009c0028325063a2f74098809e8013009c01a800f003a02a441f8f830026002402b900d141100260098027006a003c00e80a9107e3e0c0028009207e07d45139575140d00260098009004e00d4007801d003620bc00b4013801e009c01a81a300120074054883f0fb221140028013004e068c086801d006a19640b480f902160064000828f277d00260138035001e002407385bb0076003c00e8027006a02a400481a3107e1f640028013a07e008408240098026001c0138035001e0074054883f1f060014a5a81f5207e009c01a800f003a02a441f8f830026001c004916a8027009c01a800f003a02a441f8f8318fe01fa008c02711d248ec008400f804e01ac00781a3121e)) (q (ReplayFast.packedGroup 4 0x3c00f8009000201ac002800b00220a3c009865909f616e40308b59007e20fc00691f1158606ac504861324060682006c00d125a199c9294013801e007c01a4011801e007c01a8009000201ac038800f003e13ec4e3400f80060024000806b00161414007852905e200440098071004e00d400684fb0b72068ca6a81dd1205004e00180010016003c29482f1228244a401a83c10026005405980bb03ce177431380e4802b0004009806b0215004e001800b001e14a40009141006a0044178850500d6004c48194d50b662722009c0030022199c00780010a52450401a800b05e21414035828f03ba09f400d89090a3a084c00a843b0191004600180010016003c29482f10a0a01ac08689cf051e03ea007c001000e003c0084007814e001a008c0ef001201c427d80270345003e001800100160a8c28280090022001c00780030002002c15582a30a0a002400980048023000c000800b05560a8c2828009000a029c00880138026090c02d8217002e009c0764017875a1232009c07100120004035801309f6006400b89168033009c4f24017905619bc5264013800201ac09a81231a8604b2008c0030002029c00582a30a0a0024007c00f00e213ec2dc94d526de009c48f400f8006199c000800b054601ac0cf820d10a621443c4811f0012) (q (ReplayFast.packedGroup 2 0xe00180090002036401a804d09f601c43518659000e0c94035819b139e27244e082752196084a005c01d0001001e0008329006900060018001001e00341199129014e0f241fb80070a5e2da41bf400780060004005800d046644a42cd8007001e0284297400d801e007c0048071001a05b4077400d80e2) (ReplayFast.packedGroup 0 0x9340028001064a000c0c9831b0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31264 : (runProg 6 (evenMask 217) (s31264,get4 s31264 0) p31264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h52 h64 h77 h78 h79 h90 h96 h103 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3783,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,(R (R Z5596 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1982,(R Z6337 u80 80),Z1982,Z1982⟩,⟨Z2902,(R (R Z7201 u64 64) u80 80),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4371 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1230 u96 96),(R (R Z5719 u103 103) u114 114),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2188 u110 110),(R Z6491 u64 64),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3039 121),(R (R Z7466 u52 52) u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z5211 u103 103),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5977,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6646 u52 52),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3359,Z7694,Z3359,Z3359⟩⟩,⟨⟨Z859,Z5430,Z859,Z859⟩,⟨(R Z1763 u114 114),(R Z6169 u77 77),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2726 53),Z6912,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1119,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1119,Z1119⟩,⟨(R Z2055 u48 48),Z6370,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2921 57),Z7248,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4451 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1282 u90 90),Z5760,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2224,(R Z6519 u110 110),Z2224,Z2224⟩,⟨Z3158,(R Z7520 u52 52),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z551 4),(R Z5263 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1498 u77 77),(R Z6022 u52 52),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u79 Z2443 79),(R (R Z6709 u52 52) u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3417,(R Z7723 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z941,(R Z5455 u103 103),Z941,Z941⟩,⟨(R u4 Z1822 4),Z6202,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z6989,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3874,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1157,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1157,Z1157⟩,⟨(R u121 Z2112 121),Z6406,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2941 121),(R Z7343 u77 77),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4646,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1349,(R Z5827 u114 114),Z1349,Z1349⟩,⟨(R Z2264 u48 48),(R Z6554 u110 110),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3234 u64 64),(R Z7596 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z619,(R Z5332 u90 90),Z619,Z619⟩,⟨Z1571,Z6078,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6790 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z7767 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R Z6253 u77 77),Z1871,Z1871⟩,⟨(R u117 Z2782 117),(R (R Z7066 u52 52) u77 77),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4187,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1180,Z5663,Z1180,Z1180⟩,⟨Z2151,Z6457,Z2151,Z2151⟩,⟨(R u121 Z2978 121),(R Z7423 u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5115 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,Z5922,Z1387,Z1387⟩,⟨Z2308,Z6602,Z2308,Z2308⟩,⟨(R u112 Z3304 112),(R Z7666 u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R (R u79 (R Z753 u77 77) 79) u80 80),(R Z5362 u90 90),(R (R u79 (R Z753 u77 77) 79) u80 80),(R (R u79 (R Z753 u77 77) 79) u80 80)⟩,⟨(R u65 Z1689 65),Z6122,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z6832,Z2662,Z2662⟩,⟨Z3534,(R Z7836 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5560 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1942,(R Z6298 u80 80),Z1942,Z1942⟩,⟨(R u117 Z2834 117),(R Z7151 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1098,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1098,Z1098⟩,⟨Z1990,(R (R Z6345 u64 64) u80 80),Z1990,Z1990⟩,⟨Z2906,(R Z7236 u52 52),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4424 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1234 u96 96),(R Z5727 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,Z6496,Z2194,Z2194⟩,⟨Z3062,(R (R Z7475 u80 80) u110 110),Z3062,Z3062⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5236 u32 32) u96 96) u103 103),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1450,Z5986,Z1450,Z1450⟩,⟨Z2413,(R Z6666 u52 52),Z2413,Z2413⟩,⟨Z3376,(R Z7703 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z885,(R (R Z5434 u32 32) u96 96),Z885,Z885⟩,⟨Z1787,Z6177,Z1787,Z1787⟩,⟨(R u53 Z2731 53),(R Z6935 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1124,Z1124⟩,⟨(R u112 Z2070 112),Z6381,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2929 57),(R Z7277 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z277,(R (R (R Z4460 u32 32) u96 96) u124 124),Z277,Z277⟩,⟨Z1300,(R Z5786 u124 124),Z1300,Z1300⟩,⟨Z2236,(R Z6526 u52 52),Z2236,Z2236⟩,⟨(R Z3181 u64 64),(R Z7551 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5282 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1507,Z6034,Z1507,Z1507⟩,⟨(R u112 Z2488 112),(R Z6730 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3424,(R Z7727 u110 110),Z3424,Z3424⟩⟩,⟨⟨Z954,Z5476,Z954,Z954⟩,⟨(R u4 Z1833 4),Z6213,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z7005 u110 110),Z2753,Z2753⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3878,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1162,Z1162⟩,⟨(R u121 Z2121 121),Z6417,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2945 121),(R (R Z7349 u77 77) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4706,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1365,Z5837,Z1365,Z1365⟩,⟨(R u112 Z2269 112),(R Z6562 u52 52),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3243,(R Z7617 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z5342 u32 32) u90 90) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1592,(R Z6093 u52 52),Z1592,Z1592⟩,⟨(R Z2582 u52 52),Z6800,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3491,(R Z7802 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R Z6262 u77 77),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),Z7087,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4236,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1195,(R Z5669 u124 124),Z1195,Z1195⟩,⟨Z2161,Z6465,Z2161,Z2161⟩,⟨(R u57 Z3001 57),(R Z7434 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5119 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5953,Z1391,Z1391⟩,⟨Z2320,(R Z6613 u110 110),Z2320,Z2320⟩,⟨Z3321,(R Z7677 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5381 u90 90),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1700 65),Z6130,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,(R Z6838 u64 64),Z2699,Z2699⟩,⟨Z3546,(R (R Z7842 u52 52) u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5574 u114 114) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1951,(R Z6306 u80 80),Z1951,Z1951⟩,⟨(R u117 Z2847 117),(R (R Z7168 u52 52) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1104,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1104,Z1104⟩,⟨Z2003,Z6353,Z2003,Z2003⟩,⟨Z2910,Z7240,Z2910,Z2910⟩⟩,⟨⟨Z228,(R (R Z4432 u32 32) u96 96),Z228,Z228⟩,⟨(R u57 Z1244 57),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2202,Z6505,Z2202,Z2202⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7482 u64 64) u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1469,Z5998,Z1469,Z1469⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6681 u52 52),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3384,(R Z7711 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5439 u32 32) u96 96),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1799,Z6186,Z1799,Z1799⟩,⟨(R u117 Z2738 117),(R Z6967 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3858,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R (R Z5623 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u112 Z2076 112),Z6390,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2933 121),(R (R Z7296 u77 77) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4465 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1311,(R (R Z5804 u114 114) u124 124),Z1311,Z1311⟩,⟨Z2240,Z6537,Z2240,Z2240⟩,⟨(R Z3205 u110 110),(R Z7574 u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5310 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1535,Z6045,Z1535,Z1535⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),(R (R Z6764 u77 77) u80 80),(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,⟨Z3430,(R (R Z7732 u52 52) u64 64),Z3430,Z3430⟩⟩,⟨⟨Z964,(R Z5485 u124 124),Z964,Z964⟩,⟨(R u68 Z1853 68),(R Z6226 u52 52),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R Z7021 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3882,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1167,(R (R Z5646 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u121 Z2128 121),Z6429,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2949 57),(R (R Z7361 u64 64) u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4731,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1373,Z5878,Z1373,Z1373⟩,⟨(R u112 Z2281 112),Z6570,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3258,(R Z7642 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R (R u78 (R Z701 u77 77) 78) u80 80) u110 110),(R (R (R Z5347 u32 32) u90 90) u96 96),(R (R (R u78 (R Z701 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z701 u77 77) 78) u80 80) u110 110)⟩,⟨(R u79 Z1596 79),(R Z6106 u77 77),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2635 u52 52),Z6821,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3498,(R Z7811 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5519 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),(R (R Z6277 u77 77) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2809 53),Z7122,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),(R Z5693 u114 114),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2176,Z6474,Z2176,Z2176⟩,⟨(R u57 Z3011 57),(R Z7438 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z440,(R (R (R Z5124 u32 32) u96 96) u124 124),Z440,Z440⟩,⟨Z1396,Z5961,Z1396,Z1396⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z6621 u52 52),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,⟨Z3331,(R Z7686 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z5404 u90 90) u114 114),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1729,Z6142,Z1729,Z1729⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z6862 u64 64),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3563,(R (R Z7850 u64 64) u110 110),Z3563,Z3563⟩⟩,⟨⟨(R u117 Z1059 117),(R Z5585 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R Z6321 u80 80),Z1963,Z1963⟩,⟨(R Z2883 u64 64),(R Z7177 u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R (R Z5609 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2040,Z6361,Z2040,Z2040⟩,⟨(R u57 Z2917 57),(R Z7244 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z251,(R (R Z4439 u32 32) u96 96),Z251,Z251⟩,⟨(R u121 Z1276 121),(R (R Z5751 u103 103) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2215,Z6513,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7487 u64 64) u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z5245 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1474,Z6009,Z1474,Z1474⟩,⟨(R u112 (R u79 Z2431 79) 112),(R (R Z6694 u52 52) u110 110),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3390,(R Z7719 u110 110),Z3390,Z3390⟩⟩,⟨⟨Z928,(R Z5443 u103 103),Z928,Z928⟩,⟨Z1815,Z6194,Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R Z6981 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3862,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1141,(R (R Z5628 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u57 Z2089 57),(R Z6398 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R Z7314 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4475,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1343,Z5816,Z1343,Z1343⟩,⟨Z2252,Z6546,Z2252,Z2252⟩,⟨Z3211,Z7582,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R Z5326 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,Z6057,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6785 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R Z7758 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z969,Z5505,Z969,Z969⟩,⟨(R u68 Z1860 68),(R Z6241 u77 77),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z7035 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3886,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1176,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1176,Z1176⟩,⟨Z2140,(R Z6442 u52 52),Z2140,Z2140⟩,⟨(R u57 Z2953 57),(R (R (R Z7394 u64 64) u77 77) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5089 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1379,Z5902,Z1379,Z1379⟩,⟨Z2297,Z6582,Z2297,Z2297⟩,⟨Z3263,Z7661,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1601 u96 96),Z6114,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2649,(R Z6828 u64 64),Z2649,Z2649⟩,⟨Z3505,(R Z7826 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5539 u103 103) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1935,(R (R Z6289 u64 64) u77 77),Z1935,Z1935⟩,⟨(R u53 Z2820 53),(R Z7126 u52 52),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4336,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1218,(R Z5705 u124 124),Z1218,Z1218⟩,⟨(R Z2183 u110 110),(R Z6485 u52 52),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3015 57),(R (R Z7442 u52 52) u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z464,(R Z5140 u103 103),Z464,Z464⟩,⟨Z1410,(R Z5969 u80 80),Z1410,Z1410⟩,⟨Z2354,(R Z6637 u110 110),Z2354,Z2354⟩,⟨Z3352,Z7690,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5418 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z6154 u110 110),Z1743,Z1743⟩,⟨(R u53 Z2722 53),(R Z6882 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3574⟩,⟨⟨(R u117 Z1067 117),(R (R Z5590 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u110 110),(R Z6329 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2895,(R Z7195 u80 80),Z2895,Z2895⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R Z5597 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1984,(R Z6338 u80 80),Z1984,Z1984⟩,⟨Z2903,Z7217,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4372 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1231,(R Z5721 u103 103),Z1231,Z1231⟩,⟨Z2189,(R Z6492 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3040 121),(R (R Z7467 u64 64) u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z5222 u32 32) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1444 u90 90) u124 124),Z5981,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z6649 u64 64),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3372,(R Z7696 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z864,(R (R Z5431 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1764 u114 114),(R Z6170 u77 77),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2727 53),(R Z6916 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1120,(R (R Z5615 u32 32) u96 96),Z1120,Z1120⟩,⟨(R Z2056 u48 48),Z6373,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2922 57),(R Z7256 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4452 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1290,Z5767,Z1290,Z1290⟩,⟨Z2225,Z6521,Z2225,Z2225⟩,⟨Z3178,(R Z7530 u64 64),Z3178,Z3178⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5265 u103 103) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1499 u77 77),Z6029,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u79 Z2446 79),(R (R Z6710 u52 52) u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3418,Z7724,Z3418,Z3418⟩⟩,⟨⟨Z942,(R Z5456 u103 103),Z942,Z942⟩,⟨(R u4 Z1825 4),Z6205,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2750 117),(R Z6990 u52 52),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1158,Z1158⟩,⟨(R u121 Z2115 121),Z6409,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2942 121),(R Z7344 u77 77),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4676 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1358,(R Z5829 u124 124),Z1358,Z1358⟩,⟨(R Z2265 u48 48),Z6557,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R Z3235 u64 64),(R Z7601 u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5339 u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6081,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6791 u52 52) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,(R (R Z7768 u52 52) u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5511 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),(R Z6254 u77 77),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2783 117),(R Z7071 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4201 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1181,(R Z5666 u114 114),Z1181,Z1181⟩,⟨Z2154,Z6458,Z2154,Z2154⟩,⟨(R (R (R Z2998 u90 90) u114 114) u124 124),(R Z7428 u80 80),(R (R (R Z2998 u90 90) u114 114) u124 124),(R (R (R Z2998 u90 90) u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z5934,Z1388,Z1388⟩,⟨Z2313,Z6606,Z2313,Z2313⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7672 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R (R u79 (R Z754 u77 77) 79) u80 80),(R (R Z5371 u90 90) u103 103),(R (R u79 (R Z754 u77 77) 79) u80 80),(R (R u79 (R Z754 u77 77) 79) u80 80)⟩,⟨(R u65 Z1692 65),Z6125,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6833,Z2663,Z2663⟩,⟨Z3536,(R (R Z7838 u52 52) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u53 Z1030 53),Z5562,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1945,(R Z6301 u80 80),Z1945,Z1945⟩,⟨(R u117 Z2836 117),(R Z7157 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3801,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1100,(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),Z1100,Z1100⟩,⟨Z1995,(R (R Z6346 u64 64) u80 80),Z1995,Z1995⟩,⟨Z2907,(R Z7237 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1235,(R Z5728 u103 103),Z1235,Z1235⟩,⟨Z2195,Z6498,Z2195,Z2195⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7476 u80 80),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z517,(R (R Z5237 u32 32) u96 96),Z517,Z517⟩,⟨Z1455,Z5989,Z1455,Z1455⟩,⟨Z2415,(R Z6673 u110 110),Z2415,Z2415⟩,⟨Z3378,Z7707,Z3378,Z3378⟩⟩,⟨⟨Z887,(R (R Z5435 u32 32) u96 96),Z887,Z887⟩,⟨Z1788,Z6178,Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R (R Z6944 u52 52) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R (R Z5620 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u112 Z2071 112),Z6382,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2930 121),Z7278,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z281,(R (R Z4461 u32 32) u96 96),Z281,Z281⟩,⟨Z1302,Z5792,Z1302,Z1302⟩,⟨Z2237,(R Z6529 u64 64),Z2237,Z2237⟩,⟨(R Z3182 u64 64),(R Z7555 u52 52),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z5288,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,(R Z6037 u77 77),Z1509,Z1509⟩,⟨(R u112 Z2497 112),(R Z6749 u80 80),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3425,(R (R Z7728 u52 52) u110 110),Z3425,Z3425⟩⟩,⟨⟨Z956,(R Z5478 u124 124),Z956,Z956⟩,⟨(R u4 Z1836 4),Z6214,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),(R Z7008 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3879,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R (R Z5643 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 Z2123 121),Z6418,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2946,(R Z7350 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z351 4),Z4719,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1367,(R Z5855 u114 114),Z1367,Z1367⟩,⟨(R u112 Z2273 112),(R Z6565 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3244,(R Z7622 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5343 u32 32) u90 90) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u79 Z1593 79),(R Z6094 u52 52),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2585,Z6812,Z2585,Z2585⟩,⟨Z3493,(R Z7806 u52 52),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z6266 u77 77),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,Z7096,Z2806,Z2806⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4250,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1198,Z5670,Z1198,Z1198⟩,⟨Z2164,Z6466,Z2164,Z2164⟩,⟨(R u57 Z3002 57),(R Z7435 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z5954,Z1392,Z1392⟩,⟨Z2321,(R Z6614 u110 110),Z2321,Z2321⟩,⟨Z3323,(R Z7680 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5387 u90 90) u124 124),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1706,Z6137,Z1706,Z1706⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6847 u64 64),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3547,(R Z7843 u110 110),Z3547,Z3547⟩⟩,⟨⟨(R u117 Z1053 117),(R Z5576 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z6309 u80 80),Z1954,Z1954⟩,⟨Z2859,(R (R Z7169 u64 64) u110 110),Z2859,Z2859⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1107,Z1107⟩,⟨Z2030,Z6354,Z2030,Z2030⟩,⟨Z2911,Z7241,Z2911,Z2911⟩⟩,⟨⟨Z244,(R (R Z4433 u32 32) u96 96),Z244,Z244⟩,⟨(R u57 Z1248 57),(R (R Z5742 u103 103) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6506,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7484 u52 52) u80 80) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z5242 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1470,Z6001,Z1470,Z1470⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6682 u52 52),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3385,Z7713,Z3385,Z3385⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5440 u32 32) u96 96) u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1805,Z6189,Z1805,Z1805⟩,⟨(R u117 Z2739 117),(R Z6970 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3859,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R (R Z5624 u32 32) u96 96),Z1134,Z1134⟩,⟨(R Z2079 u103 103),(R Z6393 u52 52),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2934 121),(R (R Z7299 u77 77) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z309 79),(R (R Z4466 u32 32) u96 96),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨Z1313,(R Z5806 u114 114),Z1313,Z1313⟩,⟨Z2241,Z6538,Z2241,Z2241⟩,⟨(R Z3207 u110 110),(R Z7576 u52 52),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1536 78),Z6049,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),(R (R Z6777 u52 52) u77 77),(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,⟨Z3441,(R Z7740 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z966,(R Z5498 u114 114),Z966,Z966⟩,⟨(R u68 Z1854 68),(R (R Z6233 u77 77) u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z7026 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3883,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1169,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1169,Z1169⟩,⟨Z2136,Z6430,Z2136,Z2136⟩,⟨(R u57 Z2950 57),(R (R Z7368 u52 52) u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5060 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1375,Z5882,Z1375,Z1375⟩,⟨(R Z2292 u124 124),Z6574,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3259,(R Z7651 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R (R u78 (R Z702 u77 77) 78) u80 80) u110 110),(R (R (R Z5348 u32 32) u90 90) u96 96),(R (R (R u78 (R Z702 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z702 u77 77) 78) u80 80) u110 110)⟩,⟨Z1597,(R Z6109 u80 80),Z1597,Z1597⟩,⟨Z2639,Z6823,Z2639,Z2639⟩,⟨Z3500,(R (R Z7814 u64 64) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5520 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u103 103),(R (R Z6278 u77 77) u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2810 53),Z7123,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4308 u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),(R Z5696 u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2177,(R Z6477 u110 110),Z2177,Z2177⟩,⟨(R u57 Z3012 57),(R Z7439 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z450,(R (R Z5125 u32 32) u96 96),Z450,Z450⟩,⟨Z1398,Z5962,Z1398,Z1398⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z6622 u52 52),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,⟨Z3337,(R (R Z7687 u52 52) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z5405 u90 90) u114 114) u124 124),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1734,Z6146,Z1734,Z1734⟩,⟨(R Z2717 u124 124),(R Z6872 u52 52),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3566,(R (R (R Z7851 u52 52) u64 64) u110 110),Z3566,Z3566⟩⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,(R Z6322 u80 80),Z1966,Z1966⟩,⟨Z2890,(R Z7182 u77 77),Z2890,Z2890⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1115,Z1115⟩,⟨Z2042,Z6362,Z2042,Z2042⟩,⟨(R u57 Z2918 57),Z7245,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4440 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1277 121),(R Z5752 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2219,Z6514,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7488 u52 52) u64 64) u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z543,(R (R Z5246 u32 32) u96 96),Z543,Z543⟩,⟨Z1495,Z6010,Z1495,Z1495⟩,⟨(R u112 Z2433 112),(R (R Z6697 u64 64) u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3412,Z7720,Z3412,Z3412⟩⟩,⟨⟨Z935,Z5446,Z935,Z935⟩,⟨(R Z1816 u103 103),Z6197,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2744 117),Z6982,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1146,Z1146⟩,⟨(R u57 Z2095 57),Z6401,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7326 u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R Z4548 u103 103),Z334,Z334⟩,⟨Z1344,(R Z5823 u114 114),Z1344,Z1344⟩,⟨Z2256,Z6549,Z2256,Z2256⟩,⟨Z3228,(R Z7586 u52 52),Z3228,Z3228⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,Z6061,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6786 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,(R Z7762 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z970,(R Z5506 u124 124),Z970,Z970⟩,⟨(R u68 Z1862 68),(R Z6245 u77 77),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R (R Z7036 u52 52) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3914,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1177,Z1177⟩,⟨Z2141,Z6449,Z2141,Z2141⟩,⟨(R u57 Z2954 57),(R (R Z7409 u52 52) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5102 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1381,Z5906,Z1381,Z1381⟩,⟨Z2299,(R Z6593 u52 52),Z2299,Z2299⟩,⟨Z3292,(R Z7663 u110 110),Z3292,Z3292⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5357 u90 90) u114 114),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1659,Z6117,Z1659,Z1659⟩,⟨Z2658,Z6829,Z2658,Z2658⟩,⟨Z3527,(R (R Z7829 u64 64) u110 110),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5545 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z6293 u80 80),Z1937,Z1937⟩,⟨(R u53 Z2821 53),(R Z7127 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4348 u114 114),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1221,(R Z5706 u124 124),Z1221,Z1221⟩,⟨(R Z2184 u110 110),(R Z6486 u52 52),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 Z3036 121),(R (R Z7443 u64 64) u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1415 u32 32),(R Z5970 u80 80),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2356,(R Z6638 u110 110),Z2356,Z2356⟩,⟨Z3353,Z7691,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),(R Z5420 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,(R Z6161 u52 52),Z1760,Z1760⟩,⟨(R u53 Z2723 53),Z6890,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3575⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z5592 u32 32) u96 96) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1975 u110 110),(R Z6330 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2897,(R Z7196 u80 80),Z2897,Z2897⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3786,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1090,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1090,Z1090⟩,⟨Z1985,(R (R Z6341 u52 52) u80 80),Z1985,Z1985⟩,⟨Z2904,Z7220,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z202 65),Z4418,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1232 u96 96),(R (R Z5722 u103 103) u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2191,Z6493,Z2191,Z2191⟩,⟨(R u121 Z3041 121),(R (R Z7472 u52 52) u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z493,Z5226,Z493,Z493⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z5982,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2401,(R Z6658 u110 110),Z2401,Z2401⟩,⟨Z3373,Z7699,Z3373,Z3373⟩⟩,⟨⟨Z879,(R (R (R Z5432 u32 32) u96 96) u103 103),Z879,Z879⟩,⟨Z1765,(R Z6173 u80 80),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R (R Z6931 u64 64) u77 77),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R (R Z5616 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u112 Z2067 112),Z6374,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2926 57),Z7273,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4455 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1291,(R (R Z5776 u114 114) u124 124),Z1291,Z1291⟩,⟨Z2233,Z6522,Z2233,Z2233⟩,⟨(R Z3179 u64 64),(R Z7535 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5266 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,Z6030,Z1500,Z1500⟩,⟨(R u112 Z2485 112),(R Z6716 u80 80),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3420,(R Z7725 u52 52),Z3420,Z3420⟩⟩,⟨⟨Z943,(R Z5459 u103 103),Z943,Z943⟩,⟨(R u4 Z1827 4),Z6206,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R Z6991 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1160,Z1160⟩,⟨(R u121 Z2117 121),Z6413,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2943 121),(R Z7347 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4688 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1363,(R Z5835 u124 124),Z1363,Z1363⟩,⟨(R Z2267 u48 48),Z6558,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3237,(R Z7604 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5340 u32 32) u90 90) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1590,(R Z6085 u110 110),Z1590,Z1590⟩,⟨Z2577,(R (R Z6792 u64 64) u80 80),Z2577,Z2577⟩,⟨Z3488,(R (R Z7796 u52 52) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5512 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),(R Z6257 u77 77),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),(R Z7077 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4203 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,Z5667,Z1182,Z1182⟩,⟨Z2157,Z6461,Z2157,Z2157⟩,⟨Z2999,(R (R Z7432 u52 52) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5117 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R Z5938 u110 110),Z1389,Z1389⟩,⟨Z2316,Z6609,Z2316,Z2316⟩,⟨Z3317,(R Z7674 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R (R u79 (R Z755 u77 77) 79) u80 80),(R (R Z5376 u90 90) u114 114),(R (R u79 (R Z755 u77 77) 79) u80 80),(R (R u79 (R Z755 u77 77) 79) u80 80)⟩,⟨(R u65 Z1694 65),Z6126,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6836,Z2665,Z2665⟩,⟨Z3540,(R (R Z7839 u64 64) u110 110),Z3540,Z3540⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5563 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1948,(R Z6302 u80 80),Z1948,Z1948⟩,⟨(R u117 Z2843 117),(R Z7161 u52 52),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3803,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1101,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1101,Z1101⟩,⟨Z1998,Z6349,Z1998,Z1998⟩,⟨Z2908,Z7238,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4429 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1239 57),(R (R Z5729 u103 103) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6501,Z2196,Z2196⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z7477 u52 52) u80 80),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z5238 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1459,Z5993,Z1459,Z1459⟩,⟨Z2418,(R Z6674 u110 110),Z2418,Z2418⟩,⟨Z3380,(R Z7708 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z888,(R (R (R Z5437 u32 32) u96 96) u114 114),Z888,Z888⟩,⟨Z1789,Z6181,Z1789,Z1789⟩,⟨(R u53 Z2736 53),(R (R Z6945 u64 64) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(R (R Z5621 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2072,(R Z6385 u110 110),Z2072,Z2072⟩,⟨(R u121 Z2931 121),(R Z7282 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4463 u32 32) u96 96),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1305,(R Z5793 u124 124),Z1305,Z1305⟩,⟨Z2238,(R Z6531 u64 64),Z2238,Z2238⟩,⟨Z3183,(R Z7556 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z563 4),(R Z5289 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1518,(R Z6041 u80 80),Z1518,Z1518⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6753,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3427,(R (R Z7729 u64 64) u110 110),Z3427,Z3427⟩⟩,⟨⟨Z958,Z5480,Z958,Z958⟩,⟨(R u68 Z1848 68),(R Z6218 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R Z7015 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3880,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1164,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1164,Z1164⟩,⟨(R u121 Z2125 121),Z6422,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R (R Z7351 u52 52) u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4727 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1370,(R Z5866 u124 124),Z1370,Z1370⟩,⟨(R u112 Z2275 112),(R Z6568 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3246,(R (R Z7629 u64 64) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R (R u78 (R Z699 u77 77) 78) u80 80),(R (R (R Z5344 u32 32) u90 90) u96 96),(R (R u78 (R Z699 u77 77) 78) u80 80),(R (R u78 (R Z699 u77 77) 78) u80 80)⟩,⟨Z1594,Z6101,Z1594,Z1594⟩,⟨Z2613,(R Z6816 u52 52),Z2613,Z2613⟩,⟨Z3495,(R Z7807 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5517 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R Z6270 u77 77),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2807 53),(R Z7117 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1203 u32 32),Z5671,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2166,Z6470,Z2166,Z2166⟩,⟨(R u57 Z3003 57),(R Z7436 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5122 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5957,Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6617,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3325,(R Z7681 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z5388 u90 90),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6854 u52 52),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3548,(R (R Z7844 u52 52) u110 110),Z3548,Z3548⟩⟩,⟨⟨(R u117 Z1056 117),Z5583,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z6317 u80 80),Z1957,Z1957⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7170 u52 52),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1110,Z1110⟩,⟨Z2033,Z6357,Z2033,Z2033⟩,⟨(R u57 Z2914 57),Z7242,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4435 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1250 57),(R (R Z5744 u103 103) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2210,Z6509,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z5243 u32 32) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1472,Z6002,Z1472,Z1472⟩,⟨(R u112 Z2428 112),(R Z6685 u64 64),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3386,Z7715,Z3386,Z3386⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z5441 u32 32) u96 96),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R Z1813 u103 103),Z6190,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2740 117),Z6976,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3860,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1135,Z1135⟩,⟨Z2083,(R Z6394 u52 52),Z2083,Z2083⟩,⟨(R u121 Z2935 121),(R (R Z7301 u77 77) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4467 u32 32) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1314,Z5813,Z1314,Z1314⟩,⟨Z2242,Z6541,Z2242,Z2242⟩,⟨(R Z3208 u110 110),(R Z7577 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5318 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1546 78),Z6053,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z6781 u80 80),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,⟨Z3443,(R Z7747 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z967,Z5499,Z967,Z967⟩,⟨(R u68 Z1857 68),(R (R Z6234 u77 77) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),(R Z7030 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3884,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1172,(R (R Z5648 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2137,(R Z6434 u110 110),Z2137,Z2137⟩,⟨(R u57 Z2951 57),(R (R Z7375 u52 52) u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1377,(R Z5894 u80 80),Z1377,Z1377⟩,⟨Z2295,Z6578,Z2295,Z2295⟩,⟨Z3260,(R Z7656 u110 110),Z3260,Z3260⟩⟩,⟨⟨(R (R u78 (R Z703 u77 77) 78) u110 110),(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124),(R (R u78 (R Z703 u77 77) 78) u110 110),(R (R u78 (R Z703 u77 77) 78) u110 110)⟩,⟨(R u79 Z1598 79),(R Z6110 u80 80),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2645,(R Z6825 u110 110),Z2645,Z2645⟩,⟨Z3501,(R Z7821 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z1012 68),Z5531,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,(R (R Z6285 u52 52) u77 77),Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R Z7124 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4310 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1212,(R Z5697 u114 114),Z1212,Z1212⟩,⟨Z2178,(R Z6478 u110 110),Z2178,Z2178⟩,⟨(R u57 Z3013 57),(R (R Z7440 u80 80) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5126 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1403,(R Z5965 u77 77),Z1403,Z1403⟩,⟨(R Z2347 u77 77),(R Z6626 u64 64),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3341,Z7688,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5407 u90 90) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z6149,Z1735,Z1735⟩,⟨(R (R Z2718 u114 114) u124 124),(R Z6873 u64 64),(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,Z3568⟩,⟨⟨(R u117 Z1064 117),(R (R Z5588 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1971 u110 110),(R Z6325 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2891,(R Z7189 u80 80),Z2891,Z2891⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1116,(R (R Z5612 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2046,Z6365,Z2046,Z2046⟩,⟨(R u57 Z2919 57),(R Z7246 u52 52),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4448 u32 32) u96 96) u114 114),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1279 121),Z5753,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,(R Z6517 u110 110),Z2220,Z2220⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7510 u52 52),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z546,(R Z5259 u103 103),Z546,Z546⟩,⟨(R Z1496 u77 77),Z6017,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u112 (R u79 Z2434 79) 112),(R (R Z6698 u64 64) u110 110),(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3413,(R Z7721 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z938,(R Z5451 u124 124),Z938,Z938⟩,⟨(R Z1817 u103 103),Z6198,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),Z6986,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,(R (R Z5630 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u57 Z2097 57),Z6402,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),(R Z7335 u77 77),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4616,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1346,(R Z5824 u114 114),Z1346,Z1346⟩,⟨Z2258,Z6550,Z2258,Z2258⟩,⟨(R Z3232 u64 64),(R Z7587 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5330 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,Z6069,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6787 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3470,(R (R Z7764 u52 52) u110 110),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z973 4),(R Z5507 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R Z6246 u77 77),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),(R Z7038 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4140 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,(R (R Z5652 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2147,Z6453,Z2147,Z2147⟩,⟨(R u57 Z2955 57),(R Z7412 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z387,Z5105,Z387,Z387⟩,⟨Z1384,Z5910,Z1384,Z1384⟩,⟨Z2302,(R Z6594 u52 52),Z2302,Z2302⟩,⟨(R u112 Z3293 112),Z7664,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5358 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u1 Z1663 1),Z6118,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6830,Z2660,Z2660⟩,⟨Z3530,(R Z7831 u64 64),Z3530,Z3530⟩⟩,⟨⟨Z1018,(R Z5556 u124 124),Z1018,Z1018⟩,⟨Z1938,(R Z6294 u80 80),Z1938,Z1938⟩,⟨(R u53 Z2822 53),(R Z7136 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3737⟩⟩,⟨⟨⟨Z175,Z4352,Z175,Z175⟩,⟨Z1224,(R Z5709 u103 103),Z1224,Z1224⟩,⟨(R Z2185 u110 110),(R Z6489 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3037 121),(R (R Z7452 u64 64) u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z470,(R Z5199 u90 90),Z470,Z470⟩,⟨(R (R Z1441 u90 90) u96 96),Z5973,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2365,Z6642,Z2365,Z2365⟩,⟨Z3355,Z7692,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z849 65),Z5423,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u114 114),(R Z6162 u52 52),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2724 53),(R Z6899 u52 52),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3577⟩,⟨⟨Z1076,(R (R Z5594 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1976 u110 110),(R (R Z6333 u80 80) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2899,(R Z7197 u80 80),Z2899,Z2899⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1093,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1093,Z1093⟩,⟨Z1986,(R (R Z6342 u52 52) u80 80),Z1986,Z1986⟩,⟨Z2905,Z7230,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4423 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1233 u96 96),(R Z5723 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2193,Z6494,Z2193,Z2193⟩,⟨(R Z3050 u124 124),(R (R Z7473 u64 64) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z5235 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1447,Z5985,Z1447,Z1447⟩,⟨Z2412,Z6662,Z2412,Z2412⟩,⟨Z3375,(R Z7701 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z882,(R (R Z5433 u32 32) u96 96),Z882,Z882⟩,⟨Z1782,(R Z6174 u80 80),Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R Z6934 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1122,(R (R Z5617 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2068,Z6378,Z2068,Z2068⟩,⟨(R u57 Z2927 57),(R Z7276 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4456 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1299,Z5785,Z1299,Z1299⟩,⟨Z2234,(R Z6525 u52 52),Z2234,Z2234⟩,⟨(R Z3180 u64 64),(R Z7542 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5267 u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1505,Z6033,Z1505,Z1505⟩,⟨(R u112 Z2486 112),Z6719,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3422,(R Z7726 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z948,(R (R Z5461 u103 103) u124 124),Z948,Z948⟩,⟨(R u4 Z1831 4),Z6210,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z7000 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3877,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1161,Z1161⟩,⟨(R u121 Z2119 121),Z6414,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2944 121),(R Z7348 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4704,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1364,(R Z5836 u124 124),Z1364,Z1364⟩,⟨(R Z2268 u48 48),(R Z6561 u52 52),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3242,(R Z7616 u52 52),Z3242,Z3242⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u79 Z1591 79),(R Z6086 u110 110),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2581 u52 52),Z6798,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3489,(R Z7801 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5513 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z6261 u77 77),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2788 117),(R (R Z7080 u52 52) u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4204 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1186,Z5668,Z1186,Z1186⟩,⟨Z2159,Z6462,Z2159,Z2159⟩,⟨(R u57 Z3000 57),(R (R Z7433 u64 64) u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5118 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5946 u52 52),Z1390,Z1390⟩,⟨Z2319,Z6610,Z2319,Z2319⟩,⟨Z3319,(R Z7676 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z5379 u90 90) u124 124),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u65 Z1698 65),Z6129,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2698,(R Z6837 u52 52),Z2698,Z2698⟩,⟨Z3545,(R Z7841 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u53 Z1038 53),Z5564,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,(R Z6305 u80 80),Z1949,Z1949⟩,⟨(R u117 Z2845 117),(R Z7166 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1103,Z1103⟩,⟨Z2001,Z6350,Z2001,Z2001⟩,⟨Z2909,Z7239,Z2909,Z2909⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4431 u32 32) u96 96),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R u57 Z1242 57),(R Z5730 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6502,Z2198,Z2198⟩,⟨(R Z3075 u64 64),(R (R Z7478 u64 64) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z5239 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1461,Z5997,Z1461,Z1461⟩,⟨(R (R Z2423 u15 15) u48 48),Z6677,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3382,(R Z7710 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5438 u32 32) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1791,Z6185,Z1791,Z1791⟩,⟨(R u117 Z2737 117),(R Z6958 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1127,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1127,Z1127⟩,⟨(R u112 Z2073 112),(R Z6386 u110 110),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2932 121),(R (R Z7289 u64 64) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4464 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1310,Z5794,Z1310,Z1310⟩,⟨Z2239,Z6533,Z2239,Z2239⟩,⟨Z3199,(R (R Z7566 u52 52) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z564 4),Z5290,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1534 78),(R Z6042 u80 80),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),Z6758,(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨Z3428,(R Z7731 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z961,(R Z5482 u114 114),Z961,Z961⟩,⟨(R u68 Z1851 68),(R Z6225 u52 52),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),(R Z7020 u52 52),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3881,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1165,(R (R Z5645 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u121 Z2126 121),Z6426,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2948 57),(R (R Z7352 u64 64) u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4730,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1372,Z5874,Z1372,Z1372⟩,⟨(R u112 Z2279 112),Z6569,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3247,(R Z7641 u52 52),Z3247,Z3247⟩⟩,⟨⟨(R (R (R u78 (R Z700 u77 77) 78) u80 80) u110 110),(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),(R (R (R u78 (R Z700 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z700 u77 77) 78) u80 80) u110 110)⟩,⟨(R u79 Z1595 79),(R Z6105 u77 77),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2634 u52 52),Z6818,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3496,(R Z7810 u52 52),Z3496,Z3496⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R Z6273 u77 77),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2808 53),Z7120,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1206 u32 32),(R Z5684 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2171,Z6473,Z2171,Z2171⟩,⟨(R u57 Z3010 57),(R Z7437 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z5123 u32 32) u96 96),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R (R Z2344 u77 77) u110 110),Z6618,(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,⟨Z3327,(R (R Z7684 u64 64) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z5389 u90 90),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1724,Z6141,Z1724,Z1724⟩,⟨(R Z2715 u114 114),(R Z6861 u52 52),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3550,(R (R Z7845 u64 64) u110 110),Z3550,Z3550⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5584 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R Z6318 u80 80),Z1962,Z1962⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7172 u52 52) u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R (R Z5608 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2036,Z6358,Z2036,Z2036⟩,⟨(R u57 Z2916 57),Z7243,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4436 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1274 121),(R Z5749 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2212,Z6510,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7486 u52 52) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z535,(R (R (R Z5244 u32 32) u96 96) u124 124),Z535,Z535⟩,⟨Z1473,Z6006,Z1473,Z1473⟩,⟨(R u112 Z2430 112),(R Z6690 u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3388,(R Z7717 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z917,(R (R Z5442 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1814 u103 103),Z6193,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2741 117),(R Z6978 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3629⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3861,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,(R (R Z5627 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u57 Z2086 57),(R Z6397 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R (R (R Z7305 u52 52) u77 77) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4468 u32 32) u96 96),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1341,(R Z5815 u124 124),Z1341,Z1341⟩,⟨Z2245,Z6545,Z2245,Z2245⟩,⟨(R Z3209 u110 110),Z7578,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5319 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6054,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6782 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,(R Z7753 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z968,(R Z5500 u124 124),Z968,Z968⟩,⟨(R u68 Z1859 68),(R Z6237 u77 77),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3885,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1175,(R (R Z5649 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2138,(R Z6441 u52 52),Z2138,Z2138⟩,⟨(R u57 Z2952 57),(R (R Z7386 u52 52) u77 77),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z5076 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1378,Z5898,Z1378,Z1378⟩,⟨Z2296,Z6581,Z2296,Z2296⟩,⟨Z3261,(R Z7659 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1599 79),Z6113,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2646,(R Z6827 u52 52),Z2646,Z2646⟩,⟨Z3503,(R Z7822 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5533 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1926,(R (R Z6286 u52 52) u77 77),Z1926,Z1926⟩,⟨(R u53 Z2818 53),Z7125,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4320 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1215,Z5704,Z1215,Z1215⟩,⟨Z2182,Z6482,Z2182,Z2182⟩,⟨(R u57 Z3014 57),(R Z7441 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z5138 u103 103),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1404,(R Z5966 u77 77),Z1404,Z1404⟩,⟨Z2353,Z6630,Z2353,Z2353⟩,⟨Z3351,Z7689,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),(R Z5410 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,Z6150,Z1736,Z1736⟩,⟨(R u53 Z2721 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3570⟩,⟨⟨(R u117 Z1065 117),(R (R Z5589 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1972 u110 110),(R Z6326 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2893,(R Z7191 u80 80),Z2893,Z2893⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1117,(R (R Z5613 u32 32) u96 96),Z1117,Z1117⟩,⟨(R Z2052 u48 48),Z6369,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2920 57),(R Z7247 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4449 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1280 121),Z5759,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,(R Z6518 u110 110),Z2222,Z2222⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7511 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5260 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1497 u77 77),(R Z6021 u52 52),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6702 u52 52),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3415,(R Z7722 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z940,Z5453,Z940,Z940⟩,⟨Z1818,Z6201,Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R Z6988 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3637⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1154,(R (R Z5631 u32 32) u96 96),Z1154,Z1154⟩,⟨(R u57 Z2099 57),Z6405,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),(R (R Z7342 u64 64) u77 77),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4618,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1347,(R (R Z5825 u114 114) u124 124),Z1347,Z1347⟩,⟨(R Z2263 u48 48),(R Z6553 u110 110),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R Z3233 u64 64),Z7588,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z618,(R Z5331 u90 90),Z618,Z618⟩,⟨Z1568,Z6070,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6789 u80 80) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,(R (R Z7765 u64 64) u110 110),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5509 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R Z6249 u77 77),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),Z7042,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4172,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,(R Z5655 u103 103),Z1179,Z1179⟩,⟨Z2149,Z6454,Z2149,Z2149⟩,⟨(R u57 Z2956 57),(R (R Z7422 u64 64) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z389 1),Z5111,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,Z5914,Z1386,Z1386⟩,⟨Z2304,Z6601,Z2304,Z2304⟩,⟨(R u112 Z3298 112),(R Z7665 u52 52),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R (R u79 (R Z752 u77 77) 79) u80 80),(R Z5361 u90 90),(R (R u79 (R Z752 u77 77) 79) u80 80),(R (R u79 (R Z752 u77 77) 79) u80 80)⟩,⟨Z1680,Z6121,Z1680,Z1680⟩,⟨Z2661,Z6831,Z2661,Z2661⟩,⟨Z3531,(R (R Z7832 u52 52) u64 64),Z3531,Z3531⟩⟩,⟨⟨Z1023,Z5558,Z1023,Z1023⟩,⟨Z1939,(R Z6297 u80 80),Z1939,Z1939⟩,⟨(R u117 Z2833 117),(R Z7141 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4364,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1229 u96 96),(R Z5716 u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2187 u110 110),(R Z6490 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3038 121),(R (R Z7464 u80 80) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z5209 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5974,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6645 u52 52),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3357,(R Z7693 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z851 65),(R Z5428 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u114 114),(R Z6165 u64 64),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2725 53),(R Z6900 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3582⟩,⟨⟨Z1077,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1077,Z1077⟩,⟨Z1981,(R (R Z6334 u80 80) u110 110),Z1981,Z1981⟩,⟨Z2901,(R (R Z7200 u52 52) u80 80),Z2901,Z2901⟩,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31264 ok31264)

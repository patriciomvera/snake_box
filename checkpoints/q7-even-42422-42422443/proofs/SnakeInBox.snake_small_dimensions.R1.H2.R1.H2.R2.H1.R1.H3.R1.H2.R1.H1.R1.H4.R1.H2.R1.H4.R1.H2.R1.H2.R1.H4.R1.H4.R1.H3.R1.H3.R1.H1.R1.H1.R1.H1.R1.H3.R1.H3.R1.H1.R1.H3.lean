import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s15935 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6789140486433576091660) (lf 90117) (lf 90117)) (lf 3959873587) (lf 17248886993) (lf 14362402902)) (node (node (lf 113811198713999) (lf 140748226035732) (lf 113811198713999) (lf 113811198713999)) (lf 12685099188) (lf 9445854497302812360888) (lf 837756398552432670)) (node (node (lf 120407194820755) (lf 101165807632416) (lf 120407194820755) (lf 120407194820755)) (lf 1695823) (lf 3260743) (lf 12080611380)) (node (node (lf 12013854883) (lf 108864402407486) (lf 12013854883) (lf 12013854883)) (lf 120960977617050) (lf 102263507337244) (lf 14362083414))) (node (node (node (lf 1335443) (lf 103363488743436) (lf 1335443) (lf 1335443)) (lf 846777897163571364) (lf 2007251) (lf 1035941172919189582)) (node (node (lf 11879456911) (lf 140750105313300) (lf 11879456911) (lf 11879456911)) (lf 140200551768223) (lf 14093884496544902529086) (lf 102261024309292)) (node (node (lf 51129237069845) (lf 120957017227296) (lf 51129237069845) (lf 51129237069845)) (lf 1761491) (lf 3375457) (lf 786486)) (node (lf 2751782949) (lf 53332555735073) (lf 98964972404780) (lf 15435874404))) (node (node (node (lf 1237127) (lf 8117315068041846112270) (lf 1237127) (lf 1237127)) (lf 136901614280873) (lf 8523817079) (lf 11677319196)) (node (node (lf 10182836929063844724740) (lf 1153012774138593302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 127008023109831) (lf 3260681) (lf 11677384750)) (node (node (lf 18144022454295) (lf 8560118003799113007142) (lf 18144022454295) (lf 18144022454295)) (lf 134155184308434) (lf 3457387) (lf 139646433230902)) (node (lf 3959791659) (lf 128108608413863) (lf 98964972421172) (lf 139646433460320))) (node (node (node (lf 1646761) (lf 720658405899026452) (lf 1646761) (lf 1646761)) (lf 103916399648923) (lf 1144050661371723990) (lf 786460)) (node (node (lf 5972893717) (lf 87971265249306) (lf 5972893717) (lf 5972893717)) (lf 14027399365) (lf 3457327) (lf 8486430111093989425198)) (node (node (lf 105014032031887) (lf 103366441533496) (lf 105014032031887) (lf 105014032031887)) (lf 1777753) (lf 3441021) (lf 14362001484)) (node (lf 104465417232550) (lf 909355) (lf 8926298166) (lf 82472767504396)))) (node (node (node (node (lf 286731) (lf 6936723446222775697420) (lf 286731) (lf 286731)) (lf 12550824099) (lf 974965) (lf 1106016)) (node (node (lf 1187857) (lf 846767993437601812) (lf 1187857) (lf 1187857)) (lf 34638576148527) (lf 9445854496202495295672) (lf 119857371365406)) (node (node (lf 120409073868939) (lf 7969840204539308245024) (lf 120409073868939) (lf 120409073868939)) (lf 13960339654) (lf 3244369) (lf 981883683135504436)) (node (node (lf 92370051022980) (lf 17181425726) (lf 92370051022980) (lf 92370051022980)) (lf 68725987057755) (lf 8926494748) (lf 14362312790))) (node (node (node (lf 1089541) (lf 104463000387596) (lf 1089541) (lf 1089541)) (lf 1098981675319574692) (lf 1728691) (lf 981902375437156438)) (node (node (lf 14026940557) (lf 14764703764) (lf 14026940557) (lf 14026940557)) (lf 139650795946142) (lf 17181958390) (lf 14630469676)) (node (node (lf 18143888187405) (lf 96768029491236) (lf 18143888187405) (lf 18143888187405)) (lf 14698602707) (lf 3375461) (lf 1015862)) (node (lf 3825606697) (lf 1585320401323032608) (lf 113258623778860) (lf 139653412798566))) (node (node (node (lf 1187975) (lf 8117360104038119899150) (lf 1187975) (lf 1187975)) (lf 136351858458776) (lf 8523800679) (lf 442396)) (node (node (lf 84023517546404981246148614) (lf 103364159832086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8486466157489772093574) (lf 3195157) (lf 11677564974)) (node (node (lf 34636831121431) (lf 8117423167627042734118) (lf 34636831121431) (lf 34636831121431)) (lf 1761367) (lf 3359091) (lf 113262180548666)) (node (lf 33538393350157) (lf 135255433986214) (lf 981883683739484212) (lf 693631310173995020))) (node (node (node (lf 10403029131) (lf 720660604922314772) (lf 10403029131) (lf 10403029131)) (lf 104466155454618) (lf 13872496543863466164280) (lf 1015836)) (node (node (lf 12416393367) (lf 104463939911706) (lf 12416393367) (lf 12416393367)) (lf 5302231115) (lf 3473717) (lf 12080037940)) (node (node (lf 855771900802187406) (lf 7231979464182001549372) (lf 855771900802187406) (lf 855771900802187406)) (lf 16711885015) (lf 3359103) (lf 16643981388)) (node (lf 1450033) (lf 13355992208999971373098) (lf 12483338298) (lf 84671790792716)))) (node (node (node (node (lf 1204357) (lf 8117360102938608271372) (lf 1204357) (lf 1204357)) (lf 33538930286629) (lf 974947) (lf 16644087928)) (node (node (lf 2214731789) (lf 12348489748) (lf 2214731789) (lf 2214731789)) (lf 69823216705567) (lf 1007675) (lf 136350046027806)) (node (node (lf 981886983952621706) (lf 1153024869437767712) (lf 981886983952621706) (lf 981886983952621706)) (lf 13893157006) (lf 3277145) (lf 963872580610506806)) (node (node (lf 56628540203047) (lf 17181491270) (lf 56628540203047) (lf 56628540203047)) (lf 68725718605853) (lf 10604290078) (lf 136354072559706))) (node (node (node (lf 1155205) (lf 120955675049996) (lf 1155205) (lf 1155205)) (lf 31339772698647) (lf 8121131109) (lf 119855693922394)) (node (node (lf 1543675923) (lf 6789122477532624715798) (lf 1543675923) (lf 1543675923)) (lf 115462010077379) (lf 17249067257) (lf 16643981356)) (node (node (lf 51129505521677) (lf 8117414159328276348964) (lf 51129505521677) (lf 51129505521677)) (lf 14698569875) (lf 3539301) (lf 1117005965339246646)) (node (lf 12416524455) (lf 64328477483077) (lf 126452763508780) (lf 119855089664076))) (node (node (node (lf 1253509) (lf 8117414147233648443406) (lf 1253509) (lf 1253509)) (lf 1531963) (lf 7986798647) (lf 136347495350300)) (node (node (lf 963857191877664902) (lf 7969885235038023893014) (lf 963857191877664902) (lf 963857191877664902)) (lf 7047028805) (lf 3490077) (lf 11677728814)) (node (node (lf 34636696838159) (lf 7010609521500759752752) (lf 34636696838159) (lf 34636696838159)) (lf 12618104419557713788950) (lf 3408249) (lf 12483067962)) (node (lf 34637904994343) (lf 66527500738633) (lf 102263507337270) (lf 846753699786293260))) (node (node (node (lf 42334217805837) (lf 140747823333396) (lf 42334217805837) (lf 42334217805837)) (lf 68723570860085) (lf 136905775456473) (lf 1035945568885194780)) (node (node (lf 14564139161) (lf 17181130778) (lf 14564139161) (lf 14564139161)) (lf 42336231399437) (lf 3359035) (lf 12080218164)) (node (node (lf 53328528793629) (lf 8560145037491505184828) (lf 53328528793629) (lf 53328528793629)) (lf 1794139) (lf 3473791) (lf 119860592590926)) (node (lf 1369121227708629008) (lf 8523735119) (lf 927843786880041018) (lf 6789122472035066576908)))) (node (node (node (node (lf 1204359) (lf 7231970430594467725324) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337380) (lf 811059) (lf 17046741118)) (node (node (lf 5436088337) (lf 972880879511109652) (lf 5436088337) (lf 5436088337)) (lf 69823216607263) (lf 1711436586065559612) (lf 11677319212)) (node (node (lf 33537319477275) (lf 114359947362336) (lf 33537319477275) (lf 33537319477275)) (lf 14027448465) (lf 3473755) (lf 622646)) (node (node (lf 8486285992611741450374) (lf 120960775323736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 68725718491165) (lf 927828393717252126) (lf 15435874400))) (node (node (node (lf 188423) (lf 82472901722126) (lf 188423) (lf 188423)) (lf 1515577) (lf 7852564533) (lf 126452763689062)) (node (node (lf 12013723795) (lf 6789140491931134230550) (lf 12013723795) (lf 12013723795)) (lf 56630687948871) (lf 3383707) (lf 117656066375724)) (node (node (lf 51131384569877) (lf 8117360117232259432486) (lf 51131384569877) (lf 51131384569877)) (lf 16443482329) (lf 3457383) (lf 117656066375734)) (node (lf 15637749925) (lf 1892455) (lf 837765197128482862) (lf 117656066457686))) (node (node (node (lf 1384593) (lf 1153025967741452302) (lf 1384593) (lf 1384593)) (lf 94905178115550791936065562) (lf 16712130775) (lf 622620)) (node (node (lf 3825410071) (lf 127553416003606) (lf 3825410071) (lf 3825410071)) (lf 13490512069) (lf 3260711) (lf 11677958190)) (node (node (lf 105014166282391) (lf 104465416306736) (lf 105014166282391) (lf 105014166282391)) (lf 972895731106496662) (lf 3219847) (lf 139650460008506)) (node (lf 34637770711055) (lf 16712016073) (lf 113258623778870) (lf 1044912086343385100))) (node (node (node (lf 81604190059559036492267526) (lf 855771894291628052) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 33538661785629) (lf 141303956185273) (lf 963857187447685150)) (node (node (lf 50029859676187) (lf 7674638256163890004000) (lf 50029859676187) (lf 50029859676187)) (lf 51132727140365) (lf 3506491) (lf 12080382004)) (node (node (lf 10805821592) (lf 118759872987196) (lf 10805821592) (lf 10805821592)) (lf 104576584816600607743361050) (lf 95666437472284) (lf 136353267253326)) (node (lf 1466419) (lf 1908945) (lf 102263507681338) (lf 8117288045344570212364))))) (node (node (node (node (node (lf 548869) (lf 6936714439023520940044) (lf 548869) (lf 548869)) (lf 12550840499) (lf 17248886961) (lf 14630821978)) (node (node (lf 113811198828687) (lf 828752495148040212) (lf 113811198828687) (lf 113811198828687)) (lf 1548474) (lf 9445854497302812229816) (lf 10603823134)) (node (node (lf 102815008776331) (lf 8560118000500578123808) (lf 102815008776331) (lf 102815008776331)) (lf 44535523106831) (lf 3457357) (lf 139650057355316)) (node (node (lf 97867676287139) (lf 114361960628286) (lf 97867676287139) (lf 97867676287139)) (lf 14698561690) (lf 1089564) (lf 14362116182))) (node (node (node (lf 1597587) (lf 8560136003903971360780) (lf 1597587) (lf 1597587)) (lf 9002857885867424759972) (lf 2007219) (lf 1117005966212005966)) (node (node (lf 14026940559) (lf 990896377800671252) (lf 14026940559) (lf 14026940559)) (lf 105015844126878) (lf 1720444884832141374) (lf 622636)) (node (node (lf 33537051025421) (lf 1153042461624074272) (lf 33537051025421) (lf 33537051025421)) (lf 1794259) (lf 3408225) (lf 819254)) (node (lf 3288670247) (lf 53332287299617) (lf 8925921324) (lf 1015908))) (node (node (node (lf 1368199) (lf 91268994875406) (lf 1368199) (lf 1368199)) (lf 136901614280857) (lf 8121147495) (lf 98959670804508)) (node (node (lf 1237015) (lf 101165136543766) (lf 1237015) (lf 1237015)) (lf 7896134315035445444742) (lf 3293449) (lf 95663954509870)) (node (node (lf 18144022454287) (lf 7010609516003201613862) (lf 18144022454287) (lf 18144022454287)) (lf 134154915823812) (lf 3539307) (lf 126452159529014)) (node (lf 3959808043) (lf 135255501365446) (lf 12080685108) (lf 1117019159747559526))) (node (node (node (lf 7379454317793767374980) (lf 828744798566531092) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 104466222637234) (lf 2039929) (lf 819228)) (node (node (lf 3825475609) (lf 1153009475872096282) (lf 3825475609) (lf 3825475609)) (lf 15638012101) (lf 3244337) (lf 981880382721572910)) (node (node (lf 7010483411371519295630) (lf 104465953177656) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 66526963769431) (lf 3473789) (lf 14630469708)) (node (lf 96768768655502) (lf 811083) (lf 126452763508790) (lf 5903651734897633214476)))) (node (node (node (node (lf 548875) (lf 8117315066942334484492) (lf 548875) (lf 548875)) (lf 12550824083) (lf 958563) (lf 1089636)) (node (node (lf 1140973581) (lf 11140382740) (lf 1140973581) (lf 1140973581)) (lf 34638576148511) (lf 1024123) (lf 10603986974)) (node (node (lf 837756402512576650) (lf 8117414157129253093408) (lf 837756402512576650) (lf 837756402512576650)) (lf 114363102445710) (lf 3424599) (lf 1144013269855109172)) (node (node (lf 810740302977712260) (lf 114362363281476) (lf 810740302977712260) (lf 810740302977712260)) (lf 53332555816989) (lf 86870344515614) (lf 139652339056726))) (node (node (node (lf 106501) (lf 7969876222341210996748) (lf 106501) (lf 106501)) (lf 1098981675520925860) (lf 135256306499762) (lf 117656670437462)) (node (node (lf 11879587985) (lf 140752253059092) (lf 11879587985) (lf 11879587985)) (lf 13356277955) (lf 140754603131070) (lf 786476)) (node (node (lf 33537319477269) (lf 7674674287159932289060) (lf 33537319477269) (lf 33537319477269)) (lf 14430134467) (lf 3391845) (lf 17046683702)) (node (lf 7046832169) (lf 12986944727638820388896) (lf 117656670355500) (lf 16644014200))) (node (node (node (lf 1253511) (lf 96766553096206) (lf 1253511) (lf 1253511)) (lf 1116994424494424216) (lf 8523800663) (lf 113254932594716)) (node (node (lf 711652314142883974) (lf 104463671476246) (lf 711652314142883974) (lf 711652314142883974)) (lf 8486466157489704943750) (lf 3162391) (lf 113261375242286)) (node (node (lf 34636831121423) (lf 104464745218086) (lf 34636831121423) (lf 34636831121423)) (lf 48934106587207) (lf 3424627) (lf 117660227125306)) (node (lf 33538124849165) (lf 1908841) (lf 98964972798004) (lf 720652908340871180))) (node (node (node (lf 10403045515) (lf 846761396367736852) (lf 10403045515) (lf 10403045515)) (lf 1548349) (lf 13872496543863466033208) (lf 17046683676)) (node (node (lf 14563877015) (lf 118757591285786) (lf 14563877015) (lf 14563877015)) (lf 6107537483) (lf 3408183) (lf 98962489393204)) (node (node (lf 855771900802154638) (lf 7674701321951836094524) (lf 855771900802154638) (lf 855771900802154638)) (lf 16711885001) (lf 3383707) (lf 1015884)) (node (lf 26941189365801) (lf 8523735143) (lf 12482723847) (lf 1153006176397639692)))) (node (node (node (node (lf 1335429) (lf 96766418878476) (lf 1335429) (lf 1335429)) (lf 33538930286613) (lf 974931) (lf 16644104312)) (node (node (lf 3288473613) (lf 140749836845076) (lf 3288473613) (lf 3288473613)) (lf 34638307647519) (lf 1711436586065756252) (lf 10604216350)) (node (node (lf 981886983751221386) (lf 8117423164328507850784) (lf 981886983751221386) (lf 981886983751221386)) (lf 1712209) (lf 3359067) (lf 981886979388424246)) (node (node (lf 88858040197222780681601030) (lf 118761215164496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 68725987057741) (lf 10603446279) (lf 14630748250))) (node (node (node (lf 1351813) (lf 1153042460281896972) (lf 1351813) (lf 1351813)) (lf 93696104730989123407855654) (lf 8121131061) (lf 126452763508832)) (node (node (lf 1812127763) (lf 6936696430122569564182) (lf 1812127763) (lf 1812127763)) (lf 1613893) (lf 17249059064) (lf 1015852)) (node (node (lf 51131384602653) (lf 103365099356196) (lf 51131384602653) (lf 51131384602653)) (lf 14832836819) (lf 3359079) (lf 113258019799094)) (node (lf 15637749927) (lf 57731139018789) (lf 8926494764) (lf 8322285644))) (node (node (node (lf 1384581) (lf 103363622961166) (lf 1384581) (lf 1384581)) (lf 94905178124558541550665770) (lf 7986667575) (lf 8321941532)) (node (node (lf 963857191810515078) (lf 1153030366324899862) (lf 963857191810515078) (lf 963857191810515078)) (lf 5973352521) (lf 3178785) (lf 11677761582)) (node (node (lf 88521357615255) (lf 8117414165925346115632) (lf 88521357615255) (lf 88521357615255)) (lf 12618104419557713690646) (lf 3424633) (lf 126456320278586)) (node (lf 26941189316623) (lf 66527500738601) (lf 1089590) (lf 855760899175251980))) (node (node (node (lf 79174300680324) (lf 792721498568917012) (lf 79174300680324) (lf 79174300680324)) (lf 33539064438813) (lf 136905775456441) (lf 10603560990)) (node (node (lf 972878685320454294) (lf 6936723457217891975200) (lf 972878685320454294) (lf 972878685320454294)) (lf 51132458688525) (lf 3391803) (lf 113261777895476)) (node (node (lf 10625473221738958618640) (lf 107764756545596) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12765696388745191374922) (lf 3506559) (lf 13825212494)) (node (lf 11879702697) (lf 8523735087) (lf 963872583764852794) (lf 6936696424625011425292)))) (node (node (node (node (lf 1204363) (lf 7674692288364302270476) (lf 1204363) (lf 1204363)) (lf 103916265447603) (lf 679987) (lf 17046757502)) (node (node (lf 5436219409) (lf 990895278289027092) (lf 5436219409) (lf 5436219409)) (lf 105015911243935) (lf 14020088513050675216444) (lf 12080021548)) (node (node (lf 51129505521691) (lf 8560226086891635212320) (lf 51129505521691) (lf 51129505521691)) (lf 114912791167120) (lf 3490139) (lf 13825065014)) (node (node (lf 1035920284480454790) (lf 17181638744) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1810650) (lf 963857190602063902) (lf 16643981408))) (node (node (node (lf 319495) (lf 84671925010446) (lf 319495) (lf 319495)) (lf 66524279136309) (lf 2040053) (lf 136348368339064)) (node (node (lf 14161207443) (lf 90170020102166) (lf 14161207443) (lf 14161207443)) (lf 98530627489893313900199942) (lf 3178761) (lf 8322285612)) (node (node (lf 51131384569869) (lf 96768163708966) (lf 51131384569869) (lf 51131384569869)) (lf 16443449541) (lf 3309929) (lf 119853210615862)) (node (lf 12416589993) (lf 108203214782563847118798918) (lf 11678031918) (lf 119855089713242))) (node (node (node (lf 1646737) (lf 118756785979406) (lf 1646737) (lf 1646737)) (lf 94905178124557991190806554) (lf 17114783975) (lf 13825064988)) (node (node (lf 5972893719) (lf 17181098006) (lf 5972893719) (lf 5972893719)) (lf 14027399367) (lf 3375405) (lf 139649654702126)) (node (node (lf 105014166282383) (lf 1153025970023153712) (lf 105014166282383) (lf 105014166282383)) (lf 1108004270019068054) (lf 3375485) (lf 981886981670387770)) (node (lf 91277957943849737030778894) (lf 16712016041) (lf 117656670355510) (lf 140746883760140))) (node (node (node (lf 81605370651179753903570950) (lf 990879885126008852) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 68723570810925) (lf 141303956054201) (lf 86867861487646)) (node (node (lf 50031738724379) (lf 96767761055776) (lf 50031738724379) (lf 50031738724379)) (lf 51132458639373) (lf 3522875) (lf 12080414772)) (node (node (lf 10805821584) (lf 120958896275516) (lf 10805821584) (lf 10805821584)) (lf 12765696388194831515674) (lf 98964972404764) (lf 13825441870)) (node (lf 3691421747) (lf 2105553) (lf 1089612) (lf 87970325725196))))) (node (node (node (node (node (lf 90119) (lf 7969732107153134878732) (lf 90119) (lf 90119)) (lf 12148170915) (lf 17248690353) (lf 14630838362)) (node (node (lf 6420178585566483398790) (lf 846766893925957652) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1548468) (lf 9187586568371679461560) (lf 113260301500446)) (node (node (lf 120407194820747) (lf 7231970441589584003104) (lf 120407194820747) (lf 120407194820747)) (lf 12322920481182758551622) (lf 3408207) (lf 963869284625989684)) (node (node (lf 55528894341157) (lf 118760007204926) (lf 55528894341157) (lf 55528894341157)) (lf 1810525) (lf 229383) (lf 126458199326806))) (node (node (node (lf 1597603) (lf 1153024868095590412) (lf 1597603) (lf 1597603)) (lf 1098981675520925874) (lf 2023635) (lf 1117005966346223694)) (node (node (lf 10805715085) (lf 12751192084) (lf 10805715085) (lf 10805715085)) (lf 139650796044462) (lf 1720444884832075838) (lf 13825065004)) (node (node (lf 51129237069837) (lf 17181179936) (lf 51129237069837) (lf 51129237069837)) (lf 1728707) (lf 3490145) (lf 15435874358)) (node (lf 7046766631) (lf 1585320401323098192) (lf 102263507337260) (lf 136354877866086))) (node (node (node (lf 1630343) (lf 1153012773601722382) (lf 1630343) (lf 1630343)) (lf 101716906541208) (lf 8121147479) (lf 12080021532)) (node (node (lf 47832447049751) (lf 7010609507207108591638) (lf 47832447049751) (lf 47832447049751)) (lf 8486430125394151096454) (lf 3162383) (lf 102266258800686)) (node (node (lf 34636831121435) (lf 8117414160427787976742) (lf 34636831121435) (lf 34636831121435)) (lf 134155184259268) (lf 3285391) (lf 136347764326454)) (node (lf 33538393350181) (lf 135255501365414) (lf 927840488210939956) (lf 6124958620587021942796))) (node (node (node (lf 1006739467) (lf 846759197344448532) (lf 1006739467) (lf 1006739467)) (lf 104466222637210) (lf 66527500640313) (lf 15435874332)) (node (node (lf 5972959257) (lf 101165404979226) (lf 5972959257) (lf 5972959257)) (lf 14564335817) (lf 3309873) (lf 95665833902126)) (node (node (lf 720663361889681550) (lf 120958627840056) (lf 720663361889681550) (lf 720663361889681550)) (lf 12691792317210438467608) (lf 3506557) (lf 786508)) (node (lf 104465417232526) (lf 811051) (lf 8926494774) (lf 6936669403027247153164)))) (node (node (node (node (lf 286739) (lf 6936768482219049484300) (lf 286739) (lf 286739)) (lf 837768498751226002) (lf 958547) (lf 15436128358)) (node (node (lf 2214731791) (lf 846773490995822612) (lf 2214731791) (lf 2214731791)) (lf 69823216705591) (lf 1040507) (lf 10604019742)) (node (node (lf 981871590588432522) (lf 103364830920736) (lf 981871590588432522) (lf 981871590588432522)) (lf 13960339598) (lf 3490135) (lf 12482723894)) (node (node (lf 98967322140804) (lf 120959433146436) (lf 98967322140804) (lf 98967322140804)) (lf 68725718605901) (lf 837756401035460638) (lf 14630518874))) (node (node (node (lf 172037) (lf 107761535320076) (lf 172037) (lf 172037)) (lf 34638441930791) (lf 2007157) (lf 117656670666838)) (node (node (lf 14027071633) (lf 2097172) (lf 14027071633) (lf 14027071633)) (lf 14161584323) (lf 17181958334) (lf 819244)) (node (node (lf 51129505521685) (lf 1153022670682914852) (lf 51129505521685) (lf 51129505521685)) (lf 14430134419) (lf 3424613) (lf 136347495530550)) (node (lf 7046897705) (lf 827491) (lf 119855693643820) (lf 139654620758136))) (node (node (node (lf 1646727) (lf 1153018271159943182) (lf 1646727) (lf 1646727)) (lf 136351858360472) (lf 8523800631) (lf 119852807667740)) (node (node (lf 7895918115861830975622) (lf 107762206408726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 5436416071) (lf 3227927) (lf 117659421818926)) (node (node (lf 17044242358287) (lf 1153025969352065062) (lf 17044242358287) (lf 17044242358287)) (lf 48934106488855) (lf 3252619) (lf 119859250413626)) (node (lf 11068316686594672508940) (lf 66527500755045) (lf 1035926879268028468) (lf 792710503452540940))) (node (node (node (lf 42333143965709) (lf 990876586591076372) (lf 42333143965709) (lf 42333143965709)) (lf 33539064504365) (lf 141303956299993) (lf 6443073564)) (node (node (lf 12416458905) (lf 120956614574106) (lf 12416458905) (lf 12416458905)) (lf 5167996939) (lf 3424567) (lf 102266661453876)) (node (node (lf 855771350710796430) (lf 7969849227131725791292) (lf 855771350710796430) (lf 855771350710796430)) (lf 16711884953) (lf 3408255) (lf 17046683724)) (node (lf 26941189365777) (lf 7449927759) (lf 12483354682) (lf 6125039685380314759180)))) (node (node (node (node (lf 1597573) (lf 6936804511016068513804) (lf 1597573) (lf 1597573)) (lf 31339638464533) (lf 974899) (lf 1089660)) (node (node (lf 5435957261) (lf 882808885621522452) (lf 5435957261) (lf 5435957261)) (lf 69823216672815) (lf 1711436586065756220) (lf 139648580960286)) (node (node (lf 18143888236565) (lf 104464342564896) (lf 18143888236565) (lf 18143888236565)) (lf 53331750412365) (lf 3391835) (lf 102261024309302)) (node (node (lf 127005338427555) (lf 120960238452816) (lf 127005338427555) (lf 127005338427555)) (lf 53332555702301) (lf 10604306462) (lf 139652607492186))) (node (node (node (lf 1613957) (lf 17181016076) (lf 1613957) (lf 1613957)) (lf 93696104703966975552176150) (lf 8389566565) (lf 8926494816)) (node (node (lf 5570224147) (lf 7305631311597431685142) (lf 5570224147) (lf 5570224147)) (lf 109964384813188) (lf 3416479) (lf 17046683692)) (node (node (lf 33537050976269) (lf 8560136017098110894116) (lf 33537050976269) (lf 33537050976269)) (lf 14564352197) (lf 3408231) (lf 117654187327542)) (node (lf 11879653541) (lf 13134604255219359170596) (lf 810743599364210734) (lf 136347764326476))) (node (node (node (lf 1646725) (lf 8117423154432903200782) (lf 1646725) (lf 1646725)) (lf 94905178124558541550665754) (lf 17114800375) (lf 12482723868)) (node (node (lf 1677910037) (lf 118757322850326) (lf 1677910037) (lf 1677910037)) (lf 7047094345) (lf 3277089) (lf 126455514972206)) (node (node (lf 88521357615247) (lf 103365904662576) (lf 88521357615247) (lf 88521357615247)) (lf 135804250415255) (lf 3449251) (lf 136351925076026)) (node (lf 61026184060967) (lf 13282196222757233557544) (lf 1105974) (lf 990868890009632780))) (node (node (node (lf 9463480452) (lf 828750296124751892) (lf 9463480452) (lf 9463480452)) (lf 68723570860077) (lf 136905775325369) (lf 98966650126366)) (node (node (lf 1269787) (lf 6789194540624220913696) (lf 1269787) (lf 1269787)) (lf 51132727140421) (lf 3440955) (lf 117659824472116)) (node (node (lf 88521290481808) (lf 108864268189756) (lf 88521290481808) (lf 88521290481808)) (lf 12765696388745191374874) (lf 3539327) (lf 13825245262)) (node (lf 11879702673) (lf 7449731119) (lf 981886982274367546) (lf 7010483400919983849484)))) (node (node (node (node (lf 1335435) (lf 7969840193544191967244) (lf 1335435) (lf 1335435)) (lf 101716973740197) (lf 111830139851395718072385586) (lf 117656670355532)) (node (node (lf 9731956877) (lf 12616957972) (lf 9731956877) (lf 9731956877)) (lf 140200551866543) (lf 2089087) (lf 442412)) (node (node (lf 15944730714125) (lf 118757993938976) (lf 15944730714125) (lf 15944730714125)) (lf 1728595) (lf 3539291) (lf 14362001462)) (node (node (lf 1035923583082487942) (lf 127558113624156) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 53332555800657) (lf 1035914784640122910) (lf 1015904))) (node (node (node (lf 581639) (lf 87970459942926) (lf 581639) (lf 581639)) (lf 66524279136281) (lf 2007221) (lf 10603446300)) (node (node (lf 12013756563) (lf 7305658333195195957270) (lf 12013756563) (lf 12013756563)) (lf 118211393151171) (lf 3211529) (lf 98967723868206)) (node (node (lf 85837127663781805736280076) (lf 1153018272770555942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1098999269854691524) (lf 3359083) (lf 1117012562409111606)) (node (lf 15637881001) (lf 108203214782563847118798886) (lf 11678048302) (lf 1117012562677792858))) (node (node (node (lf 1384601) (lf 120955809267726) (lf 1384601) (lf 1384601)) (lf 105016045559987) (lf 17114783959) (lf 14362001436)) (node (node (lf 2214797333) (lf 6936696432321592819738) (lf 2214797333) (lf 2214797333)) (lf 14564270279) (lf 3457325) (lf 95663954690094)) (node (node (lf 87421577519247) (lf 120958090969136) (lf 87421577519247) (lf 87421577519247)) (lf 1108004270018969750) (lf 3391869) (lf 102262903668794)) (node (lf 105015240155279) (lf 1117020816129196200) (lf 119855693643830) (lf 6124994649384040972300))) (node (node (node (lf 96217938927759) (lf 10737680404) (lf 96217938927759) (lf 96217938927759)) (lf 68723570810909) (lf 136904835801273) (lf 1116979577059983390)) (node (node (lf 50031738740763) (lf 8560081971703559094304) (lf 50031738740763) (lf 50031738740763)) (lf 12249052440094493458500) (lf 3547567) (lf 126455917625396)) (node (node (lf 10805772432) (lf 127555966140476) (lf 10805772432) (lf 10805772432)) (lf 121510733439131) (lf 98965106622492) (lf 139651802185806)) (node (lf 3959857203) (lf 2105521) (lf 1105996) (lf 8560009903114404757516))))) (node (node (node (node (node (lf 155659) (lf 90169349013516) (lf 155659) (lf 155659)) (lf 12148170899) (lf 140753059315888) (lf 1089632)) (node (node (lf 7600770206283894702214) (lf 140748494503956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1564735) (lf 9445854497302006923448) (lf 117658348077086)) (node (node (lf 120409073901723) (lf 7674692299359418548256) (lf 120409073901723) (lf 120409073901723)) (lf 114912858267791) (lf 3457359) (lf 9150566944242804670516)) (node (node (lf 99517145063587) (lf 120959030493246) (lf 99517145063587) (lf 99517145063587)) (lf 53332555817037) (lf 1105948) (lf 136353804124246))) (node (node (node (lf 7158066364012550996100) (lf 8117423153333391573004) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1098979476296319140) (lf 2023603) (lf 113258624155726)) (node (node (lf 11879456909) (lf 14496235540) (lf 11879456909) (lf 11879456909)) (lf 139650796044446) (lf 141304358953151) (lf 14362001452)) (node (node (lf 51131384569883) (lf 6789149506826970382372) (lf 51131384569883) (lf 51131384569883)) (lf 1728659) (lf 3514795) (lf 16643981366)) (node (lf 7046766629) (lf 1585320401323098144) (lf 1089580) (lf 15436054630))) (node (node (node (lf 79791760605869320014184452) (lf 6936768483318561112078) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 136351858458792) (lf 8121147447) (lf 102258474139676)) (node (node (lf 84022336846697872777953286) (lf 8117414151631694954518) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8486466154191170060422) (lf 3244303) (lf 837765194645454894)) (node (node (lf 18144022421519) (lf 103365233573926) (lf 18144022421519) (lf 18144022421519)) (lf 134155184308420) (lf 3482023) (lf 12482871354)) (node (lf 26941055082509) (lf 127558852591782) (lf 963869285229969460) (lf 78074720927756))) (node (node (node (lf 9597722763) (lf 10066509844) (lf 9597722763) (lf 9597722763)) (lf 103366643826842) (lf 13872496543863466164312) (lf 16643981340)) (node (node (lf 10805780631) (lf 8117414153830718210074) (lf 10805780631) (lf 10805780631)) (lf 15638143177) (lf 3424565) (lf 1144009971320225838)) (node (node (lf 855771900802187414) (lf 17181376568) (lf 855771900802187414) (lf 855771900802187414)) (lf 12691900403601495359512) (lf 3539325) (lf 15435874380)) (node (lf 104465350049934) (lf 614443) (lf 12482723845) (lf 8117261023746805940236)))) (node (node (node (node (lf 1138821) (lf 7674638245168773726220) (lf 1138821) (lf 1138821)) (lf 1482805) (lf 958515) (lf 15436144742)) (node (node (lf 3288473615) (lf 846777889042399252) (lf 3288473615) (lf 3288473615)) (lf 69823216705583) (lf 1007707) (lf 126454441230366)) (node (node (lf 981886983952621714) (lf 8560136014899087638560) (lf 981886983952621714) (lf 981886983952621714)) (lf 114363102445710) (lf 3211609) (lf 102259682132022)) (node (node (lf 1368103) (lf 120959567364166) (lf 1368103) (lf 1368103)) (lf 51133398229021) (lf 10603446277) (lf 126458467762266))) (node (node (node (lf 303109) (lf 114358605185036) (lf 303109) (lf 303109)) (lf 34638441930775) (lf 8389599349) (lf 1035947769988956250)) (node (node (lf 14027202705) (lf 84672461881366) (lf 14027202705) (lf 14027202705)) (lf 14161600707) (lf 17114775742) (lf 15435874348)) (node (node (lf 33537319477261) (lf 7010609514903689986084) (lf 33537319477261) (lf 33537319477261)) (lf 14698569923) (lf 3457381) (lf 113256140750902)) (node (lf 11342766245) (lf 843875) (lf 8926298156) (lf 17046683772))) (node (node (node (lf 1187973) (lf 7010609502809062080526) (lf 1187973) (lf 1187973)) (lf 1116994424494424216) (lf 7986798679) (lf 126450682740764)) (node (node (lf 963853893275631750) (lf 7674737329858134196246) (lf 963853893275631750) (lf 963853893275631750)) (lf 7047028807) (lf 3277079) (lf 119858445107246)) (node (node (lf 34636696870927) (lf 120957419880486) (lf 34636696870927) (lf 34636696870927)) (lf 12618104419557713788998) (lf 3375481) (lf 12483035194)) (node (lf 11068316684945203691532) (lf 66527500755017) (lf 98964972994612) (lf 828739301008375820))) (node (node (node (lf 42334217707533) (lf 10334978068) (lf 42334217707533) (lf 42334217707533)) (lf 33539064504349) (lf 141303956299961) (lf 136347495530524)) (node (node (lf 14563942553) (lf 1153042461221421082) (lf 14563942553) (lf 14563942553)) (lf 6107553867) (lf 3277113) (lf 837768493180338228)) (node (node (lf 1318945) (lf 104466221613116) (lf 1318945) (lf 1318945)) (lf 1117012018962432152) (lf 3441023) (lf 117661569302606)) (node (lf 1369121227842846736) (lf 7449927727) (lf 927843786745823290) (lf 6493974566855176880140)))) (node (node (node (node (lf 1138823) (lf 7010609501709550452748) (lf 1138823) (lf 1138823)) (lf 33538661720085) (lf 811091) (lf 1106044)) (node (node (lf 3288604689) (lf 936852081955274772) (lf 3288604689) (lf 3288604689)) (lf 69823216672799) (lf 14020088513050675216444) (lf 1144001175227203614)) (node (node (lf 18143888236557) (lf 7969930276531855818784) (lf 18143888236557) (lf 18143888236557)) (lf 12396644407632502259728) (lf 3440987) (lf 1116994970222805046)) (node (node (lf 783718705347707014) (lf 17181573200) (lf 783718705347707014) (lf 783718705347707014)) (lf 68725987057693) (lf 927828393583034398) (lf 819296))) (node (node (node (lf 122887) (lf 9529622542) (lf 122887) (lf 122887)) (lf 93696104730988573316399126) (lf 8389566517) (lf 9060712544)) (node (node (lf 10403111059) (lf 87970996813846) (lf 10403111059) (lf 10403111059)) (lf 1630279) (lf 3514795) (lf 119852807847980)) (node (node (lf 51129237020685) (lf 6936768496512700645414) (lf 51129237020685) (lf 51129237020685)) (lf 14832836805) (lf 3424615) (lf 1035945568885194806)) (node (lf 12416524453) (lf 13134604253569890156580) (lf 95666437537838) (lf 1117005965608026190))) (node (node (node (lf 1253521) (lf 104463134605326) (lf 1253521) (lf 1253521)) (lf 94905178124558541550600218) (lf 16712130791) (lf 981886979388424220)) (node (node (lf 2214797335) (lf 120956346138646) (lf 2214797335) (lf 2214797335)) (lf 7047159881) (lf 3227943) (lf 136351119769646)) (node (node (lf 105014166282395) (lf 8117423173124600873008) (lf 105014166282395) (lf 105014166282395)) (lf 1108004270019068102) (lf 3187075) (lf 12483264570)) (node (lf 34637904994319) (lf 16712016103) (lf 8926101558) (lf 9395404812))) (node (node (node (lf 9664831620) (lf 846764694902669332) (lf 9664831620) (lf 9664831620)) (lf 68723570860061) (lf 141303956283577) (lf 10603642910)) (node (node (lf 32437673631771) (lf 6936768493214165762080) (lf 32437673631771) (lf 32437673631771)) (lf 44535388872717) (lf 3473723) (lf 119858847760436)) (node (node (lf 88521290481808) (lf 114361826410556) (lf 88521290481808) (lf 88521290481808)) (lf 12765696388745191309338) (lf 8925839388) (lf 126457662455886)) (node (lf 97318457376912) (lf 2105577) (lf 102263507648570) (lf 7674566187574735667212)))) (node (node (node (node (lf 1597579) (lf 8117414146134136815628) (lf 1597579) (lf 1597579)) (lf 134702591025317) (lf 2023669) (lf 113258623926350)) (node (node (lf 10805715087) (lf 1044938474622779412) (lf 10805715087) (lf 10805715087)) (lf 140200551866527) (lf 1720444884832141422) (lf 12482723884)) (node (node (lf 33537051025429) (lf 8560262115688654241824) (lf 33537051025429) (lf 33537051025429)) (lf 6107619411) (lf 3318163) (lf 14630469686)) (node (node (lf 1035923583015338118) (lf 17181671516) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332555800609) (lf 95666437472300) (lf 17046683744))) (node (node (node (lf 1171591) (lf 6936723447322287325198) (lf 1171591) (lf 1171591)) (lf 11511308765289616048152) (lf 2023543) (lf 360476)) (node (node (lf 14161240211) (lf 91269531746326) (lf 14161240211) (lf 14161240211)) (lf 127007486173379) (lf 3227913) (lf 810743596881182766)) (node (node (lf 1302559) (lf 7231952430489609371686) (lf 1302559) (lf 1302559)) (lf 120960776290500) (lf 3391851) (lf 8322285622)) (node (lf 3154485291) (lf 108203214782563297027211302) (lf 95666437914670) (lf 126452159529056))) (node (node (node (lf 1646745) (lf 17181032462) (lf 1646745) (lf 1646745)) (lf 105016045559963) (lf 16577781975) (lf 14630469660)) (node (node (lf 3825410069) (lf 8117288053041151606810) (lf 3825410069) (lf 3825410069)) (lf 15638012103) (lf 3522861) (lf 927837187193028654)) (node (node (lf 105014032031895) (lf 8117414170323392626744) (lf 105014032031895) (lf 105014032031895)) (lf 1108003719927611542) (lf 3416479) (lf 1144016568389992506)) (node (lf 105015105872015) (lf 909387) (lf 8926265398) (lf 6936651388628737638412))) (node (node (node (lf 113810124972175) (lf 1044923081459761172) (lf 113810124972175) (lf 113810124972175)) (lf 68723570745373) (lf 9445854497302812360920) (lf 102265185058846)) (node (node (lf 102815008776339) (lf 6936804522011184791584) (lf 102815008776339) (lf 102815008776339)) (lf 12249052440094493458444) (lf 3162439) (lf 136351522422836)) (node (node (lf 11208532131) (lf 17181409340) (lf 11208532131) (lf 11208532131)) (lf 14765744338) (lf 8925921308) (lf 119861129461846)) (node (lf 3557187603) (lf 1712305) (lf 13825531982) (lf 1153009474932572172))))))
set_option maxRecDepth 524288 in
private def p15935 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x139e2aa84e68a3f155429644e58a3e14ea261c51f09c90fa62a183e8808f130c02344bd897a011a25dc4bb008d13ee27d84fd0aea277220ac29101fa095420d848d04ae0f9c20a83e113ba15b428ac55f0a2a0dea4ffc48d13fd094e248825284b7124412d42558922095212cc49104b1124e24584928933122c24c49a5891626921bbc48f06ed0dee247837a86e7123c1b94375891e0dd21bcc48f06f10ed61d683b48a9701042a5491b808a246a4fdc04113f527361f889e0936306bc4e643c183660f020cbc043032d066602181988337010c0cd419f8086067a163c045058d0b2e02282ca858b011416242c3808a0b0a164c04505910676021819c831300cc0c44075806201d2066c0410199033e02080ce81a7010406940d180820342042c03f0109021e01f808680ef00c403b40cb8082032a0c6c0330319062e019818a856b00d415a475b891626c218bc48b0eb50b3604d82cd062d0cb6195832d004d290e1f583bc8eb7123c248875a948311641eb8568891312244a6c04506b1216642c81d31299244e22c843b06d2120a244c45906b20d6c15782c4890f121c20f84889147209c4518129122528fe077817c8fcf045409487e6890311fc24080f1048928f621d8323085528ee3d382b90f1121e643c812d02621f5a43cc8a9025220c23fac7f510f204dc489498190ae260c181898094731a4c3ce81710cd125062458940942b0ebc1f78451147113c614784f08abb28542ae4a3983220ef2278c3f30943122c25044b9897213c251bc435092b122c24a44ab88aa12aa51aca0710d513762a384dc892f122c24b49ad838626b248fc3d708ae0f12471c8810ffe047447144a1892a247c2504a33946625c2283c5470a0d28ce1d98968940f1f943f9811d11b91f9608a81290fc9250650384f0927f0834215452f8922070c144825289d30864297854709d1249e0198035124e25041d9893e946300d41a1834506c20e141d24a2f86d20d5a516c5470a5d142633f82970e1912fe2a684bf008d0c5e18b8509008d28ae29685550ac1155e07480628997155c26549eb871227aa2acc5590d3e09c434d455984ea09ec37644e38d3209d436241ef808e12fc2a684e303dd13262ac84c88a9703ac06544ed8aaa13b220ec5550a961072262c557098913ae4d984ea8983011c26085108a1312fc2a685089453028c0314a2781e2018a088c36906b5043e088801b021d28960e0827504ad0d1e12b8a2306f50cfe19f8421068d0cf615782ab0679288e27d84fd0a392886248828d13f9142e2aa850a9387124407d838f1385287e27e84fa8a73151c29c49d189220a344e84a1d8922080414582528ad30b041e144a18ad213c424684a1082a094a50dc9bf0ab5286618f8372942f124407e8376942b157c29149d5875e2752509c44907d6127a4f1c52513c528461ca807105fd135626a8a0f8982011a1a8c31f06a1283614e84ac897312e426d45418a820fa2505c45d095112d625a855c94130e4424785690972156c24c49df891e0bac4ef4a078972156c24a4a05853a12bc501c42704d12806041830c8a2715ac28949e3891e0ddc1ba83df13c5129624684a493ff0fc425249fd889a128a292c48b0ad215b425c84b50ab614544fe44b7896e14924fec375081a124a4fdc0b701a50c9e49083a313290c961928327004d27e614f84ae86bb041c29f435986ba10941ac49f787e612342268295094127d6246849313ae27ce246844907d612821dfc3af077d27c6160845f079114f625c853d07d1126e24d89ef87d2156c2b5853c8a3712dc28d49ed871a27ae24689bd092626e62ad84b90a2615a44dc49bd85de0fc42468409081a127c4de837293d3157c28a49bd937a14524f3c0230219279629b856e93c7104c24f49e18896127a281c5470a05277e2b684b50a2a15a425c855b071a124c206837293bb123425049db8106276614d81e493af247c2b445378aaa14da124c24907d1275615c83be93a70fa428c85470a8127461008252939f070c100825a893f123424f49c78a26247e2b5855a89c3151c27044c18a8a130248dc2ab058908ae01981af02fe062a110c221084608aa481c0ab02f923f6101826291eb240c47a81ad11f9240e0d481ab1205245e48d891f05aa245a48dc2d705a6246a1e0c3c105be271a4e6c17f0311272e21e8224938f010c4e349c980b6016402489c78336009416344ff88b610aa039c03100e500160218004801706bc021817f033500160cd801300c5000600580050002011c15d84bb0aae13fa4e2c48b09e213e425c84b70ab6146c1ba840d0935270e12c841b06f1152624d855b097213c42a4825307ca10724e0c101020a009a4dfc56b09e126f625a856c85ff0c5417482fe82f705ec1c143a9862a0ea21dbc3ad08720eda4ddc203045126e624683f105de127c20983728a430cc429049b786520dfa4d8c43704f61252279c48d136212e42ad89b709e612d42b684a3081212524dbc255081e12524dac56d1367157c27949b1891a13c42b48255082a128a4d7c071039d26b60fe8252876f06141db49ab862a0e924d4c48d0a2612e42ad8492934f08ec235453f86520e0a124c55f0a7d091e124805d048d269621784949347080412c43318ad615a209ec071027905ee1978331004d05e60bc805702f5268617482b90609) (q (ReplayFast.packedGroup 6 0x15b25aec06900e92d6e03f830e96b3041c1334af595ea08921dac43507692d5e1948a7295030bac1c68a8114dd2c8e5918222943b125450d8a1c935f0eb40c281bf04f214f426d89ae96ab0f3450a434781fa129425183e107be104c1a34b53892a275c5504aef803a0084086480380e209e44014adf95de01d2530ca6113b92a7656f8a1b15392d4611d844708d1000e01e8002827b0e5409e44fb889a13ea573c3f115cd27161c889c4969308045a44b4f871219b255cc27b1571293e2218a4e968703ac5a145538892154a299c4910a652d3622d84ae94bf0b6452f491b85b2246a4d8c03313612d2e04181e689f70a3427d89d0969307041468252966f116c5894207840e2cda5a3c129111d2d1650f8567092d2cd622a8b34944f06ec5134b4386aa033a054c0a900ed2d0601c80db097d2cfe0538ac4967b02a45624b3b88b20d7a59cc0ad147d2cde1028026958f05fc56344eb840208dc2758252966b12c42544ad780b62b5a05fc331139902f605f80bc962f017458b4b3385b60c1c1614b31898e01ea1eac01b0032004401083d4965f03c41264b21964205ca596c1b1048903360a980cc895712c42554b2b85ba0b0a10fc0b7019d087610f821d0855283e0b08a5689fb0c841af42bb86420da421d8342800713f450780030575151e2a387c902321f42284c5090eb21cac14586948a13142414682910ced2b3e02f8ace96530a842574b2783a61902592c1bb04992c8e11482469643134c26580c0963f08ec3244b1d84761c820f8c09703e12c6e03f830c8afb0c7c1ba457b8af615f40314b1985c20ad221cc43907660862166c30305992c5e02c817c89830bbc1bb436589820d9258ac181041924de0ec893689cb0c7c272422b831608ac0dc83c4841308241314b138792296c1e14b11904224cc0e38954961f11bc23b842a961b20f445b815112292c2e020803f02d92c260838b07020e09a2583c42907052c160558a3e831b06dc0c64b0388be2a961908aa495ff112c18f8afe935b26b41c68a449603298424f4aff871229aa4e3c9c706f12bf624989c713412bee2498a5508cd2be6160856915e20d7c1e4854b036600840cb4af7818a22da57ac0e901a12bce194835695e30b0422f8356860b0ba41824aef80d20992576c33114252bae083838295d306d40fb4ae7857227342b8850706092b9628d856509312b8e190836e8a4f149c2a84ae1884a121256fc43704e2125205dc0cf013b02ec05c842a80cf019c04e807295bb06540f040b1813e05540ba4079816201e2171c2e305692b6e1d1899a95b301741b74ad780ae0dba006c0c1001a064a56ac0ed02f92b4e16f82c895a3107c2128340959703bc5658acf80b605f2566c2a109592b2e077836e959302dc2a5433b814a28fa19ac335067610aa05ec0bd08552b1e0d78196958b01a40394ac38f361da41c987aa9583277455fc9b504a519b61c683910cd909b638086b304da1d5a55ec32906b513962228363069d0f5621e83250685011e02384e507a92aee02c8057049914d616c8534957309f431f4ab784fe126255ac9d715192ace05280769563039c0684aaf885e125a288ca0f0a212ab622084a28a2314441b34aab8896128a066c0b701990dce20983df06e52aa62b98565154f128c2048492954b10f4215456988be15a2551c18508720ed2550c29707752a7e1f3825a953b09c42a24a9b8886107254cc29d095d2a5e130842a952b124c4eb84a2938b09dc07d89c4951f0f8c1b949e3886e2a3a4d4c9a913c52a4e10182669523117c1e24a8f84f6125a546c27d086e125a26ac09909aa05ca545c42f148d27164e28254951303ac0684a8783620672542c17112392a0e19083409503271c1bb4a7f81da093253ec34d131d29ee07b825494f3080c1124a7788ba12ba42dc8d5028e216a53ac0e7019529ce101842a94e311042178a6a94df10d42494a6d88b612a2535c9a906e60f7c24989d7093d29a61b183a68a47148c533c4b509252996198837307be127a531c01d041929864eb849494bf0aac16149c38726291c18a89c30ac9297624a8a1b04a9296e0d9819694b327a41b9454f82e22492280c4670a02153a52bc06b0109295625a855094a706dc126449b85d2126a528c0b701d2032a527c431079a11a2526c34f1497142c28b40c7818e132c25d4541870e0bac2a04a4986460dfa4d1c387134504f60b8813c948f0e4c2494a45938e125a2aac3150aa9290e0e189fc944b10bc50cc38d135a271c24949fd84ee125c50d825693eb141c28c49cf815a05da4e1c4b7074926b618f838d13470bac1b9449b8916070c13b849a93430bbc1b944c3816e032a0f8c047098607c23f3c39313e91f961b184668ad71154254453585560b1a124c2490a690b3601e82cc868f12441a34549891615222afc2eb138515561f689a08aa70ebc521454d825a1f9a2a3c12b0fc9151624889ac8a8712445124541891e2862299c289139d0eee24689fc84af124412b40c9875e0eea063c0390191030601c80c680f300b40604037806e01e203dc03700f5064e01d81928a5712444d142bb807a0aea251c48d09450ef61d783bc8a4f157c29545018ad614ca26cc54509b113f62a2850089af153426b44cd8a9a133226fc4fd09bd1436293850c89a3149c268453b8a8e1502296c5550aa5) (ReplayFast.packedGroup 6 0x5c45eb4a35806228d20a6c14d116d303e028803500aa2a6420f842508ba0dbc1a14c0d86ea0ddc18f82eb0c392dfe43d8b7f11bd2c863e88877022e21aa55ec45d1579188e2ec86230476171231dc5e50b9e08ec31d42d9830a01c440042ab85b20aaa507c14101ae2c8212dc44d0402096a0c9c193018102860508a0e959f2b3c15a4c0b809605f2073c43515fd033607380cc8f672d3c605838b071e1eca605cb4f0cd11ec61ca83970f6130260ab8178941f07745074b419682131a603c28d0d8930163058aa30b4d300e12f828089a707045a2417389a605ca5e4c05f00c209123d6cbc90f592de63ac82890e5524c65bc85608a030e4c24c43bd888610c41e6850107790856109821512613006600888102621f6a600c12d180128a61728a28980304dc3ff4bff8b1209e42e74bfd84f609fc2bd4bfb86d211fa5fcc31f14e12fde1ec83db00c5264634f80710ca90c0e4cb89910606217a5fac04b009a2cd41b7845d06422fc2573c2e915cd2f361f88bcc96fb0f5c5be4bf1808201141af4bb1869a236a5cdc15f15912256194889517352de618f8b7895db2fc428d8391176127761c6849289e70a4407b84f28aeb2bb42ad44f384ee13ca1bdc14310ad096e18f857506f6096c2b683e113b9275622789d4974311445d04bf388be0b04510842b0792027458a4abf875a27bc51b49418ab612622a4c94104b1128620b840b082210642a4440f89422fcc2078abe97e7277420484a0969309d45a44bf184ea070427c8565072203ec24b840f04b1278607a852a844b10f41148225036e29fa1efc3310a260c7c1ef89e093ab0fb44ea4a6b863e112c5354bef87322a325b1c43d00a600cc0288b6284a7286c1294bed82e2197a5f5c39914852fa650d8a36975309dc5d447e5888a1f925e4cbc90e5529a60b88a68912b0b04510815d0621206644a881897cf0a3c5f345538ac6158429c852d0aa608b45274be7852a1c32532c51314c92f961f9849e97c7275c25249d184ea2742519ca33125d28760e082751439126e1cc849a97c311344e842bd857a0d7a5efc3f1093d2f461778bd097bb10ec24142c785ba0b1a5edc06b02152f6622c848495530e1c209c9df1552128c28d841313452f5e07c88e097ab217c0a388da97a70e3c52c4bd187e229625e7c39114552f36220849e89d307ec27444d7871229ba088c3210221133600e80210225003626684d700190196032803697932f243d74bcb855223f25e4cbc90cd52e9e4f1827b030a2e9c2b04a2b863e26821dac3b5145629ba5e4ca7b0eb21db43cf839708c612cc54585630aca140c26886b504fe28443be8bc906462f2c5758694979726d409e4bc98d6a01c41cd8833178f019c054830c94f727a43cf89e90cd61ebc13b842f04a2118c1cb84b3092e158c2ad8503137e29ec29786950db61db435a828300e22844412877d015228025e2c0fb09830e2c2604bc385d614ea1a3c291068d2f0614f8b0896db04a45b64a6188962982274caa3030a13a25dfc3cd1546149c527487990f2248443e81370ff52e861008ba10a5d1076172831a8787116c1e143e58a2e147420e8a1f07ca09625dac083062129ee100828b14f52eb650f82588a5f080429742538386094a510c45f175927a64f48a20976303ec175837693d327a45d88bb504ee18fa4f4c56d136619a45d186b285570aac15a437b936627a41bd4bbd8106058a5ddc32307050c1618a83048d6f0e241c986b697730d841a14bb787122a5254fc06706190dee54f837a976b09d45d84b5188662d425d9c363134d26d607a8382882b2ecc3344347882a26d41a34bb381f61e4a2baca1f0aea13e428d831f13ba0f7e1ef837a9763111c21789d0975f2d2450f85751441279e1c789e687c703ec1f14bad85820d7a530c3f113b92746146849513a229825d5c2770cc127462ad83e1137e27425d4c0f714b902e605c80d2968b2d141294b7588b62dd25d3c4e70431274e1d783ef13a52e9615e82b0974709cc5a444fb838213ea5d0c19109ea13b41194b9f80fa07925cdc329173614fa547c5610ab610742898a8e973b02740694a4b818a03e41a88a4b06e92e6e22f82c115e22b241af4ac1851e0fcc0e18ac08aa70f342a944f184ea07042784b998aca2a325c8c27117212e5e22e842a972b0ca41ad815f0a7d2c4e160845f16252e4e0c883be8dbf0fcc1f886de97232d142a24b8f88b62ca2491c923115604a44194b8d853e12b25c5c45d13f12e2609a87e2970f2aec56a4b85853a098a5c1c45d16510d5e22e835685fb140c17e4a9b875e2a6a5c0c26904ca080c1424ae188422b825bfc11d0ff12df622b83c289b3108c2138484899f0ba429d449b87ea126a021c043008a0f220c9c19309b2133a5bcc3af16f124fe0118025127d2dee038881e920b0ca4215425786f20f9c12b4895920a04a444a43e386f20f8c20e4b79889e10725bbc45b07892dd60c783c496e7007c011810a839b01c40e64b7180ba015c0fb4b6f9136207c094890a96db04d409b890a96d723240a3885296d32c1c1334b67853a09a23ecc12b025e1f624f3c2eb06f11f3e095812f0f9d228e00f89e68feb0a6c47e47d391461fd409681310fa52d96020803f02d52d8e126822696c32c1c1344b5f853609a21f4c2eb07d214ec50f85190abd29664f0831f14b2))) (q (q (ReplayFast.packedGroup 6 0x14c428f853d09be15840e782f313c500d601a85fb000a01542da859f0b7e0614002859f0b6a00c40198579050a200a02ac03500aa16bc2d0806f146e156c19889f70b45015601a80550b961d6c2ad833113ee178202ac051009e014c02a8bfd037e0fcc2fd848d00a2013c0298055146e2afc2b18a2d02ee01c417883b70af505de51b855b066227dc2b184dd037e073c0c285c0806b00141258177006a167a0bbc24b07e609942d785f9037e09d40bb42658496169c21a84f104ca09fc2c04265886a13c451b855b066227dc2e8424b887a00cc4dd826b000a182c2dd8a370ab60cc44fb85d28433112c5804177851e103a01ac5bf0b7216dc21a8034818f00142dd4035889a2742002c0050c1500a622b83d708fd001600286070bf6185400ac435148d001600a80290ab60cc401a82bb043200140288011019e05dc01a80290ab60cc401983bb045e233445d83d70766236200ac2190ab60cc400a800580a2013c0298055000a05dc226849f1426031c1f88620818f05dc2268aa10946284c2ce82871695005610c85a700a2004401a80290576033c21d801506c2031c19f4015806a015400a802905762df416184570496099216cc32315d50996014843b006a0aec2ad89bf02ee18ac1328629064628f41a2862d03f20e1421a8b49174e17cc53985c684cb18740bb844d0aca12dc2ad83310a260e1c55084a3074e30342cd828702de03d45de424b80aa005401a802905762df416182b7123e063c22b8177089a1584285824b069e0c7c301424b82ee1134014843b0aca12dc2b084ed064628f40fc8233052e0a342c883831402041c1898a310bed0866014843b006a0aec2b284b70ab60cc428981770bb627342ec85d70bbe15042ee8323068a0d0c518838506c20c4c1d3857f140205c42c541ff80a2014c126406f84fa15da014c5fb0c1618441a383cd079609941b8806f005207fc0bb84e90bc627a43a941ff887a014401a80550ad20dbc063c34306460e6a014c3470796182c30883cd06e2181c028804f006200cc01a805300aa0b6401485a10b9a15a42bd836f0b8e01c41b1882b07662012037c051006a015419f8c0f06de15a431740298c22181c305834702ee1104545856109ce0f341e58431005215a42d885e3030a09ec11d81fb043100a6029805104962a2c2b0852d0862004402a836f019e00a42d18bb30b5500a61e983d1006200cc0c2802908ca08ec40280710afd00a60c28a8b0ac214b41c98431006200a40198ba71002220c23588b903f607fc03780d506c600e406342d98c160144018803300a6173c2d98589049618ec16c43718c1618441a38607009e015418d84390c22181c1328177087a2b8c1c283711516156c1988bcd0bb213a44f485ee86e300d4318862706462ee41b8443982ee0144019805308d210e42d98627030a0c54125863b125510e60bb8a8b0ac615842ad8a2d09ce0cc45e685a904f60edc2ec862303f610e2234c5c50b9e0ed65e689d715150d1e303826502ee1844220860b068e11a45e685a90c4e0e4c4d183b5087a06142e2446984ca1844305817708d216b42ee89e90bea13a42e48aa30a4e2d42274c20316c511a6028803500aa0c8c60783850a4211a421e834306de225429f4469981e0e1429083230c0e182c308843108d216cc2e78bff0bca18ec274446982ee110454589a30ac20ce42968af10fca11a42ed823b0b8d1486305861102ee11041328607068e1634290855313e516360bb843d134618522a9c5210aa62a2c2d9863b177e173a2a9c5630aa628b42d18aa30b81148631c85b10b9a06141da4347886215bc290852d0fca16342d6862906420d1a2c6c52106460d1c2d94521886200d42b7856d0a5a12d42338a6f06c20e1419f426582ee09942c685210c3d163602880550c161844132858d06de0d8421881770882165c2338551096a277431a459787960f342b486328b1b10c40bb8035067e0e14290861f0c6a124c5fc855b0c560cc41908af10c6627cc2a985de8a4327b431a4371935614845e6426584ca18521a3c5710ade28b42968431006a2a8c2338361068610f42e7426582ee0dc43058611086211045db8a81050e03d4132861102ee168c4f48c110b4909963058177150203d4308844108622edc143838714e2106c4ef89ed068e16342cb82650bde27a42ec42658c222a2c2b084e70ac628b4305817716be0994211820304d6268c2e2862308720eda2c6c177154217621a3c60b02ee2a0407a8611088210c45db828713be0dc45768c130b1a27a413a83470b15304e1438c108b1b05dc2c68aa10ba13046134842307362b8a576c60b150203d40bb8611182217a44f48aed0afd3046041805113b6240c0b449a3888200d42178a8b0ac2156c296851308ce1f941b08343063a0c8c19089a30c512b8e028803500aa0cfc5718344981f014401a8055067e26dc1b7417782ee1862494c1c9125105de0bb8425181d28d61b1844508d505de51a8c1102ee014401a805518260d0a51ac177083e28d2609c36f17061642608c455181f05dc51acb290b2105de008800f027e05dc085829d0956003c008813f02ee303c085417780a2013c09f81770c2a304414e85830bd203dc13b8283146930462558051006a015453b836f18220c8c1a1841f095d304601a805100aa0dbc1cd833e97af) (ReplayFast.packedGroup 6 0x1442e389568ba323b40a088d6826704b4099811b10d5173e1c481928b83173c2e087cd025e22322e7c8f70fde04d4439400781b2001a2e0c12902562032005c00b0336089a06bc5c101ad0f261e48b37030213fa2e6c65f071219822e5c9cb0a6f14dc11045c984be0a0a2e3c1d91271047e08f88de840f081c4e540078462001a2e2c205044d168601e80391169151e2a6886d022e1f52091c5470b42048c5c488688b8718f433f82770d2517063ec88230252227a030c06115b116fe3338b1f0c89014e029805084df09bc13e87568b5f1ecc32f44e789ce0e5c2d745bb8b8216ec2df87cb027621ea2e0c5c1025e04ac09987d48b832dbc09681310fa116fe09c8b6d0ff116ee3f98b6d10ed16e614f816a81af243c43f81350ff9025606b80948b6f0b7416445b5843e05aa28cc3890a310e1e1c3879285fb0bf42b1418794761dea06fc0eb043d004e37686e90e021bfc00986bc8123024406f4095812a218406c8874812f00f401c88ce8123025c04840df8122026c04987f6807700e401d40d781ba035a01dc03d007622f204ac0df01ba03544584091812a024404c880e812b1fbc04a88f881c7061c11340d781c6035c43145b3854205aa2d8c67f051a1a520dac1b50376089a2d7c765071a1e32008c69f0d321ac40e180108b5b1a8c35481930d4d16ae0cd800b045116a60db8228838f071c35642af855e0d12262c14710cd05ce0a387e080f701ec26281728b4f057c4fd45a5801a1b6a2d1c5350685151e2d0812f0a8d048e08f81230f9516865038b20800f074c003459f822e04543ed414d8b3a05340a0883881fb195431e80fd0cbd1676470814d1079166e33a86f902e2191229dc65d0a82197a28cc1bf09160bbc1fa859b0a7614642b189a1081a124a2cdc41708162bf20b1c0cf02c5004600882588b2f080c32a4591863e29345154005807e00120a6c1430299066e0c0819a8b1b046c08a88a888931134224844b0e6d162e0fe858a82db05b441887d702421fa20b6c16d11da04dc437416d823a04944544167961605b40b3809f00c5162e0fd87148b13020c0f24113817a10ac53181128b0704d4097887c83970aec1558232838b2c442c181c50396204a2c1c929100d160656d89968a570a5432044b9897214aa148c821113a04a4486403380660a442c043b387661ab2088c4590221084613982108b031d04145875e851f0a3c3af874105121b9a147c28f0d8e0a5438a428f851e0a3436142d1915e051c41d421183820842023c3b305a2011a2bfc43704e22f8229bc20503110d2e1948b96848b015c12240c9888a14dc2968a9b01920d2c23344c787de2e4a252c23b088e11aa1b9c1350fe10c2e0dc81bd044d068e18c80810615064e5728540806f0adc5be400d97ce301c36040098776128c252851b06e5001e0d1800d098e00dc0038009032515e659e8a9e8aaf06d411143bb877615cc2b28389154d0eee2b984a50afe15e42b983f109460eec22585568aff15cc4f983bb0e8515ee20d82548af315cc55683bb0e4d15de1b0834e8aaf1ce452087328aa72cd43cd453181f60e444fe452985d627741c689c68a4f0c6458d4521891e2f0a28fc0f5177513c61758a5889d301a40854469852a11a2273c7b307a61eea002c0051451137e0028bf6899f00144e04207800a081a240c005144d0cb6002832c864b0014192417b800a05ea013c005004d018e002806288d306444ea89e514c1114e0ce8a870366121a220c42508422e7221cc3e117c6124a218c32f06520b2a207c0d9018102ce0598a0e87d310dc5d343b788a60eda1e9c38b0f610cae1448ba0810f028c043408b86562e92032c08b00c90f4621e8a78877310f45394223887a088a114c43d04510ede18f8a4a875b123c547439d887a2bd21b8c45f15f10dbe24584ce868f10dc5c84307924a26240a5885e8497092c13f827d0d350bce190836903310bc607280e308d509ee022804106522cea0a4c14b029220e2132c39d1231093e2a089f50aa9089e21e822684972ae43224087860e021a119c32108b228ba10bc203160507fe15c84e4833310ec1a04185805a00ac3e540558a5a13b4223823b16a208cc1e58b7480a7075c0e9894880a3212442081d110a9013e22c843b17f500d645081291049008e00f8023022500ce34b867b051a1a02018c15f14a1003e00280410aad00160078055000a16ec2f48031042e07fa018c5d30c2a182c019822104d62fa429740138a5e004650d89a4801f00d430c805504062d8c0bb80510022032c02a804f02ea003c002808504062d8c0298013032e00c42dd85a70b06174c2c8891f0bf6183403881910f8a1fb40a387dc82ef0a7c25540c7837e09cc0e684b90a5d01be1448a9c80ab170c01a861900a6014402a824f0c2a182c30880c707ee031c1e5806f0ba628dc52a8b50818f182c0c280050026014c0bb80c70c1905de00285bb0026014c1dc819902ed061600285bb0026014c22d81990c1a05de2e9823b02ed031e0cb83c480ab18542fd843b006a031c30c8053000a004c0cb891f091612c422a84810796182c30685a7180a0eb40c283ef037e01520bbc191124d01be0bb806e842f2cd401a8618842706444ea4211891e0fa20e7c43d137500d601a861482ef00cc1088213110d01be019892d042e224a02ac27b0a52)) (q (ReplayFast.packedGroup 6 0x115c0ca8485127e0a3c5e482c2819310bc51b83cd0192158219dca091425048e13b861902450cd621e8323051e297c1a1428f976a0afc07f412397c21c8207fc4cf07050146028866081df1d3c37c87210f3217cc3684051866a03fc028829f170101460288287051e03ba028c0ff00a20a0c0918168851f2eec07fc33501fe03d41478bc10f361e343c0879d06761d92147c0ff0f360a3c22284470e690a3e19a80ff0f360a3c150879d0e9e10bc14380f50eca2fac368428f8506096c3ce833501fe1e6c1b083e1070a0a3a1f0c42f169a2abc2b0852d08ce1e641ccc3cd0f2d0cd6330833501fe2b5c02884b300ee167a19ac0ff0f360cd40838610867710bc18f8528866b03fc56b8051066a096c562828300690cd607f84b2859b0f842a440ef8cc21e343ce874f01de1c82148c78d0f021d941c784f0851f1aac5ae876507322dea095c12b052103fe330805101fe08265dd839b0b1903fe330820903e225fc07f820980a211b410481f116ba0a42104c43b05062a5c19980df0bca019c43c40ff88760db4028828301fe0ccc10485da81ff097c07f8a9708ea2d0c315420980ce087c2f2412b8b061fec09587d68247019c09141a98b6a05a2028c0511595059e5628bba80a30144098c47b08fa2ce4582840680a304fc028815b02ae05645828131053628fc59c833b00b20c345dd839b0a8e265442e896511ae20c44ae81a9000e036401582cd129e263c0cb8025165504c6028815717760a0c29a40ef84022712028cb3900a1027e42b896312b2232c4a58007811e001a044c1d703b224ea028c0ef147e2c1419d805b00b2012404f8ad708760a3c5848089080e079423883d702ce040c0ce820904c22a5c19a83330262151c02886dc8413082419283b9019b0e6c2a3858512f502265828a3f013e2b5c147843b0112016402d833b01de04fc2368167019a12341308a97066a0ccc30a448d83ca08240f8819712aa258442988c9000e251a147cb05147e027c56b830d051e101c1eb85b70b5d0a3e5828a3f013e2b5c1868b3500b2016c077846d03ca18b4066848d00462cac5be819d051e26044b188cb129608c4397448d966a28f41418537091a1e7a316c46d02cf10ec05d81668c57236c4b38989045e1c8230ac1310ec914d62a38615058f0e6c4bd41c7838e2542157c2c70a6a0aba314c02d00561f42313c76b0f2615043c4418b836e062a311c7890e9609c437a45818b0224920e3ca33125e071c40b4145923a05144c2462196fa12ca30ec087003e2cca1bdc61d028a0dea30ec8e9029620ea207c22f081d1316262883682e71fec0b987c6828f215c46581471229127e21b85f884b7096c13f82770d41096e35d82730eb904ce3dd87b90eba1cfc07d825a806700cc3af8681052e1c52059c09901650236099812b115101ee046807a8893112425142b185c20b6c1584327893e284c1f883f30dc1099613283268ba71d342a08746880318744cf41c9839207c43ce8661080225ea2c2c79d0cc209f437c440187321d921d0c24b0cd21acc13c8700873f0e7c2e9869f04fe1d5a1cfc6550c7e09d433441a789be11fa023c1a7008d07261d0899f073e0722193c32713310e860e4861d073f12cc191819884cb0e7c132891c873f0e7c1d089928393151c4bd81c903e31e74355827f0cc107262a3897b0a8e2664490899f01ca0e8c4ca8405080225744ce81ab05ae07240548830839300ac0e4812f0b0a07c230fc2b912e91876492839f1335186621a87968c2b1d3c5d5879c8c231e043c6879f0f3a19b45fc460d8f3a1d3c13886f8823b04743ae4151907a054445b460b8742261a303c8ad106a04a449241f5885e290a071c20501c504760fa87c0822f045c43e87fb023a238208bc60710de045c3eb4607825204543f44387870e180e1c483930ec517ee52a84a48bf307042a445f785ce0b9420344438ea61c343768443134d17d638d823b0de517ce11d832a83eb27a439f414390ba050c47641f383e607d403145ef838614c22f4c3971519123624686df0eca19843b986d10df21aac3cb82e9135d17960b5825f02c9178e146871a8bc326f44dc84968bbf03d42a445af86061dca2d2c99f132e0e84492459d9242235c0a3885c8af321640e881d710890b460de8b2e801b00345bc85a4829b0534168859c85f72f5449242f996d6243208dca870235053607a814c81ab15e429f407981aa01e217bc43d16ad0bd62d782a482672434490813910f904c6098899510620bdc4c64131826220b417a882e82630be417d898a823f0cec0b641198bbe047c098887b023221b2098c133024e21a208fc5df026204ac08f45df8bbe21dc099889a8bbf04c4485811511cd16362ef858d11c2048443e458d8b1a04b443745df91da22a408a892082372b1c0cf82050445014e029811b0bbe1f8c09b88688bbf049409087ca8ba317444904141828224922acc0a314ad0506478814111b509b62ac826c871b1b3c1c686d88bbb018412645db9802248a01ac0351221171e2e380f11395171e4e58a530451167e471859f0b8e21c22ecc12f02561f6a2ebc8ef1156047441945d384e609dc359454d8d321acc34f83470d350e1e1c3876a826304e4099812111b9046e2a68053023604c43e445c782521faa2d7cb1503c5151e27385ae80a7151c5bf405180a6) (ReplayFast.packedGroup 6 0x47413780c900ee065401b40778f161e243a58437024500de008811d019201dc05f877b07e227342b8876b0a0e00da05fc44b151a156c19889cd0946178c3a44077802202fc03b811d01921ebc21b8192806f00dc1824193864610ec008877d08ae010c3b689c306c20a3a08ec0c9032a01dc14d8011161202fe0c980bf0efe1e24161811c817f02fc3bd8bd10f2502fe21b8a8d14d6156c05f8770832708643ca40778192065403b819304b31e2c3c487850aea2a3210cc3e7023a1eba0c9c0110192065419a821903262a342b1855b0a720cc4193877d0e561b6c10987a884330864224856d096a2a343bd825b0db108663be87af0f522a3415c8218832b0e541cb876a80ef01dc140826f054a00344b7407780ee065210cc5630ab6141c1988aab0efa1b6c1fa83050ed906563c58789156a0faa0c9c3e30f5d033612e8a3c80ef004406480cd032606541f3827d00ed0656008811d032a1eba0c9c79504321e4a066c457020e2c1c51e4011819200440c980cd0de9064e1c28a4904b103360c9828d00220a141d086ff0e021ba434d83df155e111421783ad0dda109410081c1019a15244da86f6875b1ba44fc8b290dda1af4166c2770a5e286c55742c7863e0eb2008c28d019200443c386a70f121c741cb81fb04760fa43c1401187420a1406482c70326032414683a1050a0f7c191838306fe03d41c2897f082a2d341668011140210142c4401180221eac39486d90be61e9a008c1fd086e17e4008441582c2104e1fd830c87bf064c0648bc1058f0f4c16343bb88661292166c7550eae0d8c219844314aa2a32093c4330f261c7c2fd8126851b2cd40c94259872e0e2c384421988962a3421b855b15fe0cc45f286ce83270964064819304320b342a3839b0f121dfc37a87610d4e0a1421b841300e20a1c1ba881f15be1d2a13cc2950e3d064e06482590432064a03acb5d156601d20c9c547074209e40c983a10a8e0a3431387570d66147420a81fd07bd0a36225843715fe1d341468a9483270e84142854707360eec23386f703261bc21ddc54707361e4c3b586270d6601c428d881f07760a1c56f4467889610dc2d68aff0ec62a54038828715be207a1f0c26f0dda09dc38042798dee1bc40c98700843308645dd80f5020e09e2166c2c307c109e63c486f50e96188c21b81fd0a92070435342198a4e2eec07a8107158a0a041cf882104321a8c378876b0e8e07f424f4219873e264403886b30d3610dc0fe82cd0431096612c878b0f2a1ad438182790f5e10dc4d6876c84b3032435a870304f20a143d78163072e1d644f181fd0382156c4df851f04b1106e42888c712be254c0038944883300fc022831087cf0f9c3d744178d361ac411d869c882320545a388fe8817014c12f87d287e70ebc1f7852087db1bdc38f823b0f210fae38e89f70d990f9e13e8702867b0cf416543e5886e1bfa1f1c6d9052a1ca2177c505096a2fba161c27d0de906563c4877b05de0fc45e9876a80ef1e243bd831f139a0bbc1f88076823b0e440ca877d0e0604743c54195832a1bcc161876e82c7041c5838b58824f2abc546870680ef049c52c407580ea01dc033801b00ae058a1f0c70504f21ae2108c1c1039a136c28989bf0abd04ce175821104e604ca093c56d024e14521efc1c1175904ce205813286f310941a14377838212e40e640bb81d202ea19ac44b089e1ea2146c28d0e3d04ce20b8411083204cc1bc425b8e5211a43d34257979a275c557419587221782091cbe10e3903362ad85130ac2122c18f839107c5032633080518f3a07c43c08051019a11543cd842f01922f040ca855b0a26158c0918bc10e421e343cc831f04ae1b4450280f513ce1d9212bc53916aa1e5a064c0cd00a211543cd842f0246032424587210e9e1e343cc8781032a080449840c9819a014422a879b085e1094064837f070a125c2ad89bf084a0e0c07a874f0e4214cc3688255959a0fec50040c9819a014422a879b0246122c3a787990f021dcc39083ed040203243cb4051819a27e402880cd0aa610bc2578b29050e03be3a7878d0bde1b42028c0cd024601445e08b290aa612bc0778255087a0c8c5dd81610b460c4212ac42f0e9e1e643b986d1075e126c3b240ef8246096c07741238f3a033422d89f9024501560fd80548247033459a879b085e096c24a80cd166a1e6c22d825b0246095425782871652156c3a789bf0a260cd407d83910af6095a12acb4d050e10f4217832309fe2eec52481f901ea0e1424b855b137e09543a74123819a096c59a81230f3506562a38496824710bc066845b16522d3414384950ac2156c4df812306ee065437743778b160152091c71502461b0a08ec31f023a26821bac4950ab6144c07d839106ee0dd41f3841b0a910cd6371852f0e750a462138482819b0334330411d8a362e62066c79f023a033416c82030a8e07c41488b5f01ea1e743c0878d07be2502148c6d107e60a42066c11d05b20a1406642c3872210dc535419582461afa099c49107c9048e29785450dd504763a781230c6e1f043dc8051023a1cfc3cd828d02660b0c19a81950f7e27cc2b689b317461aea19ac323023a1e6c21d873f0f8218dc028860d051e1efc1f584fb0d750b0e39f82010f82112c372825b1581048e091879e832b247c5be819506690a3e48f8b7d07ae)))) (q (q (q (ReplayFast.packedGroup 6 0xa7c2558b4d17162f040cf8bc701920e6c2a38379033a01fc1bd838f008e0b2c1ca87190ece06444a7439580e21aa451286b08597209c40881d11015011e16587610932158c0238785037e0fcc3bf438f8dae1b343648a250d9d01fe1bc8b71120601fa1bcc9db01060de21bdcbc117160a7c255837b033d01fe5e0829f095a0e6c5c580c9095610141bc826500fe01840fb437b8cb2197432f8a250ccd067e0cf866886f30a7c25684050619067e5e08bc70736151c1bc8830833b067c0ce8025162e018419f8b1904c90de63b580710d650dde1f0864486e72fcc4f88569040a296a1aaca751562027622e809c866b0cd41aa8a8884a7094c24a40fb871e03ea1b7c37d02190d9623a8b2e86af0d240644351816e054c53a434d8466259a1a5c0070c890cf62268bb6814f029c57443398b620a5c1458758866b02742a5432d80822532193c45908760c8421540b38a3612dc286857d074e0e940598350837b10bc57d4141837a0502093c5f7024d0c7615c859085ff10f459142f5941a1902179c2fb0c7904be097897485df0c841ab41bd94ae0bea00fcb73003d013e32d865d08d21992007c04f122606f400742e585261caa13cc52b0c9104ce509844b0ce103ee07d8132845709e4367401f803e00940bd40f781ee08ac33f42e38cce195453d864885bf0ac425142dd85ae2d02169c67304fe1a4a165c6a704fe1e22164c0c513f622da162c4c510f90b0e42d891c805f00bc49742bd8366002a0a7c2bd06f623840a7883c857b0dec48a42b18c7a0a5c3244219843220a214dc37d152d0a462118290851f0bd40f2428d8d2609f433a400f801e244a05cc0b90739011e35b85ac805f00bc02340af815e0b94240427384ea134a108c273042109be05b84e884d32b1c2e2819681ef03e407b874c812f1a4434583630d0d00f601e8039012e16841d188d084bb0b8c58c840684b703c42ee42578cfa0d8c33c42338cea1a4411d8676845703ec344412787ba101a088c41f06f1003e088804f04660b7c00741138226049a10cc8a50252245210ac2570de107fe3d5870104761ca2003c285000e0e844bf4135912e206c0948906806b00d42ec87ff026a22020ecc57912b624f40ec884c82bb09cc1bb4119915204d4418401182322a0a003c15d000e004417984b282bb004410a821903fe04440ae8412843308541cd8101020e00440ff8459043208ac51e42598f362c7437c411f88221f3c08f422b962a247a10ac0110a7e0e6a08fc11f11fd07fe00384b2838b25f44998973038a0eca089c1d10225075e4a1895103a6213a0adc1ff12f105664048889025223ca096c027065a0af208cc41f08420d6a016c02d005e2212077c119116503960f28ac681c303bc48440dd81ba21dc070890881bb039406e8898823f0dcc43a411990ca04a43ef411383ae20fa077c89902522072003c011000e26dc008800701de117425784150a7d03be008800706522e2c22e84af01de057c08084fd157a0b7419c834b127e2c5416283f7078903be29f8010800f0e6c0088b8b07c22cd422e84af170603bc0088321048e0a0409f81130232057c0b084cd1442067c27389450b7604b442888c7167e001c4aa4113827e2c5c0ad815906b628842738b05033a106a077c011064211742578287048e0a045c1811f02be008c26684fd06b60b741628113085a08ac07786ed0dee1af42f78700825b257c47f812d111d03be13780ef07a6257c10a889a81df03bc3ce411f80220c84140845d095e04640ac811f06b50236046897a84af1da411d8718848b0b4c1b242198576246c119419586460d02097c979069a2322093c937108d02fe02c8244806f01246054011817e1bd405f87010192049c1cb80bf025e1bf415c8195017e00dc00880c917820a04376827712ea16dc21882cb059225e402d805f056205f40ffc97707462432097c0c9024e0e5c05f8037025e065637b8bcf0a36159453786fa825f116c5e08b29169a1bb437486bd050e09dc0e1852f07ea128427b836f0de1049e00886f3017f004401b80bf0ede03243c48397086e09f40938787155e15842ad852d0a2604bc3bf84c113422f1407a831d0e960a7c13484230e3a12941b0839b068104be05f8789024e1e1c13e803717820a040ca871c824f2cd401b40bf817e03240978037024e0a041378b350f561ca40cac24704762582093cbc10f26048c28b850b0a5a05dc3d5843303fe13943f287a7056e0f2c1e140bf806e04bc06485e90ab6049c1408b35137e09f421b824712c202fc1b1823b13861c6205fc27d0eaa1c9c3b4852f017e1b5c5c787a4824f04bc06485e90ab6144c5e7827d072e00dc14f8bc109561e441b18126825f00443bd8011019200dc2f485610a5a10dc59a87790bea28d201bc0370dea00dc3808011019200dc1cb87030de61bc44e685710ada15cc28184b5096e0bfc24c812f0751064e18a8ae682470e2c5154037806e004406487ad02461dbc3c48787072e0b0c12b4123806e1eb400880c902461dec3d589cd08660d8c2b7852d094a1ca2091c397086e2a342b0855b0a5a0cc44e6877906c6129438d40bf85de155201bc011019200dc0ca8259017e04742b8856d0a0e12d4546877b0f4e15543b5411d942627343bb40bf84b21df43d787a9151a158c28385550ed901de2db833c806f) (ReplayFast.packedGroup 6 0x324345411b804a062208cc68b0d120e24349410b8f3e0a5c39040ff87720a1207dc65b05721992001c00315e103ae5448ad081b304644bd40c795ee2a2448e4081809a02040d183c103c5030e2178363138502be09c82f8811f260c3058914808b09fc24a40038582000a00fc0450d05005e00b801e8117005c057407b802e069a031c01703e5015600b8206809b005c26f404b802e0c92024c01702f5009e00b8026808f005c031404588c61a2c54585610a5a0eec04b83210d162a2c2b0852d16a20f2c11d83930d1a293c347845f1522063c219804506c20eec5338550808b07ec3458683088e2a2c2b084ed046a030c1ad4041930a0e8c4c1403f920208bc45b40378ca60e243264019947a0e6a00bc0370c2e006400b804700aa00fc086860916ca0a1c3028aa90bf900fe20c803f070a292201fc04d0092010418d8055008e012c30b8045007e01ec04584b30605022e07a85870b3218940838b65085e17c4143843913f901ee020858704f6022c02a804516fa17fc2fe86010326183a020c0470092059c2c38019002e04fc085803f008205cc162812b0252097c58640558096186a023c03f0082011c02a404b809601240be807b0b2a161c30b8bf5065a01ec0458397166a00fc02085b30b72184c2f685d5059a16f2045c0510d1501ee01f8b3517ea0cb402082c30c2618241b1860080ab05342ca4047808200fc0b24043849a0f42001c56905ce27c40d9845f00860c8451080eb00c6000c1878b5b01020dc2001c321144203ac2b4845f00860b9c4f881b30632018a000c0030002067a009c541091e0bac0df89d28003000c00080b30026011c5948425070603d43b586b302ba19a2023c00300021dac05986b30db2031c334401380060004359876b0f26084433440038166011c009820100aa023c2178255023612bc143807b0116151c13986990d461aa42a681c30005022e0598201008e03fc045837680f7004c0598201011e10bc08d84af050e095459a804701b20c8c07d807a81b3046c257828704aa02cc009808f085e01541008b35008e151c1c7827303860ddc06c86a2823709540598013011e10bc1008b35008e109422e807b051203ee1cf825281b3000c354408f8002004c59a87690d622b0c13a81c10932158c26e81cd0ccd015659a879b002610bc02a8b830191015605982010da21aac144837a8027011c000874705060e7c5e38991104a0ff44064001966a011c0008a77095e2d3421f805500261d543a7874b05961d4c1b181bd079a1d42009c055000212bc2128a77166a02cc00987690d621e1c561879b04ea07042e784990f22156c1c189bf13c1004e02a800103d210bc2c480b30402015400084af084a29dc0238b3500f6004c144825280f7138c34c838f0382177c1c1405580022d3453b8b3503d202cc3ce87ab0f121e9c1b180550b121b6202ac3ef03220ef43d14001808e0e7c0004013808e0e7a001c42f0166111c21e8a8b0ac60b1c1f986a70d5e1174552832106e500061508287008e2cd405980010db21b5c36286c90d3210bc10081c1168a0e14524838c80030a841438047166a000400980031776292407a8661070a1e6c0fa874e8027011c05986b30ed60e541418bc70cd21e9c00380710322046c404400380022cd405980030a5e287c2b380130d462a2c3584013816614bc50f856709ee14e41008287166a0e545dd8a4902c20e14188827303aa0adc20484c680070004023869f03da06fc0f580030e96022c0ce4003808e1d1c59a875515161584296856309c2156c21780b3088e17ac2f3848b050e04fc18083630fca11ac11e8003072a1d4a001c3af07de06441e7853d03b612fc1768b308003011c059800100060e1c00984990ab6144c4df812c80271d5c3b587930a5e288c2a0400386ae000602380b300021e742a989a50ab626fc297874e80030a841438047166a02cc1c3800108b6000c24c86b30eae1eac3c481bf0642111c4f882c106be063c06184ea8007116c1508287008e2cd405985610ab626fc297874b0eaa2c4c4f8805503022a940094001870e0c5c09f80fb00021d5c3a387550ea61a7c3a682eb15160ebc1f781bf13dd000618082010a5e070c27b84f509f2287c270853909da12dc2b381d508a20fbc50a8191065608dc0d683bf03b6036415b82cf011e000c184800104ee13bc189807b041e08fc23283aa84ef14bc50f8567093207fa0eac7a7155e1e9207dc387000e0e6c141811b128a06440ea87530d5e1e3c07d8766825b14bc2e9410588b60f22059c7290166095436040ff9706190404580068167011c0598a77050e09dc08280ff000e1c7c5248385068e190a07fc71f01171174552820506422fc453b8a49172a03fc19b808a820b11741908bf114ee1c4c5dd81050202057c323812d000e081455242778e1a29dc1438b3503861c9c21783788167011c13b8721073a0e2459a804707521c9c38e842f155e11141b1856506ea02ca1d4c7110b9e1c3a1cecb350e42011c1ce871f14920e1413b83a90e4d09de38682770c910ea62178aaf0ac214b4392871d0fca0f34391439d8e3e0e565a68a6d082a2eea1bdc27504a50dde54e837704a50de629886488597011c3ab8385072e0b2a163c389058d0b2e1c48a490cad067e0238756833b001c32a407f8dea1c7411d8786808f)) (q (ReplayFast.packedGroup 6 0xe0a017c4b108de11ec0c18b2d01da00640e4402588de083451e401d84da2f241fd84b108de11dc23d847908c60a94006896b12e225b41fe8951013600741068b0f120a0cbc05d88c50072036c15a818b005e25a200ecbc9017e009400e8073056a06340e340a7828218f2050c12110e204dc3f5406397760e6a02ac069158a2aec02a405b80ae016c143800d00c62e7a024c17112190086010801b017a012204bc44f0639024e1c880f9148a15f2046c39f0195022608981d6810f02240ae4081800e16fa03dc0570985019621e821b0855016605e836f0771013e14c82e4806b11ec4e5402b835600ac04982dd00c900c62ae8a6880231b6c4f986d5155a128c4ff86d708961b2c52086cc800b00140188203000a0044203830b13962cbc00280110406101c02788fd0406099c01a85a7000a004447e820304ce016420383d7166a07242c082a9003207c423980f301021e643c0877315a6187a02cc40707ae0f640b0815f061a122407b404f88fa272a01ac203064d00c64bf858103e1004610189cb021200445c2803116e20932018c56b0023080c13388fd000a013c10189cb006202842c08011009e00142c0820304521fd433080a70069013e02782031396042421e832106ca10aa027c04f0406272c01880a1167e04ac179404f80b2028410182291396042400287f502d2029c597891f006a0c3402740598406272c00285810192160401880a100230bec34540058406004400282670087041c1cd4011816a0014021807b010e01640088203087a099c05c82fb0146187452b88fd07f20e6c19181df078e0352002c059008600140e44087808601ec259404384062e140088043010e2f0405c805911fa129c549855905f6025a043c043010e129c47e4087971a01641018b850022001405c8a930ab20e6c200868b0a8e167202cc07b04060892021c3fb09510046101843d029a021c02c80110085021e07383ff0406099c47e801100f6001415484c3010e078c08c808d05fd039e101826711fa0044002815f06b20b6c1e885a9008d025e04b897e808701ec02140898112210c0e8884a802304441018267000a039c083839b0021039e0738bca8223080c13388fd00620f42073c20304ce017403d80050fea0bfc04689cb01d2021c1ff81e2810f01ac0438358811b05fc0c4407b80f6090c1e8407b80f609041e8404f809e1922045c08d01161dec3b7877d0ee2039c3ba408b81161dfc3c589eb0f11022e04581110db61ebc28c8794822304742b684b50236044436786d309ae1b6208dc71f0e46135c3944111852a11a43d3878f0f4210d419e408d8e421e7c36887990ee611a43c0407b966a001403d89cf0392073c00282030032044408d8b1880f7058c59a8005087a023402382e107f6044403d408d815a0e6c0e4408b8d321a7435a86a508d21aba002c203011a272c11480f1011606dc002812d08f626c447e81e30ad60aa2096c2030b8d04660d881af0445023647e87f504062ce4549810702c2272c114808b02d20e6c2a3808c821306ec2ab40f78b02032206ac4610855032e141897e818309e433540b5816a1a1c00a8689003e0304349809702cd02d600a8689003e035431e80c10642116434980b50bc22824065868481ab007c34880c1002a1a2406a868717f21a4a06ac01f0d22030424e80150d121a4c21789a901ee042425980d482131a4c31e801f002a1a2410b868f05a60cea06ac2470699032e5208a130d1d030631e80150d120e2c345401f8d2a1a4c00a811901821a1c190845d14ee282c14384b10d2210bc00f83b9154a19fc0fc82730ce5007e0608687141612c400f869081832cd434880150d122894341409785a618f200ac01501822cd404b40c18d261a0c345863d0d0a03043488a8b0ac6140c5088672803f19dc00f8674816b18f405a80ca81832cd400a40b58772170a00ac6930d06005434a80b50d1612cc1c9816f0d0e035431e883500e219ca05ac0150d221a5434283b50d15005634a869301821a143458683016a1a1c00a82b3057502d605a89cc802b0ba418a839305fa0052060c6830182072c34340c18d2a1a2c22580c10d1e115c5be891f147a0afc0c080150ab60cc425182870cee0ce4105802702122e02060c6950d16284c05ac56d096a005600a868c813303b409640978d221a4c5248bbb0d0605e431e868b070a03d454585610ab626fc04b868701aa29dc22e82870b92026433f80b505ee091c08f40b584720f4411940998a8619ca04bc6830d2210bc345852d0fca11141a4809708d606b428585930b1e2a2c4e185650d0a12dc5dd83a7074a05e431e82f10626026416a84bd09760c3418484c90996019c15b834f06a602d420780c1047608c403c88a715ae295c10c81df111505be1918349012e1a2c348842f088a164c2c7849d0966148c1d383a502de0c4c0ba852d0fca11ac17883cb05aa06b420384d507062cfc30341758ac2124a092c43d090a115c0054121824a04843ed417381b2227409b8820825b001c096408d811a25744a78b2710b905a63fa8ac6829f05a40a7868a8083010448a404f8cd6013c320416788960c7c532894082cb05540bc415d929625640e9885681fb102c2dd40f781ee03f2065c00705190276065809d01a105361908b96819f12cc257845d019d04b605f81748253) (ReplayFast.packedGroup 6 0x19c095403385020114136890d009200dc05a8171147201bc019860d050212c44bf406f8e9e18340248037016a020c1408179121a01e40fe8ba905161c82019c037009218340378437016a01fc0fe8033175101fe05a875f086e2d4c38a406f816a1bbc279870a8093009432a86450cd209c41408247005e2582022c179006f001c1a58655004201145c18641006e1922022c0070cd219541a5866b0afe192201bc06f0cd100be03f85bf04b204fc0bc81ff0102021401783230706092c0248037050100be09f817904b202041f68bd7005e0114087408584b205c409f817903fe0e5c042839b1241021619081ff01060e0c07a8215148e1594268824b027a105a040c081046616fc12c84b302f2153a041c42f07c901fe0408232808b08cc12c80150b7e05e4257804904be2f5a017c1ff00fe00bc37f86e9010208cc12c838906c60edc2df402f83fe09f42df40118da201140bb86d90c82001c1cb8203005e156c1988011050e1a6413f8083064e1b32017c6d10db219040178698810701140bb86db0db2059c58486ce80130e240044045808a01d436d4045808a0a1c58480830db21b5c217822b135203d45c040458c821b6424e86d70d3210bc02289d70021020e32086cf07221b6203cc34b0b35003e194845906d22f741dc80bf001d01de4868853029625ba030c45508ba018203ac01513f101c64ed808307fe0c32036c47d05a100fe0988b86807703fc1414037802a097c257402180421972018c14312410086010808d006218f433486550962199c217863f143a1922015c3fb005500c601880010caa124432d86490cb20ba45668a6d0c8219940e183f504260ebc12440318cd2198425886670002196c0618658804b023425880218cd6007e1cf86550c922ebc31f401b9532005622e8015025204fc00a845d084e107c0bc801f0042027406989fb00ae006c5b38085029d008600a801f00761c84062813f02f2198446588b7029620e403387e10d5601c43b2401f8076005439080c508b61e6409f8179003e1174253829d0da206440108bb1028223044e488d28043169c03180ea803f115400a879b0076007c3ce8a250ec9007e00a845b0f32115400a879b087e10943c6879d06fe0e141cc81bc802b00ec22d8015003e009401880210c7a193c5e08001006e193404b864a8043007c012802117820f4c1cd89988043005400f8025004100c609f8020804b005434e803b08aa11741b186510e8a09fc1cb84990ab6159428984d1004a1cf45e0825708aa1d1413f8425070603d409e872c804b0d8c3a28397024615f439880f90166095a010c64902f22a1433b401f802a1a7422a803b003e008433b87270c920e5c0188ab68043005400f83610076116c5e080010c061c9438f80970e35007e3948015807600541b1803f08aa117424e8021072e007c5e0829f000201d41cd89990736096c56b8a3f083a023c08b896501be08bc46b4021807600541b1803f08b611740108bc10002180c1cd89990b6e03ec4c7402188b6115422e863d00f2031412d80611512236c46184a70b7e232c116800b117d007e1b18179003e05c40634015804a00541c2803f007611543588ab70ab6144c0108bc100021e445e787788043009401f84550d6209fc010803b08ba05e4348806d02e2024c4928791094e2d8200ac021007e00ec22a8025002a1e4450c8768802b00ec22e842517820e0400a817900d9009622a8666804300fc22a842f0cce00ec22e849d014200840bc8088804300fc22a802101420e5c253809b0076116c22e8425083e00044c38077014a235c012822f04b62592052c0df0681028601084a71405008604d803f085e115421b86ff08ba2834256829f02f210042d2800515ae2a24054825f0042029a04dc42507360e0c01f842f08aa0e6c5e081790076117424e8667011301b400f403f8076116c22a845d0112129c01f8bc10002026c1b1839b0a8e26642db8187131d026e0008bc10076116c22a87c30f7a1edc12787b4807f05e451c89150f560d8c48e825b151200fa044c4ad053e05e451c892480f3117420f863d018a266c46a84a706aa27ec0a288ea80db05c4164403b807611743c0403b8076117422a87870d4e10bc213806d0d9a2e1413584950aca13442b1850316ce03d432e8761142204f43b78255016901b601d845d08aa1e1c217845b0f0a1c74036826b092a158c29c8b550f0501b622e803b00da109c253826280db1a9c4bf827f0cb900ee22e8788805f0e5c55b402d890a007423f402591ae29f44cc40218142175a00ec025003a0904107846f08ee11ec23c846306460ee410e8065073e00b406e834317762d7425882ab0396188405d85ab025e00ec32e876101ae0384077815905ae00841b385110a1e01b426480790fa100ae141839f02b500960bc847908de0074012816304820ff409f847b06462c3c1c1820515aa05540a9815703ca02940cb839f011200ac258800c80572314427881712da25c40158950804b0c8c032401d88de009400e80cd004a0074237847708f62d8414d8194804b0a0400e4021834a068449a401d817e00740108ac516d1008605f83fb08f62b5409586610742056a00ec46f003a11dc010401d8136009400e83fd15ba07840c681b1033600ba04dc3fd09620a9c012801d031a00bc214828f02c2))) (q (q (ReplayFast.packedGroup 6 0x84101825f006a00840048001020e0e6c00080090042097c00580750391000621e800b001200840078001002a2bbc45180bd0736009c0358005095d002e0108c0900120084008800b015605940bc8b17000e07dc10182271362079a005c00b001a0046009800b0042002404c80ed007e05e421e82030162005c53f8029120607940088453010d004e0568ad507fe002c006c009004205940bc8b1703ca001c134801280170ff40048021001605e4003815513b20044101822701ca021a005c1790012026421e803f00ea002c00f84b280170d0419f82ad159d00260108b5d05060024011800b05060e7c00c839b003a25fa005c019001a002c012829108061362012c07f0065002e00c800d005a00bc0188051004a002c01b8039009a00ac24340398146016c0204037805a003401780310016008401285b48017002c0108161006d002e00c803300160f6c0d784d9044d002e00c803300160f5c092403783c60a92018c019006610f422c8bd907ee120a017c00d005a0094010835118120594481817d027e00640198283139613641eb82bd00b6027a006c02d05060032016c179001d00360108b5d027e04ac010802500320da410f8033181205945828b1703ca09a40064025803200cc02e824300c9008e59a80198066008400c802300f2109c141822480330064011c4b301190066000839b004200040118024801f003c1538019001e02d4024806700590066010800f04de0064016c50904310066153800f805e00b42598021016a006402484c313f6015c562800f02550066010806b005a12cc1fb8031159202dc52889fb09b22b84086845900320dfa018c067005e02d4018810b043100c60108067016a00bc01684b310f20e6c00e809508760df41fd83fd01220fdc0358171030a23d4018846d00b200ec1d0890c806305c447d80410686245c02782ab007a07ba017c02104be04ac5ae8020800b008412f8287016a03f4002806900f601ca016c021005a097c017402d816a0c1c0338606804b00cc010828300aa16ea010c02100c605b2010cab30411007e00e839a80270764008400f84c20c9a004c0d902e604e409d87d6800b01bc16240038cd2003c0bc80030012001404080f50cc202d42e6839b12422fb432e852508960b7a002c00f00120084001801302f209ac24e824b04060014259801d1395004e00780090006007c012855b0662004a012c6610a02196200fc009001e000c330801f05be15bc2b6850b096a1254280842d081a10bc3b0866f16fa0f5c22b82b70aee00b2009c13305bd003e004865d00061984007865f15fe10d4331400f80120b6401040098012197c0098667004a116421d8369001e0fdc01640138012197c3308003093a118c21784b300ee0b8c10b86650cb21f9c1ae82b08013000c3248013089a0022009c9df0cb1002633080130062000c24e800917be0304038865a8063000c5a7801f05be149407a8052803f000c22686488027007c001c65900260094333866b0002197c2a38033087a008432a866105d62a2c2b1855b0a0e144c50b80b5170619040e183f30642199400181050cb60adc1fa8304802700c433580370cca000432f86610cb200e432e853b0a361594545863f0cce004c25882f4807319ac00a82510b2e2a9201bc031042e19ac00086590cc214ec28d856515162cd433340318cd600042a3828507360e844bd402f92fe00141d04017836a0c2c2034001805e115422e845b0062129c00b82a1000200dc0308ad7083a07dc093403786460e0c018802f094e005c22e80150042055c07b8b3d0c0d005e0178031094e117400a80370072034415180b50066005c02981790b920e7c17c8bdb03ba09741ea4039806e00bc00a841f0646017c00b82b5068500de017803108ba005422a842704b600cc02985c9139500c65dd802f002a11740108039006205e41cf8044806300e42568031005e11542138101006e033c07489ca806f00bc2138455002a11740188039044a008401b816a807300bc00a8282806300bc00a8032805f00e42578b3500662f040188c03048e00bc1d0896080730c8c1c180790071019614185ca80730c8c1dc843d085607e401c8345070a0d0c59a84af050e01b45cd80f500ca0a0c5ae85cb073e088408f80ef103226c40dc8b7702b2035c11887230762020c1e6872481071c5c52e874480db19543338669085e09cc31f406580720c8c21e83b900ca08741a180f107062cd40368abb164a2b141cf81c480730c8c1c1803907ee12a201cc3230556020c1dc84a907f600e4010408395e60cdc4db403980f200e4524833705dd01e60bc8157095d00e6191803b07720e7c5ae83fd012212bc52485a7066e18a406e80ef01ae170409a802b01c204bc01c81ab0489014e5dd839b006200cc21e807900a60d04541844081032eec018802100a600cc21e839b150501fe14189ca80a700c4019843d066a01e2018c079006201fc19a40318062019c0bc806300a6198413283fb080100c65dd839b006101fe211843d050a099a018cbbb02f202d42a3803080f32eec05a81790736151c2e8400d801a027a00dc247005e001c05a8901147201e40b8827d12c2006c4b18c0311ca0454448401b8e420a4c14b86d100361eb203bc247005e259a037c0af0b3901260a3814902a1011605a8077006f) (ReplayFast.packedGroup 2 0x341dc800500160084083810304060fec0258011123e2b74563839b04ca11ec11340118012000400583fb01920084083801107360992008c00900420004081800d0772012c0058075000a0fec083843d06da0dac199847b055e038c0d48047061201f4045400d884a11b40cc80090002010c01040058012)) (q (ReplayFast.packedGroup 1 0x1c59a800e80030024000800500ea12cc0068008800b00040048005001b0084083839b001200840838547133d00161fe800904060c9c00080090192) (ReplayFast.packedGroup 0 0x60014005800100360022002c00b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15935 : (runProg 6 (evenMask 217) (s15935,get4 s15935 0) p15935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h106 h111 h112 h118 h119 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15935 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6795,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u57 Z1248 57),(R u120 Z2902 120),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z317,(R (R Z7081 u64 64) u74 74),Z317,Z317⟩,(R (R (R Z1549 u78 78) u96 96) u126 126),Z3100,(R Z4972 u112 112)⟩,⟨⟨Z638,(R (R Z7441 u47 47) u111 111),Z638,Z638⟩,Z1977,Z3647,(R (R (R Z5350 u32 32) u96 96) u126 126)⟩,⟨⟨(R u65 Z851 65),(R (R Z7779 u47 47) u111 111),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2344 u111 111) u125 125),(R Z3994 u78 78),(R (R (R Z5618 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z6845 u47 47) u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1335 u74 74),(R u121 Z2933 121),Z4534⟩,⟨⟨(R u68 Z366 68),(R (R Z7136 u64 64) u74 74),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1599,(R Z3233 u64 64),(R (R Z5108 u86 86) u112 112)⟩,⟨⟨Z659,(R (R Z7483 u47 47) u111 111),Z659,Z659⟩,(R u121 (R u106 Z2112 106) 121),Z3758,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩,⟨(R u4 Z973 4),Z2469,(R Z4126 u86 86),(R (R (R Z5638 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6967,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1435,(R u57 Z3000 57),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z464 u42 42),(R Z7226 u64 64),(R Z464 u42 42),(R Z464 u42 42)⟩,Z1808,Z3355,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩,⟨⟨Z706,Z7586,Z706,Z706⟩,(R u106 (R Z2185 u74 74) 106),Z3806,(R (R Z5493 u91 91) u112 112)⟩,⟨(R u53 Z1032 53),Z2649,(R Z4254 u91 91),(R (R Z5852 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7038 u74 74),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1479,(R Z3050 u91 91),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112)⟩,⟨⟨(R u4 Z561 4),(R (R Z7304 u47 47) u111 111),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1857 68),Z3540,Z5263⟩,⟨⟨Z745,(R (R Z7694 u47 47) u111 111),Z745,Z745⟩,Z2242,Z3876,(R (R (R Z5589 u32 32) u96 96) u102 102)⟩,⟨(R (R Z1177 u85 85) u119 119),(R u53 Z2729 53),(R (R Z4346 u91 91) u114 114),(R (R Z6761 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6808,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u121 Z1279 121),(R u57 Z2914 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨Z334,(R Z7097 u74 74),Z334,Z334⟩,Z1564,Z3104,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨Z645,Z7448,Z645,Z645⟩,(R (R (R Z2024 u101 101) u111 111) u119 119),Z3691,(R Z5395 u126 126)⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R (R Z7795 u47 47) u64 64) u111 111),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,Z2351,(R (R Z4042 u78 78) u126 126),(R (R (R Z5623 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z6853 u47 47) u111 111),Z35,Z35⟩,(R Z1339 u74 74),(R u121 Z2944 121),Z4590⟩,⟨⟨(R u68 Z373 68),(R (R (R Z7167 u47 47) u74 74) u111 111),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1604 u91 91) u96 96),(R (R (R Z3258 u111 111) u119 119) u125 125),(R (R (R Z5119 u32 32) u86 86) u96 96)⟩,⟨⟨Z663,(R (R Z7509 u47 47) u111 111),Z663,Z663⟩,(R u121 Z2121 121),Z3775,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126)⟩,⟨(R u4 Z987 4),(R (R Z2478 u47 47) u64 64),(R Z4146 u86 86),(R (R Z5646 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z6978,(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1443 u91 91) u96 96),(R u57 Z3010 57),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨⟨Z517,(R (R Z7254 u47 47) u111 111),Z517,Z517⟩,Z1816,Z3413,(R (R (R Z5235 u32 32) u96 96) u102 102)⟩,⟨⟨Z711,Z7601,Z711,Z711⟩,Z2189,Z3833,(R (R Z5510 u32 32) u96 96)⟩,⟨Z1090,(R (R Z2665 u113 113) u119 119),Z4282,(R Z6732 u74 74)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z7053 u74 74),(R u65 Z206 65),(R u65 Z206 65)⟩,(R (R Z1499 u85 85) u125 125),(R Z3074 u64 64),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126)⟩,⟨⟨(R u68 Z580 68),(R (R Z7367 u47 47) u111 111),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u53 Z1874 53),Z3568,(R (R (R Z5314 u32 32) u91 91) u96 96)⟩,⟨⟨(R Z755 u111 111),Z7733,(R Z755 u111 111),(R Z755 u111 111)⟩,(R u106 Z2271 106),Z3880,(R (R (R Z5595 u32 32) u96 96) u102 102)⟩,⟨Z1182,(R (R u53 Z2736 53) u54 54),(R (R Z4370 u32 32) u96 96),(R (R Z6776 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1299,(R u57 Z2920 57),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z7125 u47 47) u74 74) u111 111),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1569,(R u57 (R u53 Z3123 53) 57),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R Z649 u78 78),(R Z7452 u64 64),(R Z649 u78 78),(R Z649 u78 78)⟩,(R (R (R Z2029 u101 101) u111 111) u119 119),Z3729,(R Z5422 u91 91)⟩,⟨⟨Z935,(R (R (R Z7831 u47 47) u64 64) u111 111),Z935,Z935⟩,Z2358,(R (R Z4070 u32 32) u96 96),(R (R Z5629 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z6878 u47 47) u111 111),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1349,(R u57 Z2948 57),(R Z4642 u126 126)⟩,⟨⟨(R u1 Z389 1),Z7191,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1706 u101 101) u113 113),(R u120 Z3295 120),(R (R (R Z5124 u32 32) u86 86) u96 96)⟩,⟨⟨Z667,Z7527,Z667,Z667⟩,(R u121 Z2128 121),Z3783,(R Z5461 u91 91)⟩,⟨(R u68 Z1004 68),Z2574,(R Z4170 u86 86),(R (R Z5685 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6997,(R u68 Z165 68),(R u68 Z165 68)⟩,Z1447,(R u57 Z3014 57),(R (R Z4810 u78 78) u91 91)⟩,⟨⟨(R Z544 u91 91),Z7273,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u4 Z1834 4),Z3456,(R (R (R Z5240 u32 32) u96 96) u112 112)⟩,⟨⟨Z722,Z7643,Z722,Z722⟩,(R Z2212 u47 47),Z3859,(R (R (R Z5515 u32 32) u96 96) u114 114)⟩,⟨Z1134,Z2680,(R Z4314 u91 91),(R Z6738 u74 74)⟩⟩,⟨⟨⟨Z248,(R (R Z7067 u64 64) u74 74),Z248,Z248⟩,Z1507,Z3086,(R Z4871 u78 78)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z7396 u47 47) u64 64) u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1931,Z3589,(R (R (R Z5340 u32 32) u96 96) u102 102)⟩,⟨⟨Z762,Z7739,Z762,Z762⟩,Z2295,Z3884,(R (R Z5600 u32 32) u96 96)⟩,⟨(R (R Z1208 u32 32) u56 56),(R u53 Z2820 53),Z4380,Z6782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6840,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1310,(R u57 Z2927 57),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨(R u4 Z352 4),(R Z7132 u74 74),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1573,(R (R Z3182 u54 54) u64 64),(R (R (R Z5060 u32 32) u86 86) u96 96)⟩,⟨⟨Z655,(R (R Z7476 u47 47) u111 111),Z655,Z655⟩,(R u120 Z2066 120),Z3738,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102)⟩,⟨⟨Z966,(R (R Z7843 u47 47) u111 111),Z966,Z966⟩,Z2368,Z4080,(R (R (R Z5633 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z6914 u47 47) u111 111),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1394,(R u57 Z2955 57),(R Z4702 u126 126)⟩,⟨⟨(R u65 Z427 65),Z7204,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1782,Z3341,(R (R Z5163 u86 86) u126 126)⟩,⟨⟨Z671,Z7574,Z671,Z671⟩,(R u106 Z2174 106),Z3789,(R (R Z5479 u91 91) u126 126)⟩,⟨(R u68 Z1012 68),Z2613,Z4198,(R (R Z5800 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7008 u64 64),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1472,(R u121 Z3028 121),(R (R (R (R Z4826 u32 32) u78 78) u96 96) u102 102)⟩,⟨⟨(R u4 Z554 4),(R (R Z7290 u47 47) u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1848 68),Z3503,(R (R (R Z5245 u32 32) u96 96) u126 126)⟩,⟨⟨Z737,(R (R Z7657 u47 47) u111 111),Z737,Z737⟩,(R Z2237 u111 111),Z3868,(R (R Z5520 u32 32) u96 96)⟩,⟨Z1146,(R u120 Z2709 120),(R Z4326 u91 91),(R Z6746 u74 74)⟩⟩,⟨⟨⟨Z302,(R Z7073 u74 74),Z302,Z302⟩,Z1517,Z3096,(R Z4957 u91 91)⟩,⟨⟨Z603,Z7428,Z603,Z603⟩,Z1939,Z3595,(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z7760 u47 47) u111 111),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,Z2320,(R Z3982 u78 78),(R (R Z5605 u32 32) u96 96)⟩,⟨Z1235,(R u120 (R u118 Z2897 118) 120),(R Z4398 u114 114),Z6789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6796,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1268 121),(R u120 Z2903 120),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z327,(R Z7084 u74 74),Z327,Z327⟩,(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),Z3101,(R (R (R Z4979 u32 32) u96 96) u102 102)⟩,⟨⟨Z639,Z7442,Z639,Z639⟩,Z1984,Z3675,(R (R Z5351 u32 32) u96 96)⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R Z7784 u47 47) u111 111),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,(R (R (R Z2347 u101 101) u111 111) u125 125),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R (R Z5619 u32 32) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6846,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1336,(R u121 Z2934 121),Z4542⟩,⟨⟨(R u68 Z367 68),(R Z7141 u74 74),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1600 u91 91) u96 96),(R (R Z3234 u47 47) u64 64),(R (R (R (R Z5115 u32 32) u86 86) u96 96) u102 102)⟩,⟨⟨Z660,(R Z7485 u64 64),Z660,Z660⟩,(R u121 (R u106 Z2115 106) 121),Z3759,(R (R (R (R Z5437 u32 32) u91 91) u96 96) u114 114)⟩,⟨(R u4 Z976 4),Z2472,(R (R Z4130 u86 86) u91 91),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z6968 u47 47) u111 111),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1436,(R u57 Z3001 57),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨Z493,(R (R Z7245 u47 47) u111 111),Z493,Z493⟩,Z1813,Z3357,(R (R Z5215 u91 91) u112 112)⟩,⟨⟨Z707,Z7588,Z707,Z707⟩,(R u106 (R Z2186 u74 74) 106),Z3809,(R (R Z5501 u91 91) u126 126)⟩,⟨(R u53 Z1038 53),(R (R Z2660 u113 113) u119 119),(R (R Z4262 u32 32) u96 96),(R Z5866 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7042 u74 74),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R Z1495 u85 85) u125 125),Z3052,(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114)⟩,⟨⟨(R u4 Z563 4),(R Z7306 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1860 68),Z3547,(R Z5285 u112 112)⟩,⟨⟨Z752,(R (R Z7702 u47 47) u111 111),Z752,Z752⟩,Z2248,Z3877,(R (R (R Z5590 u32 32) u96 96) u102 102)⟩,⟨(R (R Z1178 u85 85) u119 119),(R u53 Z2731 53),(R Z4350 u91 91),Z6764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6814,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u121 Z1280 121),(R u57 Z2916 57),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z7104 u47 47) u74 74) u111 111),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1565,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z646 u78 78),Z7449,(R Z646 u78 78),(R Z646 u78 78)⟩,(R (R Z2026 u101 101) u119 119),Z3719,(R Z5402 u112 112)⟩,⟨⟨(R Z914 u114 114),(R (R Z7805 u47 47) u111 111),(R Z914 u114 114),(R Z914 u114 114)⟩,Z2352,(R Z4062 u91 91),(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z6858,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R Z1340 u74 74),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R Z4594 u112 112)⟩,⟨⟨(R u68 Z377 68),(R (R Z7169 u64 64) u74 74),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u65 Z1689 65),(R (R Z3259 u119 119) u125 125),(R (R (R (R Z5120 u32 32) u86 86) u96 96) u112 112)⟩,⟨⟨Z664,Z7516,Z664,Z664⟩,(R u121 Z2123 121),Z3776,(R (R (R Z5442 u32 32) u91 91) u96 96)⟩,⟨(R u4 Z989 4),(R Z2480 u64 64),(R Z4154 u86 86),(R (R (R Z5650 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z6979 u47 47) u111 111),(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1444 u91 91),(R u57 Z3011 57),(R (R Z4802 u78 78) u91 91)⟩,⟨⟨(R Z540 u91 91),(R (R Z7262 u47 47) u111 111),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1817,Z3422,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z713,(R (R Z7602 u47 47) u111 111),Z713,Z713⟩,Z2191,Z3837,(R (R Z5512 u32 32) u96 96)⟩,⟨Z1093,Z2666,(R Z4290 u114 114),(R Z6733 u74 74)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7058 u74 74),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1500,(R Z3075 u64 64),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z581 68),(R (R Z7389 u47 47) u111 111),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u53 Z1879 53),Z3574,(R (R Z5320 u91 91) u112 112)⟩,⟨⟨(R Z756 u111 111),Z7735,(R Z756 u111 111),(R Z756 u111 111)⟩,(R u106 Z2282 106),Z3881,(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126)⟩,⟨Z1183,(R u53 Z2817 53),(R (R Z4371 u32 32) u96 96),(R Z6778 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6826 u47 47) u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1300,(R u57 Z2921 57),(R (R Z4460 u32 32) u96 96)⟩,⟨⟨(R u4 Z346 4),(R (R Z7127 u64 64) u74 74),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1570,(R (R Z3179 u54 54) u64 64),(R (R (R Z4989 u32 32) u96 96) u126 126)⟩,⟨⟨(R Z650 u78 78),Z7457,(R Z650 u78 78),(R Z650 u78 78)⟩,Z2030,Z3733,(R Z5423 u91 91)⟩,⟨⟨Z938,(R (R Z7834 u47 47) u111 111),Z938,Z938⟩,Z2362,(R (R Z4071 u32 32) u96 96),(R (R (R Z5630 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z6880 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1363,(R u57 Z2950 57),(R Z4654 u112 112)⟩,⟨⟨(R u1 Z398 1),Z7192,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1712,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R (R Z5125 u32 32) u86 86) u96 96) u126 126)⟩,⟨⟨Z668,(R (R Z7528 u47 47) u111 111),Z668,Z668⟩,(R u106 Z2163 106),Z3784,(R (R Z5462 u91 91) u126 126)⟩,⟨(R u68 Z1006 68),Z2576,(R (R Z4182 u86 86) u126 126),(R (R (R Z5691 u102 102) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z6998 u47 47) u111 111),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1469,(R u57 Z3015 57),(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨(R Z545 u91 91),(R Z7277 u64 64),(R Z545 u91 91),(R Z545 u91 91)⟩,(R u4 Z1836 4),Z3469,(R (R (R Z5241 u32 32) u96 96) u114 114)⟩,⟨⟨Z732,Z7648,Z732,Z732⟩,(R Z2214 u47 47),Z3860,(R (R Z5516 u32 32) u96 96)⟩,⟨Z1135,Z2681,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z6739 u74 74)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),(R Z7070 u74 74),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,Z1508,Z3087,(R (R (R Z4908 u32 32) u86 86) u96 96)⟩,⟨⟨(R Z595 u74 74),Z7413,(R Z595 u74 74),(R Z595 u74 74)⟩,Z1933,Z3591,(R (R Z5341 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),(R (R Z7745 u47 47) u111 111),(R Z779 u32 32),(R Z779 u32 32)⟩,(R Z2316 u47 47),Z3885,(R (R (R Z5601 u32 32) u96 96) u112 112)⟩,⟨(R u120 Z1215 120),(R u53 Z2821 53),Z4386,Z6783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6842,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1315,(R u57 Z2928 57),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨(R u4 Z353 4),(R Z7133 u74 74),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1593,(R Z3183 u54 54),(R (R (R Z5075 u32 32) u86 86) u96 96)⟩,⟨⟨Z656,Z7477,Z656,Z656⟩,(R (R Z2078 u102 102) u112 112),Z3739,(R (R (R Z5432 u32 32) u91 91) u96 96)⟩,⟨⟨(R Z967 u91 91),(R (R (R Z7847 u47 47) u64 64) u111 111),(R Z967 u91 91),(R Z967 u91 91)⟩,(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126),Z4086,(R (R (R Z5635 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z6929 u47 47) u111 111),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1398,(R u121 (R u106 Z2975 106) 121),(R Z4722 u126 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z7212 u47 47) u111 111),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1787,Z3351,(R (R (R Z5176 u86 86) u112 112) u126 126)⟩,⟨⟨Z672,(R (R Z7575 u47 47) u111 111),Z672,Z672⟩,(R u106 Z2176 106),Z3799,(R (R Z5481 u91 91) u112 112)⟩,⟨(R u68 Z1013 68),Z2634,(R (R Z4202 u32 32) u96 96),(R (R Z5821 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7028 u47 47) u111 111),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1473,(R u121 Z3036 121),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z7291 u47 47) u64 64) u111 111),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1851 68),Z3527,(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z739,(R Z7659 u64 64),Z739,Z739⟩,(R Z2238 u111 111),Z3873,(R Z5564 u126 126)⟩,⟨Z1155,(R u120 Z2710 120),(R Z4334 u91 91),(R (R Z6747 u64 64) u74 74)⟩⟩,⟨⟨⟨Z303,(R Z7078 u74 74),Z303,Z303⟩,Z1518,Z3097,(R (R Z4959 u91 91) u112 112)⟩,⟨⟨Z609,(R (R Z7431 u47 47) u111 111),Z609,Z609⟩,Z1942,Z3596,(R (R (R Z5346 u32 32) u96 96) u114 114)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z7763 u47 47) u111 111),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R Z2321 u47 47),(R Z3986 u78 78),(R (R (R Z5606 u32 32) u96 96) u126 126)⟩,⟨(R u57 Z1239 57),(R u120 (R u118 Z2899 118) 120),(R (R (R Z4422 u32 32) u96 96) u102 102),(R (R Z6790 u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6801,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u121 Z1270 121),(R u120 Z2905 120),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z328,(R Z7085 u74 74),Z328,Z328⟩,(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),Z3102,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z640,Z7445,Z640,Z640⟩,(R Z1998 u47 47),Z3682,(R Z5388 u126 126)⟩,⟨⟨Z882,(R (R Z7788 u47 47) u111 111),Z882,Z882⟩,Z2348,(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6847 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1337 u74 74),(R u121 Z2937 121),Z4544⟩,⟨⟨(R u68 Z371 68),(R (R (R Z7142 u47 47) u74 74) u111 111),(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1601 u91 91) u96 96),(R (R Z3235 u47 47) u64 64),(R (R (R Z5116 u32 32) u86 86) u96 96)⟩,⟨⟨Z661,(R (R (R Z7487 u47 47) u64 64) u111 111),Z661,Z661⟩,(R u121 (R u106 Z2117 106) 121),Z3762,(R (R (R Z5438 u32 32) u91 91) u96 96)⟩,⟨(R u4 Z980 4),(R (R Z2475 u47 47) u64 64),(R Z4134 u86 86),(R (R Z5644 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6970 u64 64),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1441 u91 91) u96 96),(R u57 Z3002 57),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩,⟨⟨Z512,Z7248,Z512,Z512⟩,Z1814,Z3382,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z708,Z7593,Z708,Z708⟩,(R u106 (R Z2187 u74 74) 106),Z3823,(R (R Z5506 u91 91) u126 126)⟩,⟨Z1087,(R (R Z2661 u113 113) u119 119),Z4270,Z6718⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7043 u74 74),(R u1 Z176 1),(R u1 Z176 1)⟩,(R (R Z1497 u85 85) u125 125),Z3072,(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z564 4),(R (R Z7350 u47 47) u111 111),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1862 68),Z3550,(R (R Z5296 u112 112) u126 126)⟩,⟨⟨(R Z753 u111 111),(R (R Z7727 u47 47) u111 111),(R Z753 u111 111),(R Z753 u111 111)⟩,(R Z2264 u42 42),Z3878,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112)⟩,⟨(R (R Z1179 u85 85) u119 119),(R u53 Z2732 53),(R (R Z4362 u91 91) u126 126),Z6769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6819,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1282 u91 91),(R u57 Z2917 57),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u4 Z339 4),(R Z7108 u74 74),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1566,(R u57 (R u53 Z3116 53) 57),(R (R (R Z4985 u32 32) u96 96) u114 114)⟩,⟨⟨(R Z647 u78 78),(R (R Z7450 u47 47) u111 111),(R Z647 u78 78),(R Z647 u78 78)⟩,(R (R (R Z2027 u101 101) u111 111) u119 119),Z3722,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R Z916 u86 86) u114 114),(R (R Z7812 u47 47) u111 111),(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,Z2356,Z4066,(R (R (R Z5625 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z6860 u47 47) u111 111),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1346,Z2946,(R Z4614 u126 126)⟩,⟨⟨(R u68 Z378 68),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u65 Z1694 65),(R (R (R Z3261 u111 111) u119 119) u125 125),(R (R (R (R Z5121 u32 32) u86 86) u96 96) u114 114)⟩,⟨⟨Z665,(R Z7521 u64 64),Z665,Z665⟩,(R u121 Z2125 121),Z3778,(R (R Z5451 u91 91) u102 102)⟩,⟨(R u4 Z990 4),(R u57 (R u53 Z2512 53) 57),(R Z4158 u86 86),(R (R Z5651 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6981 u64 64),(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1445 u91 91) u96 96),(R u57 Z3012 57),(R (R Z4805 u78 78) u91 91)⟩,⟨⟨Z541,(R (R Z7269 u47 47) u111 111),Z541,Z541⟩,(R u4 Z1825 4),Z3425,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨Z716,(R Z7604 u64 64),Z716,Z716⟩,Z2198,Z3854,(R (R Z5513 u32 32) u96 96)⟩,⟨(R Z1100 u54 54),Z2668,Z4294,(R Z6736 u74 74)⟩⟩,⟨⟨⟨Z243,(R Z7064 u74 74),Z243,Z243⟩,Z1505,Z3084,(R (R (R Z4842 u78 78) u102 102) u112 112)⟩,⟨⟨(R u68 Z589 68),(R (R Z7392 u47 47) u111 111),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u53 Z1881 53),Z3575,(R (R Z5327 u32 32) u96 96)⟩,⟨⟨(R Z757 u111 111),Z7736,(R Z757 u111 111),(R Z757 u111 111)⟩,(R u106 Z2284 106),Z3882,(R (R (R Z5597 u32 32) u96 96) u102 102)⟩,⟨Z1185,(R u53 Z2818 53),(R (R Z4372 u32 32) u96 96),Z6780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1302,(R u57 Z2922 57),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨(R u4 Z347 4),(R Z7129 u74 74),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1571,(R (R Z3180 u54 54) u64 64),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨Z653,(R (R Z7458 u47 47) u111 111),Z653,Z653⟩,Z2032,Z3735,(R (R Z5424 u91 91) u112 112)⟩,⟨⟨Z956,(R (R Z7837 u47 47) u111 111),Z956,Z956⟩,Z2363,(R (R Z4072 u32 32) u96 96),(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1365,(R u57 Z2951 57),(R (R Z4666 u112 112) u126 126)⟩,⟨⟨(R u1 Z402 1),Z7195,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1761 u102 102) u114 114),Z3331,(R (R (R Z5126 u32 32) u86 86) u96 96)⟩,⟨⟨Z669,Z7529,Z669,Z669⟩,(R u106 Z2164 106),Z3786,(R (R Z5474 u91 91) u112 112)⟩,⟨(R u68 Z1008 68),(R Z2582 u54 54),Z4190,(R (R Z5705 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z7005,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1470,(R u121 Z3026 121),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z548 4),(R (R Z7284 u47 47) u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1837 4),Z3472,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨Z733,(R (R Z7649 u47 47) u111 111),Z733,Z733⟩,Z2225,Z3861,(R (R Z5518 u32 32) u96 96)⟩,⟨Z1136,(R Z2692 u56 56),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z6744 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R Z7071 u74 74),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,Z1509,Z3088,(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z599,Z7423,Z599,Z599⟩,Z1935,Z3593,(R (R Z5343 u32 32) u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z7751 u47 47) u111 111),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R Z2318 u47 47),Z3886,(R (R (R Z5602 u32 32) u96 96) u114 114)⟩,⟨(R u120 Z1218 120),(R u53 Z2822 53),Z4390,Z6784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6843,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1316,(R u57 Z2929 57),(R Z4478 u102 102)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z7134 u47 47) u74 74) u111 111),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1594,Z3211,(R (R (R (R Z5089 u32 32) u86 86) u91 91) u96 96)⟩,⟨⟨Z657,(R (R Z7480 u47 47) u111 111),Z657,Z657⟩,Z2083,Z3741,(R (R (R Z5434 u32 32) u91 91) u96 96)⟩,⟨⟨(R Z968 u91 91),(R (R Z7849 u47 47) u111 111),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2465,Z4102,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z6943 u47 47) u111 111),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1404,(R u121 (R u106 Z2982 106) 121),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z430 65),Z7220,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1802,Z3352,(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z676,(R Z7577 u64 64),Z676,Z676⟩,(R u106 Z2183 106),Z3801,(R Z5485 u91 91)⟩,⟨(R u68 Z1016 68),Z2635,(R (R Z4204 u32 32) u96 96),(R Z5835 u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z7031 u47 47) u111 111),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1474,(R u121 Z3037 121),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z557 4),Z7297,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1853 68),Z3531,(R (R Z5251 u102 102) u112 112)⟩,⟨⟨Z742,(R (R Z7682 u47 47) u111 111),Z742,Z742⟩,(R Z2240 u111 111),Z3874,(R (R Z5570 u112 112) u126 126)⟩,⟨Z1163,(R Z2716 u114 114),(R Z4338 u91 91),Z6751⟩⟩,⟨⟨⟨Z315,(R (R (R Z7079 u47 47) u74 74) u111 111),Z315,Z315⟩,Z1519,Z3098,(R Z4963 u91 91)⟩,⟨⟨Z615,Z7432,Z615,Z615⟩,(R Z1945 u54 54),Z3620,(R (R Z5347 u32 32) u96 96)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z7766 u47 47) u111 111),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z2328,(R Z3988 u78 78),(R (R Z5607 u32 32) u96 96)⟩,⟨(R u57 Z1242 57),(R u120 (R u118 Z2900 118) 120),(R (R (R Z4424 u32 32) u96 96) u102 102),Z6791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6803 u47 47) u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u121 Z1271 121),(R u120 (R Z2910 u119 119) 120),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨Z329,(R (R Z7094 u64 64) u74 74),Z329,Z329⟩,Z1553,Z3103,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z641,Z7447,Z641,Z641⟩,Z2010,Z3684,Z5394⟩,⟨⟨Z892,(R (R Z7791 u47 47) u111 111),Z892,Z892⟩,Z2350,(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6852,(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1338 u74 74),(R u121 Z2938 121),(R Z4546 u126 126)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z7164 u47 47) u74 74) u111 111),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1602 u91 91) u96 96),Z3244,(R (R (R Z5118 u32 32) u86 86) u96 96)⟩,⟨⟨Z662,Z7490,Z662,Z662⟩,(R u121 (R u106 Z2119 106) 121),Z3763,(R (R (R Z5440 u32 32) u91 91) u96 96)⟩,⟨(R u4 Z986 4),(R (R Z2477 u47 47) u64 64),(R (R (R Z4138 u32 32) u86 86) u96 96),(R (R (R Z5645 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6972,(R u4 Z158 4),(R u4 Z158 4)⟩,(R (R Z1442 u91 91) u96 96),(R u57 Z3003 57),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z514,Z7253,Z514,Z514⟩,Z1815,Z3385,(R Z5228 u112 112)⟩,⟨⟨Z710,(R (R Z7594 u47 47) u111 111),Z710,Z710⟩,(R u106 (R Z2188 u74 74) 106),Z3830,(R (R (R Z5509 u32 32) u96 96) u102 102)⟩,⟨Z1088,(R (R Z2662 u113 113) u119 119),Z4278,(R (R Z6728 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z7050 u47 47) u74 74) u111 111),(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R Z1498 u85 85) u125 125),(R Z3073 u64 64),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z577 68),Z7358,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u68 Z1864 68),Z3566,(R Z5297 u112 112)⟩,⟨⟨(R Z754 u111 111),(R (R (R Z7731 u47 47) u64 64) u111 111),(R Z754 u111 111),(R Z754 u111 111)⟩,(R Z2266 u42 42),Z3879,(R (R (R Z5593 u32 32) u96 96) u102 102)⟩,⟨(R (R Z1181 u85 85) u119 119),(R u53 Z2735 53),(R (R Z4369 u32 32) u96 96),Z6775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6823,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1288,(R u57 Z2918 57),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R u4 Z340 4),(R Z7118 u74 74),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1568,(R u57 (R u53 Z3122 53) 57),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R Z648 u78 78),Z7451,(R Z648 u78 78),(R Z648 u78 78)⟩,(R (R Z2028 u111 111) u119 119),Z3726,(R (R Z5419 u91 91) u102 102)⟩,⟨⟨Z917,(R (R Z7827 u47 47) u111 111),Z917,Z917⟩,Z2357,(R (R Z4069 u32 32) u96 96),(R (R Z5627 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z6871 u47 47) u111 111),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1347,(R u57 Z2947 57),Z4630⟩,⟨⟨(R u68 Z379 68),(R (R Z7185 u47 47) u111 111),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u65 Z1700 65),(R (R (R Z3263 u111 111) u119 119) u125 125),(R (R (R Z5122 u32 32) u86 86) u96 96)⟩,⟨⟨Z666,Z7522,Z666,Z666⟩,(R u121 Z2126 121),Z3780,(R (R Z5457 u91 91) u112 112)⟩,⟨(R u68 Z999 68),(R u57 (R u53 Z2518 53) 57),(R (R Z4166 u86 86) u114 114),(R (R (R Z5652 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6992,(R u68 Z164 68),(R u68 Z164 68)⟩,(R Z1446 u96 96),(R u57 Z3013 57),(R (R Z4808 u78 78) u91 91)⟩,⟨⟨(R Z543 u91 91),Z7272,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u4 Z1828 4),Z3427,(R (R Z5239 u32 32) u96 96)⟩,⟨⟨Z719,(R (R Z7627 u47 47) u111 111),Z719,Z719⟩,(R Z2210 u47 47),Z3858,(R (R (R Z5514 u32 32) u96 96) u112 112)⟩,⟨(R Z1101 u54 54),Z2674,(R Z4306 u126 126),(R Z6737 u74 74)⟩⟩,⟨⟨⟨Z244,(R (R (R Z7065 u47 47) u74 74) u111 111),Z244,Z244⟩,Z1506,Z3085,(R (R Z4846 u78 78) u102 102)⟩,⟨⟨(R u68 Z590 68),(R Z7394 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u53 Z1885 53),Z3585,(R Z5333 u112 112)⟩,⟨⟨Z758,(R (R Z7738 u47 47) u111 111),Z758,Z758⟩,(R Z2293 u112 112),Z3883,(R (R Z5599 u32 32) u96 96)⟩,⟨(R (R Z1207 u32 32) u56 56),(R u53 Z2819 53),Z4378,Z6781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6839,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1305,(R u57 Z2926 57),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨(R u4 Z351 4),(R Z7131 u74 74),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1572,(R Z3181 u64 64),(R Z5041 u112 112)⟩,⟨⟨Z654,Z7474,Z654,Z654⟩,(R Z2055 u56 56),Z3737,(R Z5428 u91 91)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z7841 u47 47) u64 64) u111 111),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2364,Z4078,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z6898 u47 47) u74 74) u111 111),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1367,(R u57 Z2953 57),(R (R Z4668 u112 112) u126 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z7199 u47 47) u111 111),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1765,Z3337,(R (R Z5130 u86 86) u102 102)⟩,⟨⟨Z670,Z7568,Z670,Z670⟩,(R u106 Z2173 106),Z3787,(R Z5476 u91 91)⟩,⟨(R u68 Z1010 68),(R Z2585 u54 54),(R Z4194 u91 91),(R Z5750 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7006 u47 47) u111 111),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1471,(R u121 Z3027 121),(R Z4818 u78 78)⟩,⟨⟨(R u4 Z551 4),(R (R Z7287 u47 47) u111 111),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u4 Z1838 4),Z3501,(R (R Z5244 u32 32) u96 96)⟩,⟨⟨Z734,Z7656,Z734,Z734⟩,(R Z2236 u111 111),Z3866,(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨Z1137,(R u120 Z2697 120),(R (R Z4322 u91 91) u102 102),(R (R (R Z6745 u47 47) u74 74) u111 111)⟩⟩,⟨⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),(R Z7072 u74 74),(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,Z1510,Z3091,(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨Z602,Z7424,Z602,Z602⟩,Z1937,Z3594,(R (R Z5344 u32 32) u96 96)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z7756 u47 47) u111 111),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R Z2319 u47 47),(R (R Z3978 u78 78) u86 86),(R (R Z5603 u32 32) u96 96)⟩,⟨(R (R Z1229 u86 86) u96 96),(R u120 (R u118 Z2896 118) 120),(R Z4394 u112 112),Z6787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6844,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1329,(R u121 Z2930 121),(R Z4526 u112 112)⟩,⟨⟨(R u68 Z365 68),(R Z7135 u74 74),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1595,(R (R Z3232 u47 47) u64 64),(R (R (R Z5102 u32 32) u86 86) u96 96)⟩,⟨⟨Z658,Z7481,Z658,Z658⟩,(R u57 Z2095 57),Z3756,(R (R (R Z5435 u32 32) u91 91) u96 96)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z7850 u47 47) u64 64) u111 111),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2467,(R Z4122 u86 86),(R (R (R Z5637 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6961,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1420 u32 32),Z2999,(R (R (R (R Z4755 u32 32) u78 78) u86 86) u96 96)⟩,⟨⟨(R u65 Z431 65),(R (R Z7224 u47 47) u111 111),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1803,Z3353,(R Z5201 u112 112)⟩,⟨⟨Z705,Z7580,Z705,Z705⟩,(R u106 (R Z2184 u74 74) 106),Z3803,(R (R (R Z5492 u91 91) u112 112) u126 126)⟩,⟨(R u53 Z1027 53),Z2639,(R Z4230 u114 114),(R (R Z5845 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z7035 u47 47) u64 64) u111 111),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1476,(R u121 Z3039 121),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z560 4),Z7303,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1854 68),Z3534,(R Z5261 u112 112)⟩,⟨⟨Z743,Z7693,Z743,Z743⟩,(R Z2241 u111 111),Z3875,(R Z5571 u112 112)⟩,⟨Z1172,(R u53 Z2728 53),(R (R Z4342 u91 91) u112 112),Z6754⟩⟩,⟨⟨⟨Z316,(R Z7080 u74 74),Z316,Z316⟩,Z1520,Z3099,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z637,Z7434,Z637,Z637⟩,(R Z1948 u54 54),Z3642,(R (R Z5349 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z7767 u47 47) u64 64) u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z2342 u101 101) u111 111) u125 125),(R (R Z3990 u78 78) u91 91),(R (R Z5617 u32 32) u96 96)⟩,⟨(R u57 Z1245 57),(R u120 (R u118 Z2901 118) 120),(R (R Z4428 u32 32) u96 96),(R Z6792 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15935 ok15935)

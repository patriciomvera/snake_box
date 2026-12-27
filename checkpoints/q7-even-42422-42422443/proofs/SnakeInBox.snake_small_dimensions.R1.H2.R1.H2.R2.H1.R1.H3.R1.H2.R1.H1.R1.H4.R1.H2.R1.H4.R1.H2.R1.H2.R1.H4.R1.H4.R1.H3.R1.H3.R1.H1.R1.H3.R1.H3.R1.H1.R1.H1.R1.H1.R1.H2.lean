import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s39417 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309873) (lf 972865490509299734) (lf 155653)) (node (lf 12416524455) (lf 1026933973664432206) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 918829986595946542) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 125351842578522) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3457383) (lf 828759099197292592) (lf 1138699)) (node (lf 105015240155303) (lf 1144040758115811430) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 9150503893848021368884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 1022438071759241238) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 8926265374) (lf 8191345250811324891172) (lf 10403111059)) (node (lf 846777897163456660) (lf 113254932676638) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960776175764) (lf 138546787336250) (lf 120960776175764) (lf 120960776175764)) (node (lf 7986798679) (lf 1022431477910601798) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030431771) (lf 1026919677798285319) (lf 1153043565162250332) (lf 52231030431771)) (node (lf 12685050028) (lf 783720899605282860) (lf 12685050028) (lf 12685050028)) (node (lf 53332690034767) (lf 963882476886474828) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304358756543) (lf 1153006176531857422) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204363) (lf 3473729) (lf 1153042460952985622) (lf 1204363)) (node (lf 11611234443) (lf 117656670568534) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 1144009971319963694) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608659657) (lf 126451354222688) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 95117487743115) (lf 3506547) (lf 1044936279357980728) (lf 95117487743115)) (node (lf 1450033) (lf 927836086473162782) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 1116991671688233012) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911055) (lf 124806919094328) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777027746147745798) (lf 94561892663303) (lf 1153024870511509552) (lf 10256777027746147745798)) (node (lf 1107989974287270038) (lf 1135019264605519902) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804250415255) (lf 927853678659469376) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496542763149099064) (lf 140753059471464) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11476967587) (lf 9060433978) (lf 11476967587) (lf 11476967587)) (node (lf 17114325167) (lf 94564442914860) (lf 17114325167) (lf 17114325167)) (node (lf 69825364418591) (lf 1135019264605683788) (lf 69825364418591) (lf 69825364418591)) (node (lf 17249042680) (lf 1153022669206519822) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8191093043734633545754) (lf 1105927)) (node (lf 103915728511147) (lf 136347495645191) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140421) (lf 1116988373153349678) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 9372063007504822370404) (lf 811051) (lf 811051))) (node (node (lf 113811198713999) (lf 3539325) (lf 936856485370658884) (lf 113811198713999)) (node (lf 797232803100295312) (lf 95663551791134) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192777) (lf 6040322106) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 1022408385884373028) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 95666571788334) (lf 7969885255928744820796) (lf 14563877013)) (node (lf 136901614280873) (lf 6443188254) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348761) (lf 1135024762163740736) (lf 53332287348761) (lf 53332287348761)) (node (lf 1024123) (lf 972865489838211084) (lf 1024123) (lf 1024123))) (node (node (lf 125905692598437) (lf 117653516058631) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161633475) (lf 918828888023990316) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348688) (lf 1135020364117262414) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211535) (lf 720660612706942996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760605869320014184452) (lf 3277151) (lf 8560226083593100328986) (lf 79791760605869320014184452)) (node (lf 8707709976289488486564) (lf 1035953267547095140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 1144013269854797876) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 1044959917650018318) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 98965106622494) (lf 1044956070567280732) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 1116991671687872542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 113256140750906) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1022438073504071728) (lf 1859795) (lf 1859795))) (node (node (lf 4093861909) (lf 95666572230702) (lf 1153035867104346182) (lf 4093861909)) (node (lf 4094124085) (lf 1135032458745249822) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 125351842578496) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104127525053) (lf 8191237151226128269324) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503515811) (lf 112159112249420) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 1116987273641721900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 1144031961552732246) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408159) (lf 7674584206371291693076) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 140748227002390) (lf 286731)) (node (lf 15637749925) (lf 113258758275150) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 95663954542638) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 126451354222682) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403029131) (lf 3391851) (lf 936845490254381104) (lf 10403029131)) (node (lf 131403519221903) (lf 138547391594608) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609573945543) (lf 9150512901047276126260) (lf 122609573945543) (lf 122609573945543)) (node (lf 1957999) (lf 137999447965722) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 126452897726494) (lf 8560081975002093977638) (lf 14161240211)) (node (lf 12819308695) (lf 125351036977182) (lf 12819308695) (lf 12819308695)) (node (lf 48934106488855) (lf 136347495694394) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040055) (lf 1044959921408114758) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431759) (lf 1116991671687872519) (lf 52231030431759) (lf 52231030431759)) (node (lf 138551150149804) (lf 9371729710346070769708) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825498701911) (lf 9150548943038434689100) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 891800696679612430) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597587) (lf 3195205) (lf 792721505682587674) (lf 1597587)) (node (lf 1417261) (lf 1144031962157006934) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 918829987938271278) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425608) (lf 136347495825504) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 774698310208405636) (lf 3424633) (lf 936852087324147772) (lf 774698310208405636)) (node (lf 62126769446959) (lf 1026915279751708702) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297806) (lf 9371972909123995729972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 138001461280830) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910037) (lf 94566926204972) (lf 1153035865627951152) (lf 1677910037)) (node (lf 1515577) (lf 113256140750878) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1026932871938015296) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775456473) (lf 7231790286609372577804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013887651) (lf 125353386082362) (lf 12013887651) (lf 12013887651)) (node (lf 35738356228145) (lf 1135001672419328044) (lf 35738356228145) (lf 35738356228145)) (node (lf 139652943757518) (lf 9371972922318135263308) (lf 139652943757518) (lf 139652943757518)) (node (lf 3383707) (lf 1153029266276384782) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3244369) (lf 1153018271965249562) (lf 581639)) (node (lf 103915460059277) (lf 125353251864672) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 1116988373153480750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 9298276032309361573990) (lf 1941731) (lf 1941731))) (node (node (lf 927837190414786694) (lf 3441023) (lf 936857584882286662) (lf 927837190414786694)) (node (lf 1466419) (lf 1116988373152940062) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 7516717114) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974899) (lf 1022424878559035428) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 927837189676056622) (lf 1153035866433257532) (lf 1269787)) (node (lf 32439015923739) (lf 136347495645214) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384969) (lf 126450683035712) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 140748226920460) (lf 2072827) (lf 2072827))) (node (node (lf 8412526037914533249156) (lf 126452763508800) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 9371864818334892130348) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 843875) (lf 1117005965339394126) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 792721505279934484) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646727) (lf 3440993) (lf 1153043560733065242) (lf 1646727)) (node (lf 8707709976289488437388) (lf 1117018060839911524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1026919677798383668) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389533805) (lf 124805308383252) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 9060171806) (lf 140753058922600) (lf 11879587985)) (node (lf 101716973740181) (lf 112155286781982) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352149) (lf 117653784674362) (lf 14564352149) (lf 14564352149)) (node (lf 8389599349) (lf 140752723509296) (lf 8389599349) (lf 8389599349))) (node (node (lf 6241624091) (lf 1135002772535476270) (lf 1153042464174211142) (lf 6241624091)) (node (lf 8389107771) (lf 1144040757645852702) (lf 8389107771) (lf 8389107771)) (node (lf 6510321755) (lf 126451354222656) (lf 6510321755) (lf 6510321755)) (node (lf 1139548160517701820) (lf 1153043559793541132) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2751782949) (lf 1026932874152804428) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 9298185928430976794668) (lf 127008023044291) (lf 127008023044291)) (node (lf 1044961022799544484) (lf 1144031961552781398) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195173) (lf 1153022669609173012) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8191201127926667378710) (lf 1138821)) (node (lf 8560118009301034123428) (lf 1144027564110495822) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 1135002771930955822) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 139646433362010) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3375473) (lf 1044931881311469616) (lf 11476787339)) (node (lf 131404458746023) (lf 1135043454599921784) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609573945487) (lf 98962489688116) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584210991) (lf 1130522264061280282) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268876947) (lf 136348502523934) (lf 8191291208715307974694) (lf 10268876947)) (node (lf 12819259559) (lf 138546787123230) (lf 12819259559) (lf 12819259559)) (node (lf 103367511432038389123694614) (lf 125351842578490) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 140751447810128) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805772432) (lf 9060220986) (lf 10805772432) (lf 10805772432)) (node (lf 69823350956091) (lf 810742498443296812) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 1026932871938129996) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099197104318) (lf 1044923084010487822) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 106501) (lf 3211591) (lf 882793498230161434) (lf 106501)) (node (lf 33538393350157) (lf 125353386082394) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 9150512897748741242926) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129196200) (lf 1144050653250650208) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891648401540) (lf 3187075) (lf 1044938478381236284) (lf 918828891648401540)) (node (lf 62126769446953) (lf 1135001672419213342) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 1116991671688364084) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 124809066578008) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5972893717) (lf 94565516541959) (lf 7674692312553558081592) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 1135020364117164062) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8191327264458147414166) (lf 113256140750912) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185273) (lf 738678309214519308) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88253503491431971867082756) (lf 136348502523962) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047702584) (lf 94564040310828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139652943757518) (lf 1117004865827897420) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260681) (lf 1153040261392826382) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3293529) (lf 7010609509406131847194) (lf 1630343)) (node (lf 103915728511117) (lf 8926396512) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 963869282075623476) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958115) (lf 1144052852273938544) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 8926265351) (lf 990906277968969808) (lf 3288473615)) (node (lf 12148170899) (lf 98960341893150) (lf 12148170899) (lf 12148170899)) (node (lf 114912791199888) (lf 963882476215304250) (lf 114912791199888) (lf 114912791199888)) (node (lf 111830139851395718072385586) (lf 140752723410980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 95666437832750) (lf 8560226103384309628990) (lf 50031738740763)) (node (lf 94905178115550791936065562) (lf 126450683084830) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885001) (lf 139646433181760) (lf 16711885001) (lf 16711885001)) (node (lf 14020088513050675347548) (lf 8191093036038052151308) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 56628003282983) (lf 136347495432199) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840344261) (lf 963864884700430380) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859747) (lf 9371972923417646891086) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 882793497827508244) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646725) (lf 3375461) (lf 846766900637040676) (lf 1646725)) (node (lf 26941189316623) (lf 1135032459483644004) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1135006070465888308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693645) (lf 140752723279892) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 112159246352414) (lf 8117360116132747804708) (lf 1204243)) (node (lf 103916265447589) (lf 6442926110) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836805) (lf 117655261069370) (lf 14832836805) (lf 14832836805)) (node (lf 8389566517) (lf 1022438074309378108) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241624077) (lf 98965106671668) (lf 8191345275000580702288) (lf 6241624077)) (node (lf 4362575917) (lf 1135043453861691422) (lf 4362575917) (lf 4362575917)) (node (lf 68725987057741) (lf 138546787516480) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544902398014) (lf 720658413281001486) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288670245) (lf 1135019265209892940) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 1116987273641852972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1117010363386036310) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211559) (lf 1153049057888632852) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 8191246163922941165590) (lf 1138823)) (node (lf 3959808043) (lf 117656804655190) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 95663551938606) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227497) (lf 125351842578528) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 936849888300892216) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 783720896249823262) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439694991) (lf 1144013269855060020) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735119) (lf 124805576917028) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 139647037456414) (lf 8560118009296671146032) (lf 1237015)) (node (lf 16577454231) (lf 112156226453534) (lf 16577454231) (lf 16577454231)) (node (lf 135804653084887) (lf 1144040757645852730) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 1022439175968505948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805772432) (lf 113258757996602) (lf 10805772432) (lf 10805772432)) (node (lf 34638576082975) (lf 918828887084318764) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364451407) (lf 1026932871938179148) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304291885304) (lf 8191102044336818536462) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1155205) (lf 3342663) (lf 990879889287249946) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 8926396506) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 927853687049044106) (lf 95665028546606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 892971) (lf 1117018059967430756) (lf 892971) (lf 892971))) (node (node (lf 81605370651179753903570950) (lf 3416479) (lf 990896382364319806) (lf 81605370651179753903570950)) (node (lf 97318524526761) (lf 95661806960670) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750412305) (lf 9372062981116543303732) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510795824) (lf 138003608764510) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 810743599364210734) (lf 1153049060304551992) (lf 12416393367)) (node (lf 12416622745) (lf 117655261069342) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 117653784674368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 855771899526365196) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99517413499043) (lf 139647037456442) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1116987273641459756) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 963883577471844430) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 1153043559927758862) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204817) (lf 3440987) (lf 7674701303260138422298) (lf 204817)) (node (lf 130304812884133) (lf 138547391594592) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 1035926877187293236) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859787) (lf 1022438071088152588) (lf 1859787) (lf 1859787))) (node (node (lf 5436219409) (lf 94567060045854) (lf 990910676015480920) (lf 5436219409)) (node (lf 33538930286629) (lf 98962086723614) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 112157702848570) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1022424879364341808) (lf 2023603) (lf 2023603))) (node (node (lf 1269898) (lf 1026916381478387758) (lf 1153042464039993412) (lf 1269898)) (node (lf 35738222026797) (lf 139646433230878) (lf 35738222026797) (lf 35738222026797)) (node (lf 104576584825608357357961290) (lf 136347495694400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852565098911132447113276) (lf 1153018271025725452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338443943) (lf 139646432968711) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 94565516918828) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280644) (lf 1135020364117442638) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391773) (lf 999887088139354132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1384601) (lf 3539301) (lf 792724804620124198) (lf 1384601)) (node (lf 91277957880799342247591950) (lf 1117019160351539302) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232238784527) (lf 918833286473154612) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315497005) (lf 1022413882503069718) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 117656804573214) (lf 1153022670682914852) (lf 10134659219)) (node (lf 846777897163571364) (lf 136347495383070) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120960776290500) (lf 125351037190202) (lf 120960776290500) (lf 120960776290500)) (node (lf 8121147495) (lf 1130525565012131902) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636696870935) (lf 963869285229969460) (lf 1153043564356943952) (lf 34636696870935)) (node (lf 68723570810925) (lf 7527055302971760164908) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353229) (lf 9150512914241415659596) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953183) (lf 1153003977508569102) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 7046832169) (lf 113258623877198) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 810743594733699118) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 136347495694426) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375405) (lf 828750302433181718) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 990879889018814486) (lf 548869)) (node (lf 15637749927) (lf 1035941172919189582) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 927837185984905262) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 1117018059967332442) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 3309929) (lf 846773497706807344) (lf 1006739467)) (node (lf 97318524477583) (lf 1144040758250029158) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 9371864822732938641460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 1022439171270885398) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 9060483102) (lf 1153043561404153892) (lf 12013723795)) (node (lf 12819308723) (lf 117653516058654) (lf 12819308723) (lf 12819308723)) (node (lf 1761367) (lf 139646433181754) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 1022435875957178438) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636696838159) (lf 1035926879268028468) (lf 1153049062720471132) (lf 34636696838159)) (node (lf 16912982196) (lf 8412499018511429255212) (lf 16912982196) (lf 16912982196)) (node (lf 69825498701915) (lf 8412679180088710447180) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310388959) (lf 792721504877281294) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1153043560464629782) (lf 1335435)) (node (lf 11745452195) (lf 1117010364258517078) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 7600977388355065577518) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 1117019159478976608) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112709673787531) (lf 3252619) (lf 140749837697080) (lf 112709673787531)) (node (lf 35737416622125) (lf 963864884028997662) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 1135006070466150452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 124807187529788) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429659287) (lf 94566925991980) (lf 8117423173124600873008) (lf 14429659287)) (node (lf 1107986675349635222) (lf 1144026463994478622) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122609976631495) (lf 963882476215304256) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303956300009) (lf 720654015100207116) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013838499) (lf 8926265402) (lf 12013838499) (lf 12013838499)) (node (lf 17047216302) (lf 1026915279751823404) (lf 17047216302) (lf 17047216302)) (node (lf 69825364353055) (lf 1144026463994642508) (lf 69825364353055) (lf 69825364353055)) (node (lf 3416479) (lf 1153024868229808142) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3408207) (lf 6936768489915630878746) (lf 122887)) (node (lf 97318390292621) (lf 136348502523994) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1135002771931267118) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 1117019159479058534) (lf 614443) (lf 614443))) (node (node (lf 113811198697611) (lf 3359103) (lf 990899680899203140) (lf 113811198697611)) (node (lf 97318457409680) (lf 95663954444318) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192721) (lf 6442975290) (lf 62128917192721) (lf 62128917192721)) (node (lf 958515) (lf 1022413883442593828) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 95666437619758) (lf 8117459208518689669180) (lf 12416458905)) (node (lf 136901614280857) (lf 125351037190174) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691792317210438467608) (lf 1144031961552699456) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 990879888347725836) (lf 1040507) (lf 1040507))) (node (node (lf 125906229502117) (lf 8926216256) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 918828888426643500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 1144027563506221134) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244303) (lf 8191048004439824875540) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1187975) (lf 3318163) (lf 1153035864151556122) (lf 1187975)) (node (lf 8707655931444491223180) (lf 1035953267681312868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 963869282075672628) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 140752723230734) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805715085) (lf 3892559877) (lf 140752253616220) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 1135006070465789982) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 1035941170838618170) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 1022439173015715888) (lf 1859763) (lf 1859763))) (node (node (lf 6241345557) (lf 1116988374025961518) (lf 8191327255104513048646) (lf 6241345557)) (node (lf 68723570860085) (lf 126451354222622) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 1117018059967332416) (lf 1810525) (lf 1810525)) (node (lf 1153060609606910172) (lf 8117504218126684389388) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15503581351) (lf 112159246467148) (lf 15503581351) (lf 15503581351)) (node (lf 118211393167559) (lf 1144008871808598060) (lf 118211393167559) (lf 118211393167559)) (node (lf 1062977070778040516) (lf 1035945568885276758) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3490079) (lf 8191093040436098662420) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 7305658333195195957270) (lf 548875)) (node (lf 12416589993) (lf 1117005966212005966) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 1026916379263451182) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 1117019159478976602) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3457387) (lf 972874287273410608) (lf 11476770955)) (node (lf 96218744414351) (lf 138547525812336) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 9371873829932193398836) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 1022420479841370138) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 8926396446) (lf 8560118003799113007142) (lf 7748434236364146507923)) (node (lf 16577454265) (lf 126450682822686) (lf 16577454265) (lf 16577454265)) (node (lf 47834326425623) (lf 138546787385402) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 1022438075651555408) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551960982613777399830) (lf 1135006071070359604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 810742494819418156) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 9298122895628379537484) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099734106334) (lf 936836692953399310) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597603) (lf 3227973) (lf 828750302701617178) (lf 1597603)) (node (lf 24741897609229) (lf 8926265434) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107521091) (lf 9371864819434403758126) (lf 6107521091) (lf 6107521091)) (node (lf 1117020816129425576) (lf 138546787516512) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 918813498284261508) (lf 3449251) (lf 972880884343177276) (lf 918813498284261508)) (node (lf 62125695672361) (lf 1035922479140667422) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125265038) (lf 1035926877858742324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712428351662) (lf 124807724400708) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3825410071) (lf 94566926254124) (lf 8191345257408394657840) (lf 3825410071)) (node (lf 66524816023605) (lf 1035941170838618142) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609976533143) (lf 1035940071326974016) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456441) (lf 720658413146783756) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8338730055520019054755) (lf 8926396474) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738222010417) (lf 1144008871808286764) (lf 35738222010417) (lf 35738222010417)) (node (lf 14967029966) (lf 1035940071998275660) (lf 14967029966) (lf 14967029966)) (node (lf 3178761) (lf 1153030365788028942) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3424599) (lf 7231952423892539605018) (lf 1171591)) (node (lf 103915728511141) (lf 125353386082400) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 1135002771931398190) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056429) (lf 9372063008604333998182) (lf 2056429) (lf 2056429))) (node (node (lf 927837190347636870) (lf 3473791) (lf 999907979665588294) (lf 927837190347636870)) (node (lf 3959857203) (lf 1135002771930857502) (lf 3959857203) (lf 3959857203)) (node (lf 114912858316945) (lf 138546787123258) (lf 114912858316945) (lf 114912858316945)) (node (lf 811091) (lf 1022435873675477028) (lf 811091) (lf 811091))) (node (node (lf 3959676955) (lf 927837185984806919) (lf 8191327249606954909756) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 138546787336222) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 7516930112) (lf 16711885015) (lf 16711885015)) (node (lf 2089211) (lf 6493992581253686394892) (lf 2089211) (lf 2089211))) (node (node (lf 8412526040113556504708) (lf 126452897726528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 927836088755142700) (lf 13758931139) (lf 13758931139)) (node (lf 1876195) (lf 1135020364117311566) (lf 1876195) (lf 1876195)) (node (lf 3293461) (lf 828750302298963988) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1187973) (lf 3473761) (lf 1153049058291286042) (lf 1187973)) (node (lf 1433647) (lf 1117018059967332359) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1035926877187342388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 1022407285298987028) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027071633) (lf 8926003230) (lf 6936768495413189017636) (lf 14027071633)) (node (lf 103915996995749) (lf 113254932627486) (lf 103915996995749) (lf 103915996995749)) (node (lf 14832787653) (lf 117654187327546) (lf 14832787653) (lf 14832787653)) (node (lf 8121131109) (lf 1022420481854636088) (lf 8121131109) (lf 8121131109))) (node (node (lf 4093812749) (lf 1135002772669693998) (lf 1153043563685855302) (lf 4093812749)) (node (lf 35738221977645) (lf 136347495825438) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605901) (lf 1117019159478976576) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089087) (lf 1153049057351761932) (lf 2089087) (lf 2089087))) (node (node (lf 3288670247) (lf 1035940073407561804) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 9371972904725949218860) (lf 127008023109831) (lf 127008023109831)) (node (lf 1062975421309026468) (lf 8486529212276024311894) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227941) (lf 7674692292762348781588) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1153024868766679062) (lf 1204357)) (node (lf 1400875) (lf 117656670388310) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1144009971319914542) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243881) (lf 1144050653250650202) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624270987) (lf 3408241) (lf 140749300826160) (lf 13624270987)) (node (lf 131403384938639) (lf 1144050653720461432) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 1026919677798596660) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735143) (lf 1022438072027676698) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147925139) (lf 138547391594526) (lf 1153035864956862502) (lf 12147925139)) (node (lf 12819259543) (lf 139646432968734) (lf 12819259543) (lf 12819259543)) (node (lf 122610110882003) (lf 1135032458745249850) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023655) (lf 140752723771472) (lf 2023655) (lf 2023655))) (node (node (lf 10805772432) (lf 112159112134714) (lf 10805772432) (lf 10805772432)) (node (lf 35738356146207) (lf 9150395803058917769260) (lf 35738356146207) (lf 35738356146207)) (node (lf 52232909938767) (lf 112157702963276) (lf 52232909938767) (lf 52232909938767)) (node (lf 9408965512754617893054) (lf 140748226936846) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3227975) (lf 891800697484918810) (lf 172037)) (node (lf 33538124849165) (lf 126452763508826) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 963865984212058158) (lf 13758980235) (lf 13758980235)) (node (lf 1117020815994978472) (lf 1144052852273938528) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1171471) (lf 3219847) (lf 140750106132540) (lf 1171471)) (node (lf 62126769446929) (lf 1144008871808172062) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434573) (lf 1135006070466281524) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 124809335013468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 1116987274514333740) (lf 8191210153817619808312) (lf 5973155865)) (node (lf 11511308769138242289688) (lf 1144027563506122782) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9076798002144061571222) (lf 113257214492736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 792721504743063564) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88255274378863047984037892) (lf 138547391594554) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 94564442964012) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 139652943757518) (lf 1144026463994773580) (lf 139652943757518) (lf 139652943757518)) (node (lf 3293449) (lf 8191345238716696985614) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204807) (lf 3342681) (lf 7969840201240773361690) (lf 204807)) (node (lf 130304812916909) (lf 9060614240) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 98962086772788) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 1130488178260787212) (lf 2056431) (lf 2056431))) (node (node (lf 5435957263) (lf 9060614149) (lf 999913477223727184) (lf 5435957263)) (node (lf 1466531) (lf 918833285130780702) (lf 1466531) (lf 1466531)) (node (lf 114912791167120) (lf 112156226453562) (lf 114912791167120) (lf 114912791167120)) (node (lf 2056439) (lf 1022413883576811558) (lf 2056439) (lf 2056439))) (node (node (lf 10403070090) (lf 95666572050478) (lf 1153035866567475262) (lf 10403070090)) (node (lf 94905178124557991190806554) (lf 7516979230) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711884953) (lf 125351037239360) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050675347516) (lf 8560027917512914272268) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846892702916925472774) (lf 138547391594560) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369609413) (lf 963864885774172204) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 1035941171509903438) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 936836693356052500) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253521) (lf 3391845) (lf 936838893184614436) (lf 1253521)) (node (lf 34637904994319) (lf 1144039658604183652) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 1144013269854847028) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 124805308399638) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 113258623778846) (lf 8560081973902582349860) (lf 1543675923)) (node (lf 103916265447573) (lf 125351036928030) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836757) (lf 1135024762163740730) (lf 14832836757) (lf 14832836757)) (node (lf 7852564533) (lf 1130525564877914172) (lf 7852564533) (lf 7852564533))) (node (node (lf 1279072875734843412) (lf 98964972503092) (lf 8560280156475442823248) (lf 1279072875734843412)) (node (lf 68723839311917) (lf 1144050653250650142) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510321741) (lf 139646433361984) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 7674521152677973508110) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825541157) (lf 1144026464464650316) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1135001672419770412) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 1135024762163953750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 720660612841160726) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8117504223624242528278) (lf 1204359)) (node (lf 3959775243) (lf 1026938371710943318) (lf 3959775243) (lf 3959775243)) (node (lf 14564335817) (lf 95663954591790) (lf 14564335817) (lf 14564335817)) (node (lf 108807751456828358694338600) (lf 1117018059967332448) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1155085) (lf 3506545) (lf 972878685319921720) (lf 1155085)) (node (lf 8781505959783715651726) (lf 94561892663326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491847) (lf 1026919677798645812) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735087) (lf 124805711134758) (lf 8523735087) (lf 8523735087))) (node (node (lf 47830836387863) (lf 783720902088310828) (lf 7010609521500759752752) (lf 47830836387863)) (node (lf 16577257623) (lf 112156629106718) (lf 16577257623) (lf 16577257623)) (node (lf 122610110881943) (lf 136347495825466) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 1044959922884509788) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805772432) (lf 117656670355514) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705583) (lf 927836086473277484) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909873183) (lf 1035940071327137868) (lf 52232909873183) (lf 52232909873183)) (node (lf 141304291885304) (lf 1153012773601722382) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1220741) (lf 3375437) (lf 999887088542007322) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 7516930055) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 1116988373153300526) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 1135032458745348196) (lf 909387) (lf 909387))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 999903581619077182) (lf 81605370723237347941498886)) (node (lf 97318524526737) (lf 918829986595848222) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843434513) (lf 112155286831162) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488242360368) (lf 127558583844968) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877015) (lf 95661404307461) (lf 8560145037491505184828) (lf 14563877015)) (node (lf 16711622837) (lf 1117010363385823262) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 117654187327552) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 882793497290637324) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 125905692565667) (lf 112159112134720) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1135001672419377196) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800657) (lf 9371909873022863589454) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 1153049057485979662) (lf 3244301) (lf 3244301)))) (node (node (node (lf 335889) (lf 3473755) (lf 1153025968546758682) (lf 335889)) (node (lf 130303739076749) (lf 138547525812320) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 98963563167796) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 1044959917515800588) (lf 1859755) (lf 1859755))) (node (node (lf 9731956877) (lf 95666437472286) (lf 999917875270238296) (lf 9731956877)) (node (lf 33538930286613) (lf 98962489376798) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761491) (lf 1135019264605519930) (lf 1761491) (lf 1761491)) (node (lf 2056419) (lf 1022425978875985968) (lf 2056419) (lf 2056419))) (node (node (lf 10403070090) (lf 1026916381612605486) (lf 1153043563551637572) (lf 10403070090)) (node (lf 4362575931) (lf 1035953265466703902) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608357357961242) (lf 138546787385408) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 8117414146134136815628) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503532199) (lf 927853682350473292) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 1144008871808548908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076773038304280612) (lf 117654187360342) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490077) (lf 1044923084413141012) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646745) (lf 3359079) (lf 936839992696242214) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 1117019160485757030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 8412634130898297126964) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 1022425977131155478) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 8926216222) (lf 7674692301558441803812) (lf 10403094675)) (node (lf 846777897163571348) (lf 138546787074078) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120960776290452) (lf 126450683035706) (lf 120960776290452) (lf 120960776290452)) (node (lf 8121147479) (lf 140754334236734) (lf 8121147479) (lf 8121147479))) (node (node (lf 52228882915351) (lf 98964972716084) (lf 1153049061915164752) (lf 52228882915351)) (node (lf 8389107765) (lf 7600842279266732589100) (lf 8389107765) (lf 8389107765)) (node (lf 16913244364) (lf 9298086866831360507980) (lf 16913244364) (lf 16913244364)) (node (lf 141304358953151) (lf 720660612304289806) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7046897705) (lf 113258758094926) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 810743596478529582) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 138546787385434) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 846764700942696470) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3473717) (lf 999887088273571862) (lf 155655)) (node (lf 11879653541) (lf 1035941173053407310) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 963865983540740142) (lf 7047028805) (lf 7047028805)) (node (lf 8781695141208057757862) (lf 1135032458745249882) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812062219) (lf 3342697) (lf 855780696961564720) (lf 1812062219)) (node (lf 105015240155279) (lf 136347495825413) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945547) (lf 927840485727911988) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906480301) (lf 1044959918186889238) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 125353251864606) (lf 1153049058962374692) (lf 14161207443)) (node (lf 12416606359) (lf 6040322078) (lf 12416606359) (lf 12416606359)) (node (lf 52232775721031) (lf 126450683084858) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130791) (lf 1022438074980466758) (lf 16712130791) (lf 16712130791))) (node (node (lf 52228882882575) (lf 98964972896308) (lf 1153049062854688862) (lf 52228882882575)) (node (lf 16912982188) (lf 9150368781461153497132) (lf 16912982188) (lf 16912982188)) (node (lf 53332690034719) (lf 8486466156383682871372) (lf 53332690034719) (lf 53332690034719)) (node (lf 140204310388927) (lf 846764700405825550) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597579) (lf 3547567) (lf 738678310154043418) (lf 1597579)) (node (lf 11745452171) (lf 1135024762768031830) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 7896125293534955274286) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899593) (lf 1135033558256894048) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 3375481) (lf 855787294031331388) (lf 112711552835723)) (node (lf 62125695688749) (lf 94564040146974) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191291231262545068174) (lf 1144013269855109172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 138001327063100) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429642899) (lf 918828890909671468) (lf 1153029268558086192) (lf 14429642899)) (node (lf 1107989974287171734) (lf 963883575726948382) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976631447) (lf 112156226453568) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956299993) (lf 720657313635139596) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11476983971) (lf 9060483130) (lf 11476983971) (lf 11476983971)) (node (lf 35738356260921) (lf 94565516656684) (lf 35738356260921) (lf 35738356260921)) (node (lf 105785658228184424664121374) (lf 8486529206778466173004) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 7674701296663068655630) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3457359) (lf 8117360110635189665818) (lf 188423)) (node (lf 103915460059301) (lf 139646903238746) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132727140365) (lf 1144009971320225838) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 1135033558256975974) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 783705509597364358) (lf 3383707) (lf 1044942876427747396) (lf 783705509597364358)) (node (lf 97318457376912) (lf 1035923578652311582) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553310987325458780586000) (lf 125351036977210) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 1022418281489170468) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 918829990421299246) (lf 8191246184813662093372) (lf 14563942553)) (node (lf 1116994424494424216) (lf 126450683035678) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691900403601495359512) (lf 6443188288) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007707) (lf 999887087602483212) (lf 1007707) (lf 1007707))) (node (node (lf 6641602578041397330052) (lf 8926265408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 8412634126500250615852) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 1026933971449806926) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260687) (lf 1153006176934510612) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253511) (lf 3375457) (lf 1153040262198132762) (lf 1253511)) (node (lf 8707709976289488486540) (lf 125353251962980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 98962086821940) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 140754333843470) (lf 1941613) (lf 1941613))) (node (node (lf 11879456909) (lf 8925954078) (lf 1044957170078908510) (lf 11879456909)) (node (lf 103916265447603) (lf 1144013269854748702) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836819) (lf 113257214492730) (lf 14832836819) (lf 14832836819)) (node (lf 1728691) (lf 1044959919931719728) (lf 1728691) (lf 1728691))) (node (node (lf 4093861901) (lf 1116988373152940039) (lf 8191345269503022563398) (lf 4093861901)) (node (lf 4094124077) (lf 1117019159478976542) (lf 4094124077) (lf 4094124077)) (node (lf 53332555817037) (lf 1135032458745249856) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606910140) (lf 1153035863212032012) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8486285992611741450374) (lf 112159112298572) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 1026915280557473836) (lf 118211393151171) (lf 118211393151171)) (node (lf 1062977070778040484) (lf 117655261151318) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522847) (lf 1153018271562596372) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3326265) (lf 7305757412386998288406) (lf 286739)) (node (lf 15637815465) (lf 1117005966346223694) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 95665028284462) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 136347495825498) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3539307) (lf 990888685782925360) (lf 13624254603)) (node (lf 105015105904783) (lf 139646903238768) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 963869282344288308) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 1130507970409906202) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 9060614174) (lf 8117414160427787976742) (lf 1220629)) (node (lf 12416508055) (lf 7516717086) (lf 12416508055) (lf 12416508055)) (node (lf 52232641372183) (lf 139646433230906) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 1022439175163199568) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551960982613777399822) (lf 1144013270325116980) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244527) (lf 810742495222071340) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701903) (lf 9371909871923351961676) (lf 69825498701903) (lf 69825498701903)) (node (lf 9445881521099734106302) (lf 990879888481943566) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 846764701211131930) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 9060483162) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521035) (lf 7896134300734210031662) (lf 6107521035) (lf 6107521035)) (node (lf 1049465172316979368) (lf 139646433362016) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 990895282852692028) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 94565516541982) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092016033906830) (lf 9150620987438333214772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 124807858618438) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972893719) (lf 1026915281966759980) (lf 1153042462697816112) (lf 5972893719)) (node (lf 66524816023593) (lf 113257214492702) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116066455) (lf 112157702848576) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 720660612170072076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1351717) (lf 9060614202) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 918828887084367916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17047478486) (lf 9150621000632472748108) (lf 17047478486) (lf 17047478486)) (node (lf 3211529) (lf 1153035863346249742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3227993) (lf 8191183115727181119514) (lf 1237127)) (node (lf 97318390243469) (lf 126452763508832) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 1144009971320356910) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941707) (lf 1135043453861691504) (lf 1941707) (lf 1941707))) (node (node (lf 1187857) (lf 3506559) (lf 140750777221190) (lf 1187857)) (node (lf 1482931) (lf 1144009971319816222) (lf 1482931) (lf 1482931)) (node (lf 114912791199944) (lf 139646432968762) (lf 114912791199944) (lf 114912791199944)) (node (lf 811059) (lf 1022438072698765348) (lf 811059) (lf 811059))) (node (node (lf 6107160603) (lf 927837189810274350) (lf 8560280145480326545468) (lf 6107160603)) (node (lf 94905178124558541550665754) (lf 139646433181726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 136347495645248) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 6936714439023520940044) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855876) (lf 8926396480) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 9371873825534146887724) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 1144027563506270286) (lf 1892579) (lf 1892579)) (node (lf 3326229) (lf 846764700808478740) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1253509) (lf 3490145) (lf 792723705108496420) (lf 1253509)) (node (lf 34637904994347) (lf 1117018060974129252) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132620) (lf 98963563216948) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194605) (lf 1022418280415428628) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027202705) (lf 9060220958) (lf 7231916400593078714404) (lf 14027202705)) (node (lf 103915996995733) (lf 117653516009502) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832787605) (lf 1026938369496236090) (lf 14832787605) (lf 14832787605)) (node (lf 8121131061) (lf 140752723574840) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241296397) (lf 1144009971790233646) (lf 8117540284307098763344) (lf 6241296397)) (node (lf 4362575925) (lf 138546787516446) (lf 4362575925) (lf 4362575925)) (node (lf 6241869901) (lf 1144040757645852736) (lf 6241869901) (lf 6241869901)) (node (lf 14093884496544902529118) (lf 720657313769357326) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825541159) (lf 112159112429644) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 1035922479812231212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 9371972927815693402198) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 8191210134026410508308) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1153025968278323222) (lf 1335429)) (node (lf 3154485291) (lf 117656804606038) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 927837185984954414) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642341) (lf 1144052852273938522) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3441009) (lf 846777895753318456) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1144050653250650119) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439695047) (lf 98963563429940) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927759) (lf 1130525562596212762) (lf 7449927759) (lf 7449927759))) (node (node (lf 12147957909) (lf 138547525812254) (lf 8560280133385698639910) (lf 12147957909)) (node (lf 12013854871) (lf 927853678659469342) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748119) (lf 126451354222650) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023639) (lf 1022439175700070488) (lf 2023639) (lf 2023639))) (node (node (lf 1319064) (lf 112159246352442) (lf 1319064) (lf 1319064)) (node (lf 69823350956079) (lf 9371756731943835041836) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451415) (lf 1135019264605634636) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304359002361) (lf 1153011674090078222) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 303109) (lf 3260743) (lf 936836693758705690) (lf 303109)) (node (lf 90671650296583557193433100) (lf 126452897726554) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 963865985285799982) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 9298194966416557129828) (lf 909421) (lf 909421))) (node (node (lf 43433863667727) (lf 3375485) (lf 936853186835775550) (lf 43433863667727)) (node (lf 91882494582086001678942224) (lf 810743593928343582) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434569) (lf 1144013269855240244) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 138003474546780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 1135001673023848492) (lf 1153029269094957112) (lf 10268893333)) (node (lf 94300641436780481642561560) (lf 117653784674334) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9076770979996205891734) (lf 1135020364117164096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 828750301762093068) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414891845003001860) (lf 138547525812282) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187618913452080) (lf 1026915279751872556) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 53332690051161) (lf 963883575995449422) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326217) (lf 8560280120191559106574) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335879) (lf 3359067) (lf 8191201130125690634266) (lf 335879)) (node (lf 130304007577741) (lf 136348368306272) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 98962489425972) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 124805308317708) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 94566925828126) (lf 1044949473497514064) (lf 3288473613)) (node (lf 1466515) (lf 927840484519739422) (lf 1466515) (lf 1466515)) (node (lf 114912656949392) (lf 112156629106746) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023651) (lf 1044959919260631078) (lf 2023651) (lf 2023651))) (node (node (lf 10403070090) (lf 95666437881902) (lf 8191327250706466537534) (lf 10403070090)) (node (lf 1548349) (lf 136347495694366) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 126450683084864) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050675216444) (lf 8117360102938608271372) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144904496058220550) (lf 139646432968709) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 94564443177004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 9371981930616901648462) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 972865490375082004) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384593) (lf 3424613) (lf 990882088713158692) (lf 1384593)) (node (lf 25841409253391) (lf 1144039658738401380) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232238784583) (lf 7600977391653600460852) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501005) (lf 1022407285433204758) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812111379) (lf 113258757996574) (lf 1153018272636338212) (lf 1812111379)) (node (lf 101716973625493) (lf 126450682773534) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564237461) (lf 1144031961552699450) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 1044959920737026108) (lf 2023543) (lf 2023543))) (node (node (lf 1279072875734843404) (lf 918833288956182580) (lf 1153042464845299792) (lf 1279072875734843404)) (node (lf 8389140541) (lf 1144052852273938462) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 927853679464792140) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 8191029986742780477454) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046766629) (lf 963883578881130574) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 1144008871808729132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 125351037239386) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260711) (lf 1153006177068728342) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 8191291199919214952470) (lf 1335431)) (node (lf 11745468587) (lf 1035945570965700694) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 95665028333614) (lf 15638077641) (lf 15638077641)) (node (lf 108807751488355205353373736) (lf 1135032458745249888) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5167751181) (lf 3539313) (lf 990893083829436472) (lf 5167751181)) (node (lf 8781505959783715618958) (lf 94562295316510) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 1035926877187604532) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449731119) (lf 124806382223408) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256524826167014998022) (lf 810742499852582956) (lf 8117414165925346115632) (lf 10256524826167014998022)) (node (lf 855785096216887446) (lf 112157702848542) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415303) (lf 138546787516474) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 140752723869788) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2617548835) (lf 117656804573242) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705567) (lf 963864884029112364) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451359) (lf 112157703012428) (lf 69825364451359) (lf 69825364451359)) (node (lf 17249059068) (lf 7674638246268285353998) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1351813) (lf 3457357) (lf 1044923084815794202) (lf 1351813)) (node (lf 90673421238059478307602444) (lf 9060614234) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 1035923578652721198) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 1144039658134306916) (lf 909355) (lf 909355))) (node (node (lf 81605370723245044590043142) (lf 3473789) (lf 140750240350270) (lf 81605370723245044590043142)) (node (lf 797232803100295312) (lf 927837185984806942) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843418185) (lf 113254932676666) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 17181728928) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 95666437570606) (lf 7674728343549600366652) (lf 10805780629)) (node (lf 16711622825) (lf 1135024762163740702) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348809) (lf 1026938369496236096) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531562716496056) (lf 891800696545394700) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 125906229436579) (lf 113258623778880) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 1144008871808335916) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738600517712) (lf 113256140849230) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326221) (lf 720658413683654676) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598033) (lf 3490139) (lf 8560181047596826542106) (lf 598033)) (node (lf 130304812884109) (lf 139646903238752) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 1116991671687921716) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 1022399588314824718) (lf 2056395) (lf 2056395))) (node (node (lf 10805715087) (lf 95666571690014) (lf 140751985180760) (lf 10805715087)) (node (lf 31339638464533) (lf 1026919677798285342) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 1144026463994478650) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 1022431476434206768) (lf 2056403) (lf 2056403))) (node (node (lf 10403070090) (lf 1035923580733145134) (lf 8117504250012521594950) (lf 10403070090)) (node (lf 68723839311931) (lf 125351842578462) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608357357895706) (lf 139646433230912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653501) (lf 1153024868095590412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745419427) (lf 927853682484691020) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 1026915279752134700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 117655261102166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522845) (lf 140748226986004) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1646761) (lf 3408231) (lf 999890387479543846) (lf 1646761)) (node (lf 105015240155307) (lf 1135033558861054054) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232104501263) (lf 8486421107193269551156) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676941) (lf 1022431474689376278) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 9060433950) (lf 8191210142822503530532) (lf 12013707411)) (node (lf 828761849185206420) (lf 139646432919582) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118761350267028) (lf 7516930106) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523800679) (lf 1022438074846249028) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696870927) (lf 98964972765236) (lf 1153042465382170712) (lf 34636696870927)) (node (lf 8389107757) (lf 7895990184446622285868) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9371873843126332932172) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 6789095451536813932558) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11342766245) (lf 113258623926350) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 9150395804158429397038) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 139646433230938) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522861) (lf 855771900197453846) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 1044923084547358742) (lf 155659)) (node (lf 12416524453) (lf 113258624057422) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 95663551889454) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 1144039658134208602) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9597722763) (lf 3359083) (lf 891809493980594224) (lf 9597722763)) (node (lf 131404458762415) (lf 136347495825415) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300559) (lf 927840486801653812) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135037413527748780) (lf 124805308432410) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013756563) (lf 125353386082334) (lf 6789194543922755797030) (lf 12013756563)) (node (lf 12819308711) (lf 6442975262) (lf 12819308711) (lf 12819308711)) (node (lf 52232775720983) (lf 7516979258) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130775) (lf 1022439174492110918) (lf 16712130775) (lf 16712130775))) (node (node (lf 52231030431767) (lf 1116991672560844852) (lf 52231030431767) (lf 52231030431767)) (node (lf 138551150149804) (lf 9297942734051098345516) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690001999) (lf 963882477960216652) (lf 53332690001999) (lf 53332690001999)) (node (lf 140204310257855) (lf 855771899660582926) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335443) (lf 3178821) (lf 747685509408800794) (lf 1335443)) (node (lf 783720904639398026) (lf 1144031962022789206) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107537483) (lf 918829987535618094) (lf 6107537483) (lf 6107537483)) (node (lf 136904835899561) (lf 1144040757645852768) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552868493) (lf 3408249) (lf 882808891795603516) (lf 112711552868493)) (node (lf 35737416622121) (lf 94564442800158) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781587041621250719886) (lf 9150611980239078457396) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718383) (lf 124807321747518) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 963864887183458348) (lf 1153030368069730352) (lf 963853893275631750)) (node (lf 1107989973884518550) (lf 113255738097694) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 118211661586583) (lf 112156629106752) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956299961) (lf 6051198665889813790732) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013854883) (lf 125353251864634) (lf 12013854883) (lf 12013854883)) (node (lf 35738356260913) (lf 1116987273641410604) (lf 35738356260913) (lf 35738356260913)) (node (lf 140202699579599) (lf 9150611993433217990732) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 1153025967741452302) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3178833) (lf 8191147086930162090010) (lf 319495)) (node (lf 95119232770189) (lf 139647037456474) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 9371981913024715604014) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 1144040757645934694) (lf 1958125) (lf 1958125))) (node (node (lf 927820697673220230) (lf 3408255) (lf 140750643003460) (lf 927820697673220230)) (node (lf 97318323159184) (lf 95665028186142) (lf 97318323159184) (lf 97318323159184)) (node (lf 101553901283135817486237712) (lf 126450682822714) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 1022420480512458788) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 927837185984806917) (lf 8117504244514963456060) (lf 14564139161)) (node (lf 34638710399003) (lf 7516930078) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691900407449987383320) (lf 125351037190208) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1007675) (lf 1044923083876270092) (lf 1007675) (lf 1007675))) (node (node (lf 8412490009117514285188) (lf 125353251864640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 918828889500385324) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 113257214640206) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 738678309751390228) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384583) (lf 3408225) (lf 8560280126788628873242) (lf 1384583)) (node (lf 8707709974640019669132) (lf 125353386180708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 98962489475124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194661) (lf 1130488178797658132) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940557) (lf 3892559879) (lf 140752387833950) (lf 14026940557)) (node (lf 101716973740197) (lf 4295442462) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564352197) (lf 1135020364117164090) (lf 14564352197) (lf 14564352197)) (node (lf 1126035161941164210) (lf 140749300326448) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 6241345549) (lf 1116988374160179246) (lf 8560280150977884684358) (lf 6241345549)) (node (lf 68723570860077) (lf 1135033558256893982) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 1144039658134208576) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606779068) (lf 8560280119092047478796) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1384489) (lf 112159246516300) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 9150611975841031946284) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 1117010363385905238) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 7674674278363839266836) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 7969840199041750106134) (lf 548883)) (node (lf 15637881001) (lf 1135020364855738446) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 1116988373153038382) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 138546787516506) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 3285391) (lf 999895885037682736) (lf 10403045515)) (node (lf 105015105872015) (lf 1135043454465704056) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606508239) (lf 963869283820683316) (lf 131406606508239) (lf 131406606508239)) (node (lf 7584211023) (lf 1130517866014703642) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 136348368306206) (lf 8191210143922015158310) (lf 10182836929063844724740)) (node (lf 16577405079) (lf 136347495432222) (lf 16577405079) (lf 16577405079)) (node (lf 103367511432038939215151174) (lf 1035953265466703930) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089207) (lf 1044959922079203408) (lf 2089207) (lf 2089207))) (node (node (lf 10551960982613777367054) (lf 8926003258) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 810742496966901804) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332689936415) (lf 112156629221452) (lf 53332689936415) (lf 53332689936415)) (node (lf 9445881521099733975230) (lf 999887087736700942) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3342661) (lf 855771900465889306) (lf 1089541)) (node (lf 26941055082509) (lf 125353251864666) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 927837187193028654) (lf 13893214411) (lf 13893214411)) (node (lf 9150634525732254580904) (lf 1135043453861691488) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828891447050372) (lf 3539321) (lf 999902482107449404) (lf 918828891447050372)) (node (lf 62125695672337) (lf 1116987273641295902) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 9371981916323250487348) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 124808529707088) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410069) (lf 94566926385196) (lf 1153049059767681072) (lf 3825410069)) (node (lf 11511056563710483300376) (lf 1117005965339246622) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798002144061571270) (lf 1144026463994478656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956185305) (lf 6789095450437302304780) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 55528894341157) (lf 136348368306234) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 963864884029161516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17047478478) (lf 9371981929517390020684) (lf 17047478478) (lf 17047478478)) (node (lf 3227913) (lf 8191327224318187470862) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3277145) (lf 1153022670011826202) (lf 1368199)) (node (lf 130304007577765) (lf 126452897726560) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 98960341942324) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941675) (lf 1144050653250650224) (lf 1941675) (lf 1941675))) (node (node (lf 1140973581) (lf 3539327) (lf 972891879459455056) (lf 1140973581)) (node (lf 12148170915) (lf 98959939239966) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 927853678659469370) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 1044959919126413348) (lf 679987) (lf 679987))) (node (node (lf 6107389979) (lf 963865986695086126) (lf 8191291221909447508030) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 125351037239326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043033) (lf 138546787336256) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727329366109) (lf 7231862344203410636812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1368103) (lf 136348368306240) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 963864884297777196) (lf 15369543875) (lf 15369543875)) (node (lf 1859779) (lf 1026933972255146062) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 855771900063236116) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384581) (lf 3514795) (lf 828752502127525924) (lf 1384581)) (node (lf 26941189349391) (lf 1135032459349426276) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 1116991671687970868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 1022420479438716948) (lf 8389501029) (lf 8389501029))) (node (node (lf 7674638256168252850316) (lf 112159112134686) (lf 7674638258362913259556) (lf 7674638256168252850316)) (node (lf 99517816152213) (lf 6040272926) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 1035945568885194810) (lf 14161584277) (lf 14161584277)) (node (lf 8389566565) (lf 1130507972691607612) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241624085) (lf 98964972453940) (lf 8191327260602071187536) (lf 6241624085)) (node (lf 68723839311925) (lf 139646433361950) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369947) (lf 136347495825472) (lf 8389369947) (lf 8389369947)) (node (lf 14093884496544902529086) (lf 1153002877996924942) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7046766631) (lf 1117004866700378188) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 9371981911925203976236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 9150621006130030886998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 1153043560330412052) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 7674737329858134196246) (lf 1597573)) (node (lf 3959791659) (lf 117656670437462) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 963865983540789294) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227529) (lf 1035953265466703968) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3457393) (lf 855785095008075832) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 1144052852743716988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 1116991671688183860) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 140754333941786) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 139646903238686) (lf 6936804530807277813808) (lf 810731505810817156)) (node (lf 12819161239) (lf 963882476215304222) (lf 12819161239) (lf 12819161239)) (node (lf 122610110881991) (lf 1135033558256894010) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 140752723837016) (lf 2039929) (lf 2039929))) (node (node (lf 1319056) (lf 113258623778874) (lf 1319056) (lf 1319056)) (node (lf 69823350956063) (lf 94562295431212) (lf 69823350956063) (lf 69823350956063)) (node (lf 52232909938719) (lf 1144026463994593356) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304291885304) (lf 7305658328797149446158) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 565253) (lf 3293511) (lf 972865490777735194) (lf 565253)) (node (lf 90673421238059478307651620) (lf 7516930053) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 1026916379263713326) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 9371981942711529554020) (lf 893003) (lf 893003))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 972881983854805054) (lf 81604190059559036492267526)) (node (lf 91882494649641645356941328) (lf 95661404307486) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192783) (lf 9298276004821570879540) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 124809469231198) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 1144008872278605868) (lf 8560226100085774745656) (lf 10805780631)) (node (lf 12416622761) (lf 117654187327518) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 1144027563506122816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315186392) (lf 846764700271607820) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 95119098552483) (lf 139646903238714) (lf 95119098552483) (lf 95119098552483)) (node (lf 4765294659) (lf 94565516705836) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051153) (lf 963883576398102606) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178765) (lf 1153042460416114702) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598023) (lf 3391835) (lf 1153024869035114522) (lf 598023)) (node (lf 103915460010125) (lf 136348502524000) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1026919677798334516) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 1022431474018287628) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 94560953024519) (lf 140751448309840) (lf 5435957261)) (node (lf 1482805) (lf 963869282075574302) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1035940071326974010) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1022420481317765168) (lf 2023635) (lf 2023635))) (node (node (lf 1269906) (lf 95666572099630) (lf 1153035866970128452) (lf 1269906)) (node (lf 35738222026805) (lf 138546787385374) (lf 35738222026805) (lf 35738222026805)) (node (lf 52233044189211) (lf 7516979264) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020088513050138345532) (lf 8560081960708442816524) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745435815) (lf 139646903238720) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1026915279752085548) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 1117005965339525198) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326231) (lf 990879888884596756) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646737) (lf 3457381) (lf 140748495519780) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 126452763590758) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 7896125296833490157620) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 1022408384944848918) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812127763) (lf 117656670355486) (lf 7674674287159932289060) (lf 1812127763)) (node (lf 103915996881045) (lf 7516667934) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 6443188282) (lf 14832672917) (lf 14832672917)) (node (lf 8523817079) (lf 936853182742134846) (lf 8523817079) (lf 8523817079))) (node (node (lf 17044242358287) (lf 927840488210939956) (lf 8560289163674697580624) (lf 17044242358287)) (node (lf 4094074925) (lf 783720897055146028) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 8412643151291691417676) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 8559964868217642598414) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3825606697) (lf 963883579015348302) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 810743594331045934) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 7516979290) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309863) (lf 792721505414152214) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 8560280124589605617686) (lf 1597575)) (node (lf 11611234467) (lf 1035945571099918422) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 1135002771931004974) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 1144039658134208608) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 999900283084193848) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 918828887084204062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 98963563479092) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718439) (lf 138000521756720) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 94566925942828) (lf 8560136023695180660784) (lf 84023517438318590189256710)) (node (lf 1107989974287270054) (lf 1117004865827602462) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441649815) (lf 139646433361978) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 140754334498910) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11208532131) (lf 8926216250) (lf 11208532131) (lf 11208532131)) (node (lf 69823216607263) (lf 94564040261676) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364418639) (lf 1117004865827766348) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249059064) (lf 1153018271159943182) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1613957) (lf 3490125) (lf 140748227035162) (lf 1613957)) (node (lf 97318390292645) (lf 136348368306266) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 95665028595758) (lf 42336231399437) (lf 42336231399437)) (node (lf 811083) (lf 9298276031209849946212) (lf 811083) (lf 811083))) (node (node (lf 113809185431691) (lf 3506557) (lf 891820489096872004) (lf 113809185431691)) (node (lf 97318457409704) (lf 963865983540641822) (lf 97318457409704) (lf 97318457409704)) (node (lf 62128917192781) (lf 117653516058682) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 17181925536) (lf 974965) (lf 974965))) (node (node (lf 12416393365) (lf 95661404307463) (lf 7969876248729490063420) (lf 12416393365)) (node (lf 16711622809) (lf 1144031961552699422) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 117655261069376) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058409375531192) (lf 936836692819181580) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 99517413531813) (lf 117656670355520) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 7896125292435443646508) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401457348696) (lf 113257214591054) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162383) (lf 1153003977911222292) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598057) (lf 3539291) (lf 8117504225823265783834) (lf 598057)) (node (lf 6936768500368374268044) (lf 139647037456480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 1135006070465839156) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056363) (lf 124805308334094) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 98964972404766) (lf 999920074293493852) (lf 11879456911)) (node (lf 33538661720085) (lf 98963563118622) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 113255738097722) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 1022435874480783408) (lf 2056371) (lf 2056371))) (node (node (lf 1812111373) (lf 95666438012974) (lf 8191291226307494019142) (lf 1812111373)) (node (lf 33539064504365) (lf 1117018059967332382) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584816600607743361050) (lf 1035953265466703936) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304224522429) (lf 8191210129628363997196) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 127005338427555) (lf 963882479369502796) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 94565516967980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307766132901) (lf 1117010363385856086) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359007) (lf 7231862348601457147924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379454317793767374980) (lf 3424615) (lf 140748629737510) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 1135033558995271782) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 918833287546896436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 1022435872735952918) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 6442696709) (lf 1153035864822644772) (lf 14161191059)) (node (lf 846776247694688404) (lf 112155286831134) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 120960373522580) (lf 136347495645242) (lf 120960373522580) (lf 120960373522580)) (node (lf 8523800663) (lf 140752723673156) (lf 8523800663) (lf 8523800663))) (node (node (lf 52228882915343) (lf 1026919680013271092) (lf 1153043564893814872) (lf 52228882915343)) (node (lf 139100905971885) (lf 783720899202629676) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034775) (lf 963882476483821644) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358887615) (lf 8559982882616152113166) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11879653543) (lf 113258758144078) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 95661807058990) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 1035953265466703962) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457327) (lf 936836693490270230) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p39417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51c03f485d8a9614ca0acc6ff0b2a13642ad885d10de205c466834f0c7a1dd20abc1590042055a95cc34f255e158295bc3bf077213e295ac0eb033201ec26952b386ea42b2958c67706e61d5a957c819104a217a956c74b0e161a7c3c651b5a36a2152425c8ab1095440e8ad85d52205465634685950dfe4652955c0ed00fd471e3a3814f0ada471a954c82510314a0632586472501220644c88809187230c407876f8e861dbc364834aa54f46e445a529d8d6e0a8414b51c58e8e0e3c0a8929d069a190c8e252a589b215fc2ac52a38e8e05442c2855ca54303b426a929f80fa0b1a94ec38f23214a6e0ca8ebca53322e44334841916a231442045f58b9217d294bc6fd0d261db294ac1e305314a4e06f80c6a5230f642f8523f90da48fa947c60d0d6d4a361058344a5170a8c1d95289885e119a943c41900fd4a163d88060a5070824318485190a2202e431880aa5031c3c3c547a98f521fe290cd2190ed949fe346876c9117222c322527d8e1a1e2a3d1c7a3116d49ee25986b8a43315bc3a288c3118e1ea43d188b510ae486431b8756a45b1d142138675245949e63d488b50ea549de1e98466a4eb1b9427d527386520ed2938c8c510a948fe3a2855d0ab618ec91f526f8ebe439a3b9c7430ee549b603b807b032549ae1f58196a4d31a643b95267994215a464b5265832a439a931c3b324c322dc45c881e90db1d0446188c70f521e8c45a885724c11e963d2886ca4c315742ad86370d821d4292cc8550f5221942e045378cee49643b642c389ba137c01642bf858601d415f45318a6e1b5c298525f886e10d4016525d8e861bf4349876ea4b7173435083eb0e22182292cd2210ead495e1d0878ca4ab080c0fe85e4a4a717342e881e4a32b46543b648878f52221c32252518c8a22d44628886a49f1e9442e524d8cea15ac925c5990e8649243a888b50f522154461919ca493166421486990e861afc360876d09a21562923c8b910ad49162198431005913462688856a48700a40aa43c1812e0f04084802ca4830a0416245f38c1a17ca43fc87f119148fe363876ca47b173c2e8802ca4771bfc2cf876c907b226441e52398cda12cc212809d089548de35b9235916e22e44495233a31a2242918c4db0a6948be2138743245b231c3d1885711861ea445a856b0ea21b042ac522b8d1a48a63a1876ea44f0ab435c52258cfa198a911c5cb0cf61792910d20f118521fe455887ea43f085415282769113222432245f587b217d290ec1512075486e07282c4a4331d142b785590d821d52137c6390c861ae413784808edb1d0c3b6521789b61b9a41dc55908962154462883aa42b051c1a2521384320aa413b521190aa483e46288b48fff22643ff520d819603240108073024d482e1d4832ea4130ccc03088090f63223c3d8520785aa1b9c0828320a40b0ee41f75203807a07f40cf81c8a40303a40cd40a98072094405451ff81fe03f437351fd8e2a049a8fdc2cd064147e601d82cd05aa045a0cbc713032d47de28985190dcd102e205840721a947d601d813f00fd47ce0cf81c6a3e301441de842f07d947be24284cea3d3172c2e783d4a18b47a4862840121a942fe85f83fb07f2430285fd0c9080242fa8f6c67d0c5947ae75683fb1d5d089e0d28226a3d3102420290c0a3cf1a848f2c42f0cc5478e0fc81f520d9478607d81168a5303ec09f81168a4714a429186e6a3bf103c24484d2a3bb0144209807ea3b743a435990d6a3b3094416351d7a11e1e0484951d5821205528e9c5cd0e961c2c37351d181c606428e7c03901511fa645987e8a39b050c0cc51cb8e82203c40b87a90f4a22d442e855b0aba1b0431b8758a3930e6405a818ca38f0d448e2c6cf0abd470e3a4867b0ec9470620e807ea37f1aa425651b9918a203a8dbd1bd0b7946d6462886489a31e8c46344cd899a01dc26851b389621702408c81116c5178e2e585e2a3531c54373519d8e861a64214876d0d8e1562411c743073a052c1b28217069d1e9e3d388229b5705441a948119c8e46748d48e450e9220443b491b91b55204672385911022215c42e87a30f4a231c40b91b50e8635a41cb87710d9246ca408ce470b221d0c8db86c70d9e46d46b483970ee2231c3d18811236746cc68a51b5a36a34528ded18d10c946de2b18e470b221d0c68a814b236d36ae3a487690d0236ac0ca91bb8ae642b28dcc68317da0dc46b451b78ab638228dac35b1ad146ce0a5834ca35334541ce8369235146c60e191af8b960f4c2f551a38de219dc1bc8752a33b391c8ce8e471a2a0d548d191a91c89467e1a686c3233d46a62c88743029615d48d487a9116a1d5435f86c30ee20d348d6c8c7235722e440851a98e86203c461834d0d921dc28d1c7432346204440b87a30f4a231c42e85910e861dc43b986c70c76052c2b08e08a34f0b2c1a551a38296468a8d2c32b0761468e1aa834f069a085c1658bed06fe32aa8d0c4b10b79467e1a786390ea546761cb8d68a337106431851998e86215442b87a90f4622d446387510c6a1db28cbc1510432156c3678352a32b19144638889917222228c9c53f0df61bb4195871ea3231d140a8834ea31f20748c6c8c51185065e2e686a303c618220cac19500e6065a8c5c3bd07e946263878792a30f161c21283d908fd18ae0398079058d18a6314807d0c55) (ReplayFast.packedGroup 6 0x1d1441d51978732465a625c04b189548be2e59342a43f006496b45378e8214da8e3c427238d05663a38158a33f1d048cf520f8e024a42906c5752565482e0fb920aa3df19a4917519d8b3246726d5c7471b55461e34a9186a3b311348f751d58e864d128d3c707268123161b992dc91731b5c99248b38e96495a458c747234d047e022811e9157172497748a9809e4b9a451c743241d2286383933691331d1495248978e824ac2447c691243d2236026920c911702240a9487b81124752439c0e523b10d3e3a3834e8bb3171c2ec45f18b9217c20d9c035036506d601a81b4836300d40d843c7806e0f1a04fc031013d04860228120823b011408e410f8066043a05bc043016d02ee02180ba8173010c05c40bd808602f20eac04703a9074e02381d2879300dc1e443dd80920f721efc04907bd0f6e02483da87c301241f047718e861dc23ecc8b90fb121be45c8872906b231443d47df918a1f7a3fac88f0fe91f1644787c49067223c41a482b914620aa3f9c8a30fe51f4645187d08f93228c3e44825914620ca403c825100d1ff641287fc8fcb20943f247dd904a1f7241fc86f107d1f8e43787e28fb721bc3ed48859132222a441c899112d21d645588a8900722ac401482f915621d240dc81b105d218e40d888490a7206c4294839903620e2414c8631105200643188008fef218c3fb47ed90c61fb23f7c8b310511ed645887ee8da322843684645911a1912030c7b500c11ece3d980608f5b1eb403047ab8f5601822f9c68b0b9217ca42bc59d073a05441a686cf0e860d3c32186c90c7a1dd446388b910ae1582934c74324d10d2e3a3834a86a71d1c1a9434d8e8e0d321a8c74706a11d463a087508eb31d043ac47578e821d5a3bac7430ee915763a2855c8ac31d142b045598e8a15622adc7450ab5157e3a2855e8bb7171c2ed45dd8b8e17729a5c04b26954a4e0259292a4fb1d2c93e51fd809a47f2054c0e5015149562e59254a40b0144902523b8d3248ea8f9c1fd23e514a601d8528a3c300ec8f041e5809e07921f8c05107e10fd602883f487df01441f743ed80a20fb21f9c05107e5462e028918a8f1f1d2c3c7478d8e961e323c8c74b0f211e2e3a5878a8f271d2c3c951898e9646220e3c03d038d1d9e3a48766815f00e405740ab807202aa0d5c5d103550f0e2e783c2822f00ec08b40cb8096032a304c5cd0c11049e02681268193012c06440c580960312063c04b018d02b601c80ac816300e405845e58b9617922f4c5cb0bd1181e2e686068c0b173430246038b9a180a300c5cd0c01071601e81c4839b00f40e641c9807a07220e5c03d03950f5601f83d4a3471d048d145e78b96179a2f5c5cb0bd51da63a487688ecb1d243b247638e921d8a997c03d265d494e0279252a3d300fc8f44c4b818a02445f9c0930cc52e1e5f98b87183e0a945dd4b8785520ab45c34bf39ae2312c1518bf2a6a70fc42e783bf0dcd4d467958fbd02be3fca9a7c6e70216450a270c4e109c600b28a1c65b0cb2026491e510da28617bc886534d8daa1cda9a5c093018d4d2633981af046d4d1e0288530a68b1a5c37e8774a687174432d81c904c5120621284b109014cc619f9330a6830cfc0918322a667048c999533f8e0e152c39d52d7804a10dc96b533d89b613f299dc14503354ce609d81390e754cde2a7853489d713ac3735335885e12a2999c54f0a614cc619e807ea65f019c00e81c8a65b3ce47e7816d21714cae7bd8f2302be3db27c6d039200605dc7c653078032006c0aa48199032209498352798e8249e2994d29710e3463443853278432230e1cd88c2a533171445bd299116d230e34d880f8e82230a3d4c7a9101d4c9628a873aa6471bbc33787538e821d4a402c8050ff722643fd532182be3a1a98fd0291f92057c799518fa31e0ec23aac7410ea9469e10c91a6a63b3f740af8f48a6370904331531980da4c5e035819aa62b3f74989cf4902be40fa907c4d90b2a156a461c753241e230a422c89910894c462ca876ca61f207c1d950319e6e057c8164fd1807600e401f8fd11e76057c8185279a4f2203a986c8c10f4e0eba985c46f13754c2616582e0a60f233c92e487790ee226440253058dca13f2981c03b007a4c06166833b05f94bfe0d78ec6a5fb07a476a52fb85ba0b7c1d642bd80d601bc15e52f9a372207297bc03b007e13f427f853b0ac616f242ac855118a21942de52f58a9614ba979c89910ed14de2b385830a6d1efe02188b10f7e02e2978c74b050a0e8a977c6930be11ebe45187af00c14b069608060a5db2ae41cd8ae6a597018496581b0a5d7480c19152e990ea22ac45d52e7850207923e7c8b10f9d4b96440885aa5c7159c92552e18a1227da96fd2dd172e0d8c5c652dd86ce0de462747c791661f1a08fc0f3023d36ee96e857f0b02160c6dd52dda5ba37342c98de8a5bb16542cc8db6a5b736f42cf8ddaa5b337842c38dc29b6b16242c68db4a5af0fc4256489f9156227c36852d591621efa969c6fd0d2614d4299857d07ae1dd443f85f08f7322cc3dc52d1809a013c19152cf86de0d7462b52cd946228bc03f4a4b9492292c03f52cb8fd21eb2964c88110094b1e075819a8f6301843d8884ea58b0bcc1c152c1a5821eba961c0e92399213642692c1914621223f5c8a30fd54afe5398a7500fd4af6070807ea577)) (q (ReplayFast.packedGroup 6 0x14c439b830921461c6461d85811861533e03e807509a5531639a863087c34db49ab83e1298653121f0d36d29920f8426194ce87c34db4a6494d107c212fca6747bf810a1efaa68c4b7299f4fbc86b43e1a6da5324386878f07c24fbc412d0e721ae16dc87143e1a7de439c86b93ef057e08a428184c10b724374a6782c501ca037c7a48f930062010c041809f0f761edc41292d5017252740c290090a3e4334184831707c2428c83f81d129961ebaa67c1e70416083410281ff214643a483b907f006a067402394cb0f5a1eac3f487b5299b06cc30681d4a99704bc2798fdca7df03a49f782c4a993065484954c781c64ceaa46c6692919531695a9092a98703b4269807d0589530633486f106de1d4aa5fc2cd291152f638986a303c6180aa5dc64d0cc20982a5cc6830ed10c96227845d0cc50c7619286d9063952de107841f0e6a18caa5ac719066152ce27386e6a963041c37354af859a1b9aa56c1a3039152ae1778116a953178431954a78f76027a187c30f060a1b9aa51c3150dcd2186a51809e8f8b1f1443054a5811202aa3f3c1d50f6a1f9aa51c7b90f81528633f8663048e1792a4fc2d50059527604180baa8e751cc3e1549b810e036c063476fa31a46e43b75499903e20748d5918d0edd525e37186d506451b163a386c5110a2054465876e8d8b1b143669495a452524e8d6834aa923039c055548f840a0722a46d2370ea1522e92f945ca9131c2418f5287807e4a1a007d28500c21f4c41c8121001e0f6aa43cc7117760d7c665548590ea1c729e9c59527a5520e16184fca90309248e748ad8dd61bdc38e88ad114a4bcc8c685d90c6a48a2a3fd2e90bb151f6364834aa8f703448445479827e0bcc1a25477810a02e2a3ac0d31f0551ce3e8811c9fbf00cc01b80351fbd51c60ab810aa5e3037c14292f1189520a606987ed0f6518763d988290c3922ae270853290ff1bf492e887f11554ace20692b2a8df21d4464546d833a06c2a35c24d038d4b7e1b0837706da2e5a462d2df118a0d741b78b8aa8d346f42e054678cee1d5aa32d2210ea9518e07180b0a8c30374064545f8d420784304545d8d42198aa2dc08f02a9516606d80b0a8af05dc7c354558dd21d52a29c2cb06ae0d32a28c35b06e22e92a27c0730589213e942884ea89b1bdc3b8484f909e1512a1fc397287d512e33a8756a893040409354478c761562a22c2cd0676070c17e544382ae40baa20c33b284950fe46688bf0ee61dc431a86bf0ea150de0a8838f286d50f675e86e699b333942588cd8a8770654a1cc157207d50de1ae919ea86b08648c854338d061d92a0fc709283d50ae42f924f25522334a1554318d421c441f58600a85f107c319542d835e1bcc2ed542b873a1dcc3b8863d0d920d4aa13c39f284d50a61b188b0a84f1a6c3b95425859a0beaa11c4b1206922ce38786a71165508616981e49b570e6410c8daaa83f0cec39d541d8732086442f92a91b55506e166833b05f1506610e829aa82f0874331541582a20d425e3c675178d504e337867717c931fe63f84b1190d50461ba90b2a81f10bc9e4c6a127915036381878ea817021c01654098cee1d42a03c7050c1105660a78158a7371bc49cd5405838617925e3c677178d500e3058602a803070c2f553ff86f64ff63788754a7f71ebc3e153f98dd24d9a9fbc66104c91f963f2885ea7eb038c2354cb3a7ea32cc1b08d1ca7eb0dec1b48c5aa7e710bc2d553f180ea4fbe03c8192a7db15a486f53eb80ee06629f4c4db09f54f9e1e584f8a7cb01cc26a53e382960d329f0c2590cc54f7e3e387aca7bb070c9edc67f0bd54f661ac8217069d4f5e3b893d5a37a16fa960c8b70b7d131e96084c6a7a71bdc37493c0a7a319bc3778750a36b46d49b753cf8122032a9e6c08b239d4f2e2b6855ca7930fac25153c78c3e4d8a9e2c70b0d3e1e2a9e1c67706e61d4a9e0d1990ab218dc31d875124421db29dfd1ad0ee14ef629f85bea777209442453b9a31a156431d876ca76f065485e53b58a761c6a9d9d2210ea54ec60d181c4a75f0ee41f653ada54e0d329d5c32b016a3e829d4c69f0e16104420f8600a74f1a7c38586090c024e961018632a7470f149d0c4db09f14e7e45f8750a73b491c2ac539b86f61d6240dc3c7103601829ccc67b0ec54e5e62584a687a319f41e885e2a72b493c36853938cf6178a9c8c08f01894e3e2a8873aa71b1e8c453538b8dd6183c38e5389841e18c29c3c7b30fee074a9c2c50f109621629c1c13f022d4e06165834ca6ff023c065537d8b960f4c27e937ba3fe045a9bcd0e921ba1c648515369829a4da23e7c7cf0f554dde383854f0e7549de33e9276a6eb1a043b153738d4e4dc6381878aa6df15942138898a6db1a9c93e53418aca4d029b5c6a70f214da62ad91b5a36a16fa9b3c57126cb19d43a853638cfa0f4c2f151878962461a9aec21926b94d86374935f8cea15ac9a192110ea14d761b4875926b74a9c1a753598d021d929abc6a524f94d5634085790ec54d1628b8554a68713642b59341884e156299bc20d0c594c962148558856f1ecc40082b6a5df14fc38d52e784320d4a96ec20d0c614b5e38192d38d4a1e2a95cc0df0191129632a84a4a5670ee41f8487d911221f2958d24f0ab14a96307871aa5231d0c96952578e8e4ae28cac743232909be34e826e9077) (q (ReplayFast.packedGroup 6 0x1f340028139027656047d08fb10bf61c647dd40058f9a00142a380471f3601247d5804d1cca0c6c18a830d26a63e842fd8fbb0e3215547d847cd800a151c0238f9b00923eac0268e65062e0c6c18a8fa726a6078c9568965152a0e544e840058a8e0b5c0238f9b00923eac00280531cca398c38b8a411ede043c3e688532b1201247d5805300ae140c28f85451f612906ac4958305d24cfa2a3c0471f3601247d58411148255fc2a34a4180923eac2098fbb08223ec416b80471f36001402980551ede043c3e5880b061a52d47d04547808e3e6cac380491f56104c7dd84111f620b5c0238f9b00a6015c02a8e651cc61c6418d831506621b9c40684ed10a629047db85690a8d29ae38c85d514d5260616e85d513015626026831b062a0c3439c85fb26a5561e1868fa0ab0b011c7cd80491f5617ec0f18fbb0e322a541ca8964ab07149c29686e6a947149c29694a2ab0301ec1f883bf0636528aabfc31b061a1cea8fed1fd294555f609a81391ede0b747d0557b833e0712abcc0e5239d55de0ff820d0c0d55d60e492030412180aab9c5eb0412178a611c4bf096e308aab8c68504cd55be0a091e0aa071baca81556d81ca03b4235556b8e4e1b9a9fac0eb27e955a6074933aaacf152c39b556589fa118427d55638e120c829e0c6ff09b2159c9e0520f8b92483aab0c137024d557e3a892112649548615f81952a4155769e192352a65556e3a89559a71a1c6aaabc4b70cd2159c3a888bf0f4a17029cfd24f0cd24e7aaaac5f10e360f5c29d852eaaa7422485a83a9213155463529188906b20d445a554f917a220c35a554d87d61c4429753118dfe4c42aa5c6150e35552634095478af21da28f3c5cd23cd55168c69296aa874aa44679228aa831834a9fc68b2a6554f62c285beaa7748a431e834aaa731c74a9bc875112954d61568236a6130cac98455338cda0ab435b553184120732a97d3830e7554b620c83d4aa571a341c886c4aa53187c39e552787b248ec2cf88cb108a11faa92c567264a548e92788bf0ead54861569092aa3f15ec871551d832a055c0a8903eaa371394a8b5519a5f20ebaa8bc74b0e1e52baa8ac83f1135544e10b834aaa23182c15086b6aa1f182c9b1550d8e261b9aa00c68d0dee1854a729228a3631a148d84bfb8cd22fec99186ef06ea1d442b78c18984f0f2c1e14bfb97f60dd41b48bfe97f719a43ab87530ade15dc35f86f117f619a43468c27180e30dc60c9363072250043059229055a542ea7a88caaa130f4c33e85eb05ee13faa00c3d30cfa50045bf5507838619fc130486f90de224aa42d4851191541626d8554aa0718542ec5501828a4b1aa7fc68d0b0647bc3b654fd8ffa2272a7dc26904ca06e4110802ca9f315d41b48756a9ef18342ec54f591061adaa79c6d70e7953c63ce941ea9df1c2419d91faa9db1bc41b18752a9d71e942df54e9897e15c42de54e787a613faa02c67f2809539691986b49023204471054e3899a135407084aca8bb040c08287290dcd47c61f883ed23e25172396c7350e5a0c3430154e1820a040c37354df810e036c8e780ab29360314a6ec42f0d52252aa6dc13523fa47e437354d98f6a1eaaa6bc13b0a3e049aa03c6470caa11aa238c62d280e18ca234c4710c9a11a2a6ac46508a6198a416c7ed1059534e33f85e48f6b1ed40e9826b01895316327866108d9449e20e84d48faf107ca6244ab90721f5a252c4a50955200634f8792856b1ecc40082b487c306541f090e69f3f22cc1624c2d8c621ee603c855487c30f843dc82a911661c3c9698c2d0b1e30b42c38abe8f7306543dc88b329a51ee63dc847307c24f141f994d509a603b4070912708fa3e7aa6ac7b9096e065486b47b9832a1ee421d84bf1166534c86b94d12125534e03b807d058a424aa68c0ed09a937be03985548f7306541f08def0f71532e22d84d4a7d7039c2694defa12603946f790d70b72437445982c500fa01e4106820b299615526f7cebd116603943a582bf058a530c121807d0d4a1eee19284d48f7306541f093c50f72033426190931e92435c0678f9327d60b14a61807d00f208340ff820b25ae12342aa90e920fe428c8668def21b91ee60ca83e129921eec7a48f930f7205fc0c2903f201204044598127289f01e4a2747b981061ee23e0c11d001a074a3dcc0b90f821ee404f8229299b22cc15f47bb832a3d2406f93eb058a07fc102820d03ce0afc114819521d241dc83f94cd0f76027c04080c4a99b1fac3f9819d2999532e3818738a7d71a9c1428790985b30b42c58abc90c3021443094769bdf141438c85ef1bdd4e1e387878ea66b104c1f94c3b8d4a4cd2618c14527d625225bdc6470caa11b24a6c70f25a5252e3429416929305142aa43e1832a0f824a3d1b90f6f20741d843e187c24db49ab87b712920acc15882a921ae439c41291db096e13042dc820f040608244a3894b21ba428c83f9077033a532c9c349498f6e0f84154936d26ae4f145bd90d721ce476c25b85b91292253486e841f298a01fc9bb863096f71edc1f082ad055249f432a86570c8e4db49ab93c500ee0a8486b91db096e12fc3168b7b1846029c23585e104c51ede1f082ad05660aa4386878f26da4d5c266843b21ce30c426980e101ce3e4c7a48083013e1edc96a80b70b1e5272618d0e7083a103c20d90e921ba) (ReplayFast.packedGroup 6 0x172c2e6862904011fa67ca8e87189e053c632420193963edc20d95850f9a1c5c1bf865b0d0608a4ac58ebb18f6051c1a282010416081c0f38e9b1d3a3a64131819d19261fc43f481b30baa56247554c938b9a173c0ea81d30bde09c47568e5f091a0fba63dceb30b963a8498b82571d3215cc2b48c7b1f2a0cac27a8eab0baa351a63dc5cb18f6115c75585d5192556362ea8eaaab17272c7db841b0d060dfc91795909f6f272c3e68fb700fa107420a958c9f6f5614341837f139648bc3e687170dc234acac58ebb0e32563c7db84f92b2315e426a4fb78cb61a0c8f484571f6e3a82ac7cebb0e321c5c370958d23d215e427d94791d41563638b86e109f213f43af94791a51562eac28eb0ab13115c8f455878042045aac2c68306fe272c91787cd0e2e1b842e585cd1cca4cec0cd807b00f204f43178d292b031d7c27d4f178daa1b842e685cf0a6a14cc24483ee93971f3438b837f0b96173434189cb1cca4c64431933b033601ec03c813d0c5e2a543af8d299e423c5c38c8eec93973af44e587cd06fe1a0c3af8d28a3d71b5437185cd0ba207941d083209a57172c2e686289a531c5c2e585cd1d663abc2db8eb70c5256047498ead009247ac75787170cb208a475d95851d4234a40fd91e909ea11b4734825704a200cc0978f951d3a1e7c35980d9056a1e046368c5b071a3a9a694ceaf1d6619642e585cd08ce3aac2208c7b065634a43078d2aab0b1b543718147068a1554100851b064e31f63c0879e98f7172c2e68c7d0c1e31eaac0ceaf1d661c5c32c85cb0ba201ec03e841f082e0d140e48ebb08ce3aac7508e990baa1104694832b18f5272e75e875f1d66272c758557f8b96174410481c8a997082413154b58afe4b4626c855aa45f01ac03a80e701da48ba749c5cd0b9e145c1f84e0b88aa10541ea47cd8f9a1d7c94d4e0381f613fa535c6d50dc64b424e5c5bb1d5d259601d8a6a8f9b1a0c3e6837f0dc2272c701931912c9380e2e58e931d6615a47058e0d0c1a380a705c5cd1c153a4e2e685cb0c523aea61bc41b1bde134a4e5c6e1139600fc01d84fe93971a0c3e6837f271e3acc341837f0ec61e544e5938f06aa1b842e585cd1d265604ac28eaf186e13e420a93bb29963aec99b94b4a997182ca654c37ab0a3abc2e587330e5e15442a98ebb2afe3a741548569262e095c9dd80e71d323aac2ea8c37259a08460eb8210ab0b16ec758872f1d761accabf8e9cab034e3c2e685cf102256147539581095e16dc2dd8eb71d621cbc2a8854b1d760fc475685ef1d36194432c85b107460a3c2535585872215a467e5581a71e3abc92e88cd119e1e943d383b107660ca415095810a76152c2e185830b123772ac0c6d50dc213e439e93bb0c1652d2abfc251262d3a4e2b48e930c16532c399931704ae094474c8e9d2afe13d49dd8f951d5e1acc65a557f8b963aac2ea8e06a9971b54370873d1d6216ec75784f909f614a49dd8e8702ce39529ddc41501ce115c26a4e938dc23aeca65872f1d6216ec7498eae93974e3c4e593baaafb231c8d5834ca7773acc2b48d4a93974e3c4e58eb30ad233024e5d38f13961cc439793ba9d27039c20e84d508ae13e2635c5cb0b9a01a4033862c93971b543708ebb13964c5c39e8eb30ad255f43068c6b1d2555f62e58d4698d714a427d49cb84ae272c6358eb2aadf0e6c40c88b098d7172c2b48d4693971b842e6860d139631ac7498089247a03ec7ca873309f53a4e2e68d49029e15a4749538f9cca1b54431938ea9973acc75d8e551312059c0b68e8723c239a2a5ac65b04c648bc03a80790412528e0cd8ebaa71f4e3c0cd89890e794eee4c486e10b96173427d84f9022e03e420c862d0406525a9c7c86326754c5e7598e5502ce05b4743956f1cd139967328143262d4b6e07394ca9f77051c03f8fb78416081c1314fb181ce133a7d4c1e506453e8610381c89f371dac6dd92da9f2b3a8474c82dd1cd13c562e585cd0c593a0e7838f150a123a0a732c86323991f363e68af1032a055c7438e63829a33da3e6c7cd029e052c5a04a958dc213ea535c0fb1483022491e49898b9617344c0c07b00f218b24b2c8632676066c09e84fa90c701d407480e3245d214603a819a901b1d7c75e47cd832a1cb23d8c85f25520d32396c1571d0d186e214855c8bff053c6fc45fd883a151607684d286674be41d9431b8d1a1bdc9144005808a00147bc41db8f62150a02bc33310a2151202ac4070b7211d41ed93bb0989014e323864f0535001602480471f563e6c18d85fb0bfa17fc00287370e5a1ce2002ce631cca011c7cd80491f560c6c2ff85fb000a1f340298fb1062a076ca5985e30bd219fcabd40538f9a174c0238f9b061a3e840248fab063617ec7dd85ed00a6015c02a87190c36218c406831706663e9c95695848f9b00140238f9b061a3e847318e6500923eac18d85ff29c217ec7dd92031f2a1f347d88719131255f416e81171edd1f360238f9b000a480c7ca8e631cca01247d5831b0bfe17ec7dd83150dce52cc2748fa913023dba18dc005008e3e6c0248fab009a3994731831b062a0c34ac180491f564acc7d080471f3639949a9807d0822104c9c78fb10f9a480cabd88538cfe178a3e6cfbb1f523e542f48a6a8a8f03e408b4005808e3e6c0248fab1cca398ca5180471f3601247d58e651cc6)))) (q (q (ReplayFast.packedGroup 6 0x8f23fbc41929511fb609d851b024d06c60ce87f710161fb40d881d305460cba0eac7f703a931a62928105024d315e24c934a948312741f64833841e081c2f2482b89b6152c27e400390664a1400183da905303b48e047e984c2099c07280aa8e5b023c91e44219daa290219ac65b06690fde0258063053e0b121f1c391073a2b42100ce6f1d8a3bac16f8e6c80ab1a0c10083e30cb61b8c02a83f7084231ec17d43f78cb656749c7433584ce567c13240558d06080432d87691d460154130826701ca0cd4755846109ee52943f4433580aa3a6411482010d061d9432d959d07c6098413380e5066a3aec2ea882906763a8c1fb82df1cd21cb49c143f78b960fda414cebb1d32175475186e30b963a8417c82d907ef31a41ad8c56866b3a6401a8ea30e2e1b8c2e585cd0ba21cc499b872f131208348ee8ea105f20fdc20e8eb1058a3ab416c81f31d5e04cc0248335074a3a9c45482851d36397c414946c866b0cd46368c671012130c942405584023a8c341876507c61c5c3b485cb0b9a01541268e9d10563aac01b8c6b1d761cc4abf82091d420b5c97e862d075607dc19a83f7082610744048ead1d5e012406c928498d701541268e9d04023a8c34183e30ed21b542e585d10c161f34750873d075631ac65681c91cd201f416d92db18da32763598eae98d71b8cacc482b80aa0934341820107c61da464e87cd86763e8202ac2010d060f8c32d82652b3e0cec02a40818dc20f1427e40558d06196c1008265054239543b283e30f2a56743b486d50cb21b8437185cb0b9a08a417d84f31d621cf4305933718d6104c20c841d07ee3ab47558eaf08d60edc22180d700aa1f3473980f9247a0f1c040882b294d1f3608c85090a6a36146c68d831b0e1a2c3e69296a5fb1b8c97e82fb1d4204cc2798eb0a5fb0bd43998e6902623ac2079c12901e604726afc6111abd36b63068dac9d833b0497e8eceab47036cad0c087018932b610085cb0ba21a0c0e4807500f232b2acec03d0072099a656c1170e5b0084aa380aa87c70f8c34182010e5a1da4ace865b0dc613cc17d959f04ce039499d85791959567e2e585d1291d56762e5868304021da439684f30dc60f8c17d865b0ba2099413081c900ea01e4aa394a50336566e3f48ea2ab3313cc17d4cad9d46196c13394a509e61fa674381611cd11cb61f1868304021da42e585cd0ba2173c3968c9d2b2e01f43f488a90b9e172cacb840d083201f403d80770dc617342e884f703360bec7508eb11d763a6c75681c91cde1c642f78cac8fd3173c2e5868304021da4396959700fa01ec03b83e30cb61b8c2e884f705f6072413387e903363a82acbc57907a91fa637182010d061da41f1872d193a0934072846109ee0be4a5291e900f6066c7518ea7074a1fa264ec65b0dc6172c2e8826504c2118427b91e905f601f40e4472d87c608043964c7bab0204f490082648e5b06542e685cb0c523a847518eb11d761c643968e9d07563272396c5cd0b9618a475d8eab1d423ac438c8c7b1d461744102946b1caa0594396559581d2564e09e819a9cdf564c73782d91cd5564e16d82dd1d8d31ee7518ea10dc6172c74c82f905b231eaac0c13d23a10f8e2e585cd0c521a0c32d820108420f8a965c45b01553b060fa81ef1d81374e0ce92ca8843050c0cd80e901c609921f1c68304021da42bc85cb0d0608043b4865b1ba6099c1f1826104161d94ac084f701ca0b143288ed5294a02ac8fa808709e61e7c21083a1099a462414f85a7061a3a8c75d8ead1d3239cc7558eb11d0e3a9c28485d5068e33b2ac0c6e30b96173c17f8e65068a051cac0846107a9374e34182010ed21b847d082f51ba65624ac7d3bb25b6106c27e4dd39f420bd41008dd3049a5622ac5c0df050a0b12ac4cea31cd251c60b58e549ba73e8417a8207007a0f8c34182010eca1b8432d86e304ca374c027830d2b12021ca38923c9ba717346e98ea31d763abc7568e9b1d3a17bc35988110f0235a41d38ea69ba7194432c84a30b9a3aec7578ead1d363adc74e86b31ba5562632885cd0ba20794ac2c30728313b5600c806301550f8e34182010cb63b541f1826107eb0bd47d043e38d0608043b28ed5027e00ec028865b04160d1417a826712ca039403f82c5081a196c36a86510b9617342e7879f07421e4c1f183f5093a0a7c186958487c71b543288793081a172c1f1852b293656167518ebb1d4e39cc7558e5f1d0e3a642ea8183068e2bcaac0c6e109f93b561008ea31cd205843964ed39da63b940f58ed49da707e40f78ed29d27104474954019d623adc2dc8eae9ba711d42f78dd2a63301d403983449ccb01ec03e83449c3339a474381631d6535ae3339400994f04dc0c8486380d6218a02ac50500a932766b78d63192718346b54c7b8baa329a2a3c1350a8d1f36333950a84031f34100819518f63aea100cc9304021f341bf86e10d06182c64e8ea12632218c99d819b1a5204f4ac04c9d8b96173464e860f19360cac6a94c9d993a0cac6aa4c9384021f3438b837f0b9617343418e652b0a3aec649868306fe39943e687172b0a3aec1008e18ab0b172c2e6820f0c5e01ec1a24fa18b9617447d04e198b9638627dbc5cb1f6e386630786111c313ede2e585cd1927385c30a8e2098f71c5c69549cb8dc213e23f8c467004202aa100c7cd0e2e) (q (ReplayFast.packedGroup 6 0xcac88b4e3b9c76183c7224e498c2a3922231c45108c6198ab41c7070a655a06213855eacff5124055482da5aa20b2b3ec0e5016159ee323865508cd59ceb39908cacf31a4435b56778c3e1c143015243804a490ab3ad02902ca3ccab39cfc902c640a2b36cb7306562b92b30d66d2cc22fd2b38c05107d200b2aedc36b2bb521be333860d2a8221bca1653978cae196c3309396acdf04ec093566d855a0a8c626566b8c2238dab34c10902a9599e13295b328315996209965eacc703b4163566185522e22949c29725260a7ab2fd5730c62178a92ad25503c959763368238acb717948cd85eaacb319fc12585e50bd6106496e56578c6e157ab2ac5eb2ae60712322c4270c8a2214954885b238d4e7698884d90b2a4e744635653a49e1572b28c089015d593e44388908bb74bcc44185db045a1adab26c2cd037258fab25c139024d59260f18713297a0c7c30583290e39591e30586b6ac8b0aa4a85564381f2049ab20c6152bd558fe11181dd035558f633786ef0bb557ae34895eaac7707840d556398d0a11bab1ac59d0ade053491f5485a90a0c6ab13c20f0c65542e346866706361854a8547a986ae199cb1a87a92c4d58de1b582a3042a4d22b1ac1af042e54d294ec6a3297a078c305929cac3b22d431e961cac6716740a887730ee218f431d86c724ad58c620983eca51f0aa4947562f8d2e1834af5548f8d0a55c4a478264ac5b008c0138154ac571d1c213814f110a1574344857d0f1554e6a9c86b6a9db008c10f87e89e9b02741bb8f4ca7674ecc9145429a9da4a9ca14562985960d849f1562785960d7ca89554386b6550a02bc13300ad1eee07387baa9171734a454001808a0002948c5c9252106c60f981b0ab330fe4acc43f780ce0fdaa92c5812a4952862e594a0a6d315a49b4535380a24d4a41dc4271075465e3a39196abd719a4af54def82ee37ba63dc35918f502e604280b8aa1b494ca864861819e2182a6dc0f929b5549e34c95268faf083c3eb4c2d883e30b2aabc58f2aad003e096800ea697034c9a556258b9652ba041c0d30105108601c8420ac4704f4963538b8df24e2ab0ac0e52c29581e1049606ac430514ad6516f886645baa41c11329051fde10487f6a8db07a4a3648638c92218a917c649245d540e3339502866b192419a54bf867652fa907c695241d517e389945ea93b033ca4e546b840a51aaa3dc0d328f551d606c9474978f19a45e354138cd2504a08fc129023d22a60ff88a890e7082c439400381b6000a775c0871dd50016021800490031c2c40053af881a4eba902c40d240947ce01e91f2ac3f187c3cf551986ae0aa4a8c55fb85a257ea984c6ed261154661c695191b0558768dc834aac37053c2ae561986fe1d92aa1c391029e550c1a756178c6a18e4a4a52bb84164aeab0ac205049a0b1ab09c205038958461068632905b101c06c87aa8793039c05841b3880a175405591cf087608a41e4882d0365574e207848907e5048627786e6801f142407b81208007021ca4d86a90189000600780030002574ab07c07d00ee0b12b06c045025a1ebab05c5e3038d2fce03e8077058d06ce0f785d5033a06ca005c00b01750a4e112829317e5582635484a6ac0f17840e4560581ca5782b01c0e708b65292b00d3a70c5120a6323865704c1025e1068828812b025c04a8662abff03ac26a55c981ce5722afec54b0c5157ee167802cabf303b426755f7892257d607084ceabe70b3c168925eabe309fc06f8c4aabdf109422455eda46a1ae2af5c2a90d6d57a636b873aa8e7103c1f752fd8e961a9c3c586d50cc537be97e80f728e50a7603b8dee852b0a7432b829484f71a4413d55e78c3e52f2af2c67b0ed15776aee8466abc71c5429a54f78cce53daaf0c089239d577e33494eca2df02948b1c22101313ebe7d7916f08ee458aaeec685239e11a2aedc1af21d5576616a810aa9630fb4a5483f082130424a5855d78c5246be33e91aeabab091c33155d38fa60482ae8c19d03a5573e19280aaab9b006c0098141083601faae5c41100fd4d2e042934aab93115c05555c7832a420a965c0e7259509a639294e084bf097c3278268a907008400d8013004e520a255c12109560f7aa86c02703ca0b54a8655af828e56baae2c41307e1570e20f85548f8b071442981c88b4b1184055455781c6473a05cc0d308f216dc2ab80b90f8a1692ae0c70d0b4e39b2adfc20f00fd56f606e81988fab202c3ea55bb8c9a12b2adcd4e1024d56de18983190dcd56d620883ecab67021c06d80aa86170c2c18186e6a3bb08248ee55b19232245c03f47918d4a1e42ad7c20f068956b620d8554ab57004c00d807eab53004400c807e85cf0b9c37355a780e601dca8255a5a9c21fb2ad0c3bb07a9566602483b7103555ee315821d289d52a63508602a94f0bcc9c1544981160234331538f8a3647029abc1fd2af54d2e23b80b8a5fb05dca3b409f80f201f409385550e125382041c0830886027a8e0c13b28913bae06d91ce9d4f136c29c4e6f8072038c03f4487890e124c3314831883613521edc3f9076e0f6c3f7c3c70fde20c2736c6a50f253616252842f09462dec35495a09b070d5c1c688b0995b1ba43a94c7b8722085c3b74c6d8b4e4d5a635c37f29710a2624b849f0cc509fe13f82890cc508f603c807b0bf618c211ac2350c72) (ReplayFast.packedGroup 6 0x48d4b825801872e168c93457ff829a40eabfec6750aee1d5aadfc41d2b7d20ee2b6883aaff70cac376871caff31a649ce57f78d1a4e7241dc679013a20eabfac7030f2a4b4abf9c2ad24f55fc62c497ef8dfe49fabf6c7090e795fae2b485beafd312dc33485bd116e1d42bf3c8650b7d5f962b797caafc71e8c9e857e18dee1db2befc56727a15f768c69736afb72dec278940690bb136c42e57d98d821d426e9c5ad09451fce38187928fa307a46e947c18fa21fcc3e057d784a258129efc417007e012c06f92ba81eb04c407a93deafab03941635261a4c24c8abe9c1ff053d5f4601097cf80e6045a9cac74526de13649ca57cd91761d4abe5c4d90b264c92974d63d25d24f4230dc14f0ad2160430d57c991062052be3c50109ba0f52be2c4271109215e1ce8856aecf172cbb357c38e9252bab60c67d2d8159161ca9644817305fc05c53c18b064f02a0bc749282d58ee169963aa85b19cca1654d9808e5362be0c0750c655efe213856508955ef60d19574af77437c7ec816d1e895ee6323927cae271c2cb8957b78cf65c0abdac6152f5d5ece44197aeaa6f199c30a954b2a6e5ebabd8c8670b795ebe34784b70d695eb634586b4af570f143059392af5346acbd3c219069549ee335927aa75b0d749d68754af0b1c44bc257a58bf61292bd1c3b907a95e8625b86b8af3f12fc33586b8af3b1a3435a55118b1a46ca6b5c31b119221d46b585bb2a9512ee25d847eaa0f5014a889506af37209c1e357998caa11babcbc7470d3608644425795837253b2bc9c747042e19b4442579182962d1abc7d0b902e23ce2aa5c6eb2a9535de25b84bf1aed31d625f8c74aee71d24bb95667843a599abc6d2470ab958663419618ac671aa4a0c51ad8a7e16f242bc857235a58cabc5d2a9119e205c92784d90b2a1dd431d8560af13481427e53dfa7be043abc3c58326815a060a7856d2d0146862c691a0af0b0fac29c57838b1a12dc2de5781843a0a62bbfcc570cc55df638886a30c05093e11f824f0cc55dee0b28f48aef30f5c23f577795d650c457a43cd89c249141e6802caeeb585c9d957738d52505abb8c14f168159c6b388608aedf19a43a8576d8ac64e62451c6f724fd134645184d126215dae34693108d9b0d9410b866d0d995da6901831caecf17343148f20a92b47cc1914877835e50b443b82e2a77f0e7c9144dab87361a6c10c949490470e7441185a1277d204e04a81528c7f0a9435b435382a21d1c6d58353102618fc2b056e188525b82bb2c70f2ec71e343c786a50b555d8632b8264aebf077418f43cdace20f341e1553ba31a46e4a9d575d83ba4a4a461c367042e19dc461575b8b2a2cda9add35b0ea9385e30a8e16aeb3199c4425757873250a2a1ac39928695d3eba78c78aeab068c373549f85a6527aba9c14b2d895d4602a9516ae9f327c2598c84ae9b1c34373574b98f61fe2ba4c75f20715d1e17586e6ae8b00f401d82feac8704d4b215737872a5cdaba1c79f0ecd376e2d08ddaae832f7c1518c3eae7f0dd41ad8d0aae7b038c8e6573b86b63152b9cc66d244d5cde34d9228ae6b0dd43aa57338ebe40b2b98c39518115cbeb9797310b4616746de57319bfa166c6e654658d360e541ba946524515cbe5ac8b410b322ca2b96c391071a3112b95c7a72d255ca60a5903ea4c349841d85727a4e2156ab92c38f06955c8e1c7834eae432ca42d38b36ae3f10bc2354b81855a0aa45c0571d829640b2b8dc42f189612b2b57c38f2d5d5c6604a9668ae2f05ac79653698b0a4da2b8ac15720715c4e34f8600a82f1a0c02a9416ae230aa4b3c570f871a0d5c19589471b055c3625784a4ae17220c43557098cf617aab82c2a92e095c1e1959518ae0b1a4435c5703807e00f42f557018e1a14bab7fc57d2d3d429e79b90a90886429ab7ec38d15995bee2e4869508522212b7cc80711815bde10a82a32d215bd6a2480aeade7052c0ba46cd8d9a0d42b78c70906761cf2b77c67d08d55bb60af8f42add72fac3068beeadd31b6439e56e78c165b9633e85e4adc75a7c61c56e18d3a2212b6fc6a70f255b7602780510c115b6e330826283a7074c3fac7f50fa55b6615483b2a22f1a2c88b56d797b20a8c61c56d5833e0c8ab69c19f03c95b460a48174ad9f0ea485c56cd8cfa179ab65c38b2b815b26305873cac7f0b4cb1f56c7829e5b161c68219069d5b0e440920ead3708641c6969aad8300ac1e69654ad7f0e2cb2456bda48e46acb5dc55f2d73190c1a7530986ae4c22b5bceeb05320c1c14d56b5875642c2a7ed4fd0d715ace03d80790c655ac688e967d1eb55abe1ac93d9055a0cca31fc63f113d500e0a78b4ca2370e3488d488f8d221ffc441888f280654ca13bc7ff110609dc35b9403839e500ab56c60b28095aae34f870b0c0519060ab902c86a71d1c42c885f113e4aa43208352ad5312a4b53c64d0cc2099ab52c2ad0765077e11181df03555a8e01e803904bd5a864008628ad3f1a9c1d09188ad37052cb4d9692ad3b10f435c569b903e46ac1a75699885e11b2b4ad69515f60e34565569795f60d645585695871e0e4c60846cd8d9a2212b49c39307655a4604e867904715a3e05a859b03195a3607280acad1705ac0b690ac87770eec21c568996da0aa4565568782c240aab42c4290ac149ee347927aa22f184435b4e4586d6))) (q (ReplayFast.packedGroup 6 0x295c40c8d09029e0cccaef8e2f0692493cb0e974294af0cccc1b8e30903334241998e311ab20e440a788191942514c95488cf306e356419998311c61206652b8de71032388c38885cd2bbe38bc26d97c2903334246ac83331c62577c71786930dfa20641bf8be1042e550a40ccca11ab20ccc7188d090722053c40c945294af0ccc7188349249e34246ac87a98722165437f84d906b6053c2b0978b2d710cceaef8e2f1a120d2492783330d02367c3d483c11bcd1ea652b8dc92b820e2c68495df1c5e0ccc33d8e1b1c521a0c5f08d590f52328432484db2a2d295eaef8e2f06661a046cf84270d062f84714868f16aa46446ac43c189b25a02199cb5506662f84aef8e2f078231043539417245210cc21898131b9210a402a874914ae2954bc9870d09b6527c373527b8b361572914ce29302637246848d9f099a12cc0ca8157107f053c81a43c19c52604c6e4868f085235641998be11a121d1c1a4883f04320aa41e08d9f0cd649ec259856d112657bc8d58889078a360c2e3922919410f066ac8d09071a086471498131b921a3c21487470782593470d975910425b62b26c33317c2577c717874914ae2954aa48579235e0f4c0e082572c9a11babacc5c72eb1604e7148d5916aa605c62083c13025605ec0b8b552f2660fe2d3969eb02f577c7178d591c520ccc5f084232ee631041e08b5530270aa4b4d8d08af27379c26c8349249e34240a898130ac10cce1998d58a32334241ac82172bbe38bc1c79191102a220c3fd8d0906b2085c714866d2f2654d4a9985c7035a182c9118e1a866734241ac82171c520ab45aa984106664642b2bc70f0f1559368d784330cb206ec12b9245058611a427c84ff2b9a47fc386829ca4a3171c33792512645577e5aa8d091ab20d741a4924f02a215bc8e292a911821d543ab86c12cad49e693c8350aa0f0864c0b54938b9a172c317435389b20d4a914d3dd1c3517fe7148e311a1219a434685ff17c2085c1b38d5920a30e44407c80f20a21b0ca495051a4521afc40745ff9c6219a468485ff1942577c1b186f1116a4c9c8c68c411ab21a343348d0907224ecc92e86ff1c46379c9358dc930022d522ffce310d1a19a46849051116a46348dc8d5906ba0e4491486c90bfd4146684836930950d268288e2f0692205c6848d590f420d74a838be1042e0d2c1c68391309a3102a83d0511c5e22fc71486691a120d74aef984b194141461a488171a1241447188d5907220d6c2ffc5ff069941468288ca11ab2205c6848b5522770e3cb1450519ab20d2440b8d0920a22f8410b83590bfe0d42828cd09307e0d2440b8d0920a218e41ad834aa0a30dfc1a48e291136205c68483c12f4e0d2c62082130c7a0e84a83929d1c36388c314860d22750f061ad8d08869334241a4835b1ab10d261a498411ab10d263618e29117e613c71898511c5e614c68482cb1942295c52a8219042e0d246208be10d4e0e84ba8837f282e59341e09050b0a7342440b8df923222d52c28c6690ea5613e3648e29119a48aac26c8b31c61612e99187571c3615dc8d88d9eb0930d9c33b8217102e22fc2b7814f0eb21b0c1a858319a120e44c185847a49e233442f92a9308b0e44a3e58438c12180c1de9630b0833424c1fc38f16a960f610481c6b0775124054583990420ecac1bc59d16a960d61e784feb0671e7c9aa5831a4d21dcc3b892971b921a6c37f8e23188249ac6f345f58d2a17d2c17c19521655cae154972b11815dd6044802cac3b158c2ae84270af2367ab0bc6cf0d8e1b041ae83912c2e5dd4b0e8752b05b00f401d82fca5b336ec96c555b837a47cc304955b0c0560ae1568a98b05318543078d688fcf06743f3946caa6f1be4a9b5827a46a5ebaa0ac151282a6096367855aa54f4a9c99152e78b1e0e643f051c98d9e15823f0c151085247243f092472356158436792e6a4c30dd493052efa1c61e0486f46978df64bba2f8c6970be1555637c9554b03f607c2e05823a24a175487a4dc38b1e370ac10c60b07ae5c4ac0fc8b727a14ece1ae83912765607634686f7117a22ec45a888310ea463435b871d07520c6a9dfc69b277d606e1d29322a77349c49dc58198d321a6c601554b8d0a119aa37c6f7114651bcaa5523f8aea053c2c1923eb02f0e641a7545f87d65e149e4945f024a497aa3ec7730ee218f4a3e581584325b82c09c5850b2e379ac08c195301f161481d4b658c1a2d92c06c68d0ee5600ec019364a687165c9a1580b85520d741c6926326456026337955ead875b0c42d58078c1a5ebac02d2712372465abfcc35d2d8a4a9c6565735a4225cd2b5fd6bf0ee1556e20982090c65202637c86690c22556a197d28510120cbab47c4292ff1555e1c9968ea89b0d6cb4d53d7917a220caf54e3f8c22183471f51b3872e4f5a8c7c8a3097e46da68cc6a50945345e2518d1588220fc267dc58f23652bd657a8cfa9a0b1c1c39e4cd78656463a62cc7a326cd2bd668a8c5919ae341425f84270aca2bd4687c5850b82219c9238cef829a1572671c6f12aad331e2a585aa98b32bd40a68d050ad2055c2c2944d18b2331c0ca9039207640fc2bc8d1706ea40b41c291b11a1e4f4445a92712c6a15742ad8d19085213643c08ce32b8233baa26caf5029a34142b48157198e0b5c1b68195205a40e42bc8382a31f0e5c8c7944cb007) (q (ReplayFast.packedGroup 6 0x4f4a434c6472b7509d613a89a4901345c47d9847722c91bb67d6847d22c1181637488088a1745e48b584771f7109d613a806300a2013c025806700d214ec37689b50a1626e47118af5135a268430289711332134c25b858122be45e488887950bde18c48bb4605935a018c028804b00d2265426a84bf0aca12944cc8581128216f2285c27500ca01a429d8605133a15542c48991132a142c39289b08a171624028804d204645ac28589a126821594938886510d126c64ca827500c60144027804b00d21cbc4d684d50c0e12fc2528af522be0f644cc499180d201943028555133a1bb44da827500a2013c02593550e4a1cbc4d693630c0e1a34bf889a915ea232c30686671c72220c4cc970d0d69181613a87150c0921a6028804b0b7a468425784a513311bb64d0827500a2012c43489950dda160c2c089b9133225c6352842f09591bb643489950ace09d4028804b0a7625c44cc84a5085e12bc25685bd0d4a1a8443286ed137125c62b382750a76250488985bc928310a4028804d10ce2194923918d264a22648ce84d7133a26e4386853890d309d4028804b0a7621a425289990b0212c423d486984ea14ec257847b0afe160c4ce89b90e1a181626d8db088f7159c42a97b084eb14ec4d28275133211ec4da89a10c0a26542b3857d10aa219c2de84bf1359215692387a326821b046cf46058ace15f4028804b085e26b43348855094e12bc2de886b10ce220c92387a30ea21b04a23860490ab159c2be86a50d4226e457a93d5252d18164d68051009e012c25384af0d6a182c9b186051c5226a2376d54515e911ee4d089ad134a15f429d86ed133a11ec4ca84bf0aca215223dc06900ca15544ce847b135226b4333827513322694028804f009610bc9aa89910e4a1e5439789b90c0e1a34bf88af51196183444197110d6a250425796088ddb26b423d89a904ea26642be853b0b4e26e4a378e2e88f726b423d89a50afa14ec37685630a9615e44ce89a1132a12fc42ac85526dd1bb623d867b0ec61e544dc804f00a21c94397860715ea15f494b88cd0f4a269429d9363132a12fc2b985bc88f709d44cc857d00ca01a429d85550b4e23a44d889a5137225c44c8879f2eda46ca13ac9a50afa14ec23d8275136a393436086bf0a96444c4ce8e310b7a21a4432884b231a143c91d83d90dd909d613a847b134a15f4028804f0a7619ec2a5899d2226393c2b187630e5e1c943ca93630c0e26e44ca8af5084a549a727ce4f0b79444e25b89ac9c9f219c92397cb134139364d2857d0a7638c4bf489ac9c6315d44d249718dee1be4376c9b91c462bd223dc06500d2155428c8513136209d423d86e90dda26d44b887492c4911ee0328069136211cc4d2806300ce11ec4dc8e2315ea18c44d684d3033212dc30890d488f709d44d889a50afa14ec37b8e431192233443a87a50e36182c9b189950ae6468213ac47300c601a426989a9134a15f429d8e31136a1bbc13a89b108f622ec45a8875231a390c4dc8e2315ea1be49524e438d325f8223dc9a90aea4f4213ac9a91c6226d433787410b8e26942be8051009e012c4d6868f096e390c4dc8e4d15ea1c1430386090c161cbc35197af1f5a45848898941112611ec13a88889c9b19bc94b860d2f66232a721c9a5135a12dc71889b5135219bc03380691c462bd4316860d2f5e45ec44987810e661e8c8a88991303644da718c9a9134a019c034853b1c6226e47118af51c8626b431684b70c1a45ea721ce2315ea1e544d69537136138c634c84731c6138e64d2806500a2013c034899d0aaa48ec39787251196181c4d6888315ea199cc034e318ed626942be853b134216a42a589b10dee1db446687a52fd538be2a589b09c53183457a4e238d3e1c2cb6e4e1b8822106c2514e13a1ca17bc8654e0d8dd219a434686f71c1a384c1d283a72a71384e70686e90cd21a3437b831b290a232c1d594f49c1b19a4374981d195937e61bd93ff2df20b8a6f8c03d23b906d6087800d0369375e33f81bb29d936c602680510a7135be5048a07005935661ba8cc89a370e1417d4d098e2a0b4c3734cb18a961e82624c5b921692fc6282850920452dae0948fc0950f0144ae54a85885e115c1dc84a68fbb1f745a485911c251f762c1858516e5131e3cf8762854f38340bac3330ad235bc0ba8e4f0f3e160c68488c7248e1e8c6ac8e4d1c36053c68d4175866605d42c28b6a82eb05d462488b31a360ccc3d08df91ade15a40a7835b054e217c3ee92a90f4e05cc1a6945327b20ec408682c919622fc4194837f05f50a9e0ca8db082eb37e41998d6f0ad22a1c5428d1b029e0d6cb6288172372493c3d287db103a186c2ae97eb0b8205cc0ba83b3084e101c09880d7054e131a6d8c3330ad2156c2ae84d9084e10a46f88db11bae15e42d390de9c370ccc2b4855d084e4d546d84df99ade346c1c78b6a8beb10a444c92e50be9342619985831a120e5c5b54061884e4f2a005c0610f5e20e43e1800b07b9379e0dc955a901f1a6c4074dc98dfe5e2a6cfc56b26c935661ba87570eaa1bc465886ef1c7219dc33a8bf1236236c2684c7730ee24974934869b0dfe390c6eb8c4924d637c2650c63d0ee9310626c968497c319ac34882a529fa5a425aac40f07e1295e150829490331b0c3a945f58e0217d2199c3331bf10d2637e87748667) (ReplayFast.packedGroup 6 0x1af434582ad17dd1ff633387fd1c4e2fbc25f82ad0d791ff6333868b2a821ad425f8be28fb736bcaa08bc88bbb04d42e585cd0c521cbc37084f905c2172c6b386670b9a04d4314879d1aba01545de89d70c921da41aa872f06d6182c53586d50dc21b8c1e2841909f618b4101831f06460e2c07c923d0bba2254449882f235617643619513199917762e68d6d0d16172c6b386670d6e5ebc1528d371842030c0eb45c3a50e13e21b5c5cd0b9604d431486d5041a4cdc03b841f058e1cec02a879c826b0b8436a8135197108d62e68876826b04d43cf42018b961734b7541378b9617346b3860d1ad904d636a873d0aa6080411a81352b7a3aea09ac2e1026e04d472086d50e7a1b8c2a586db0b9a15449a98201046a0dac2a994a301d63aea1b5ce611e12194432c86e30c9217342538f0f08ee375469b8dcd179a12fc4378d7d191615e417e84f508cd080636a86e30e7a152c36d85cd0aa24d4c29d82e1026a194432c85cb17d638dc6b38e1f1bda19b4156820106d6129c6e883d9096e3c021b5c2e10b9a172c71b868b1c3e12bc35c889b0f4a0dac6e884d307b203b476d436b895e194432c84ad0afa170a100c64905c204d436a873d040213c42e585cf0aa20f546b38beb055a152c6f68e1f14e6154c53586591dd611b471894cf0ffa1f6c15f420185c204dc72086e10dc6172c1b582fd09fe32a43af820086d7172c6b382e1026a2fac156866d0daa1cf42a58ded1c3e173471b86e30db615449a9853b0cb21924279836b1db60f646e885dd0ffa119c76e84bf1b511ff62e584911dc615fc70345dd8b9a172c71b868b0ca2196425384ad095e15f435c970b0b850dae27985cb2ad23acc2b48e06846b0b8409b81350daa1cf42e6860d1ada2fbc15682350baa3b0cab48e98846b0ab433385cd1c9632bc379836b035e1774764887909ea13c43fe8e6b1d9a05b411a4e4b8dc60bf427a8ed92ad23aaa720c79d0daa32e62e687391e4221de43b86150c1a392a43bc5cb0b9a59ac72047998d663ba209ac6d500aa21dc02a81370cb619243cc8cb91cb604d4738826323a23af2738c13700aa1e6465c8e5b026a480402a87991d79396e36a865b0dc619242e685d10642525c45482632b023af265cc6e305fa172c2e68f211da23bb473882dd197104de2e885cb026e072c02a81c900f201d472d87991939396e36a88778f3a1ce209bc6e30b96174443b82fb026e08140e380551cb60aecac988509cb71b5437185cd0ba207941d1831e8fb71b54371828505060c7a09bc6e310ee0bec32d85cb0c921f6c09e813723e6474413247db8dc621dc17d87db1d79391e7518ea107563a7270cc5cb0ba2092c65ac205038d21de43b929a826f1b54371831f064604dc328865b074656f414c4c9d83223af243bc2f70b96174443b879900aa1d7c0e3807900ea06440ab8e1890ef0bdc36a85cb0ba21cf43ce80550ebe071c8f9854b10ed2fd675d8c9d1d3921de36a86e300ea4cec19191c11c3121463ce8ebc8fb71b54324879f0e7a13cc3b4879c85c3347c2e585cd0daa0b843ed8e470c52262439d841f10a11f6e3ed879d05ae35cc83e85cb1c7a174402a8bf5039606bc1c08ec68fb70b8465a87db10ee391c0ca879d1c8e1d7c72d8e2c9c8f172c71e85cd1c8e1b5481148778b961734314898910ee107c39788518c5a214475e4877996a0b843ed85cd0b9618a44c486d50dc21cec43b875f1c5a13e420c862d00ea066c72dceb30ad2384243bc5cd0b9618a436a82e1100b1e7439d47db85c235cc83e85cb1c7a173472386e305f206b43ed88050c1621dc02a8e510cde1bbcb1e882f2f99201617086e305f21b5417085cd1c8e172c71e8d7320fa1f6c39e88051cb655a47514e5b8cb6172c32485d104ca3a8c0e3807526752016a638ea28fb7172c2e68ef485c335cc83e85cb1c7a1734723880505c2444c65a42e1900a396c15083291ae641f42e58e3d05c22fd402a8e510fb63bc42b78e108fb7172c71e80551ca219bc16b833501361bcc6b9907d0ac61d6445f87db2da235cc83e8e8b029e3842402ce5b05420ca46b9907d0b9638f4772833b196a4544170c2cb0de6085c0d79349100a0b8277ececd0baa3bf2888c41709f53b9610585cb1c7a17347238629054e183c89b8055058e03a475d4e5b8b9638f42e68e4722223b9431482a70c1e396a772d11106763b941c04e5b8b9638f472d8fa1196a3b3c0d7915197ea3b9602a83829cb73b946b986510cb60cec1788ecf226e01545fa9661045e5adc72d51378f325d9a888cd7320fa172c71e85cd1c8e4444889c33b1deb0a9c30786291de941f61ac835d20f944462e58e3d0cb619247d08cb504c20d5c97f8bf4a0fb2fd402a8e508e5b040439650238e720a9c3078f209f73107c31648778c16172c71e85d117ea60f4339941b196a1bcc10082cb06be043443b4fb380ea18b20ebc6510cb6075c14c4e4f8836134a65cccb91952183c6574e4d96e62dbc3088b689c7340fc0b38f48983330647ee4e3188364af2717c669249538a637494649c2741dc7a4822f212530660b68f48937330641528bb0936b44a487f822f1ec9101620287ce93630a8c156895e935b5f7445249a1a1721d7c852499d8a961c1c26d813f027220ac29a959707ca48124ccc35d0ead2656709907c9323527c8d4494189b2))))) (q (q (q (ReplayFast.packedGroup 6 0xd47578409067e1ebc42487ad0f8e012c2e785d1007e021c01680f11cd2172c2e6843b08c23acc54a810f1f2a3bac39993df00aa3a045fa8e3b0aea132219fc6e10b96173c02480451d5a39cc206833f115104de32c86491bb23a0c75981371cd2102c236816f1dd6095c7514e199d423aec36a853b0e321cf474041379d063acc09b8ea11d76376436a85cb0ba213d4758873d0e323a04a358e191caa05c47514e839d7604dc7508dd90daa13c4758873d0e323a0427b8d369d032fd415341379bb2081c7d083f505e239a409b8a951d021184ad94e81a8e23a8a09bc04b007e19642e586490b9e105c278814707aa04dc2364dd99b7a105472a8bcd1d661b8427d8dcf988e37060b38e869b7b13d47638e68908f172c2e88229307a21da3dfcfb70665177607584d28a5711cc2c6972e88171b842e585cf22220f52139c7810b5d03d60598d6d0ca219640ab81951d0e370420a8eaf01a603d475981631cd213d475885bb080e09cc21d840b094e3ab423b84c5108e4b549a5814d1b79102e06980b30ca219642e69205256611cc25484c50a56211c64587be84e7105475780b30ca219642e585cf07aa01dc20680b1094e3ab402a85dc81eb105475780d3008602cc32886590b96173c27884f708c23ac47558e6907aa102c0988ebb1d7a00cc0b08077081a3a8c05884a71d5a1d7c114825704a211dc74c8e9d23c62fd407a8dcf1bb20adc15a82dd04e649826e0ce871caa1ff46bdc16709ee3aca3cccf210f323c4a2eec4770bb935d66ba8dbd0ade372a6bac5750ad237022eec5dd1af615bc6ba45dd8ada15dc6e044158b96173c20a85dc9cff3c64782850d1d0136d66da8f9a9cd739ac78684771e0d39ee7418e7f0a0a141c73d4e7f9e06143473f4ecb809a04046e64ec78b96173c20a8bcd07aa3acc22b8ec69d9339a47598ec782da3952762c5cb0b9a4cda761c72f0c513aae37085cb0b9e10644544e8b8ebe15ea738c07309a539ae23c847d1e013986208833e946b28d4527856714fd396e025940a9cb30504ad64e4b81f248f26d0c56f1b4139068e7846a9b4315a42b68da09c6f119cad984a69c4f03e43f64e0b85ae151a703c45b079136562b985751b2937b6073845b0162375602a857a988f012c6234b558b9a173c5aa4dd197a202746c04dcd8ba2173c01c97749b5f07fc14192529b53098c1c04d7d850a4e426b6c1951d55359e06e91cc9a6f1b8c70c82fb2b3d32e60958dee996b094415f4caf8c1e18341534ca9b05a263264ec0dd2b25322e73981771cbd311e01d85d10b9e023c07d802c97df052ca014b95972a3ab25e6c5cb0b9e382a5cace9b0bde3aea541c20b2cc529d67908eff0baa3b42535c2011d75276607289d5ab52473a4c4c5cb0ba232d2116ce9d045a3a8a44ac5cb0b9a083c44a48a9aaca0f5244ac4190c5d21de72a8e9d045e3a62437c20303c920bea16882f1176468a3fed3211cd11f6e7708ecd045e39623e6c42924f5177622b83d48b871b8427f433f8b9a173c28f83f0867b19d42b8875685c34c3499142358daa1b8c2e685d1064222a4a4b4201ab1a3a620ebc41f08e104de06d807e826b04d417085cb03ae1e743cf805506761f3439882011ace04dc5de85dd18e5080609a81d70f3e0cec3ce805505c2172c2e682011c3e389c652886f17c5080611a813503ae1e7c39887330f9a1e7402a82e1032a3aec7588e9904020ab474e80e501da395475782330b763a8c3af8eb2846b04d40eb879f0e620cfc19e879d00aa0b84163819b1d3a0ab41008eba83af04d40eb82350b8517760d78ece846b04d41708f21046a0cf49a685dd04020ab477482c701d23af22eec2e10b96177411a833b14ea29cc3ed855126611f6e4318ebc8bbb08d43e68ed1067619642e586490b9a173c30685d515062a046578eff035e105c27883d504024cc491780a708d9170e09a82e1026e3c840ebcb89239a3af209ac13513122e240eb8c9c86d7080c92941d783ae17342e581350c521cbc1b587170c160b8437185d10f3a01543af983d05f2170c6b38d6d13b227545de8c730cce1a2c0d7942d1d8a3b0c765882f02660abc0fb88952412101c35a45c3826a172c2e8879d00aa60f437181d70ebe0be45c4836b13120b842e185dd03363a722eec2ad17560d5c5ca45c3826a2e244c481991d45075e2e685cb026a18a43978b89131229ac37081d7292e080c2e141d7826a17342e586290e5e2e244c48a6b0dc204642e1813506d617342e586290f3a19243b48bcd00aa17743ed889d0f4e22443ef872f13120b8436a86e304060c7c1c58bef03ae02cc62387fd055a21dc55994010afa063a623c35500aa5a945f14bef826a0dac3ce80550b9a172c31485dd0fb622743d386490ed20d5439789892cc21ff45ac969318892f365c48bc99312066a5c4c5cb0b9a21e603b8fb290ef0dac09a89890daa1b8c2e585cd083a18b403a820303ae0c7c19180b303320e2c08c8ab31d66063c2da8eb08ffb3b7c77085bb1d3a4b1c76e47db8b9a172c314872f0c1629ac17086d50dc21b8c43c86670ffa21dcb8887db007e106427d862d04060c8c07c923d1712389c62397af03ae030c6ea4b8990f2199cb8886590c921a2caa086b5171212bc0eb808708d921e62e585cd17d654fc71b48778cb219242e686670ffa1f6c23384af0d6a) (ReplayFast.packedGroup 6 0x98a426c42f09a521264c682cd1951211e1c287ca906f269cbdb89b2904f0b34c1647fd8cde19dc49647f58b8e221c3fc93488fa71f4c515858d13f11c869c687208fa7160c2cc89fc8fa34ed427e472d85ba1c72207c40f00fe15f4b4f872d148a23ec2c88a2a8f970b34ba247b586aa0d643e389288e5b103c03f872d0f691f1e10e86832b391ed62be969f122e161452e472d8b3a160c480440f8afa5a7c2078a472b62161452f45c3809e013437286d7064d167e027804b0cc2195414f43ad875a4be4a2944c98992150e47c859f11e913262d085a313ed12ae255859d0b4627ea255c8f50b3223f2207c051009a15f420787151d4d103e20785a10b3a2852207c8f90b2a23f2205c40d2f450f1e14182c483eb0674610838f182506761ce839717fd03e63a4838280bb13a4373405984864f32006c00d00b239cc0668bc8801b016400680cd01e2172c2e88e8500ba39f406980d91cba39e40438daf28d639dc0d98e7480bb0164739800d00ba116c6ea946280bb016473980cd26761eb202dc40b01e1016602d8059019a03c41e286e1267613f202dc54300b3003406686d50dc607d40068059078e3a1c20786e10dc6042c0668021239e132474e80d11cbe12ac74c801b0b8603e474d819d01e2131475683b7015610ec02e805b0f6a5e6a2e1c0f1078a29ac2e140f9883a080c8fa80f8895700849658eb304ae12aa2e1c00d00424b2c75985cb0aea15bc6fa44c980424b2c7598e87015212aa207c00d03aa397c0688e9d0ba2172ca3580f1078a10545358e8703aa322c579814f16850f1e00680f1078a172c2e685d1078e3abc2078dcd03aa013c0288e5f01a23a74a35841514d62e54531440f81e200341e38eaf2c0603ec205c3c50b850f1e066840a80b3033402c83c71d5e102e06980d91cbe3a746be840a878f003406680592bc2015407883c50dc2580c70185cd1b9a0754034804f00a229fc72f8b9501a23b1474e4059801a016402d80cd01e20f142e585d11d0e03dc20783c703aa397c64580d11d3a51ac20a8e9914d6132402a82bf058e09ac0ff8e9b023a1fd4ae844c99d0e322c2e58b60878f1b84006840f00421b8c08592cb1d6603348e780551d0e03c41e286d50b9613e408995cd09920f1c1fa92ea878f033400680ab0876473c02e805b01e20f1474c84ab04a23a740688e5f098a3ab41db83c7104e29ac1018e9b033a1ed2264c5cb1c0a15a470e44ab82d23a8a207c00d019a1b5437181f59d5e034c06c8e5f1d3a36bc26441d5807217442e78e5a801b1cb40fa800d01aa3a7406695930101003611a872d019e03340068daf239a397a006c2350f8e10540fa840f16aa016402e805b019a03c43e591cd1d623a6c5ca8ead076e14241ef84ab106e00340ea47cb846a03348e68e72881f1b54370840f0a691f1e39680d501ae03347578edd239a08d20fac72d03ea035c75780d52ad23b720fac0cd2676106c39680d5019e033472f8e9d03ea131420a8daf172a3aec756804b1ce6106c06680f1078a1b5437085cb0b9a3adc29c850d1bd6287410092bb040a34dc0a08e308f5b03c41e289ca881f103c78b4081810203c2396c1951ca9150e09e80cd033513261938087050a0312262c48d0b9a173ca394415883a3b120e9c1d302390cfe2e585cd1d8503ce94287d301e507d624884d28363172c2e88ed328d63b0209bc04d1c95043e20384c5109a150a07cc6d50dc617342e881e5051e0c8207ac75f0f4103c60ca929b01ea35b43708e5f026e106407c8ec5021e03c45e68dbd09f5043e398889481e335b494d80f51cbe03e42e58137083217343168ea11d3a3abc734812f0b9e172c20c83d5009600fc32c86490ba2080c1048e9b1d323e540fa8eb109e211b4043802d01e2043c0d887ca83eb011c74e80d91cd200cc29d84071d56211c3e840f98b96173c09b841907aa012c01f86590c92174427a84f71d6207d4757846d080e036c043802d01f204440898e73250e55fc09681e70406083474c8e9b1d3a00d40ce80d929b104de6ec813683eb105472a8bcd1b9e3aca09bcebb026e3a640fa8035009600fc7578409067e13d4758872d1d3a2fd470c80d909921facb068e7301f248f40438877061a3a6c705946c8993036442484f71d6613d475885bb099210ec22295b31ca91cb619f8eaf009600fc2e885cf0e5a035c72a8087005a03e411a833f0096173c2e8803f1d5e1cb406b8e55010e00b407c8e7309ea3ac427b8eb30b7636bc06f86d50dc2173410591f5081a3ab45ca85350a12378a396c1371d3236bc74d819d01be0cfc27a8eb1188e3aec757840903ea00d4025803f0ba2173c3968e55010e00b407c8e73025a5362396cd7b1d0d0cfe75d8eaf081239a419f8e5501ae1cb43d6812f02623a849ef8eb08f5b04dc74c8daf1d36067475d81f5006a4c846d78e9b01be023ca6c472d9d5e0cfc72a80d71cd23aec20481371d3207d401a804b007e1b5432d85cb0c9217342e88e9d17ea21dc1318be512622fb465784610e5a39cc09482b504d605b40b58eb31d4613c43af873d07120b5c1a087d103ca3a6a230c7fd1ca90cfe734804b007e036c043833f02521184739433f809600fc04380db1cd23abc19f80d91d3a568c142840b08c31cb474381630b4a3aca205cdaf0daa1b8c193433fab663aec09b8e9903ea)) (q (ReplayFast.packedGroup 6 0x1e5c52c89cb0cfe294426a86e90ac624ac346948d28120a8415582af117622d44da8875231a12f438d871d114604cc0ed8a038b4224024a0c4cf0dee225c396876b00d600e401e803f00e22504bdb85eb0f2e272c332867f09aa158c50189f1124a27b437494090d1a523445d88b5054221d48c689b50e3616e44514a038e8600e401e803f14062984544822b8d1a12fc7b290ff22ae3c4435a843f0456593a530c6f7007600fc37493f9117622d443a92710e361a5c29d84fd09ae136cbc38a12940724d449793f90d1a12fcaa74941912e1cb426789e914ca1a3433584bf0d6a22448c68a2f122f160c4514897807a00fc30585e914d2299430894bd14c11ed62c68e428e5b133c3b589170f36133c48b803d235e1cb430587b5112e29bc30788a7a97a29f244bc4cf0e5a1ed401e91af112e292430a8a50912f133c39687b5007a46bc4a08897007a46bc4534897899e182c44b866f0c1e4b8ca5e8a02912f133c500889725c525063da860b007a46bc3b588a70ace25044fc8a1b14ca50c43088a6093f3182c30a860f13b72884a188810914f28e430a8a2e8f6b182c48b803d235e0ccc5348a8f0dde1ed46578a792862288c9e08a3e8f6b245c547803d235e29a4337833314164b8c51f472d807a01bc03891af0c6601b4035819321d1133e01e806f00e2133c3da88a713e646bc3198d9f1526245c01e91af14e61bac03780710c662a345498a971bb200ec01e87971fe244144e585632ede22ec43a872d1951245e036803b007e01c44ed48a7899e1ed454989f92f6e29cc03780710c662a346ec8039007a229c48b8937035e02747a94917899e2a3403787b500e227e4bdb86331526376445394bd15021a2c6cf8a730dd619ac01c803d043a1a0c13189d705420caca9c48a780de1ed403889f92f6e18cc6cf84cf152629cc3758a8d1bb232a44539247099e2914213856d122d367e26787b515261be4a5e8a80995300ec01f871b0e3a14ec19484fd0dca32a24fcc4cf151a1ed45498a970dd2376452284270ad6367c45d88b510ea49c44fc4dd980da01ac01e803f00de01c430586150bd24afa4fcc4cf0f6a2a4c374806d00d600ec01f806f00e2103c2ac84d70d8e1f424e5c06d007600fc03889ca93b715e44e5c5012a0a13fa48bc06f00da01ac038840f099e15740a789b6912b01ac01c803f00e215e43408469109b213423747b5807e00ec41584cf148a133c52e891700da01ac0cc8a270b16004c00885ad136e057490e44cf8f6a225448787b5120201b403580130022133c4e584db11f623dc29f819902ba24a481b49cb807600fc27e84cf899e22540368071307e1552267c89500da00ec01e803f00e2133c6ec8e0b09b6155428085631396288c5058a3f2f96493c45f93d114d246bc2bd49cb899e376444a8e0b09b61ed401e89cb13fa27d44fc857f26c2276c8d78dea93971ed470289cb120138162678dd90dd200ec01f806d112a01c470584db0aaa14042b1803d1c32285c5158e0526c246bc4f24e19899e376470584d709b600ec01f806d112a01c42aa85010ac61ba43da803d1bd617a42f5860b0cca1d44aaf98271471382e2678dd9112a1ed401d803f09fa13fc29d8563121e23cc48086e913965fa44854e05942e28ac4fe8a4909b260226f5c90f11f623cc48089050ace19bc9e888bd11065ed448544cf8f6a23ec3da806d00d600ec0098011007e01c44798901033205746f184db09fe15e447784cf1252508a6f1c5ab2d3d37663da8912979b49649b74a418ad24964be549318cca19bc334970314c9235626c9524912f19a45324895ad3e15f43da88fb007e00ec41588f711d6240444b88951225225e3da803d007e159c498889727a223549ed89049263159c26c8bcc8f6b004c00881550742378c49887b50d4e00ec01e803f14821c0c3f9878d1bb215f42ba84fd0a761cbc2df85e910ce5f8c4e34a419bc624c46f5803b007e01b403885550a0201ac0c9874d007215ec21d8a41147e284c29f8e039faa3d040af90369483004c0368127007200ec9a88fd1002e01c40a68585205e40dc81d81830b564cac2398a41206614241ed4deb92621d34353870d0f421e326f1c7b5138937663da893109ae136c4e189bf029a165c2b7855b131e493c1b488bf139a3756334875692631ed44e287b500da01ac0c980390026004403889d3126215e44e18155137605347e88f2d0886135481a493180da01ac0c980130022270c0aa85691261373e25f847a93474a8c32194148f6b01b4035819113461ed43d088b29b9b05fc0bb90049adb3e3c0bd8f7096d700ec01c802f20663dec7968ff316d6033cacc47b58f6a1f2c6b68dbd8ebe22ca3dacd6d1346004c00883a111661e843af815d1b7a0e3c81790a502a21ed26dec06f00da0d144d7896f065600ec01e8fcb1b5f41bc16f90949adb35b4b4f4d7d807600fcc168d7b8dca13fa6b6c03b007e14044d1806d00e213fc2898554984300ec01f8bc98dae13fa4d1c03f007620ac45987951792266c4d189b31356162c334899f06ea13642b38757179b22d493889290ab52f26009801102ba0e3c036806b033200ec01c83a1152b3ce47e7815f205d285681794571ff91ec63d8855a939716042c788fa926300ec01c88a89253053c0a688e491533f5cb769038912b1e5445948878d0a) (q (ReplayFast.packedGroup 6 0x1db63b689850de200bc4af869b107e29449b388b5231a1ed451086ff0fa51ed6017895f007600fc41582a71186242a3b6d303054e1ba437b802f12be1a6c41f876b007a00fc528936714c222d4305918d0bd21db43da8a650b1227e450348c38dee4efa453c82b135d2296017803b007e1bdc37f89631056253a44fc82b1441225ea1489aa901f0864407483f907e00bc035806f13da24bc162803d235e29943778931005e257c01c825f06aa4c9c4d5483f805e00f44af89ed235e299437788c3135520be37486f1130d1f4e2c4876c8e5b49fc368d2212edd19c6532840f13d9176e49a97b71259133e19482e0881f00f401f867d0bd508ae34686b6832f00f401f93da805f00bc267803b007e19c44158197144a1bfc36888cb110608ac2078a590bb624d410e8a890d1a199c396860b0c1a229a396c039007a1ad435b84bf0542221c4f845db805e4c0c1148388881f065c267803f005e00ec4158a250dfe1b444658883007a29bc54485e90bd61a3430586650cfe1adc49a82ad13a508ae0cb84cf007e00bc01d882b144a1bfc36888c7235608ac981898b00de01b40358071081e26cc16585db126a085c1a5839d12251b46037806d00d601c420784cf0eda1a3454445db899e00fc017803b1056289437f8039007a0874ab896a32b3a2a244f882a10cca1a343b688cb11061ae425f8a58845700bc981898b13660d5c4e94197832e00fc017803b1056176c3e986690da24c0c1158355118a0874ace867f259e271a115c7530eae1bc44be856712f5065e2ed802f007e00ec415930300de01b40358071081e004c33786d127a24c8c2b1850109fe1b940cb801700e20fc41aa85d3099e1dac0358039007a00fc03788c5043a55c4b53959d0c5a1e7426a86471ba616a411541978e1252f40cb81e30e6a535c19146d180de01b40358071081e133c45e88b51106463494b86d10e5a1a34bf7980d124e0e2c10e929c8e5b01bc036806b00e2103c2678a210dfe1dc44e6839113551b4639684ce8bb700bc01f803b105601bc036806b00e2103c26785db0da24a5c396ca1d2fde29da368c03f005e00ec41585db2606133c01e88cb118e220c3d191a313061a4c368897f0bd2182c4c2953312e51b4633b802f26061bbc39645db8cee00bc981806f00da01ac038840f099e579ca5e860b0da2232c46387a3234626144bf868d0dde176c99146d18d8e20bc4c297ef12f11b1e53297ef143519c644b85c7005e4c0c267803b007e20ac44a867113ca277c4ba89e10de61b1cbf889ec8d8f136426786ff005e4c0c4ba87431192227c16589928ce300bc44a803f007620ac03580710ce2285c51084d5097e00fc017803b1056284c036806b002600444cd815b033620fa338c4cf0ce228ac363868d14a11b1e21384cf0ada4e72338c4cf0dfe19c4037806d00d601c420786d1114a1db44658883147212fc35a860b0c1a1b1a452c4cf0d1a28e2368c4cf0dfe171c017930300de01b40358071081e1d0c26c84270aca4d049ce924f0d1a261437986d1059626aa44bd7b7005e133c036806b007600fc03780711056225450d92cd13d2109c5248565273a1a3453247d3807a00fc53285eb0cfe24ba3e8c6ef26cd1f1e3e38a170b06284a3e3c58914051cb68d1875306ce25ba38dc97f0c2a2612155c4270ad64e72115d103230900be0378071005e174c319872d05562794017822b0dd6133c37b806d00d600ec01f806f00e2103ca5e89eb0c1e4a5c46488750e361a5c29d933d13bd1b1ea5e8a3285571b1c15584cf045600bc036806b00de01c420787c714711b1e51582ab805e08ac26782ab0d8e14ec3e887d328de29423e8c06d00e200bc11582ab0d8e155429d86eb099e1bdc3e8871b114a463444b926b1499225e26792970b3a24023e8c60b0c1e50c452646c78dd6133c01d803f0a02158c21386f709fa135c37284db142e16549ce93b90ab21a4c452924f149a2334b5f42ab8456133c2c1856505561b1c29d853f0fa2390c46687a52a211f4601d803f267a27d2363c2ab099e00bc11585830f8e159450391a1237a390a155c6c707160aaa363c565005e08ac37584cf0dee174c01d803f00de01c4363860b0c5e1f4438d853b09fa133c37b86e52c911f46267858304561bdc036803b007e01c445293b909ae13f493585548d8f0aac26785830fa25e1c92788cd252e52f436347d1899e08ac37b802f09ae52f444b87d1252e1b1a3e8c8c910ea1f42363c6c7099d225e115802f099e183c363caf507222722155c2ab099e00bc11585830dee1dc446488c710ea491c8d5978709ae1b3c3e8860b0c1e52f436347d18dd600ec01f87d08d8f2bd44e4821706b20d2a155c4cf005e08ac2c187c705561b1c49747c78ce21a3430a84bf29ca228a363c21d045601b40358039007a2a243e3868313960dfc131819b0ebe27349468985055f0cac85142ab899e160c017822b0dd61bdc2e9876b00de01c4926935f245a53fc94b8a070c66276a115c72d13de133c19989cb147e158c2c18427054e1a3425f939d1446136c97b886710ca491c8c6978703b71b1c93f402f912e1cb4267876b0e8601ac01c803d007e01c4017833314d227bcbdb85eb0f2e199433f82a709aa08ac499402f912e1cb4267876b00d600e4017803d007e01c437b894111a229244f297b70bd6) (ReplayFast.packedGroup 6 0x5edc0358039007a00fc03882a5149225f40d78f4b21da4d5426a89e5088643ba115c60104da08ac1cd898e84571804115871d04da273434d8743087a248c10a82a526065edc4e3802f00d601bc162803d12e606bc87a87b506ee43aa3e3c4bf21dd1ed61aa875d0f6910f61368601045627144e6802f00d601bc16286c72d4625cc1aa898f11624aa4467980d0b06270a136c02f00d601bc16286010d360e543e382a904da086421e96a306aa1dba21ec60104da08643e382a9072a1c7434d9303087a24741ab876fa9320eca21ec60104da08643e382a904565edc34d866d06b231eca9587f91122108cb2e9705087a12bc407876f13d1203e01c803f0d0211aa136c71d260618043e382a9072a1c74017806b00de0b14115869b04da00e401e880f0d065a8c1318355106e084c32b882f0cce2bd438482773071203e48f837104da25bc41b87c70c020aa41ca96370ff660e23e3c9ab0e3a180401d803f101e26141ab87c70dfe227a407d3030e3b08ac30088890dee225446787a70e3a0e5441f880f0d8e1f2c4978355251520fe38e88890c0209b4b2288370e3a18044449645072a1bdc44a88cf0f4e08acbdb970712fe1b1c3e5883f12591c7644486f7112a232c441802f00d601bc162822b2f6e180434d89cd138e199c30a86b7054a248c36396a312e61c741aa87c6912b1804b9b93bf11d52226037807104565edc3198601139e0a9c5348395105e29e44449737301a1bfc51194311416166451f4889935e0a9c30089cf0456233c3d388c723560e546c189870d8e1f2c499883f86aa5a92417c667072a1a6c947923324b9203e37b8601135626143e8c3610f8d08ae115802f00d600f4037880f058a1f4487a480f84da2a2421f8600845709b45448601045610fe15489d284571f441368a890c0200bc035803b007a00fc037880f13a60b141ca8fe52606262c21f82df05ba24d41d78197104229bc4418667304608aa21fc7d104da2a24300869b0e8600bc0358039007e01bc11482150cda06bc1608a6f224a3d6477387d3081e224c4f8843f1111203e1368a8f13a61bdc1368a890c021a6cb22973714de232c3fac8830fa700f401f97030bd21994b2347d18ed61e723e3c2cb1b551dbe30082150d3625d44c9934907361dbc3fc47b5af6e08a40178039007a00fc15e8973138e19cc0d787f521d643d47a590ed08461d7c21f930a8edb1d7c4e5471d8c0209b44d7898f106e25bc37b86eb065626b438e46018c0200bc13689692f6e25644af86c7123624f44a183911362542c98189628d8f00bc035806f06fe0b14b514601805e18044af463f8ebe41d2300c02f127209b44b497b712b201ac01c803d00de1a3445289510c0206bc48d8683058a18fa300c02f00d601bc162802f04da25a44a888a50d1a00e401e860112361a0c31fc263127a084caa189428c0300bc01c803d0c0255247a689448c0300bc4a1802f12a200f415690f50ebe22544aa90f10aca25122ffc03d007e5b3229bc2c504c50aae1cd880e84db1db4017803b007e09b415588b5231a14dc4a289e52fe2277c41589ef0dee4efc4774537855622d49388537145658d448045378a6e1bbc3b686690bfe18044cf8369264d180615588b5231a1db4bf89271007600fc2c1923f1146229c4cd45ff855622d48c6876d005e22944a8858324fd14de01e91af055622d49388a2f2c6a2412155c26d0a6e158c3b686690d1a01b4035803d00de01c4bb793d10de20aac46588830bfe46bc52594f9134d17fe017803d007e25144f489750bd24f74305863f12490aae01f803b04da1db429b856327a25dbc37482ab10561afc3e3927e855700f44f791af14d109b629b85630eda19a43a6876b00d600e401e803f00e210ec26a82ab097e18043cb90ff1eca09b445e93f926ce1f443ab882f14d208cc9ee893284db01ac038876d0876135401c82ab097e1d343b586010f2e3d9401f9157087e00f487f8f110d1a14dc2b185ff0cd21d0c0178883110a1ad435c860b0baa17a4534895904da0c6a300c2ab0eda1a3429b85630bfe5fc425f8669005e00ec01f882b129e4c0c4bc86f1300626fa2ffc4bf0cd200bc01e803f1196231c44187a30d6a1ae43e887570c160a841aa85e92d462564152892c85571db4346876b007600fc30085ff1056285c1558a2a8c0300bc4aa85370ac61db437b86e92ede22d48c69737138914de4e58537007600fc280853b0eda20ac3e386012fde285c6e78a128c03233491687a529d228aa29bc76d0cd200ec01f853713ca272c41584ff13be1b94bf889e1118e4f042b387a30de21d5c4ba83552e8914de01d803f0a6e1f1c41589ca8a6f00fc01c8469095e00f48d7876d0cd200ec4e5882b0c025e7430585368c031db444988910f464634bf786c7142e5f7c5094537807e00ec4e5882b00d61db401c807108d2134c217846f0d0a191c01e91af184214dc3da86ef0c1a1f4c30091df1ea244040b68fe28f6b01ac017806f058200f45248a2f12b224b42b382a521e114de035876d005e01bc16080390a6e1ed45248a2f12b224b42b382a51ea91ed63b6806b007200fc377860d0baa1f4c7b091df0c0114de3b6874d0ed601ac29b86ef0c1a17543e9860123be1ed23e9ca4d143a4f0451947b5807e1e748ad45378eda1a345248a1b145e24b437f82330a6d)))) (q (q (ReplayFast.packedGroup 6 0x1ac062806f058a004c036803b007a06647e490851f06475c836818505ba3fdc1849080855f004c15794c111821e9c1b7802f00d601bc162806d007600f40cc8fc920da0b741da42af80260dbc378802f12be294415e82af05830e4c48542bd805e01ac03782c5002601b401d803d03323f2416e906c855f0ebc170881f18b219c2009c22b131a0abc46f8011005e01ac0628985127225cc154806f058a01b400981991f06475c0bf815320510abe4b9802f1272237c1c9806b130a0aa403782c500da0664842426d896e0f648b0401584da00543e5426d84da0af44b9426d85ae09b40358071002a0abc3b2868109aa00bc037868305820af4bdb803d1286271c4e68923137606bc15287c684db01ac00a802f00de0abc3b2868305822554528826d12550af6017806b00de0b1401782bd13620abc00a8039007a44847ac823321e90af600a8039007a097c4978015007200f412f802f12360abc01d82a922423f940b58f58855f005430097b70e9a00bc036806b007200f403780710f2a1f2c31982c5068a097c15782bd1266176c48d891d125e0cac154861522310af6bdb86010f2a00543e58039007a00bc035806f058a097c15789b1057a29a4aed8986857b005403786010f2a01c4bdb8633005e01ac16287cb007200f412f82af13620af403683451c8a1c6a15ec039007a43cc7ab8233223d0abe03780710c6600bc4a189c712e6248c4e789cd0c2a18fa00ac601002a0abc3ca876c802b01b40358015033600bc1bf82bd0026004449e898f123e0a8c0ad880e86a700bc1a942af802600440ad82ae86a726c4154891a855f01ac036819b2e521d0a0aed2ad2d560c1c41340158fc21d8434e8071002a5edc037815d0c5e1804387806d068a0d54035801300224d540cd838102b614dc3c6878b071615f4157835318da175c3da435386a60aba29bc02f00d600e401e806f0cae14da2ebc6012f6e00bc3c6878b071615f42eb47e1802a272a375c7630d8f1a0c1c0469d802a1db20aec0150eda18040ae8c6d0fc1175e34e8955005e175c4ac89431272257c30a832b2271057600a8355055e1804956838b278a15f4009801102ba16ac363835386a620da363c6012f6e00e401f80710d0210bc9d3848908d50abe036806b033201bc1a289af131e0abc4b7435380da01c42aa806b03325edc3638a55149225f45158901142e1bac16586fb06a51b1e037806d068a1b1c4c3890f144628fc4f782cb02a213642b287b08d8f20bc36388ef13be054441fc53f20c91b1e10c84270aca20fcbd386c7102e1b04958483f8d9e0b2c92b815111bd1b1ebd392af26821b2c21386c70aca4a8c47b4837af6e00bc4ac895512c624e449e894f12a225142e386eb05961b1a3f0c601255a0e2c9e2857d00de01b400a834506aa00bc009801102ba1ed434e8943127224f446d895106560544827469d802600440ae802f00d6031434e898f12de23949d589968d3b01b40358199002200bc06297b70bae27144be8a2b120227f41958151016a3df22ebc5d7120a28043f08a2e8baf08643a3803d007e171c41b88eb11be23ec4798d8306561a742148815226a43e42eb8884906f20bca1a92e7237226f44bb881d234920be4bd82af13851ed60178963135e0ccc505890f25ce28fa00ac6010f2a005495685cd00da01ac0cc8011005e03141aa80130702054c34187630ac61d0c3da874912e620dc4c747b58c021e5401787b52e5224f23dac02f00d601bc162880f0e920aa44c289ab0f6a28e2407c03b00724c7a3a1c02f00d601bc162806d033223ac46d890b002f0aa4849401580da01ac0cc8011005e0314300879506aa00ec01c8013002a00f403781e50e860e2c1c080550d061d8c0a98563002e239446f88eb11b622c48dc932b103a23ec0a79025204e203c7e040178022004c0a9801500de00bc0f2806d00d606643008795002e20bc4cf8929207d20be036806b0332004401780c50e9220bc41bc7b5138520be1c5806d00d60664008802f018a1d2401d8039007a1ed44a8962902964cac8dc9025204e3f0440e880f84e24bea3dac2cb071600ec01e8151204a0d347e08f7b05ba205c815924f06120c2c7f984d7030a156a00bc0110026054c1c5801500de00bc0f2806d00d6066406286010e061e54bdb8017007a01c449c897f12fa25bc4b9897b0432171cba9814f0b0a1f847e88815102e40948138977249e175c0f48c6d2c560fc40938b6a8e8701bc017806b0c021c0c3ca8039007a1e3416286470cae36a238ec02f0432085c48d46c78df64e5231fc02f00d600f40378229054a06bc16090f28c031804036806b007600e401e819b0e3a1b1c7e38f3102d605b431f90708e3b08ac4eb806d00d6066c300802f12da00ec01c8937057a0a8c1b88fc91e66420c0b6875f21191b1e115871d0d8e263238ec22b13ae01b4035819b005e25b401d806f151a0b141548fc9136e0b74a8c46458ebe4272300c22b00da01ac0378601152619144c689d7068a0cac0cd90a28c8b08acb0c8937005e01b40358039007a0af40cd8e128c0308ac52e802f12da00ec01f9355105629144f98a2726de216c3fd8601131a586449b89d7136e0d6cb7b46018456275c1158a4526aa27cc52e803f007620ac513936f10be4aa4017896d1b0626da21ec7450c890dde30a912e84db) (q (ReplayFast.packedGroup 6 0x200c48189e714a628b402580510fea12942be868d02ea1aa4b04859f0716074452786fd0eea47bc26d8a5b0f56131a0e8c7112db905d6516804f12ae05d492d8a4e82eb0e7c33584270b92475446597971349000626d87ab095610bc93b87b500a2012c25386a10d121fd423383c52c12200c252857d08e60004483890d1212244499495028003136c3d58503000205d44b3895b114621c4a81417589b61eac03480670c5e509c46592f302ea298ca818a7a82eb509c46391ab248e232c441888125e6136c3d5804b0dfa07445188a6d232e05d20e8c6670c1a17cc35b82711f6905d6a8189a8800301a4033862f00a2013c025804d147a25844088a6702ea0e7c30791671f6a45cc88a901f115a0fec06981d1025600023dac4ab00a2012c21784a70d421fd423383c52c12200c252857d0f6a240c5298957149e0e7c8ea88cb25e60194031806700d2136c93b87ab1496540c19947b589560144025842f094e1a84b048803101e1ed451a86fd09b649dc3d5806500c6019c034882f0ace28f44a992cd104e290a417c96b14e22a2c5488827873e35aa407c4ab085e012c02887f508da0194031801b00321d8c8e78c6b0f3e045c404c4db0a9613ea401ca5f148e15a448c87fd80ca018c025804d03264c1c7c647f58c8e193425347e19e86434422190c28f570144026854b0e0e14d23a1c5091f5d12ae2d7874309561eac4ff87d38f8e1db23e5d01908ee40723e3c06500c606623dac8fd0ace24523d5c4ab00ca018c0cc87ab0eda27ea3d5c4ab27d91db6028804b21a63e3c23b90ca8eb316ec86947438b5e297c5238a110b0215a4028804b10111c7e18986e68e3b091412c871b89421264331469d95e22ba42b88afa8ce304e4634830e8bff0b342ff463f88e614acb9785811699180600895be8bff1c5490b45db8062033c3d545d78ec21d6c859453789b61c1c97a452380ee01d431844cf863a5084190443f802218ac04b440f8b2251a4c0643af883653421bbc03300623c921a9cb0315fe0d4c5868aff0cd612cc3478b132476232c44186b50c161094a938b0b297a0dda1a9cb0d16060ebc1a98b06875f2c0c42d8b0726de2c121a9c5870cd60d4a1bbcab915ce08643a38b0d15fe19ac25984250d1e11cc58983a324760e6c4658885099a3bda1a9c84506a6461c5854353897e211444197af30421094347847e85831c1cab342bd897e4dbc2bf927110ca46b2157c66d042a0a9411b423b86be085c16581af0de619cc45e88bb116a1fec40191b904760b8c0af83508457085c1ac972482bb42f41d490a281870894061809880e312fc2598ce080df205c954924f1182157c036c6370ead01ae341825f04ca06840e4403fa4e246e48e2403d802201fc95d820d0e7100be00880ed012e4aec39c40158c8e195c13340118022209c115801513ae1d2c15789cf00221f2c01e85d300e20b9401f86c90df21bec01789c9137e0e2c2e693a70d3e148c8c4403f80221f2c1aa82bd007a1bbc337803f0eb222ec43a82af00221f2c1728329002a273c11589d7057a00f437789c527161c7c4e4853f23a6136c4df403f855e0d4a017c0110f960d5400a898f005e250c10c82bd007a4a9c1a5403d802a263c00a8011007e00f49ee89c6807b005449183af00224c0c15e8367007a005415e89c7139e1ba44e687530d220a943fa88bc807b00bc4a18015857a00bc1bb893d06ba0044166982d06524c0c4b1803d12b24c8c45d887527162574035801500de01c431987a102b900f615e840f005e0ddc49e835d002200f401f85eb27ba1994160871d00da32b2207c02f06ee24f41c788da875f0af401e803f0cca17ac3fe4377857a0044498930306ee0ebc15397f9029e28e21d7c3af06ef00443e5835526060af44988377007e247c4d589af27ba32b44d388bd110659021d7c2a9071a0af41ae8219002224c403687570ea6158c36197a7237220741d783291af90dde1148011002a211a036c011116a23048dc87a706960ebc1648329305901ae15e822b005e00f401f896d136e0d741c6806b126e0a8c1bb8a730bd22a3430586910fa6557444986c32f5101ae15e840f0cea08ac017896d136e0e34008806d00d600fc037807127ba4afc377857726ba053c522440f845600bc4b6806d00d601bc03889f3081e4afc1bb82a915190dde115802f12da26dc1c682bd06ba004416b84cf10910d4e2b189ca858300bc4d88353125d0af60089303002a274c52c82c1057a27c4017896900d601c454484d50f4212fc154912885830a8400a802f12d200444e987cb06aa26ccb4d8912857b00542078a89002a00bc4b4843f002a29bc017806b00de01c41578a8f0c660b143d08376855f4c0c0084197a7ae530201dc6470f1900e6330846a80271bc4bb74011802208ac4eb8a8d002a2a5c017896d0026530445e88832bd619a4b828a5d0c1608ac546801513ae00bc4b682a900d601bc162803d007e12fc3ce89f3304617fc5394011805e065c00a803b128600441508039007a0d4c1c1825e832f004401d82a90026005415789d2807700bc4af803b0582273201dc015151200bc4af8011002627344d8892f032e29943378896802300ec00882bc855f23ac33482ae857b004c0178931128623ac157d757131d00ee008801513a500461578015005e25a448983930022) (ReplayFast.packedGroup 6 0x2f5c3d0896d12e925fe5eb8aa9071e25dc3c0815102ae25f60ca902e92df2f5c4bb8be70f2a2fa41ae94130ace26644b788b492ef2f945da88b317060aa44bb497b86761ce24bbcba311662e0c5da944d1551259e2b9896689af5f0c1c0442385960d5c1a5434f8b0615a44bb88cd0f4a170425797eb0a76231c9238aa9032a0534b1a834f0aba2fa426b8423084e2f14340857908da13ec81c897981f6222a4bbc3fb072e2aa24bad69f170525ce2e088b70ead25be01f8aa892db0e4c2c2896f178a109c2b2896d19dd25be135856926aa15e415f8be50552448c3c0912a92db49c443285c1097e2f924b5c6e709f20f1407849698b2612dc5204967884e12fc6874963842a2f82448c6810d0622441e491490eb6451a448cf5d0eb63d6a362c68d042e0ab41c8835918f6157c36288912d39258645a899892bf0dcc10b905092bb01ec9f2420f8412083c17e495b8dde4d7a4acc66b097e5eb24abc679244d255633a952326dd223e06082bb2f011b4636897f09023152c19947cf85e207123e0c0e7048e0ff6a2495ce801f011400783fd0f9d1ec62b4961a8d371e54636459bab82049a1a7c59d0ab5074e3ab87550c6a1afc90c4009859a0be2003c1eb0f821f0c05b80070012074a1a4c583119a1dc42c188cd0ee615a42c1863b119a0d24c06876b10221a6434d86ff069d0d360a7834c87f7160c1a4980d0ed6204493487710ee61bfc31d869b069f166c2c183fb0f610d364668817069a1b3c1a748158d9e0d323d8cac7167249ac596459b981a33949358cf086931a4c1a4434f8f620d3c3648ca08abf085c34682ad2e9659720f0c91b03c215f42af969f187a38846aa881515e9157e48d8b5103c315f42cd855f03c2165c4ab8b068c1f053c2b7860e83c31734b4f81e1166e30cc6758d3b02a225522afc59b0afa1734b4f855f160e165c0f08d3a8abf166c2be855f0b2e223a4a9c4db121d223e2e6969f03c230cc6758de5102b0aa4a26455f8b3615f4400838b0d3e1734b4f870f15e22b0c5ab81e12fea2cdc1998b5309b25c1c56d82a90d2208640a7835b2d8a205440b888f04ee493c55386370abe158c635459b8b3615f49e2895312b21734b4f874b15e22b0c5948b570b261e5459b8b5306665c1c2ff8ada8b3715f49e2895312b21734b4f874b0b2e166c6db8dcb19c230bc3ca8dc706665c1c2ff8c8492b32564583495392a62c1c4a989598b3634c24a9c57d10020e2cb4f89590b3633843878c2f0d3e254c6e349598afa255eb4f8af11586053c4aac56f1281254e10c835d0d220aa43348277102a22f4bd389438d86614248dc57d0afe16142c0891b2d3e250c2e693c512aa2c9455e8b0115d6255c4a98b3092af5a7c55e874b0f2a2cb459797070bfe2b524aac57d10020e2c2e6969f0b0a15fc0f08abf16062bb44aa8b3d2fea2cec59c970705522b5ca8b84d7029e15a41ad96bd261d25562c2857f0afa5a7c2e681e1157e2bb458189538ace053c4a049438afa246c2c0858516562bd4585969f158a1c3c9698b6312862d9c4a8caf51616055c0ca894f829e15a41ad8945ae6640e24a1c38d0ace0d7449b491b9236160c2c28b68927b07f4b69491b923624f24a0c35d2d8a4aa403788c10d821d5248dc9410afa160c09a826b03c215fc2c28b3e91630ecc97c88b083c31c4c35096dd24b60faca1881e10406243c36e84e1086e4f24256841d01c201fc6259127266619f4319490fa862496c10181e107d61c4c35096dd121e14bcbc281250276236c48d84ac928316142c1857f16d224f4566926b167d24f62c085850b062cca49cc5bd2e161ad249bc6690552498c3ab4935854a59e2499c09d2f7d24c63a297c4925f045c01381c4925b0b0c1e1492ba21a4532494c4272739249e1ba856f0ead2496381873a92470da42cf491f8d9e0d4248ec56f0eae4844be547d58de20b2c6fc411d82f204ac08e87d5241504de6d088711bf50046008813692370044718491980222a1a489c0111321243e008945e879b00441e6490b802259c2483c011293d241600895f292030044afd48fb80224aea04bc011012d23de0088fba91e70044a7d48ef8022522a455c0111155138600884e091d700449a748e58022450a46fc0112661236e008925e91a3004492242c380220b0a464c011247900b6008802c80ff004403f48c38e965d32456c29d1061229e353869f03c92296008841b2555227e7c9818320110476095811c912f136ca6d48958e824942444c745302920de32f8836905f199c41742bd8aca0af20cec39f0339221620e8f1490e315a46ca452b8ed614aa424c65530851f9e2e88d0883d307a43f3484786b65d4a061c43701851eae26d87aa8e8f0d94b5246cd8e8e1b3241bc64f272d20be345928e89771a3c25d48278e8a5b82411c6ff1045203e1ad96f2900719b4a9a47fd829a555a3dad6cf21191dd601b959887ef013c1fb462f8c5e5a5c588462f8c5e0d741b98a9a8dfb42f487381891f2518be57383671539183e1b4935a8be70e843539418895700441e984df05864914052846e820b0c9c18f81052c95000602580510956129400085ac8b3f052ca834175a3f20172000c00102ea167c47888fd0aca0194031890d033212fc868459f82ea00042cf89e30ae61ff22cfc1750ad21ff21fdc15128564a8a0bac0010956))) (q (ReplayFast.packedGroup 6 0x2d9652289b905520ab45bc8b7d057a2e125afc4b7097e34825adcb6516be18445ad4d6b88224d126aacb1b1aaa2d025b2c61516c935562b58b5694fb29f47c54be18836039c5f084d29a1315942b88b4a8d3b1c3c2674347a1a240d485490b5068e1a7225ec4c1097a2c6a677c10b1191336681a90a902c23f4a649c6151925333eb4f95a2997305e48164ca995b20cac5a44ca1954e0ab45834c7b91b6198a62ccff70d66401a61ed08d0d664382390d689156a1c845644c338d665ad45da4c2f855260aa614d0291f06423405c908e984718c431482092e1130868449099075642a25f5c6a50952129421a83f0970301145c04a15a962129421c4271942a09c47bd81831fe52f165e28fd294e3019c483427f84fe0afa52cca5914e12fa67b986b31eed2f9e1e280f104ae097412485e52b42198a5f2c1f103ee41ba52cc0d914b12f86ae0855497bb3f4c27990d097af17443734bc59f921acc7ed4bb5a1021acc8504ba387420c722edc5db25aa52725c1c74b0cc609f418e4b818092011c80549a5934a36625b5d59f040a5d543e24aa9808a2aa2592c04f03fe01fa58acdaf05b60b7483849dd897e12dc4ee489f913e42f2554c0431ee129b65368a6f94de0cca54bc12f02523fe24d6c04b13592a4e39787a095231ccc2ff8554951f29345204a8d840a082c18040d39e66035c84440cf81a6033a545c4bf096e2c52069c0d701a63c8a067cf3f019e3e2a544c2c309fe042c4f64a87a07e3e4c0bb900895033f4c7b68fd71fb202e47e0497b8e1225ea53ecfff030a434a53dc831123225c42694a7985fa1b9c161819f03420a6253bc50d07b529ce3a5812714a21c3c9034a71a8f651d47ce4a6f8c22385a536ca070c2a35da1a9c35316011af6587861516111aee35e86350d7526e64dc82ad05522dfa20cc4190772102c30f83ee94d3159c4b9484d909a1352533c64b0cba11b2530d3230dde51fa52fc20f23a618c2351c7f705fa1a8c3148a6123351a8e3518a5e94cb1b5c7118de70585298603383cf1201297e36c84192dba24041dc83cf274a182252ecb0715fe2c4458189551609296e2598d308bab308c2ea8c2894b303447c54a558c62388c03f4a5380a2103403f4a518e96049c3bd94e09493013c5244a4d8e661e82522cb811489292e0d582c2877f4ebc1f683bf09fd2926480802d033e0bfa523c13102524002522cbb3054a306a521c4e72e8d290602d87a10f3a1c0c39e855310121d2cadc426984d2049a51fc0e709a9047627f83b9120103de07b811c947b1c3c166831e947306545188ebe946b104428f813b0aa928ce01b881a94631d243a5879c945f03746534a2d8b0a370a515c74b0b59289e324865908d52896176805c94473d040b2903694433d1481d8165215d287617786e683f70934b4641eb83f628740fc81eb221528760fd910703de44620fdc1ed03f607dc8844a1b8502513a50bc13b1231284e22c895c941719ecb329392940f0a9c25f84b71af1280e38885348e431ba41b7832b0e4232b2500c16102ca3c924ffd0311f9909c650a817d02f23dc2003c271000d1c7e28a871e93fb3c8c7a28f3d1e4a3cac7968f3508fa04bc6f749f993f227ee6e68d6c93f33dec7f98185207527d61e1890693e7142c23c84751f5527c603a84ce93df3fa47b78fc519723efa4f6c3cb0059210625b868f0852159c23f88412edd27ae37497e893d3234423549e785d214a24f2d0e302e23d224f1d0e302c63f7240cc4d9270a5f2a1a5c367042e19dc40c834a93c31844aaa49df8cd6220c41e84492f561ad24edc5cd0e2652ba300c14301d618024ebc4d90b2e156a4e9c5cb0cfe198a4e5caf90666272c0ca8b49029e15a4b8a49cb9692055c57c814f1396273e0ca89cd8ebe40fa4e5cb0f15f206540ab835b029e40b24e4d69f0f3d271e0d081c4938b1b9427c49c38ca6197425348978cb21944253483996062c4c2ca8b04836b04bc16e81b48f7b225cb2143dd883a134a041c3f9076e11dc04183dd10721ef20e9c375277222d40e949bfb08e1ea2458c38d06ae22c24bbc68d12ed26f686084471e7d26ee7c5907b04e242224dbc6490ec526d60a78af693672fbc57e49b1a09a3f0c16e9040932f12fc4cb483b897e20ea4d7ccf50afe340a4d6c0df00fd26ae4d4977115e126a60a58e62931f260c4c78b591bd2165c6fe49a78c8e1822366c04d009e0c72356c85b10be20f43fd92a908965a4435686cc934b18346cd499f809e080c03f499b8a2a0c8a448c09d11212666279952e869b053c1b096530699265e26c883a932746dcc0649919056102c29b498f931e376c5a0498f8b3a5d6a4c6cf39214a05ac7e745d5987e12cc6174233846617541a7485d8e0e2172038c07119b2341a038c07119aa12dc667498b953605345cf4987a092418c359906a887b171c34683650879261634689289307260c2c8858b0b0a37824c1c983169a15fc59f49838b12160c59a497f806e00d40188f4e92ef053c268458d9f3616442c68589164919e66dd86788a5714ac2c18591164d247ead495ab02b519e66da92d91bf910f610b867908791ec68d59247029e1ec42ad8643123d1d3e31b86c10e9e15624bac4bf28d125be2c8980c869f0d3c5da496d82925e321a7cbdd12da2fac1a78bd692db2f745da8ba312fe25bc38b89771552) (q (ReplayFast.packedGroup 6 0xb2722c68500b61d2ca5d846729660c44722482981921cbc39980830aa2154c02d810314a210e4766949b0ed620a427f83d5114f490c05c48298ed621ec05c4439832a032402d81030efe1cbc2a887950e661d2c21c82571c763c0221cc1030efe016c04180c90f2a154c39285510e963b7412282590cc60e0cba381bf0372137426f84e70872134c266806311a1040e06488a7288203243f98083114e20a42a9873324065da43998102914f3b7406487f30f2a0e0c0df81b9114e52fa76ec0c9260203243ca8382810716ac0414a4baa2e4dea0fec05b01ca090c12a9449164a0fdc33187e908a235ec52584fe810755a406485530e4a1ccc2a8872f04523c1c0fe84f51dba590c2a2874b040a3bb4b0a89ad23d6173c1f680829dbb151439287331e2a039478886e30cb20be4ac38edc9e231c947884f159e223c4e324865b04cd3c463a58f0fa8364dea784cf3f02ca40d20fec0c90e6655a42a9805b03fa29443bf85511e0e1c943a58ecd01ca090c12a9449164a198c05584511af60c8a0fec0c90fe61cbc2a883bf2e263c1c2a987331e1207f40728f0d964a0c720fec6a703f93c2602d85530e9609a2783c0c90aa61c94399874b1e0e590c11a8a25944a4dea783c0c904961e5498083829e075684780cd7b1dff0bf41c14ef794823bd6a77838281930324a5c87a09b8b0ffc2aa841710a536662e584f51dda17aa6bbc24304aa198a614cd771b8a35dc2598d98817327e405c835318421acc6144ef18c92196c1324eed828247fca55805c9dd347e48e94ee79e6e40b40b390ac9dcb3d1c858817121c13b8e3b589fc9dc355243d04edf8e96049c38794e09dbb577405541038eee1dfc08181269c8b3b4c5e28ed902de391276dd51726313b6684186b321513b4e8588fdb02de4382768c64d27ed3b3e32397609bd70b0c6f54ecd9d9a3b3c79281711fad3b3e0b7968b1e853b3679b968b1f99369630a86111b493b1e02a87a09d8b31ac3d04ec3ace63b0435982de9d832f1481e816321c103262d580c89d571d2cb8c4ea79fb63d1c0af903c9d3b29b4742ca811fa53a0e33f8e818bd6098ca5983cf1cfb088448343f388220fca73cc24527c1206e069881b2111392ea598468950340d40af8f3e81931d2c3d0805518d60324539c1410fe3045c38791fe8193032412b82490f420a7434180550e961fc43bf94490cc6526c0558451235e13fc43d895114e64ea41df93a694e70a74727933b0ed630b44fec9f916b602e24a8c13b14a11fc614e8e4f26761dac40081570fe230b4911949b1ac602e681e90d521c23e4405c90e481931e8463580550e9625443bd80c911ef05049bd40c9ad3e1e8402a8683053a4cec0ab895118d6392c5398e4f01a61dfc3a5876b019239e412286631cfa4ea471183bf11ee2a044fe815f02da40e273ece79053a0154341933b18d629cc0648e4f0e9630b48c58e5d272606ec92a84e7061607ac0058e191c7d39e602a868318d629cc3bd877f0e96098c110821f1cc64ea471183bf0586182473ac3110dcd398e14e80c9267630b49118e5c9c9725443bd877f02ae1e8414e933b0d0631ac02a874b049609047258e5b0cc60a0414282b91092596c6168e5d93f22d6c71f49518f4220046168157053a4cec635805514e65a7c0648271139638fc3088b5112a22d12539c13b0aaa39945394e5ba89e583c2aa4e4b82764a345394be18d0601543a5877f0ef65c623f8c29d027615545f0841717921e4c32a87f1024d39262318bc89c8b07ac61e800a9c87388492183d49c6b08749e74dff972a29ac7598e350ade37fa71fcf4721c2059c81e408381e22e5472f8eaf1d5a020c72a4e3b8492118c5f34e3189ce545a710c68508d910e62348439012603bcad44e1d859a0bf270cc6b32ce5385e8708f4702da3f6a709c16d1e65382ea8b838284230c749ab82109c0b0a5414d804f0cc2088c112831e84231b34108807e9bf3357cb504debb06a00b26f4c321120e0f2c6bd4de78d4e0a626f0c6a5094e12a420587811af60c826edc1e11371376612d95d483fb1a7418e81ff03fa097a6e9c64d2db5359633486671ac92c5682c914f02fe3e92503ca07066524b615488b0863f24b4016410382060c7a4ddc2a906ae446a2f7d70b0d710ffe39795c280931cbc6e1400b80922f1486a89bb213243247c58dcf14b241ec019812f07fe17bc00542dfa1aa426485a90890752324a16ccb151f8e3f2c16c8fcc85b70b6c16f8feb05ba43ea6e5cdcb1fa5373e8698f8b08fa432216dc2df05b60b647f04dcd9c7e392471a4dcba1320b7483942dfa1ee3f9c16f91308093012402380431f2d370e20f92829b774e4c20f8c229b6f00cc01b80311e512f5eb2f81bb09fe388c16147c58f8a52b45eb4db58a2e0a748ef4da9915a169c2664a97952e3ef40958fca903736a485f90c92182434479f90991ffe0edc22381f70256206a6d7c5a70a062a2c6d584b32e4136ae5458b1a9b53012402290169ac709c45ad4c75ae9e12dc63a4d5f883e18ccb0080791ad5324e6498d5f1ac535b63158d6c9b3f037c4d682b9018a032401280931b370fc468c4d958b9a18a45fa40d381a6036406a8f3e9afb106c27f95a7109935e6019803500623c9a6b6c29d253e1552690cab9054a2a725c2c41b10992de6252841117d521de5358877069d) (ReplayFast.packedGroup 6 0x5aac959971a836f1c3c0648ec5115a016c02f8083032a11cc3a58e6d0f4202f45f089510f92107cae18c2d00f201942f68633036e1fac72d8a1b04d60a140678d79045227e40f489cb05b612f419647eb80b61a0c74041e9a0e641ec6e581e88f93017c0418e6d01921e845f088ad032a0d1c72d8281050a52a45bc4487886e241a1a3d6731d4e1acc5408bc48193016c02f80830d4a1d2c39787250f2a032421786851c42132ca6e936308de198c27383cb29660884705834714e20b121a3c42f0e961a943428663043e088423794dd1c42097c1a3805125662404aba434789961a943a58c4b12e103262a987250e661544397805b00be020c352874b01920d1c24383af0f92102c6bd82fb26a652a40ff9203135a5aa23e4cd19094a5a9c10289ac890f1d2c12f8ed1079e102c6bd82fb26a6480ca5443cf8d4a121a1a3c6a50fe6154c39285510e5e1d2c42994d303820f3ca598347075e093c4d68437062228521a3c7250e961cbc42994b3079e1a943f985511da20c44a5884868193020c02d805f0d4a1fcc3ca85510e5e1d2c0648347075e092c129824125e2198c2528beb086e5684028847b89fe58ec16143478aa21cbc3ca808301921c94399874b068e01442058d7b09fe4d4c26f94a9048a3bfa12cca5d1b422c12122c259048a067c477434780be154402d872f0f2a020c35287f30aa629443928733032a0d1c23d8dd3090f538c68c447b80b60324352874b04b2091473c9719090e56846db96731d4e1acc40d43478e5e5c4c041805f0e66154c02d86a50fe629443ca87250aa21294256921f1062374c03180c92b4235ec27f96d505850326a02838280bf020c35280c900be0d1c324865901e23a4c02d83c51cb238da1a3c29d0d4a1d2c12dc7a1036b1a0c3b494490492479405541b39d663a8c0b48e8680bf032404187790f021d2c3d0805518d61a0cad280bd11ee017c2178e2129ba11bc20d8db507a61554b00971300f2133a05ec1471cca155202fc0c9115a020c3d0874b0ef20154ad281570d061da43c0819508e606cc20f95c31bf201942e981b704b6396c120826b0e3609c44e582db02ae09c40678d7926560cb405e805f097a1f0c8398fd321321f243f581b4865b2a5c554932b017a1f0c3d7832d1f963cd40b6909c85b72bfc5838b03057a2c1212dc0551d0506de341876900aa1a943a587f71cf210dc5eb41b38192020c3d0874b0ef20154ad281570d061da43c081950d4a06cc72d824b0482505c911871b092a09c4b898b5b1d4d06ce06488ad01061e843a5877900aa56943418c6b053a1e040d997691ba6098cbb98221043e20dc028840b058613fa0d9c0830e961de402a86830ed203243c086a51b8a179403281bb1cf2481c46d40c981061de43c081950d4a1d2c39785510e66154c3ca81b7019202942178685014e096c27a964303423bd416d961504862c943dd80f11d763a640d98e9a85b70b6c130865b1e1d0b6e77686e30641096e342842f014a016c52094dd29be198c0ab8249048e090c10f82710602096cae48d7b151209d447088ed1376237212dc86303fb0c04568810305b503260db80c90f2a154c39985510e5e020c3bc87810afa0654352874b147e3b54ad981fd2c860934512937b00ba47fc482888b04e2096c6bb9553187a30cc81481692105096e5848aff16062c144ad8b10849b3a4c44b41fd8f021a943a5824d04b658540fe425b8e961a943c0824d148256cc51f825b2976129c20584ff10f609c4081834684b756cc3c086a528321d2c520805b147e1de412d847b28921254055971313e109365f382571e0106de041824d09ea06dc3e0c42f2c7106de3e08083049a06dc2a985510ef21d2c1d788a71e263c3a453ceed040a3a4c4d688968f830934b2187950f023bd2126c1b701921e54399855101060654352874b1d9a016c12582530482198c2178f02836f1de40ca874b049a06dc766447b8ef23782126c7950aa61de43a5824d144a192432d81c9070509363ca87330e5e1e0477b40c98f2a154c399872f01061de43c0857d032a1a943a5853b0b9619fc9b188530bca09a46cc94b30376032412b824d0f823b54ad994a111b6041c138847b10c7040caa9447b95fe2c1c5888b05020611ea064c67f0ef2172c3a58d990aa609a43ca8781032a3bd47664083832a0324397808310a64d8ca6981c10e4a172c3a594b3079e139c27a85530aa2218c76a807f0142241a431cecd0b9602e2414d099216a0e948544439a11a384c7e441a1814a029caee41039c323b4a05cc7951c15020e2d580830192154c39285510e96040c27a81a101724cec07181b7144a192432d886303930bdc13141a1899a4fac34281b708de196451240b9810603243978bf501921c943a58083020606840db949b0aa6590c27a87330aa21cbc9bd805d23fe3bb416794bb2a961dac76a80b9114e0fb205cc76b063e022405c41b784be3bc477641a18192154c08180830e4a1cbc3a58bf51449040e04180c90e4a15443a5805b087206840ca81028343533c26984cd27d6018c342825f1da2099423781a129660f2c0e482d111e5040e064872f0e66020c2a883bf0aa6016c08184391d9a1dfc392874b105206dc17d83011af6091c23141b7814e1a14052949b0efe016c3a58e45048e4cbc331846300fe10c427f81b709be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c2bb94410fd6531c2bb85ab0e5e0d4c3ca85530e6615443a5800b08a6119448e959b04d1247600494c71dd64fac48e89d9057e07fc353959b170524764fc89058c5e07f676c90b0801700242d581eb0b5600243f58eeb298e07f42a883bf27d615dc005835283fb1e543978a8e80171cbc9b1873313f2002c0fe88f31841002e8f981cb0016088c6f341ebad3e0afa005c2bf03d6002c479d6730d663b02453c8d113da0c7a44bc08b2fa5218e5fa810286a7002443180af004259f4a318eeb2ca213343ca85530e66331c09389f9079e0d4c1c28c2090c7055c43184f30f2a15dc09b8195036d21c609b905f228e05947b1486382ae1fae2bb87c5832a206a2bbc79500120e1209bc871026e15dc2b78d8e8f731b8c3708cee8eef058481c477582c640d2306c90105f512ce80390e502f640f21f6d553186642421e7ca8b1b5612cc594437bad3e3ea219ad69f0d39068e6b28ae715722b44a148b1081732e14234401584a64c6a004c0090172218c05c8ec7002a002405c829d0156023411081a3097a13c4272874b0af61d6c33187770d4e1a7c72d824f1b760984ba887c48347002405c80f481e704ec76f40b9801213cc27280152b1e154439987250aa603cc05c80890c1a10ec053933b0346173c2e680f105b63b2c1f6891f152e00340f382758eea3ab20d1c74b2cd102e605c80090f2a13cc00a857b014e4cecacd8009002a1d2c278872f0f2a214c05c80f30af6029c99d84530e6613cc0d1877f12a253544a582470602333c3f5424386f60db41b08cca83471d2c00484e50e4a1b9c00a84f10f2a03cc2bd80a72676114c0528553100239b41f9949b078609a41388907066a09d2079c1570172002427980150c1a029c99d959b0012005430680a72676114c05c87810efa1cbc27885530e6613cc272958f0e9653544a582470486568c2d58269094e24640f382711fbe2f148628cd914b203ca05cc00909e6005439987950492095c3a587b901721dfc1e794d48173002400a84e509e61ccc3ca81a30fe6194405c41a384ae09243a5877d03460f3e3718efe83475354745401580121d2c00a85cd0e161a7c0d183cf0f4221ee3ad9718879f0f3c00484f3002a4ea40d189491035218e2bc87a0903727fc50097171f81068e00484e5002a1c2c9d484f109e61d2c39785532d56068c40d8b2528822dacb5387b90d0a55b240dc1a30012139400a91d30e5e5aac0d384f110a61a7c385874b04be276caba43f787ee0d6c1ba8afa87ef2b9c1b48b108347002400a85cd09ca02e200ac00909ca00543d080552a2e005400487a1079e12f40d184f1049e214c035969f1cb5005600483cf09e6510400a4335922a23b447a88f911fa19a41ae891c802b0fdcab487950e4a1ccc0d1800909e2093c42983cf09e613943a5833516d60054b5387f312a21834342894b2ada55c4b8c8221018a1fae16c89f915a22b745678ab530162b8a1fbc7950e4a068c00484f1049e214c1e784e509e61d2c7788ed104be3b3c3f989510c1a1a144a5826508d60884a80971928821d2c3e28075018a27e43f583f713fd1fae5688ae706c227fa306c7b900110fde1ad837515ea3044689860d055242420d1c1a3049f1cbc61641a383461df43bc8781079e002427884e509e61d2c3f58579149a206c18082fb1a6e093c11f81b905a20fdc468481b8d0a1d2c19a8b6b0dce5a9cab8846b129655b411095d3058a0f0c53847eb8012068c3bc83cf09ca1d2c3f587b90f420154a5747eb80121df43bc84f109ca1d2c5b596a70f721e84a0b8e5a8f731e542bd41a38ef20f3c00484f109ca1d2c778825f0dce012442981a3097a0b343e244bd80fa1ee20d1c00909ca0f3c77895170f2a1d2c00484e50ef20f3c77886e704be13c4024885303463b4499784bd0d0a11aca4795d30fd308844fa44bd8af600221e7c00909e2139427983cf0d0a12f4a8b865908d654043e4c15708c11c866e68a6f0cd24a643ab40f3952e316402280f2897b002423dc75f070510464808382879f3a2c004432d920a23da081c10300b90b6e2e786591b35096e33f965e83431d2c2e6870b23a6040e17688f681932b441b08ae681074acc5e4405f85521c82004c0830d4a017c00480c90206050472c85550822386c252842f2b65040e064874b01061a9414e800900b6096a064c00900be020c3a585510e4a154c06484f5020610bc0d082db16aa333c4b842db8aa60966512937b1dda506a081c6a50e9628fcad981e909522894776864d0cc210dc3f440c980be020c35285530aa200243a5805b019202942178685014e198c10f810309ce0b0c0d08067009629ea081c4ff08ae333c61d40c980be020c35287f300b625443ca87250e6615443978009032a1d2c51f8ed52b6612a45f5864d0cc210dca5480ab01ca03243f4819f0586236c373810905a2040c53e8c2115ce09641b08ad0819300240418551147e1a9402f95b3095210dc3978beb0cc23b5402d874b04ae38ec23d400981061a9402f80c9028200242aa8e1b0cb21d2c7628a728013020c06484f50f82017c2a887250e6605043a581e91dda23dc512800883d3173c2e6865907e20f3a0dbcee71e86059481c40c980be020c352874b00b6032414e81b7085e1a14a6e8e1b08de198c2aa84e707a60f2c110821f00f20194319802d2a1a) (ReplayFast.packedGroup 6 0xfb2060c07501821a720f5c141049a05d20ecc68b15e9014e0ab805281fb1d2c37391d305b5014e00586a500121d2c07e8795053a014c456842f2a921a042bc805b0cc64f3423784e7023b545c1c04053801203f43ca84bd053a014c00581d90ef60a4c0f5841f185a570ca498633028e19ec14a84e509e2047214ac67b10c61a943a595e507020a5406186a308710a5662582cd2f4a0c8a149c6a501e628d432c84a283d70024005805310c603f40ca81eb05071d7c40d41eb8012002c029886301fa1e546b68195068d03f6029800903d603f20ecc00b00a6554207ec19500120e140ec87a10aa203f496d881a81fb00240058053032a218c07e41d9832a00240ec8eeb01f907663d08a93149a2904005805b0d4a014c2a8819500121d2c0ec828309960a4c9e687ba85270e143f54283870a28fc40d41d980161a9402987a10fe6154c54981950012218c5bc81d91526002c0ca80530012218c4f642258ace2552029c15700a5027e85a8fff02f240d2029c00900a6106c04f92db044a1e842bc8da8844b06543ca80fc813f014c20d800b0922122424281950f021a94004874b00b6027c3d0829d1b521554340813b0cc64f346be822507a6357a112d71326c6358c70b409f80b6014c20d800b092206543c086a500121d2c2a9879504d20e1404f8897057d027e0ca8271013e0a6c14a82250446013c16184ff277603f204fc1952ce63484650920d170d014e0ca8009013e1e8414e805301ea15e4058881a823b17ac8e982cd2761014e005809f0f4200246b6829d0ef21e04352874b00b603cc02980bd028e2a4416697c307fe35ac03493a9082e0c9c26f939323e60bfc3ae811d03ba381414982c2823b1e849c981950f021a943a58c4b1ac63b02029c00b013e1e8402d80f3001235b414e87790f021a943a5811d1abe30b433d82110506014c24e871b05161822141c195189609c4b398b651a4108462179276823b002c04f87a100b603cc0048d6d053a06543bc87810d4a1d2c1088053093a3bacb89881b1ada1e841c088f305bd014e02d829b052a014c33082250446013c3b483812c120b0c08e8a7884231e840ca87810d4a1d2c108849d18965c4c33d8ec284230654138967311e6554c690409f80161e04004874b0e5e15442a987330f2a0e144dd821109e215ec48289d91dd626b41418a27013e0c724ecc1950d4a225e44b881a920b065400489051dd6206a482c00b032a1e04004824d01e609c448242118e9600243bc87810e661e54397800b1376154c2a886a500b6290410889d901862e8c36681dd240e0a0c6f488db1bd637824ecd4df112f55e444b89d884231e5439787330016290402d874b00121de43c083851376154c2a88ba303c61b34a2081dd0642481c10888db1af60304959960893771d2c3bc87810f2a1cbc1c289bb09e215ec4fa95a5144e568c12649f5857e0654482819504e2568c40d49bb857e1d2c3c087330f2a1cbc1c281951482241402d82bf032a09c4a6f89ec90f7420c7998171211921c68418f3302d63f22431ceeb0d4a12a461d8437015d10e627f8a650bd50fb609b887108721acc1f644399eaa44740b2904487db419c7b3816522990efe0958006815b022405640398c9e00e219ad301059a5252180c3ed0d6607f45da83a521090686219809881fb0e1440d400b81fa06844bc81a1028213a477481a10b56590c00480fd1dd6002ca6384f3186e1dac180804926c627f2180c00901fa002c14e80b0850325440ba40498092575a0d0c5ab01fa002c61b8009053a02c48e780252b6a3b84004829d0162473c21995e11dd603d414e933b097a49dca179713097a50bc02d80f31dc503f60058c3701fa286c0d089f50501093e0b481711e590766b8996ab03b20a3c07789188343093c14084e901fa068417b964309e6002c52887a0849f0a0427481a1001622b40ca80090e961de41278d6d10c50a0614083350d3e1c2c2e6800b032a03f43a585ab10020c043d0887b10350c0634f870b27520efcb898609060e0c02140c3350d3e1c2c9d4800b001216ac40080f5077e10e43048281057d10e619a81950b5617b4004969f2f76376c21c4335801603f400484bd148626ec2728a5d0f4236ec387833494bb26ec00580f494a35a7c0ab8e629377290c127800b115a06543d08dbb02ae26ea521c0fd09ce105c8f495169437286c2348a272a35286e07e83c501e238c250ac35b06ea0dc45d44a0194de15d46e649ff93123bb22f4c4f50b963bb42f449f5801603f427984e90f421da4324951693e3324c772430186020bec3fb8d7a93db59cc4798b87137215bc12c49bb9d3a38fa19ad7c3059a17440e382fe85bf016c16f8dbb1486488a07ec3350a8e13a40a0811701fa474c1ff84f509e6002c010829d018e065400484bd125e17a48f085ab1cb9256e8f5949686a7055c40d4335866a00241a9891f870255221a9c00b0f410cd619a877b0efe247c1a9800b115a00243a58d6d10361e84766887b0b96365219ac00b017a247c1a9881b2382002c2d58334923f002c618435380120e0219ac4bd10020cd212cd0351e7e057c5ee400b8e961544392855306a6002c27a84f3123e4fac12c89518c921964233491f801613cc27a83530aa61c943a5857704b124761d490828fd727e43178ee68aef192432c846e8017)) (q (ReplayFast.packedGroup 6 0x117402d8d7b0f76137c08540f380be03f42d58491017230c43a588eb0f0e139c0798db5053a10bc352800926aa206c3e28c19065a22a41c282d1059e11548b7831e81e702e407e8c3100124d541c1881a80bf02e425e88eb01fa16ac004874b01e6091c126805f034602e42d5800911d612f4123824d2a3602e461880fd0b5600240eb42478e96537cad182850601017e05c84bd053a03f42d5842f0d4a129c50b824d01e630c447580090e96017c0d1ce5b29ba35b202fd35521ae09341c5842f0d4a15f43a5853b150e475c35886b303ae53549e68247129646bc02f81a283af084434340f3817230c425e829d01fa16ac2178009120a0b1c0608d5f07a65bba05cc8eb0f0e03f42d5842f0d4a00243a580f309ea13a43dc84890922588c26583c30172117412c81131d7a366427a85530aa21dd43dd873900ce013c0eb47bb8f7651249e6821f063d0966b2185530aa2002408b801b00420962327cc8b1d0d02e627984f50aa6154405c85770c9e19f49bd877523fe01740d08739059e0c7c4cf806703ad1ee627484f309ea154c3a58951149503ce475878701fa16ac00480f30f72132c21786a50e961fa422d845d00b65124331948128811fa6265842f0d4a1d2c1668553065a064c3e2c4611832198c22c88a88f7303f42d580f30aa6132c0c9800926aa0e0c40d845b02390cb6327865b29661b9c27280b8823b278c81f40f38f8a1fa40ca85530aa223ac3c380fd0b5610bc352847300124d543a588b32b46047412684a714b20cb407987b90e6a0c2c18384dd29611ee654b83f71f46404c6f79056810f012ca6f80870f711f163f487c4920b1a1471084f108d51fa6475878701fa16ac352800926aa1d2c482805307060cec3f48384920b1b8c3728e0a91d70024bb248df8daa535472448978d0a09923f9c685043e098a3f5c6472f311fa612b824905fa1b8ca6a84631af51dee1ad86a3a5be0dc45c545e994b6349a196c009049a03cc543411d81ca486c033803c81fb04741968c31115a03f4004857b238650cc6af8d6d01810fb614292b8868f0d1c868432d801203f43b3811d186207a214cc9e52165047607e80090e0615442a98195023a0fb42f484f31035047608e85510bd213cc38180fd0afa00242d597630af6470c3b286830c9203cc32786a5032a206c96d95b301621fd454388790bf60a6419691d6823b154c2a8811d00121c0c39c820b135a534407e874b0d461dd41268cc68eeb4dec174805c8d47154c900855107da206a08ec0090e061ce42a8874b0bd213cc27286a32bee1334bb1811d06151a8e004869c8bd3002438180fd0afa1d9c0ca85e92ec51a760ca80c0890f40fc804817921790b7e7ac8f6b0d663d9207ec0fd090e12f414e82de89cf01a40328554890f139c07e84f10e96002425e88ad06021a743b085ab0d4a1a8c27280c11abe30b42f5870b1c46474cba38471086a121a351c0fd18611a762bd84e781fa12f414e82df09ce002407e8c31273222b4343cd5f0181139e07e84e701fa30c42be85e9826e4bba273c29d106200249568c2d07ff04dc20b40fd81fa13cc1ff44719cf24ec221cc2f30e710ffe07e870300121d2c1ff4417a2ea44b4359918287ff050451286490ec604dc78e43ed81ca3b5401e43478eea3f4a19ac2512cf90cb66178d20864f1a9ca0b427b855209ea180c5cd0b963ee43cc42df80123e7a16dc20927610a566aa8d091642159c58c40fd8012065475e80fc85273064871411d8dc61b8412684d5147e2e240318739061223aa07ec0fd0526139408e4293801203cc14993990e0603f41c0833b0669096646f89070e72267c19140fd81fa03cc02a857b00b503f62d5870300121d2c14a80550d061d8c27284f10dce03f40258499093a1fa438d40fd8e960024381855101fa1e242d582950d061d8c27284f1032a0b6c02a86830ec6139437384f10ac6154418595d906220b4c39c82df04b21354242848900ea39e49ed847085b71d2c381878900aa1b9c34184730616576418882d30e720b7c16d82410496083433193db092a11c216fc68300aa3b541248c7a85b70654a3a931313dd0a5600482938af60a060ca81e9826e438a07ec70300125d8a060d1db2125014e02984e509e2289c373405380b6392a005c2eb276100260ab874b00a6030472c87250282106c00584f3032a13a427a96430d4a002407e81e909960a04149845d1dd64f348e791e7243d0a4e27984e909ea15dca8b4281822e4dec01091cf0aed07a63a581e9149503f63ca87330e4a106c27981410d4a1e042488271070a18bc07e84cb1e1a1d2c138862f070a106c14093cd0f760a6c7238d211dad0a063a584e909e613d40a08577149503f609b90ac8183055c3a5800b01821a94029814101fa155470d86590c9a0a7425e8919094a5a7c62540fd80a6002c060814109d21c942a891f901f90306029814107fe13cc0ca964300121d2c3c087790bd203043d0829d097a35b42aa93a905021da4324805d11ee0ba4aa480b113e20c0441442818e96040ca3c895a83d70934253832d00b903063a5805302821de427984f5050200243ca874b00a61e043bc87330aa205041ff85e9001613cc0ca84f52c861a1c0f58499093a5c4c060829313fe2c946ff827e852700243a5800b00a613cc3bc814107fe1e540f58eeb070a) (q (ReplayFast.packedGroup 6 0x89a126c24d115126f639a95ae8f9f081c3e741c18c4e070213bc69104ed00be20d802e933b01ec4ce49a38b0a268a1d6c3570759242e388890a937710d448941f5ae5e14ac516419d83ea06741cc839319991f86a2487e0935b43341ed90c6930f1d244db8102929b0dfc7754919a7321d8c27f95a10c8e102c25148f387d6148a475d0e91402438a0aec15d212523162a5879e915b038472748a98cb2194425447f78a961e7c3d0874b0e1a1dfc3ae97188bab0c0415485d48fd7424c7c980d1000d06968f881a529611fa6217967b09451f8607991ce851719840d588da83e72f9483681f32101089e14582268f8b0e541c88c008f77427c1d590ae8013369400447b9a936568cad98eeb085e5dca3c8c5cf0b9a19643288d168eef368c6c785951b011bb64ed8546888b11143f046b19d6e139c75c94de888b11144de45e9a05240f4359903489d31a1423494c50fee098a273d0df2076059c7a2445785520ab45be40ef81de139a15cc2bb057201fa20bd0af207605a486f416f882e05bc7eb81691f8105be20b816f0eed105e7e6816f21590ffe86f903b02c63f621f9c9510206192c32e846686032d7c2f4416d91520c04796816d1f810c060b381631e490b7e21b9162851b23cc1a341c18382534a0fdccf70ad6342a0f5d039200605ec86f4191a07e40240bd90e6810738e4871405f8c523972001c7c5000500f64629486801336b46d34003800607ac004805f2c86020c0c881fb12f24f1401e80ad26c6526c16f41fb8012017c0018083032213d49e2803d015a24643f441eb8322000c27984f50012017c9e2803d010602b472c80b90fd10646001808301d205040c841a3a2ea40848c0916922b211d453b40838106000c4bc828d010600f4001800900be4f140d181fb2936590c0f542dfa1d227e45ad41eb93f207aa146c00900be000c279803d01060a740a093c5015602c46168021022e58641ff841b1f6107eea638083800613cc27a800900be020c3f596568107002402f928103f6000cb2184f309ea00f4004805f278a03ac2f180c10106055c72e41fb807a5884004805f000605040c884f300ea0c042748191278a148c16f841702ce261ca8b91e081d7107cb2f86288107106cafa403d8006017c004803d2c864f141f993710e961c0c3289581293615448ff93eb13c6222c543403d800613cc02f800926e2065400186510e061d2c0a08a250531005e0758e4e800700244598003002e396a001c0030276005cad687b9002f000c09d800900be1d2c3819371024e1944a7040038d62002402f8003002e020c2328453051a396c35880030012017c00b808308ca114c146870301ca0b1403385530aa200f2041c0030012017c9e2808325ae1e44456894c81071ac400180e5294a26b4004805f11d627e404140ad883e4b72041c6b10006005c04189e50012017c47593c507e6158c29d8d6d0f76095412887648107017c00493710c8e1ac400b8003066a1d942bd40178d62000c072800900be4f14056801701064b4a00bc9ad002e002402f800311d60612056c01713b21ac400189ad0012017c0fd80e50012017c9e288eb123230b405689f8802f1ac400180e50012017c9e2801725a6020c001805f0012005c4ec81fb915a1bb200bc00913b2005c358800303f65f5c02f93c5034626b49b18b5b1da50a369b5827d25f907ee4d680090239005e004805f0006276435880e5135a4f1448c8c2d002e02b604480ad03f6534c1e14017935a000c48c83cf068d000e4d686b1002e27bc22b89fd0012017c9e2874b1376526c00195a325a61e4414686d529aa516406084f113e526ee004805f278a2a1c06080890346148c05544578d62017c00489bb13ea4b4c22b89f500be002496986d50d4a26ec20d86b1002e0a749e2874b29be27c24fac9bb002e30da041c08308af115c5e44083810636124f7c0170d62002402f93c50e9627bc4fa92d30daa537c5bc89fd88b622b24fac6b113de2794a4d800900be4f141f989e28f77142c3dd49f39b864f6c31449f1a43e02aa4f7c009135a27b60ab811c9377005c3dcc9ad0f71005e004805f25ae1ac438193710ca21d2c4ec89e51376005a4f1c50b13c5279622d84cc802f002402f92d70d62526c4d693c507e64dcc54389e51602005c55e49e593e6435a4f1cb0107c22ca24ecc05f00124dc432886b10e0626b43a5811d13770224b3449ada98e1ac2376d3c5129a1e42285c9f30dda142a4adc3850706095c17e4955837617aa0c2d00921ce06147c9494d96f20a1415f960f289e367a48cc41b2bf123ae1f6936b2571214e37e8b5a8fd335b442983c28f8b002402f894c8f73002402f93c50f711eee5988b2f0c0a2caa3dccc2d01811dd637583828d63055c0048687832a4c52273d4cb00fd111622284411e7512f61b2836906b62eea23bc9c70cc5017e0ab805e878743a453690d6877f04dca8f432d8e065d8a003d0931f264024003907e84b3475c7c990a320120efc83f4247a0c23dfc23b905c83d74d8c0ebcb5b21d1068e20f86310412575a0b7c16f02c640b207ec251070903ce34282490cc502e672c84f508d1017e07e85ab0d4a1d2c47587870172139c02f81411cb213d42798d6b03d62544a6f846880bf02e4273829d01fa16ac21786a50e96017c20d8db50aaa04ec079845b2776) (ReplayFast.packedGroup 6 0x148428d851f01aa1d24340950102ee094408193550ebe055c0b64177857e09fc8df40d5800e106c2a280d52b821e74a8081770a960a040c1c157010505dea80800708361514ae0879d0276013445282050a42147cabb80ed012e23eca6884af06aa14ec2b1845908aa179c1bb85210e71035628f851b000e106ca688545085e0354077c2bf074603ae3a58c6d0efe005206ac285237d031e3348757117a22fc44187a50d7216f43468b58811f1a343458b68807305fc7c34007800e00e42a580f4807300e404787992a023af2047c007007213c432485cd0a9603aa01cc19500710226960875680a7014c044817902fa3de2044cf8103063fd2029cfa7202a05dc82d4039800e152c07a80c70a960354003803909e2022402987110a71014e063805300710226a52965100ea097412b85eb285d014e0448ebf2cd100e600380d50a9613c401c841f00a500e600380d50a96153426d80c7083e1c4401c857b0e921d84084971902b6195c3508019011e133407784d68073001c27884f30af200e41c1838527ba18fa08fc64b0cba11aa063c1a109d2031cad9869d000e03542a584e9018e13c426d841f25b6047c0da87490ec2308c2f58711080a1b9a0dac57b000d047e1a381b4818f001c278854d01aa107c27492db0a9613cc1aa857908ca14e408f838504ae029c05291af10d2031c31994b7150e074234ec1a3150d10462958f1e83a32a5c10187ea823f1c4428d8a35023e503ca4d81a30a1614ac5998b31165e2c9c34686f72431014e611862904b60e1201cc4f10a9a107c2bc8039280e14e40e88711070a241434280ef0cba024c218841100a514e6314867d01d513a6003847d89e64c52202c20904ae002a0fccae715a22c4c585956f157106d61e790d6825314ac873411f8a3606d206ac1f92a02001c0d0854b03f2035441884cd01c250c408f81d702ae068c274411f89e24e4c2bd40d582ae001c2a581f9034213c408f850301aa146c51a8128836b06d43c741a38a36148475f81a2825310ec09440d583f2106c00385630a9612bc96d84f303424d8c2bc84f1023e10141aa853b0a0603544fc85170b5e4e9c1bb440586aa14eca1883778e4243a208fc43b0a0622b4246811e81ab035480441f9800e152c07a869c8343152c07a80068253439c8668f9308fa26b208fc0c1034222b206ac377008a3d247ee90e92126431c094811f03f2035420244e9832200ac543445d95de160457543f39d723a240c08ea8809338cc6858ca32ade3892003c049000e17342e583f32bfa1e621f9c00701e20f14024841b1d7a531c2bb95fe8787039c9f58a3f08ba10bc2478ebf0fc10a0651a85490a064eec9f58a3f08e6017e21d89ac8057124445640078a96012400385150a4204ec51a805f0502531c01581e90e924e643b194e123fa269c314428182ae001c02f804905020654290898702d900ae01580490d39017e2a5800700561454024805f298e0fcc1e194c709d254243148ebf13b513a62a3811c87e7012406043c38202222a02fca670bfe1dd2015c54b000e28d428d805f009200aca8081e883471c7c37e405f8876152c0248007146a106ca80850300be4eec9f581a188e626b202fc04902ae5404041402ba6aa13340d08830800f01240ca802b03d200ac003805f032a152c02487492732152427a81030ec6146428e87110c8e19342518c23078500ae003805f009210ec9aa84f508d20fcc36985190a3a537c28587e91aea068a003c0070056065402481e88057001c02f81950a9601249cc854909b61d8c27f864707aa0094014802b018250bc31482031215001e26d94e70a9601240ca805f000e03041a3d42f0a7218a2003c4db29ce152c02f8157009206549aa80c1285e52dc1018a97070a13a4a4d8a8714b2001a02fc1950a96012402f81e902ae0d1c2a5841b028213d4024805f032a218c265808308ba21a42f1943111d521a6075899f24b5218e20d8049032a4fac04143478092055c1a3463f8c5250bca6785398406496a1a3c195023906863b180e110d1017e9cc8749083606540d09355020628fc41885190e2203840ab805e83434e6420d819509b64d5451f84ff07aa490c0414049832a012436a86510a961e7c3d0805503421e4c28d815700b603c41e285cd0b9618a41c0811305ee0d1c13881d510ed0686024805b0a92152c3d080550f3e06542e5878102ae0d1c0d08d9507df1b5437087811b62016c2a48381022623241f78831147e02fc47243ef81e20f142bb81d50c9e39844b841a18daa1b842e685cb0cb6173c1f785390022365445693eb034213321a3c5cd0b9618a4190cb5b1d750a364838320836b1c343a5871e8093055c462854b009206d4ae0874b0e1a040c26d81950c7e0a340b683472ce637e4a6f94e704e2146cb4f85d4836b1d2c3868103032a1e043fb87a102da1c7c3dc89f8809318fc2a589e3118a136c386874b032a1e8408181570eba13fc0b683470f7201246d783cf10c6129435288f3036901263a5804929ce114434f942f00ea1f824f1c8c50e1a1d2c0ca863f0206055c146463f8a96278a295c63f2e5e14ac59949e389b606543cf874b0e1a230c08181571af64eec0b6440f872e103a082c6e5020907fe0ff92408e8b1d14b7d49d98cde298249ac66d12691b1633586c4915319a4bd742278122)))) (q (q (ReplayFast.packedGroup 6 0x42b2326c68b1b2d0d661c8864d0d162efc6c38359042e1ae634682ad0edd19361c886ff0b121dc446388cf248e1e9c3d483910c9a1a2e1ad91ba8c9b364c3a38bc0887b10f46608cbf199a552465d86b9199110f6aa494b9087a350c6a88d2f177a35cc2bf8996887b52e4aa495e50c9a1a2c69c8d3d175e348c21e8d3e8d171da4a5c95490d161bf4388856521591c466a584bf0ae6224237ecd251a5a15a44bb44d18d1a1342345cbb10dfa2eb2326c64d0d160d945d886fd976e1ae62b289848d3b4b7c1b28b8c8d170d945d7464d86ca2eb228dc51b2159192e43c91268c7f0b3419d941b0e125252319c7092f8514862b98d8a8a3b148487144bd8a3a438a1a5c6930cee257a1a1d1ab0f460d2a0ffc34303fd0df650a84bd172e0df466545e7a1b2437c2dc90d08a3f1eec84745178a2e147a28dc51b215d153e10f802c8a8b0c3cbf645398a720e9c1d290808a73425c1d590848a4343742dd90d68a3f1d6486d451d8a3a439a28bc5b50b6e433a274d7411aad135e2d690e6894713a428b84a309ae15a4680451b8b6a42aa26bc4d70946145c28d451d8b6a437228dc35b0a3315a46a74517894615d4274c79d21c5135e3ce90b289471e74859973f19860da46ad449f893e0dd4661836318cd127e6858ca306ae356a24bcce70962336a16ecfed22660b7487e448d9dd602bc1e4808d095111f608f94072e3111e60af84f309cd11d6664814f1a9511b66a2856f1ab5119605288a688b315d42b48e0e888b2f542b68bc28883368c2b68dfc8823368c04e8be282bf3f647a2815f20750e7e2b485731b2502b61cf839d015910163da909c87df19f4b2a43e381e2111c2208e5683f707ec66a43cb885e123c00a862a878f374c1318221063d00ae2c8802a8787012c02884a4877f0e5c85d406d8ace01b21cfcaf707362b1a1cac3950b0a163c6df4395968e16045964377871e0e345634347874253ba1a0c6750ae212c44b9432187220e5455b42b9829640ea140c7570e9e1d520f4c56703d101b6b0b83910b060fecc2388c70ab21e8c036427f871a5e9a0ffc34100fd07a69248755116a49c48c6919c83a31ec41c881a1918e0fea024c049188502b61cf8c0c8057160c5a3400b963a12c459640099a3e2dbc1cc8c4c800f001c00585cd0b9603c41e2802b2ad2152c056805f01aa06843af8951066a3aec222800883430154a6640d58f423af202fc79f1d7900ae00580f1078a172c32485cd000e106c07684150a8a54040158c6d2b82017c02a869b0ebe2134beb83ef0641017e003841b0a8a00ac6588c6c8057001c20d94d100160354a8088508017001c015805f0e92002cab481d103d24d540d083350a32040c0da41e980160744003956900be152c3a4875d0f3e1c3435295c1020660ec0ff41d1800e017c2bc83350ebe13ccab481b582ae4c520d0d35509b615243b189190c8e19344c3851d0945002e02f87490056001c0e885190342002c08181572ad206d419a816c836b1d2434081b5307605b20e8c27f03d2001c0e8833500be1d240d0870d0206002c26d88c31af655a42a4802b0496534cad08e4302d909fe0d0870d000e0afc13f96de83d3017c0d080070a9602b4400800b03d21d24386810303a20cd4ab481fe84ff074400383350016017c3a481a10e1a040cab481e903ff1fdc0b641e9af721d8a0e8c05f0e92068438681030016136c4618d7b1b62001c01583cb0d0206d4c1d846d0866241a0d0c0072ad2002c02f854b0f3e4d5419a82930e2a261a005c05f09e2001c3a485490a96136c3b0800b272615e43af95690056435c5038c290c2a43a2005c20d015a584438885eb0dce092c00540fd95ca0f8c567405f800e03f4ab485490a9615343d081a10096017c250849903a1017e07e80070a9a15240d080df0096152c3d095690056017c24b849f03a307440ff405f8a961e84003956900be36140f4405f8a961e84239850309e2017c2bd41a181fa00ac0d08517138617fc1c141a181fa152c3d080072ad200ac0ab84a50a3e0fac05681a1066a15ec04141ff857e3afc00a41a387ca00b2094cebf0bfd03f60ab854b0f4204a400395690a3216bc3a580fd02064c52094c54d0a92001c094804b03fd04a60ab80072ad2152c3d081a3018e1bf409441a3800e55a42a587a1077e001cab4854b0f4215342a4802b04fe039412897d5196a2c94106936d2efa068c0d0427fafb649f423e88252e5e439a13ecb0706562b6a0ffd2b903a30ae41c241b58d4e32d45bd41a38a4216bc38f81a3082103be23c84751f1103ae33492371ba9031e386878e8057001c20d854529a210bc0158681018e570406ac8c526a9031e3a480ef04fa0a1c331402f8c565dcca27402b81aa001c20d8545095e0d5407595c10f3a5404017857d0056227c06385630786060a017d501000e106c2a280eb2b821e74a6880ed095e0d5429d81d1009612340ff802f03690746a80841b0a8a57043ce94d1085e07442a580ad26c6214c87440c7854214ec0638b1116ea2d5c4c9839115f500be383854f005d07fe388925b2aee0f1a0e8c3eb0d4212b2075c007083653442a2842f03a21e74075838483a35404003841b0a8a03b40ff925b29a212bc1aa853b0a9606d6056936321d2280439041a1a6c606140eb41778cd257b46ea40d5800e106ca688545085e) (q (ReplayFast.packedGroup 6 0x7ce0f98f3720e208bc15b400fa10e3ccc840908b1fee40a483c803103da157c00746a3a1561a8c8574a4b8b72380a455c66514961c7a332ca4d2e76319a298c24904ba198a0d1c3c303461292127c53100a222aa106c25110e60834bea41b7836e093c33240358d061a04b284033806600d47e340ef81de373a523c1651e89285e2dc908a90d3291c434812d1f7908f611e85fb0a45070650b902881430ee42058ed50382375c52980a100592946201913c8c3f187c2f14a4d86da0d8466145f1a5be17c2525c36d06c2332425b8cbc948b101c200913e94871d7caa44a1782c23f2250acf09142d138610f84e092eb25d41fd450d92ea4a5a121c243142a1432420c5811081290626d97892e01289e2a384b189e614ca180c4b10602355a351c5b9215117c62f886a3189d1c7e513974e873f0e7c38f4509a29614248084a2d992a15fc6474a2798ea31fa02cc0e500b25352512d09f0c8a16d484d4477aa62082433e84769437118c28045179436145c50b4a1b895e179c3af90af0b7242aa50bd0d10ebe42a2322c645212928561ad837518bd14862ba852083a30d6c0e847b78dee0cac16583910f6d28062bf84bf179917be25f85ee93ff0e34b6c45ef8bde17024abc44b0c76255a4fed355099927d62b985691afd27ce2c384b7235927c68ae8509203527be308976f246a22a24f1c60b07ae5c4c57a472d8dee1ba439649dba7725f9a494c9b91a9514662ba851889a315a426847c187a646bc12b87c0913b518c444811c8a1b313c1b48c7087a318941e845058a0a14348074405854210143fc83a9205e059c79c4889815e5f4405848598046257a425d029211a059c79947f9a13a40ac0b38f3485470a8c5e947458dd251543a9856f0cee2f6211bc37528a908561518215046d1abe1ba97fc8d5b085cb4887f924e246e48e3469d8cda085c0a783c10ada109c04e86ac8d33165444e461386b60d945d842a5854a305a2ccc69906b616622f8c35b0d3916662148599029e12d2288d7c92e09025ea2780968a1f1c042f844bb8dae13f213dc219071a09ea13bc6a10e0a09da0e9c6ff0ade165426c81d2896b611c8e487728907585c1c8806f233e484440a421b86b65b1a05bc3d90d2a1c042e484d90b2610a4494885b10b22114440884b090611fc25d920f0a1e144435784b50c26583444487450f86086c05b49d1a28a4504283900c93871c24a0f81752881078e0f194be9253164c49449c186d219a491582ab118e1e8c5fd44ab8d0a12aa197c1f7065d26fe2bc8c6a935f15bcb9a89a6902b2054b5d49a7829e15bc36786370ab9257e33e895e8d9f1d4c45a9271029e15bc2ae855b0c861b3c93c499f8226042a4cbc6851bb211aa49bc38d126d264e36c873a930f493c45f944a930b5fcca8a923892ef13749f3495f87a659524aac3751ba922761ad89be8e8f22743d387469253053c620491d8eea1d9a3dbd53b0f6d209636a882492331c14a94490b85064c52462c6e92ab25152456c8c5115923ee7ee816b1e912316462972d2e6113a652284e885070a0c0b648f399860d945d948eb8ada24a2472c5631ba91dce1c8957d0ee523262c98dc68bb70e0c1c282cf03720bf220bc41707fe3adc08140438086176a462ccc31aba0e6c60d48ad988a35741c68d0c863f236c18f41c9870607241c2471f9bee15b46ce417ba05a05ec7fd4445888a42ea0c3c71f205e061c7f948a598a2054464646cd9f0a05fc816428d8d9a0a32448d08d0b6a423a434ca471fa912c61808d33096234b23dac7b51f9d08f6209823d133d218e07883c5144d214e16184fa90a35f1c27d484d99263584c1482a690633bc450e825e904b1b8c370896a8fef2e9c29f8b9c8fd301ec73847e1acc62a0c106c20d0e791eee4e8853f13811ed67b6817d1f811ec685590b7074a426a005ca8b00151ea681b90b702f24002390c72121b91e3ea0b8c4a8eef1b5439e476f85a6558a3acc709295d128625095f08e9f011c0218f9881db03b4893472b8e561b9a390d0e70b72435a38fc17b03023ff2388d03f1f2605f485e45398a72429448e90948dfb1c9c09c95b88d8b2d5c2b78b408d170b0c9f3802c8cff4adc01646659e6e059c81645c78cfe25522ddc2e32df21d4a2afc12d0abd0c9607383250791157e0998ff8864b4f3419244a3a2fa40842849168888b40ec0bc90048883423484485bb2115104639186e687cf01dcbe04379974a0de462d40ad83c60c72004c0ad00110a7e305887e833f067c14f435987ce0c7a0acc4a306b257943b49549297219942e3868b02b23434716844117c610441ad86fc82b3056422283710d8a157c67b8cd51a0e15b437ec2ad2d61157e1b8814f0abe37da362c09b02ce06da345c1492ca21114686844108220d6c7ad444582b2111467b8ceb19aa341c213856d2fed11161c893d92552233c22286c50eee6032222cde51b9237da0accba117aa2f44222839106b605622e3cd3b1a8a330c6ae8d531766349c6ab84270b8e085c8ca464d86da335a2f3c5170bcd10f62b985691a490d66251843d2a9252e41ac864d1a0626bc67a8cdd1756265c68f464d8c9a1bf42b284270e221a349ce868b17391c463458ba48dfb2e64345c3710d15193667e8ce919a62e7c34697f1097e48cc4ab4359894652e4aa4843d06b20d6c326868b8ad2) (ReplayFast.packedGroup 6 0x2c4c5738ab916220e6c4e0427d8dbe041c4094265aa92222212cc2a716da2dbc5868ac70dee38a210fd675210507e60ca808283e71e7c98a41d79ff205e4815419fa62e2092067c7af0f8602ea056c4db118501ae9f984a6802b065400a85f107023a8c00a8381015a5524056874900d600541c08157032a22240b78a5b0f3e1d6c3be96f4815b00541c085f1032a1e84859406b832a055c00a8381015a206c0db84f31446158c2a385f11d4a552427b84ed00d61e7c3ad82590f021de42af802f0dce4dec03c862b12ba4ec450a8a4504fa25fc2f5800b2d66169c29c81fd0f7607ca056c7a114b901ae00a8381056d00be8528cb91ff500560ca801503ae02b400a80cf0d0600bc035879f0efa1de43a49549152659fa035c0cf0d0600543b2402f819e055c00a8195036e07e405685630e92151c114954909ee1e7c3c0877d0ef209648ff937b00f20194039895d142a0f1c18088ab05be01ac017957b289e5a9c0cf88da80d71a0c1328ed1140601ac10f835914150f1e341874918ae1e3a180c19504e209f4005902d08e63cdc7c290a710c10ade0ca815714b9033e3d080ce84b7053c58240cf802a090cc1740ad802a06540eb801502ae06540b7881b015a1d2434187b9019e096c3c0877d0ef215e40ca8157103605bc1888cd908a259fc0399319056e14e438f85a72b7209c45848aff097e2c3212dc79f019d02b600a81570f4202b20fcc157002a065452e41d780aa03e61218ea2819f00540ab80ad832a296200ac383002a1d7c341805501f2055c3cf87810ef21df40678547020609649bd91ff00e6075c26d95c111864e8429a9205034e02b471a977e834f14c4a2483ba815b06542a382710fd201cc0328079015a29b48b7868b298a513c0d39292815b06543fc871f21a202b41629553087a2c1a0ebc38300aa03e400a879f0ef2033c9bd807300ca47fc12c81030a8e1df43c0875f0d06055c2d58a7103ae07e438d821d189507e616f81f9086a0a320fcc663094e087c33f41d780ca25742488489090a0f2c8b788a71cf21fca067c0150f3e1df43c083830ebe1a0c02a80f902ae06540b685312892033cae083de819f03e41c180550d0600543be819502ae1d7c0b694490a621de43c085ab14e210d403993192b720a3200ac7d10eea0c041c1805501f215e400a85af04b20654851871f21ad00561808775070615e4279854700aa03e40ab819503ae1a942d38259002a289c3dc8a911daa14c446d91ff0f0e09c40ae81f9160d005607c838300aa1dd418081d704b2169c27b87d109e61a0c0ab8195002a1c7424e871b0bd6087c120821d106e0f1c1f387870182057441f401581f20e0c02a87750602075c12c85a70d4a13b42bc84f70fa213cc2a380cf0baa005212cc13f0fe1033e0ab8195150e033c2be827d03f205743c38e7504b107e641f8b03160a2bfc15e8b0e83af1dd418084f309da151c2d6838303ae5dcc24a95e283af1dd418084f309da151c2d68a6f07461dd418084f309da151c2d683eb09ee0d540ab8195150e075c0fc965904b639940ae47d18eea0c041c1868300aa03e44fe848f090a505c73c935513fa1244279854712ba4dec27b84ed0bd61c3c0ebc157032a1f442d68a8707d6075a221c14f15f109f60ca89ab066609f458d8f2f2132110c82545d5aeca1e1c9bd91ff0dce0b4c03288da878f4dec8ff8065078d0c4622d8adc86030e0c59287750d06015407c81950af22b7476a83010caa0234b3f93190baa435c851871f04ae06541288add0caa59fc24a85a7053a0c440609379054d0c4603b85232c021c2c95686090bd60c44275483f854e34fc6ab8475107d17562d685af09b626ea180c0f9164a1dd41c180550d0615e456e8251032a14c445686a70d4a1e2484990d7217a1754180837700e122b659280f90706015429887750d0615e456e8355032a16bc350977321ae0e8c85e8009115a067425f81f90f8a2c8a38fca070e3e0c02592c1570d0d2c2613e833295c71de43be8eaa94b342cc52c8fdc95bb039c4f2848f2cfd2ad60b390d89553116c7d84a978f2e4c520e0c1c121052a4e039937a83e7034c0f9908286b3045c032835900591f4654382a716de1bdc3e84a918046009cbe780aa879f0f3c5a94a8f88ca15ea53cca7915f12a2e0038002944f094451383869447288c8554a5d94ba42ca544c71506452a0e03d892e95030b0c5294167a06e059c7a04a7d8d0a132cb4c8a7b89ee5c7a53cc14f1691286e02d8a1a912b2bdc5a38b6d158e2cb45ae82190852225253bca870d8a438a3e8ca870fa1075e31481d694e71f5c5298628839b271c91281cc94e30974515853127e659fa501cecf1da2129a1f5c3eb140529be24e95e28fa32dbc5638adf0fa22bda536c82514da1fa49bd4a6d9c4211a46e983d3240a5ef409046c58d8a299e2b485751695299641584190a6d29863a4943c856f0adc84a471f86561c7a52ed77b207d296e1c085f1216523eeb0188fa94b3058481f48fb91f642ca529c3d309f929463f4811688b31164715856f1bed1aae24586aa877b0974a248531077a00b2513d35511111146072845090df136c51347ef9e5605947f9445180b259fa1fcc5fb10dd0f7e1dd84db09fd0eee22883ba876f0edc1fc87ef07bd0ff607383fc949b151c42e4a45948a294215bd6871f95))) (q (ReplayFast.packedGroup 6 0x3c400584f3078a1964324846f0daa172c3258438810f01144bc80450022002c20d854b09e617342e78d1501e21b5432886590db6021c20b898f26e2000cb21879527d6538c22c847308763c1473f83da810f00442a58ebd0392004475e80450a960e0c00887332c86066c2d6404580b61f242e685cf0022152c68a800b0ba24b2c703801900420154547400b8022152c0088087001613cc0ab81d680170114008808701f204b42798eb701e20f144a887912c86526c4fc800b0f2a14aa096c04500221e4432893710cf23ada07cc0f1078a03ec279812c808b00440438045008e590c07c873309e6075c623824d033616c207cc01101f2021c022897b008d01160228086825b254421040878022152c04380110daa194437185cd0ba21e4409695891d92118475b91c10b1a04d49b887330ebe0e0c1c282fd037e0dea096c011010e1e44a4d85cd0b9e345472f8e6b1d6e263c00183951b8d021e008808703aa152c09641d581e20f1432c86492b123b242358e8a825b055c043812d03931e542d6412dab36004404387330259021e07c82c10f921b5407c87390022055cacd8873010e09342d540878ca2196c36d95a3010e0c34184829681f300443978ebc80170a540058f0a808f13cc98b4045802203c41e284f3198e2544ad9824c802306540ab8010806f3a647518e5504663aea008c0f9008e020438b86d50cb21b8432d8eb71d62075c0f981c90ebe15ec43192c50eee22140f38203006e004404c84c50a5e590a01bc0f108061b5437085cd0b9e14cc00680452b8a39ec01b41c981021b5432893710e760bcc526898e81f3011c04086d50ca2196437086db01f2311c4b28ecb00d201446d88e7b095a209450c8aa9280103e63d68ded008e5004113404782ae03e201bc0f1006e011c42740f98daa092c39d80f903ae07cc3af87770102196c32481d5082a07220eac24b01f2075c36a873b03e61d7c0ae40f98db6209412587770daa1cec04086e30b96174407c80550ebe60f417c826481f3092c3bb856303aa1b8c30585cb0ba23a1c07c82f9035a51ac723820d0296332c9748cc4841b0fdc75141d584961ddc36a873b0102194432d86e30706044c0ea82530f02083414d836b2911094e12586d51009066e3c0819a8497020475e87ad049607cc179847a84973af4040824b00aa1d7c19d826484970204962833b01f1089e4d58e86825b1b8c4ad4047825a39ca022c047008a39da0fcc2570f9d07ce7518e5502ca3a1a0ebce551b823aca0d2c06900c61352060ceb51d1205a4752405f89da0c2a007c195001e1b5437086e3002a069406a80c11d96017c3af8a6080bf172c2e6862900be03c41e286d50dc21b8c36d8ebb0f7e3acc743856902c639a417b8a6b12d62a2c70040c1802a003c06a80550b961734314805f034a1b5432881d70ebe055c3c684612c860e8417984f30b4e0afc6949355099a030415341d79d92389c3d641a5801e005402f80d500aa069417981d710e60afc6de8ec883af00540d282f305e2003c06a80550b96173431481d70ebe055c230894d1c0e193c3cc80f1078a172c53a8b5c83af00540d282f300b6003a0d2c00f01aa203400a800f01aa1b544db8c7d23f5057607883c50cb21924235857a825701a4033949282533a840958e72801f065400740d38f8a30ac1c68cdc813f1c54a57852523f5003e094800f0e920e12007c129002a05740eb81a51dd6003c0f98779070a07e4141400f82ba04a4007875f0709003e00a815d0b5a1de40eb8129034a3bac0b682ed02060bdc1798781070a1d74775816d0f7a005416b812112fe16ac24e849109321c6c25080d3044e212c04f8405001d069600a85ff034907ce3cf815c834b057409483850eba1d7c0eb80150b5a1df43bc8781034a0bcc3de8015033616b204fc84b013e10140f98166834b05b419296f52892473c9f9927700ee018c14e83e70b56119c4298a85034a129a0ebc1d702ba1d74571879e84832d645788391160d075e3d0815c83371c3c8fd415d82ae00540cd81d7129a05743de9314836b05340a58cc082bb00540cd81d7129a06d40ab931501060bcc17684f30ec2437427688c30dce16ac3c384990942121c0ae81f283af066c9aa80150bfe075a0fcc2ed242d075e0cd81b502ae04a41aa81f9015e02c41e4802100e60a740938a870b561a94b7a87610a3a075c6508b5283f300540da8157262a07e404141f3961e2c0c29f8b0683af2bc45a08b1b0d5a2a9a0dac0150bfe16b2005c00b079d066e094838481ef1ba44f7409f90961fe485c900301ee40e2007cb81001e027c3d484070abe0cbc0eb9096825300541bf87a10251060e28c846c825306540c1825d04a2092409481b5002a0dfc1aa874b062200540ab94df0af653548d886890f121a7c35386a50c52030438888948253060c00a837f0336005409485ac8337038cb9e819b027a0b344ad41b5802a0dfc0c189ed036a3afc3de94df14ed06d64f68979030706540c181f3002a06d40fcc4ed2a2d060e0ca818283e7065412581f90482094c00a837f03e609642bd8a7b0b5d096675f857b089a198c24785ae83e7055c0f9424b83f2092c00a818324024b0c09e8e1c83f3065400a837f02ae07e454b92c505da0bdc75f8a970ac615ec3428263043a13b437386f50f7a0e8c243815d04b2) (q (ReplayFast.packedGroup 6 0x51f22c9c74906d516363cf961885d30ba427684148aef1b9427682fa8a9f19dc3a940358d0600d444e45458442153a0bfcfd91eda05fc7e0453196262b341548b6e8a13142441c4185830a0642284c5091aa2168469c45198e121014a7745098b3a165c6a14505926222f2275c1290e75131649489b92dad024e0498254895b0d6cb8e44a18b3a5ffa24ec35b2059124679b967d210512260a689b488870534221448591f62962241c9d10a0a142223ec4db2e0111ee27682a4830b4e440c2447786f64c52238c36b070502b60a6814f15f5002e00580ac813f002c04f405f8016017a1fec00b07f909f6005827c839b002c0e641a78016069a1dec00b077911b6005847680b3002c02c445180161142233c00b0a6105d6005817488c7002c4cb44618016270a22bc00b0e55111e00586fc888b002c50e443980161d62208c00b082110860058632864b002c192441b801611f220bc00b295d1056005956a880b002cadc43f5801659fa079c00b01e50f8e005847087bf002cb7a43db80163b6a1e7c00b1bb10f2e0058e78878f002cb8c43bf80163bb2081c00b02050eee0058eaa875f002c47b439b80165d1a134c00b04d10dee00587bc86d7002c2ff43598016118a187c00b061d0176005805c867f002cc1d43358016244a04ac00b01290cbe00594dc8243002c090431180165122186c00b26f50c2e00595a48213002c084428980160a22173c00b05cd0c06005830a85ff002cac142f98016485a178c00b29c10b7e00594de856f002c4a542a58016545a14dc00b28b90a6600594d4852f002c6254275801613aa12ec00b23fd096e005920684b3002c8fb42558016198a129c00b0dcd09360a687cc84970dd4b958954848b0dd4a2a8955054d08d633486e906d21b3a0e5c35d039508ce189822d900257045204227829a052c680420dad865f2a100c1b503cf096c57341d7aca2075a087c59d03cd035e06b810e83e71f343f287fc83cf1bdc37491992c69075ead980af016227e40108073024d07561668322839700fc4b041c993c22bd20dfc6d910de4cf20d9d39f0f9906c607d945a833f05344d9419b917e4f44a1f8d69183a579c6b040e9829e03a20c4c3691ab1061e00585448303296419a931482e3115c1528bae82bb061c2224039807205140c081891ef5051601c903b02fa3e3a01cd0bb007240ba09ac00b2b6d04b612a967c8257375c0164129801619c2082c00b1bb25bd2077c57d01dd03e61ab87b681eb159450040f186ca1a72074c35d090503562c883be810f029c53e406d86ba01b201bc691006d020636b810480b702341dd4055809e0912023c35d126d011636988de807b164c40c4037871a484a008c5691a1d002e01b803d008a004400580f1078a196432480470ed2531c618846f0251011e02280372a02004401e80f1078a254409b403d806e004407c8f1b007a0114ab48135008a172c2e8805527e2531c0e38086808b004400580f1078a172c2e685d1008a019c027805102563acc5ca8ebb149e298c10081c700aa15d453f4045802203c41e280450aee016c4b281b301e20f140748ebb00b600440228577008e0804005803712a23964003808101aa172c2b48e00810303a40408eba81d300dc19f8ebc80b7004402d40458022035407a805b01e20f1436d85cb025a03a472a8447008a15a40cf81711d460bdc1008d90825b03d406a8037001604b41f180451d5e39542db81711d6e003c751412d8022002c324813700aa1da4058829d0253001c1cf40f581ea3aea074c0e9079103d601b801101aa0cfc4db813681d3015409b40d580223aca043c01101e20f1477e80868103002c3df403d80223c7201bc7ad002300f40089595006e00f406a80551d7a002c03ec9c9057d00f60ca80811d7a1d7c02a80e901f203c41e286490ba200f4b05807d00ea5642074c0e901f200dc00594010f7e3aea074c4f30021020600880d52c460574008958101a900460ca801101025622008c011010203a4b02959a81d3015406a4011810203e475e800b01d23b1c00840e9810203e401e408181ea3af201bc081006e03a465392c3046900de09480f90102035402a8989006e0154aa4967c8103065404080f90252002c2e585cd007a0fd4723884d1d7500f632d864904c203c41e285cb00790206040812900aa002c2e585cd0c52004409640818252020406a81450016172c2e68629025a00448e88ef080231b8c2e585d10022072a09ac00b0f4104b600586e305fe005206ac00b01a904a6005800e81eb002c07a40f9801634aa008c01105f5021e32d85cb0c92098c3ed834e808f172c2e8825705ee072a022c5cb0b9a26946ce403d9d3229ac116834e806f3c4c07885cb006d004607883c50c921744103960a801b1dec01e400b832a004407883c50daa194432c86e10dc61b6c2e586490b9a17442e7800b08360114043800d008e07cc07d8c4709e6152c23780f90e661cbc1d782f91062582c0338075005a134c90f938f0c7d03e60088045010e00342798298801b021c022801109e606cc4b287ab008a021c008800b09e606cc07394a508763b2c0068965009e03c42e685cf1a2a3af4399872f025206c413a408781e20044022800b09e6021c02382f7078a1964324846f0cb6172c07c872f075e098c43b40f9808a004404380470b9a) (ReplayFast.packedGroup 6 0x136c3a493a127d20a2e205837b2bc500ee01d87670f2a1d241b580148077002c01d8781059a1baa01dc70d00761e54007403b80761d8a0d4c74909b616bc0d4933f02520c0413841a98f56152c3a485cd0e0e136c141837b04ba09c429a83e5092a06a404c8334835306a41d180c3005909a60ab81952e51090615f94c8846b1c5412942338aa609a210dcd4503c3330c42b8d5c83af012401c87b90e9205741bd890a82ff024c02d874902fd069e81d902f2056263c26d830082ff0124199811b09b61c54129806102fe12846a28cf701f232420bfcd5d194a0cac815411b931e40ea049c05b13561d24313903a80eb27e41bd817e80b7016c0248749032a055c03a8c6b06fe58640498c7d2ea215dc276812910360b7c138409398d60dfc3a48593054a1c3c2bb84ed0672206c20282df13f1020603983f480eb26ac0ab819500b6020403a809301e3136c1524093a07601240eb8f2d1ba2165c6c7809d17a901d64d58157032a020481d804900ea016c049859301e2165c67b8df72d5e2f52078cceb17a25abc6f240938af235146ab8597151634ec00582ed27d101d60ca807500910206024800f00eb40b44798371095a2e8202dc665032a26ac0ab902d02ae26ac4e78665032a26ac0ab801500921d2448e870f01021dfc02d853b00ea1d741c0809302da13ec93a850105be095c23382491436137c0d389f91daa0c5c1454093809200540ca80810e920dec18689f900e60e8414b4075a0aa05bc1bd817a80b7055c0ca870f0cca26ac3a4805b0702414c1d7816e80b7012448e801502ae0654040877f0e1e1d2434194b901e201342a3816d00b60bc416f825708ce092421788db07fa0fd4252807700ea535cb1d965b10a1016e0ca81570a8e05b4026809309b6137c26e966f0a8a140402d825481e31d244fc81eb0f72059c081816c8127065400a80492d3e04d404989f88103057401c85470f7205b2030c303060a0572024c0490afa2d4c5a08af100c20ccc040823516ad02060248061001e00545788b4116a6240c3a4954906d62c6c59b85ad0b5603c415286a5154e137c26e94330d0631ac2a2878104aa13b40408437149101865a0811b00c2158c362856d0f2a4dd458d4061960e046c4d58af1168201242be81e10f2a22cc561821b102e493c0309355163507865788b0706b626ac5a080490afa2d4c5ab8669124e26bc45a86c12e4d046e5a98b590d1a26ac5788b41009215f4583835b096a1dcc32186c92a8502de2a5800280932c1c05b8b5915e201243198b5680932bc41ad80b702362a9c34181e106661d245ac8b410d32166459b8b2906d6012442e41e184822d645788b530e2e0c6c3cf88c70ec6491c8d58563168226ac40a40b795e2046c5538b532d3e2b0c1198b37016e0cccb838adb1682086c40b92a9249e23041e081e1137e2c6a05bcb5315e208cc59b969f158602dc5ab86c5008d02de5788b5311fe5fd43ca8b29278a2d0405b8b5084675a7c561874b0c920ccc3a5836b1022173442e8a4d046519265a9970706d62b6a0f0cb570c922d4a08dcaf116a619b415682290c965a7c08d8ac3057e0ccc1c68747222e2d040ab89ab03c2411a325caf1042e0dc45a98b5904821ae208dc37116a60ab411481952d3e0afc08d83852105046e08d879526e20e0432387648c931b144aa463f88421394a0f46338d8a03a45a0462786d6263a0f1c3a103c5173e38986308b43107403991d90fd2284c24782548ac3101c09987b28a570424445412382461c542a685328a431f2c7ba41f583ea14aa289c14f0ad24b42239c3932db11146353878c885b2fbc68143c5882e0b344cd405988a20164096413184ba266206bd339080902fe02693468093055c26d84730a8e202441587171022140c4d580bf087615e4529956508aa127c0248e911cce394c747813101ad012626d87171022553429b882b07720f140268335030e1f9c18780c30c16581c02489d91c3e326c5a78df50b3a26c205fc12309b614dc2a3882b077210344048717102201342bd83d50e920cd409a8187061e06543328627250e4cfc05f875f0072090485240c78dca1d2c3ca80c706024cfa0c6c35b27c5062e00a969e82e7144c001411b8f2a0ceca0f933f0005033e92787e30ac2062c0c6842d0236033a097c3692396085cc248351249e6092065c5671345010e6c080cb1b12010c6c685cf184a2c5c35383a10e06348c3c68d870f2a362c29086691afe072c66840439a4606543198563162e36046c38cd1072e25bc46787a7119a1f8c46387d92356103c25b84c10b220d6c0a58847101e16841d8818d02e60ac409780428c672c5c1cb8d810c66361c4b788c7119e46ac3d3863f177e31ac63b913b19a118fe1b896a48c672c5c6c085910ed614842d690de8197032c0ca8d811b1a2c5c2c887170b5a18a63cf90e6819718a43198b170196173c4598c2481971c5c3d085cf0ebe30941d080ca8c67065458b8d7f029a5c52314c9f51b0117fe4d090bc83a3160c0e845d58b06276a2e7cd871a463344154944d162d09fe8d587a3128609fa065cd230b9e032a2e8c7952c31173e1ad8cd08197348c06581952149032e1c78cd081274f3c04980ca8b9b1c1c17c45cb89b61c1c2a5880904a614d417685468b6f0e3c4be45b18e061e54bb145a18766207c40e91ab231a))))) (q (q (q (ReplayFast.packedGroup 6 0x45c05480630032019c03484d3034a0b1c0418ebf13aa572419793dd074601a4032806300ce2754217815300a2013c71186a5121218b407983f70092299c49542c780a2012c3ce878112e102a6054806300d256440a988ed121a018c00c806718d6473c16388d9055a212a054c15300ca018c00d801900d2045c18d890d11da0e04201816d1daa02a4227967305522374bb984d288070c6c00c92cb0ebe4c52097c14f025d0c6e40d816f08b63b520a9c06500c6064c00d8019009601340a98a87003600640a9806500c6064c025804d04e2100c63e831a8807019403181930096013400d801902a609c418d878108051066028804d13e245b218dc7c70096013418d405d80ba0bea207c051009a432c80290db0eda4b82205c56f11f9100e3d585ac87fb504447643eb939a40b21f2d17f17e245aa1ecc03b0b5907be028804d094501ae2d388f480830144025806b0b5500f61ec87010d2a10a402085670bea5f2c01e885b249e150429e8845110222fc23f920f27a212dc25c81ef11a618721e1c06500ce0d142e1841687831ba4bb788bf0f4a0f0450f80f713ed0f0629f89f30c0a28121dec04d00960144252831b11e90ce647e858f0fa5099e3a1915e84c308741308267050e0162198c04f009a0756384833b03a90c6e98389f8862b11dc0c843058d1e5e8216ec58126490b2638187950e750a8e69f82a318690b06448908a851710bc14542b988460cc214bc04b00a20f0c4b881a485171a1412a42598d0a095411084e0845b15d41ba926312a907b6381943100061cf20edc67d2cbd075e2bf8512835319ac25f85111b050666180873a831b1614c02417f86aa50cc24f412b8cd604aa099d3430ad6261a095c691055217ba06acc5d24ce0ccc1538c9701aa320425f812b24e2219457085850b8104ae06a8c81192e109c9518ae081df160c42d88cb03b6156206acae101aa32dc3a48c970b0a0a9c637838f01de00fc40e88652d4a11cc2e08b9317fa12dc1978c8881df0d6c63740d586d2325c199856715c205442c291cb1346493c45f943718dd0336360806e80af2dbc0ca891f00ad031e2b48b4c80af2acc1568ae506da2c8c04e8381092100d6018803b09b6140c3a487170b9a152c42e8537160a0f5c0c3860b06d60c3c18a83131982031c6328d511a8a0e746a5859110fe25bc8aa910f2266352446581ed12324bcc02b8d470806199c37985d8806300ec01a885d0e9217341898031032a075a018c03509b61d2401d885d061e17340638313062a048c1b585370a96061c209860b07ae1eac38b850301de00c45778ad9072221fc5a289192a9a188ca5681f523f20b72018c0d50b220e5c9f88a2f1cde06649639155221e44cc3a78f5f019a2c5409981ed0062101c42740ef806a1d2401d885d0b9a031c1898d03169a10b42db40358e2a00d2030c19501a900d601d80350e920dac030803b01de0ccc67f87dd04b103be3a4836b09b6094c16480ef19322b646488c530dee0e5c2c88771118e46ac0c640ef806a384407c8cfc80c30a9c67e8c952e1e5b8a01ac0610076136c3a48195006a1c346d8805b07c2164c049828305be05fc17880ef2e024fa427e822d2aca1d7c3ad840b07721dfc1ef8311025503be005803b0a922a2c51a9549062628fcae0803901de2c9a0bfc70d0076136c29989f90a922a2c56c954906da2c6451f84bf2151024e1bd83af0a6500d6030819503ea1e7c01a859302fe024c279800714b1024e01d872101261214a19826514b905fe0ca803b135605fa049c03b017e136c3a487210e2a1f9c1c082530a6614bc16a847709160ef201ac79f26aa065401d974301061d8c0038035097a024a030c74906d60a2c01d81a900c22b645779707036b5a7c5604061851600ec0d4800b036a314c195819500c2427a0dac03b03690a2e01d8cff04b32d240dac195057106a601d81950c5104160a6842c80771d241b5803a819317fc1ad8aef15d225d457b403b802a00ec14b875b0ebe06542bc84db0e921c1c2a587950b5e0b04064873d0bc6179409484f70a6a126c24a81051035032616082970f2a16bc3d5854b0e921734383803b0eb61d7c2bc85630afa182c398961f035201240ca84db0e9203240da8afd15d22bdc2868af4836b079c1ad8bef029e0e445a290a5026a4a42064d02d205617c412c902f074a03220d4c1b5135206a20dac2970f2a00ec2bc8563035206d40a5814d1a06334c1458cfc83530a5c3ca85af0f561d242e6803b0eb61d7c0ca8579205a17c412c902f033a1aa4a0b966700b212640d442598e920e8c3549417086a0962160c2970f2a16bc2a587490b9a00ec3af81950af2136c160837b030e20aca968025062a496c43c85a510350b062a587490b9a1c1c2bc84db0a6a0fac205882b061a26744c096e8852f00ec11a8297286617c43b281950bad08d626d874904690a5e01d83810af2136c3a486d9002a152c3d5933f058204c427e81290a6a0ee420c840b0936125473e89d2851712fc20742598746241c061c311018500ee26d874904b24e849f4803b0d0219ec145403b84b24fa414b803b0b5e1d243b1879f0e0e173412e82ed06090c5e2988acd15ca22c457e43058f560e042e5849b07ca12542a2825484b300ec2a584c7052e1d2412c82cd0d8d0a5e14b854b00765d0a14bd5e52a92) (q (ReplayFast.packedGroup 6 0x1a0c3af807f04ba0c3408187c1270625dcbf6898103fe479a03fc1570e9242e414182df00fd028619d846480ff01fc8174081833a0c84201407f82c61ed47e7832103cd01e60cf842c80cb019403c961906761e7a03cc06506521a0c3a4807905be01fc1d18081019252948e6827102720282064c2df00e6038c98c87090a560286138803918d20c3a040cad315fe2ba4a8c8aba80ff1aa41fa82bb2b0a028203cc06500f201fc35481570102242a050c6a9111d02060a191cd24020374ac2978080ff0e8c03f8195265a26343af90bc80ff034c20140798d061d249c1813f0052008426f830d00fe1c4c3848e6526320d1494683f10156081c6e982632ee6135441b40658672119c2398465032a1c24341874902ae02041d1825b01420ebc08b85472fda01e4039895d0ede0c741fc84cf106e0192050c157032a242c3a487090746096c0ab819505be032499f854b0076136c4048123105614bc3af80a081930e8c4c785ad028a0ffc57f83210ac60322040c7090d061d243549773086e10d403482530b9a137c02881dd0646035c2a3812701020a0a23fc59121cd11ce233879f2c321a0c3b28015032a055c2398477931e439a239c715000e1c8425e886f207e136cac7931c88cf0ce4233846518f1119e693836d0092335442b8d8e8673368c6cb8d2f0ad211946418b23032a0db40a6846708e60ce448e44738ebe50e2233c339286511963a4961918d60dfca12879f089f13b421c443fa8821e7a21bc221086e095220cc0632ee5103e1c783b088172b1c56f8d8315ed100e0ce92ed16250ff684d90990b72427a1e6c715082d0f0e3ca943287832a2c3af82c0877b42545458a2486bb06541604339832a055c4a243358ad212dc30d858124b10cc600a9264863f159421384bf13bd03a62b780e88637003cb4f42c786560e3c4a3913a84ff0d741c682a9261e0d7413f4241898a0902162c411082617ec2939352858712dc2e042aba8820deca774297ac321e7c136c37f18d6099e210833b0aed09660ca83852165091e00783e08003000412c41ff800215120f7c0010c0106960008a80812f000404b41a380020c7a0c9c0010d1505de000846482b700040ff415380021832079c001114d02fe00084aa8153000421f407f80020cd2035c001079901a6000890680cf00044804065800223ba031c00111b5017e00088d080a30004161404f800247d2016c00100590136000807e8097000427b811313d1010604a8154807b14fca75401f8a8216fa00ec14f0cd215bc49388b524e246e440a401ba7e249b43184019a11e285c8444001809601440548041094a054c47a81530092000403580190b0e017c001804c803301ac0a988f88003054c0358001009601440548041094a28a42a1806b009601440548041094a1f4c4fb4001809601440548041094a00045088153009601440548041094a007c00e8019003635bc01e806b0a86013c035804b00a202a402084a5017d013e035804b00a202a402084a500ca013c03485550e5e1c9430387c7132a281201ec03d009601440548041094a01ac0a980490a8645e49aa89dc8003012c02880a900821294035815300ca018c0338069121a56c4264923b119a012400087a5009a158c29d9782807b054c01e8048817f1f1c207404d808202a4028804b009a12dc1338520807b017c03580bf1c46012c02880a9008212940a988f911ea2454484858702ee0f0401e8338817f017c035815300ca018c0338069017e238447c89152b621bc40bb86d0817f056c02580510152010425280bf141e0cc42ba80f2817f01040548051009602fc285415b809601440548041094a01ac0a985431452161c50840bf86621e5a02fc15312190106035815300920194031890d11f2064c51580bf0082068c00187950f021de4488800f078623b429f87b0808301ac2d681530092388c4848041034a23d2020c06b02a601240328063032602a448680030a3a02fc51580510036006402587f50d4a01040aa8765015623c400784bf059216c402f8e84817f054c02481a31c46056c48481a511ea1a9405f41a582a601ac47c890d0152014413641a380d616b20adc77d017f054c48a80bf00d602a4020857a817f01ac0a980490aea243447c80a90002000c0f784190efa12fc02088f080d71eac3e380a902a60194031805100360064025806700d202fc7118a5502b62434488890911fa23a4308814f048e01ac1de40bf8f3e02a4028801b0032007402581a5001e068c05f80070a1628220d2c1a50f8e054c1fe8914834b0064031935901561f1c9838a5c81e7006c00c801d003e283c6b78a110e5a2832054c0f30152006c00c81a502aa00ea0d2c0f3034a1a040548153017e243400395468153054c47c890d00ca019c0318069015256c402497f1118e491c47481d711f902a6054806300d20a5c26940a981e602a40d285b1001e55220bbc153081503ce0a9890d00c601a426980f3015212bc0a98065009e012c03389152b6223a420586690d1a0da4155817714ae2372079c153052e169c4868049122a23a447e88f90cd2075c90894f881534c1c3e3801901e64b2c054815300c6013c025804d00ce01a426981a5058e4c5475f8a5d09e60e1496290dd065e157c16287ea81e702a4031806901e605b476a84d3058e0472079c0650036) (ReplayFast.packedGroup 6 0x7ce0248b050ace2c420c1c75f09d504a6094933e82ff0e5c1c78d0c829335741ce8cc2806b052401a805b00921d2c4d4815706d6065424f902c829300d402d874b08e1033626d837b096100d60c1826b009203340a2869b006a05240ab824509d2174448e817f0ac6092c0f987cd1986217c954859e8497371c1548d30848b065434d826b009240a415f92b90ba23dec99f80b5065234c46428ce107260eb20a4c04904d233da01ac0cd009205240a68034819b0124066814d1bf60a046fb40cd819a38ac0c180491ab60aa4a268d0a819b0914140824b030601242b786691986248c1b48399019a4d72140cd450497060c02482a9049651342b78cf6848b060c6fb84591aae250468341838092060c140874d061e169c6ab8245116a49c46fb8459049a371a122c2810e9a060c14f845904890a7e0ca828106ea0124187829f0d4e1d344d48157205a40fc1c1878105750c3eb4f829f830630fa140c183187e0a7c7154183832a0a040c180491352055c6858145207d0a060c18013032a19a43a680490e9600446618cf71352055c66a8375124e15bc81688b5070a49c419787cd19c1060e140866909b60a940c142bb8e1a1d2c3c9809f8676027a0c1c1570e9a0654024814b070612b46a2818318ce4e6c45a927123721f3409196cb1a610a06024828118860514134428185020a7e0a288b28503356c024838f032a052c0ab83a1205d08b63a583a1068e078c28c9643288a2602103c8350a9d07ee4c185ad09cd07462b481d083bb16b403f41c9a4de42ba0e1c31f01dd00ae0d9802b1bed06ce2c1859d0091067e21791ed04a9064e29986e51511058e3a5816280230044b4f407188ba16142c78cde8023064c2be819f0366169c0088ce515ee33f4212856519f600ec4b68866802306cc2d38071032610ec24b8ce715f634042128010836722cc038819f036615f40c98cf119fa14fc2b291b483670a9c3ca8d1c833f067c0c984bf00e206cc0c984bf11661e5467f842700222be20cfc193033e070c66082bd03ba32fa0e1c193097e01c40d9cd01084e004457d419f833e1c5c45987a1032612fc335857d03ba15cc2e0886b107a220c0d982bd173e02744ab41b3897e19ac5ce893319d1067e38b88b30f421e043bc81930d4e1d2c21d8683033e140c29f8003002a0dfc63583bb2cce01640ca8a22833f1c5c45987a1064e1a0c0c984bf0f0215f4353874b0876003c00a85732cce31ac2e082a100b221acb5381dd1106070c35d861519d9064e45980711a1605163ca805a80e35a7c038819f19d601243a6874b0876169c6708cf703f6051419985cd1a0e064c37882cd18a9064e4d581b2828b1ba49b288b524e20932038c1c9097e05140388192839301c4664414595ce01c6b7f843b040e01c42b881450b82072466f42078ae2067cb4f85a719e233a40f3c4bf03b317040e4c85510cd067e33a819f039215c41ba82252dfe25cc25f8cfc8393067c0248375026633da0cfccc319922b9c25f81939982109c008414586ea0d02030c5670501004e6038061180a302426c80130a7e4da455b40d3829a15bc4eb406198122adc0308c1103ba301c0ab8585033d01866048c0d0cd2004c37484db180e159c3a888bd117622d4440888310ea463448b8c1301a6300c2d38061121e0762069c5670dd2210407b89e31151018638685a7121e0722009cc0f156e004c609808100c2300cc0c85a301a649a446588cd11061e946098bff1812168c60684b70b825ce45bb80650ae63002069c0611806004c6098081156e0e8c6048c0d0f3a12dc06992b522a501860a28ab70026304c5ff83a300c1051600985ad156e05146038013182602040c981dd82ae00ea0c9cc1318120d2492796351821051600983a31826020455b81451df2167460341458026304c04084db0a9614dc42e890f07ae061c14f8af480c3018460440138e960514601801302c757042d380cf89b60772009c1451812301c0c9893f127630142bf84d9181a004c3ca8bff182219a42b38ab701ea30040b184c3098208b44aa814d0562033c45f419f832a5ffa009c1e718022adc6068c07181230149aa8c110ace067c6048c071822159c33497df0eae004c6058bf723620df20f3cc0d180e302407a8c04828b30240a28c0683bb04d442e41939812301c1c58c0d0e96051460195c1180a2adc2d88bff1822159c0c98bf72982067e45a9271029a52d20c9c38b0a320cec0ab8195289e053481583a92051058e2b38a69303e0dcc1b78c0b16ee46c45fb4145981a12dc2148011156d050e1b6835b159d048e1b0938080cb10ec03285af02ae10ec032819503ea048c1ff8a4321cd048e21d8065137e07d40ca81430e92151c0ae804921ce1e7c3849549061a040c3af8122828710ec032954903ea16bc0ab83a3032a1d242bc935507fe139c3cf80a504ae1c24b1f810304ba064a091c7e90bcd038e0b090ae80ff1ac41ff810d00e901e60ce96fd08050196032807f0e920cbc0ca80791aba012462283931bfa053406ec3a3288501e63a4832f032a0374589831715fa055c03c837f093903763a4832f032a0e8c0ce954906aa17fc2b4815700f2340c2db8d5081a70e8c0ce90bc814315f44a9898e80ff01943a4832f30660e8c04080a1032a42f40ca807f2a91032681781611f9d01fe3848749065e))) (q (ReplayFast.packedGroup 6 0x570a148c515079908de2f387210ebe1a8c3a48157046e0b7c14b83870efe0e8c35482910f3e0af416181f507510b0e0a1803c857b1c24166843f06760dec19142978e92179c390875f02ae08dc16f86a3071600e401e814306b60dc41d283a715360ff419b82970d4a1a9c5758af7243612dc84442378bce158c3908a23142a16e411b405d8e4a1ccc02e40a181422d120acd3a102b109360a68aec846f1a8c523903a83e7206c22d8cd883870d2414f927681871aa40614187a3965c8c31c81ca82c715d49de88b7046d048e2b781ca823b15bc12640f785be2a1a066c37b0239023e0d98569002a065401e833106da437c3cd875f215d00f6586803d0a762c14024808f1606000c26c8b130dfe15a42ea408f81ee00f40668049011e2c0429d8b050a96001c587954915fe19ac2138565097e463c2de8b1310d6169c41e8157032a112c04d847881ef00f40668049011e2c0429d857d01ee152c0038953161e55245858aff0c2210f425f895911361e942e240cd811e2c0401e853b162203342be80f70a96254c58781f30c0a2c2a07bc0030a1103365888b050ade023c580803d160a033445a918d01ee02dc2a58b132ed62c0a07bcb11007a2c3c3d0872d162631b4001408f807a14ec58280490b02023c581854b161e03dc58881f313d503de01e808f1606001c2a58049096e2c142c0868f0a76552457f866b0aca24e42de86bd063e21aa047c049160a00f42818003162615a4b47403d811e2c1402481f3019a22d445f918d0f4a03bc580803d16261a3498883fb03662c0c94b8b0b24d6100a077c581058503360f98b110cd20fdc3ab403d811e07cc0248b0524e2033401e8163161d03365818201296900f60478b11160a1c5c07788bd116a220c06680490f4207cc07b8b0118da00f458140f78dd22c1442088a901ee0f5c30583f881df2c443748669160a15bc3a840cd96262c148c681b31145023e3a48b0502ae0af407785630af2012457f84270246136c01d87072d0603340c38a6513221a6c4878b13011e070a091c049160a2c0c26c857f26de20ec42f924f153a4aa446697f1162616c42e88ae704020e2c0918ad081df0af40ab8b05009203bc57f93552a921e54589840d16060804268440d8e9200ec9f48345149903be58282bd009215a43358427041e12fc3ca8b130d1a03bc475883d16064e8c22442bd82ae080415e8aff0af22c1402481950ad240e215ec20102ae2c142b682bd032a40e215ec201161e055c3a48b050092065415e84bf160600ec81f875f0f3e1c34005847d019a4c14206828325b633621fcd71316150f8e0768201055a09a21eac2d32ebd0f16b368b1287774a541d1419daa920f5203cc19d00f22bf21d6c1f502bd0ea675c903b01c601d21c3d0b7189242ea1b7c36f1b7e15fc6dc436f8b0e16046ee4349a6c60f4c33e927708de10749f543458b9a0bb44044341864a11ba149d357052500f645f857f00790b1e37f84d9277222d43ab86350c6e4e720c7d3c70019046608c80b3031d0a4e30496310c05083e48e81c78ec6191c3b381c7058e1c3c007878a838f0b349ba8c6b0ece4e643a48709067625eca0f8103267e083c98081c723e6008c0138323015e558414942c78ece003c3b1864726ea31ac0ca81570106439c24681f485470d5c16341938e2a064a050c0a103e900761b4801c82e305c415143398e2a0f12064c0c9214902063b580808187025406140018dba0002097c56f025d043e2b7810e82eb05040ba430f85d60c3a193c431184d0c8628b8720863b0da44d3431786ea26ba187c6df07c50bfe2a8855300990aee53c8443029633fa140c3031325089e0ca8eb4815b089c056426989125e4467e40ed9316053c0a58aa4815b02b45a540db8ebe4fa2054c2292a41025e02f96ee8037025c05480ed065e17f2006d363001a0f4c00d86dd09fa107c36f865304d215e433e9573085e18c43eb882b0aa60a7c026971f01b6129cae28d1b2d81006e00682690af219f41e9957326c6006c03d8073050218c40ad855314a60e142bb4281803601cc03d800d04d219f41e9957326c646bc4e3895f0502008c31891cf10565c7c4c785a12c5a07e60ca815e8037003433e83d32ae64d8c8d7829f2e3e3bac00d96c112be0a0401191cf0a4620acae285ad0949006e1e9867d26c655cc14f971f1dd600341348579235e10bc0de801b03f20aec03b84130c4a578425386a50f2e49b452c42bb87a619f49b19573053e5c7c006804d0146069439a81da853f1074265804c80370f4c33e971f1dd6003413493630036107c209862514a61294007857680370f4c33e971f235e06f4ab9804d0146014421c81da801b09a42bc867d07a655cc9b1801b083a132c318804d022a04f414f8387001a3a9214fd1af26c6107433e83d32ae6132c026811505020b6c4e3813d09da173420885a108ed0a06217874b0d4a11b200dc26909e613b42bc867d07a655cc9b191af2e3e0a0449782f705ea0bbc00d8523053e1d2c2088924853f0f4c13484f3235e19f4ab9971f050224bc9b1857905ee006ca78852280373bac21789d51be2189425386a50f2e006c1be90b2850301cc08a8859239d09a633e83d32ae64d8c217846f2512039c8e7841d13aa008c31885532caa0454280424b8a8e13bc17682ff0dda4aca122c73118f9) (q (ReplayFast.packedGroup 6 0x6543728749007204d44fc40058b2608d436c86e5012606540479315046a164c36c86e50126023c03180350d061d8c0ca87b904ae0944019810504023e4c0029077299207c404280d118da1d244f2826921ae0f8400382a9096e00540c190dd017621a44164063832a018c12881b500c61ee40ca81552c6601e485e4063832a036c0aa8a9500c601e2049c7490076024a0aac3a300c75dcc16982d500c5036e2d783ac811f023c3af879f0a961032047c75f0b26065411a86e50db21d243ca801501260a0c1ff824901b600d43a484ff011e0d64352839481b71d7c0ca80db000e0e7c1349038820358b40aa8101049d07ce0f9816e841f1d243838252836b16bc0fa90e68353015c63341a785ca264a06bc1950e921ee406b89f881fb03f40d381a900ae31ca040c2d70a72584c16c4079810201e20d9c79f299106a61ce8c4e834f06a4572838f18c1061e0a88585030d066645a806e831b159c0a88585031a22d4bb786c10d8650742ad4193913e4dfc24341498aea1d5a054c8b3015103563ca820e80af035402b815707b1015e06a803d0292015c0bfc5850b2235420a4c0d505ae00f4332821a81ab08040ab80d50f2a04160ca903e81ab006c16b83331a9a0054100803d032a055cc0740c7a35e5b04149408f89b6002c38687490af24d54aa48a8b08fa14cc06d824b1389006e04787170f3e006c02480c7029a065438b82d7002a4d540478749123a055c2b180d5065605fc0d340d58092349c6ae8cc30292109c0d9834c818f006c0248d45054633da047c7170036016a02bc19501f1013e1ab840e8037006c38b82d7002a015cb4f808f007a0db40ca804f018e0354563970f15ed035638b93191cca0f8406a85790ebe13548578321123626f430890b081ab1c5c86f891b0bda18449c490e0818f0b5c01e81b515dd013e16b93191cca158c2b4857300e22c645a3867b2bca20cc1e98a8b009e140202bc01b011e00f41b6832b032a1c5c16b801500ae428c2b483bd168d015e195836d00ad023e047858b0b0a031c0ca871705ae005400d874901aa0cac151836d00ae5a7c00983930bfe0c0426d8ce881ab1c5c16b80d4811f031c0ca871705ae005486f808f01f1031e38b82d7002a158c06381950e92055c03f40c78ad21c5c16b801b0b16055c063803101ab0af466040c79a720a8c674408f8e2e0b5c1b683310ebe035202bc6452145006e02b808f0036065438b82d7002a04140cc40578036052c38b82d7002a065404782a302ae603c6a8401b832a023c38b82d716260f1457e83570036428c063864480371c5c16b8057002a023c5898afd06ae1a0c0c98833242a006c1384193811e2c4c57e8357032a1c5c16b807117de055c2b489452875006e16b8717263239940478b132e1e2b3410e86830e9220cc027819300360c7c9ed93bb04c50c7e0d685e12612201c4579193267a2cfa0c9cb130e2e52f4a698b69035a1be49848807115e3934bfd4057811e0b5c0c980571625064e047871705ae0c7c2f88381054606540c980d4863f023c16b8bbd199a0d7c6668195070204e60a5864081ab0054857408f811e1c5c16b819501a903e60ab82012075035600a879f08fd023e01e80f90e2e2bbc16b808e80e3035418f8cff06560d44681801506da055c0ca8aef19f233fc67b874919fa0f8430a83bd1cca589c38790e5096601c418482f10272166a1a8ccf715de164432643378f3e60ba18fccc101ab0c7c6a680d516910c7e18f83371a8a354400a819502ae0804582859120750cde06a80f916990c7e15e80d5036b2d1c496801503690af66a28d4b002a0d840ca8157040240fc816903b0ebe2a2c81c85b5206d0906459824083b30e042f8982e83530e441cb8ace8333055c81d85910327161468140dd832a055c3ca838f0e9226ac256902f01ba1c240d4837b020609740cc94a7207627e44c7828f032506a63af8795033240ec404898e83331e541ec40d78e120c2406b88b90269035616b82a30666055c0ca814b002a40ec2c580311bbd0276384819880fb00f403e8b7106661e8404e81952822003c3ee90e6813b01f45b883330aea0ccc04e8b2f096e01f43d083e10afa2dc4334837512e5027604e833300fa1e841f0874b16e22d242b380d5065e2abc1b9800f305d035603e8b711592011c57c409d86662c7c25f807d16e215c43d083e10afa07645a4407d813a0354557803d055a0ccc03e8b1f097e1e7ca64862b2542480486b409d807a035455782ad066601f458f84bf06e215cc04e819512c626142488ac9165e2a2c00786a7091a0c849508f3281ab00f40ca81a901aa0dfc19b41a995f20ccc01e81a916e607445a441a995f200f4199807d163e06a456482d7031501f601e8333169206542b4831f159201f4154908d057a0cda03ec31f159200f403e82a106a20dfc06a88b115f10d4601e8195066f2be40ab82bb09390c7e03e8b490e920ccc1978af9066a2cba03ec57900f90af6199875f001e439c1f087dc80fb2abc9aa879f057a01f401e82ad06665524545835c857b1a04007876884b30df412c406f8eaa1d5c36086c30c7201bc1a84271832a1a8c190838282e305c4a64408d82ae0b7c1e494632cfa02bc058807504e20094046808b00ee16cc1d186a92c120eec1f840118022004a14bc14d0ade40e20a3c1470e6a) (ReplayFast.packedGroup 6 0xb047038018813b1e5402d80050e921df419284410eb615e41ef40938f2a016c00783c0806300c4002807fa8a233241b28bb68063006ca64803108ea352c6ab90430ad21d7c82240318036420c00d94c900fe00c4683407f80b2006ca64875f2ce60bdc002884b013642341cf8569235e33f45ec8e01042e19cc11c87fb104202ec1d9401b80fe024c0029451003600141f183ea8037001403f809328a201640e3801b19fa341c1f1809c803701640e3800500fe024c01883e3003500c6024814501ba1e7a00dc059038e001403f8093129e2f6405d902f00622d1c6ee858b1046006c70840bb871e2d1a049c4751a96355c2b49039199211d40028bb706ca0faa03fc093040201fa055c26700b1021631f805880ff024c04280051dd61d2405580bb098a3514309903f205a1d7c03f86a70f2a2a2c192800f064101fe01e874902fe0f6403f40bb807a0164002874901762ecc274836503c2051401a86a700b6000c0e38a87305e4dc43818182817700142b48967207e40e43af902d06ca15e45d640ab807a330c660856912ce40e42bc8cba8127021400282ad017a40fc04980ab153602ecc078569013a40e41d583a71c0e40ac81782450bd102ae81f8093129e02aa049c093028a1e7a055d03f06b640b43af80050e922a9405585b700622f3c2c5807f00360f6205ec2ad000a03b205dc005173e0ab467e40b98e921c9408140ab800a2f541568df6813b15a44a24085800a0f8c02c8f2d010a0274117902505ee242a04ec085000a0f8c81f80050ebe40e404e800f0f3e40ec02d85b50ad2059c5458bd8813b40e40028795012607ec2b480311761024e0028049176603745d04085800a0f8c796902d0462024c52e808517660d6c5d040858f2a08c404e8085000a0f8c1ec980e812700141f18f2d205a08c440d81b714ba0274042800507c601643a4879f028a603c63e902f074e13cc5dc80930a7e0dac5d7409d800a00f41ad8a9a810b00143098b9e80b300140ca805902ae02142f88381205a0f8c10f4085810a0014315815700b206543a48709061a0e0440d4085800a0afc0c5879f03b1020604a810080cb00143a480b1239e1a041884059832a00143a485f10702055c132902d02de08041f181c1057e55e4bea80590046082c14386a7010203f40644063800a4d54b3e4057857e05c201dc4c10c2e1ad2019c00517e5006e0ca815720761e04a1d400582ae0654019800500c60b5c4c78057007602141b685ad2076006c8574063807600cc0028063131e16b481d8085003602140868033000a018c2d6898f20761d2485781651e8a0b7c03a804915b22b5c56f80f500ca2b4a00dc033000a16b400d874906aa26ac1388709061a25740328268810b00cc00285ad131e40ec1ff8fd902c20722038c749089d018e136801a807700cc002803b00bb263c26b403b80361d2401d837f00870b3402e403b80361c9401980050e92263c1d785ad07fe3f6481d875f01c500ce002801b0e061e542e8976302ae065401985ab017200ec1f0804301ae0122021c01b0e061e542e881570e92247409886868067006c3ca8157032a00cc05b803b84d240fa019c74900361e5438185d1123a0014bb1803b0d061a9421b815702620f0c164809d260a0c1c26f84dd00a207fc0d58257006500ee13a84f1050100ce3ca86868037055c002801b00b6263c2d68195135640ea00dc01b0066163463584e5054900ce0ab819500360dfc002804300c600ec019902d0b0a162c674835b1a7100ee01e89cb206e40b429f835b15d900ce0ca803b0d060dfcbca9619000a1d2481d85ab0efa10dc0194063832a00142d689832075010e0ca801b06fe001415d8201008616b44c190db215e14fc1ad824d19d1010e10082bb02ae065401d801b0d060dfcbca8c6b0ac65864002874904d2018c021853f21b6288c63e877d06220fd43d8805107b5010e021812b0022052c0a78b3480c7006c0ab8195007631acb0c857d0176018c23d828280c700ec341837f2f2a1d24188803380a20a9200dc03b000a1a0c3a48015032a01c40ab8063131e021481b82bb003600cc86e8321215613343af86a5086e524455a4085800a01c4031898f002a02e40ab8195017a000c055902b01a2021459d857f19510346002801b145902ae002807100c6263c001826880c7055c0ca80150076001486d903b053a11e415d95b30156006c010966f13f6018a05dc6a5099a08da038c195002a00140ab80b901b640ec2da80d1205a0db41ad82c30b0a314a01dc005007655241bf800f032a055c03880ba81b70aec00d853f114a2b5a068d749207d02eeaa48157032a003c00289ab00b6046a038c0bb00e2314c6468ad90296162c81d40bb8ad202ec2c2857f1676006c56b40bb8af2437a05cc195000a015c63281a918c615fc07c409382ae080481b408f8d4a0a2a042c58b0b0a377a01dc005032a55240ab8579235e0f4c12b81bb02da02fc05c84f8806706540028157058640dc2c588a4800b055c01d82350b261b643728093000a00cc0ca881b0f720214064803900f20b0c16982d5215e10640fa40858f721a0c11a8769032a1b943a483a3026a055413089f9060607d4b0a851f007900ce2c98235000a50cc3ca8015032a1b643728093103600cc4e582c3003640b4031cacf029e2b62019c7b9046a)))) (q (q (ReplayFast.packedGroup 6 0xa45e880c317be046445a927101a504663348926805303a401d80c30e960dd42c28567030e01843d381c710ce224ca9e85c10a761fdc2038b9d12421c0c26c8133003e02045d286691baa08bc25b88bd116a2e6c9799271031e15642ad834f0c7610ac3778225043a28cc01496c90bb1018642f88c100c103a6061803b06ea077c01a85850ace061c5d2866903ce37545348081116a12bc25b87df17361a942d395c1085e07f442e838b023100ee024803b06ea2ab40aa982f01d2091c559403b841e2a7c1058aa306ea00ec991834f26c64f1c0c7860b15562a8490792e5043500ee55680e91566030c45a927104162a8c10d8aa10092159c44c842b0c76083c54f818f069e1bbc2bf88bf0f4a007ca0988c10f4e22f444192f311ae0dd4112822f007628cca7b89d91556182c0f6832904621acc1da423181d22acc061820b154601242bf837514d108be26185c0844b1bbc15886192919087600186ef0e060dd4bb1873b0e6e0e2c194860b05c21ad42ec82b105661004519421b84162a8c0748ab32fca030a107c20b154603a455980c306ea0894024420b841e504c33a8a9f01d22acc3a584db07a6082c3f383ee841f012455680e91566030c1ba85670eae22fc3d2820f01de2a82107caad01d22acc2d380e915665a7c54c827f1535082e07480f1156503a655280e91535030e06181550481030e0618b8f0de2082c45a91b9154a44ec5cf40c38e1e1d2c16682a5067609041078b7f07420d1c0f1969f07aa28f412d87ed18d21494b2197ed130216ac17e85df058a030c2f081a2841f2f6413f8b9e84170dd4c288bd883cf16142b381e683fb169c25441fb8cde0aa4b17827715e90006271805f000107c62b392470f465f6416e4153a42201ba016c02d0226054a0f0c595058d077e0aa803080bb065475f836b00b907760ff89d283930f4c2e380bf09f1061e2b38186838f491c3d1806080cf0b441678067077203ca0e0c0490aea5dba03ec07d054d05461cc81511f4e4dfc82d41b599fa0b2c64a4185968e15ac58e405782aa015a0bcc54b028a507a092c093066d02ee0498145305d02be168899e8103334c057807515d2055c0ca8296805312bc1948731088e0ec41da817d02f21acc5f48d67200d001e0a280bb1bfa15d40038d51169a06541ba982f024a3afc871802900ba2f6c26d8081001e04a40ab933f0602121a040c68500ba136c281843b1d7e439c39081f50b1e116c22a84cb121e0cbc4d68315030a14b43558080800f35440ca80bb06ea0514c17805d000e3842092c229006100a603a90e2804300a40108125051906ce2c28e2c83570dbc6fb88c91bc906a639d81ef0e6d03f603a84df09ba1a140ff82548037006c1ba835b01f906767428a4b02bd062e0bd90ae800b001431740ad800a02b20c1c00504850606002845882ff00142ed4171800a32ca0b7c00512b504de002813682d3001414a4167800a0fda0b0c0052d110566002969482ab00143d0414b800a1e5a0a2c0050f3904b600283848257001460f4121800a2cf208dc00519cd04160028b308203001456540ff800a38aa07ec00519e503e60028b4a81db00145ba40e5800a342a071c00515f503760028b6681b7001469a40d7800a2db206ac0051be503460028e50819b00146b840bd800a347205dc0051c2902e60028e0e8163001459040af800a336a055c005156102760028b60812700141c1408d82de14ac766408585be206a03bc3f300720b7c0ae837b103501d6002857a80e30c24b21942480cb00141be4063800a0e2202dc86d284d016675f80cc80875de491840338ace5dbc45e8883108a19a42c084b72abe09bc36588268063001412c401b800a32fc1b48d4080330bc4b374005832a055c0028019057e006c01980430d4e00c407280648063006c00c8031006606dc021847b00b1010e3cf876526b204b452e40338032006c0198005036e1da4340967c8067006400d807100630164002881b151a5f5200dc01900b21d2400d8031006603541a287490092263c0ee40338032006c018875f010900c6019805900b60ccc3cf9355038e0604279876109ee0bdc17990dd0bd6428c38c961121d1006e00c801b008600c400282bf00b21d240e3816d0eba1e7c353833e8087006c00c8059008605b4b0a93008087006c00c80318ebe018c98a401b80320164179801b0062035427982c88063001418d82be8037016400c800500361e7c00781c709e61c842bc92a08037016417982f70066006c3af84f30e761cfc382933709ee5c2200dc05905da0bcc17b81c70eba02e42108005003600cc15f87490dae03fca7981210fc213742f585e7266e16a40ef80c30059006e26d820e8033016400287490036532400c81b300621d7c425967305e602e402182c10882039c192848f0b520f7468240438036532401880190ebe59cc086800510963bac3a4804907b201d2018c01b043e532400c81b3038200c4021807180e20162021c10d000a1da4af286470d0201940578077004a06740ac8717000a1d24408804904660232018c01b003206cca6480590e92010c00d821f000a00c43b484410d020f22018c01b003202ac0d940198036532401880050e921e54049821f0382006427a80030e1a0efc27995492e1202c41e483e7211a17a40b481fc80331e5402d8005013a) (q (ReplayFast.packedGroup 6 0x15dc0f781f2809746bc0de936304120f4c33e804b29ce140436e84df00a2107c02f927708de039c04582ff009a370c8f387e8809746bc0de93630412044c08a805f0385010e8d883d30cfa1b4c02986570cc2010c1a092768087014c36b86d923620f4c9b191af0ac601fc03282f7008646bc17b81bd23620f4c9b1867d066e474c0ed8523083a4f3402540658dea182c00584bb0a761ca446282a680a71b5c36c91af037a00941e9936300a610bc02f81132906107c3948a5f0356252402bc14b0b52439a029c6d3004a0f4c9b191af0cfa09542fb805305ee12ec3948c2c80a74d8c2fb805723620034029834880af1b5c36c86d326c646bc17a845714e5014e8d8807f26c617dc012800d266a1b6417d84f300860cdc3c186a72c86120c02b4043a6c61c8cc174025804a1d2c02191b102f21d2c0a58030808700943a586df235e4d8c10483d302e2010c9ab8063066e20ac8d3892e808700943a580430a960492021d1af004a1d2c36f865f0cba1c5426d936304120f4c33e84fd0a8e48c4209804302220134053956d0126225a021c5470e2a4e0c08b8323047a05149bb40258e2a136c8d7936304120f4c129836b0fce0b549d8805f008600942a5882b26fa06fc098854700e622848ef846309361df42d74025a35e0dac9b182090e2a136c12993b105aa1f9c02f83d3004a13f49be854700f648c431883e90bf20772012c71506d646bc9b1820909b6094c9d882d50fce017c1e9867d0a9215346e1804d00d6029cab6802501260192021c4db07a6539c1d793a08067033c0aa400b8172033407f800b01a2074405e400b819a02f41ad80b9029e03fc021803301ae06540ab80530272603c007854b0126069c00540438172035c2c280fe8067055c07f80b901ae053402180d50afe00cc0688053819a035c0ca903b0f0216dc05e404381ae547405e403381aa1dac07f8589028a035c05c85ad029a41a200bd189002e01dc3b580050d4e2b1c57b803d071a0dd4852401780ee01243b5800523121a9c35280430066014c374807d002e00f4399837511ca146a019c077020a1dac00286690092200445e8883060a0a84019807d002e00f43998375013a146c4f286a280671dac00280490cd222f444197af0dd2184456280331689010e03b804900861a9c3528105096e00f4a61882880a71dac0e08004808714e401e4017865a1c0c22880db002603143c686a50ed6014c021800501ca046c0c984b7016a51847d680170351010e38184510f1a1a94a0680c501b6014c344857d0cd2037c024810515de10a425b81f1108602dc021405380a62bda06dc70308a2036c06f803d06ee4eda06dc0db01bf031438184510f1a1a94029c19328c2055c02940db81b61c0c228876b000a2b0413f803c81b71c0c228940d0afa1e34352803501da03bc07a80db02b24eda06dc0db01be04aa07ac6690ace06340e58bf919c63052077c76b000a04141618567038e219c07740ed818a53ba06fc0b502a10316a06874b025101960ff889680370b7c0c5881b06f632740d8801b02ba059a00dc0f505be0d5400d80df050a562c0628205012201d4ab882be80370b7c1aa81b1193a03d42798a2301da060c0328ed11d9e097c03a82ef056e28841d185070016006a07acc9d06aa0b7c0d881b681db327416f837b03621fba00cc70f003103760c785a88163224c3d18148805700ac70881b316dd02ae57a8ce519fa0834678401798da005a002c00501d900a601480aa813b027429c8ea5305e02c40aa872706a604fc18640b18a720cec06e809d816214e41d394c9043e21ec4388e9f013903760aa982e8163429485e8f391d5214e44c6978f02ca40bc04ec52913ce13b417482530e1e052a01fc03f033100de1ba982e800b027407a803d02c2061444180d702021a44024979f0162001408284b72a1e1aea002c00501ea00f40b081851106035c08086912f3e02c404e818711021ffc3a586a5085e023c071803704f6073c059967701ba050c30586bb095e129c0fe83d70a1e04820a1c67d0bca501411f83cb0286571a002c09d01ea00f40b081851106035c08086912f3e02c433e87fb015624d430585e5035a0014157409d81ea00f40b0818511061ffc06b81010d220274333882f0d6e037430596ab039e00dc071418781ea00f40b0815529924fbc0ab80ad207d061641080e301ea040406b803d02ce27fa07ac0e32d3e061c09080d7030a02c402480f501f106160c2812101c65a7c0c3c5a701f20414024833501ad061607c80d702ae02b4024874b02ce06544b4902d020a0cbc0964105807a2bac0828185157a09fc5964185830a2ccc6f1818516661d2c0828aeb030e0e3455e836b2d3e2b54593857d0de20c5a0c3c18515d62ccc0828049164e159c0788ad50de20b2c0a793ac830b0414575804900da2c9a099c375007904661ba81c7034100261b580090ed6055c13480e98f3e3a5a004c00900fa383401e40098c1600240748aef15ee5ddc2b78e2e8013182c03e8119168e00245b185c9195e1a4c5ae940526c62ab45e38185163a085c1b3850528a900265a3807d0dd21daca5e8ac700120864307411980fa1ba437b868d0cd24ecc01e40e980fa184457b40c3967215fc5a3408995de2b04c058b42807719d42b88088805300a41ba8145025a60ba014c0e90076) (ReplayFast.packedGroup 6 0x360c115842318722f6431e8027054e013c1d9832905424cfc0a2874b2dc61a9c1d085f30fce37dc2be85a7004202cc6df80150902364a013c38f2349009600593230ea6380433a8024802f002c6a583751bee33f401387a30016352c1ba8df7004e22d48dc881f10ce005a016c00b06ea1e8c9918e01001a1abc6c940179bee352c5a38ddd0b16002c1ba8a3714760e3c1d883b3005a364c0068e010cde06040fb837512e6005c2df402d83ee0dd433a8571007625cc00bc01f277a101c06c85611016005a00ac00d00be0adc00a402780164c8c19e8e01004b00346c9401783ee0ae410b82190569005600594130de200543a9800a802b22d48dc92710016005411d8e0101962d7200ac8b5237249c40058bd901962ab2006c67d235e4d8c1e98025002e003401381bb0356005426f805100be0294235841d0bba010200ac00d004a005c01381ab235e4d8c10483d30cfa13f400a82ff014e00b49fa804182ae16ac0af402d804e46bc9b183d3002e13f400a87290376197402f829b0212576200ad36307a6005c27e841f001a00940d591af1b86252400a870b00ad00560068017004e01049b183d309fa0094ae187e9083e25248d78dc3035606ec0168015120a010c12b80a50ca61a7c2fc8253029603cc0838a58802b197402f8453021200540af4043801a009c9b180252b861fa401683d3235e2414231825700c901068d781bb017e539a013d363004a00b400680430356195432e91af0412071401189c7002e0f4c33e80270a02107c02085572c5a16ac1ff4041838a11a42ee962d02d9009e0d58027053201042d581f88087010c8d79363041200b40e280270046003400b80250c160f4c33e83490ac606acb1685ab008a0f440268eeb0aae473c039812713f22ce45968b47041a2d8a026c46b0bba057a022c67d03b6148c20e8e4080874d8c0068025005a5b04b1891af0412071401382db002e0f4c33e843b001617b430f807f054e16a433c814b1e3e45ac8ad83b7008619542fb834904a613941f2956121cd010e21d83d300fe16a49b196c12c6219e48b585ed22b60edc37d8fef235e08244e3860b018e011425d8bc91ed214ec2b1816b11890036026842f005a46bc9b1820900a60034350804280a70094026842f002e00b48d79363041219f40dd805300f618c4350817102ae018c134806b079e10dc1e581a512920d4a035c6dd0dbe01aa029d1af03764d8c10483d30cfa570c14f81a5014a5c7a026c42f002e46bc9b1820907a619f49e383d1031e06ec026855314a6069436e84df044202940cf809702ae022a026c04d053e029cb8f401782ae014c03b818f235e4d8c1048087002e013409e802d04d201f2045c48b0926458c0d1407d82e2024c816407780a64d8c8d78209002e18c4350842f005a010c0b8806302ae01da031c6d30e160f2c19b4043801607343a5804300c60cda03bc02d0a8e014c9b191af0412005c31886a1004a10bc043804d02e2050409e8015039209a4276806b061e062c82a80c3009101ae8e980e904a5005e029802d07a64d8c8d7867d00f61074312862104225c7c006825723c2005c186806582e21d2c19b4053821a00b401293630c1646bc03e8053083e18840e48563035a019400587d50155005e369825708a60f3c0b88337002a1e14936801680a74d8c8d7820900a618c403e81bb004a00b41e981ab011601dc02f806b0bf2045c3f48171012e118c00a82571de5022e9b191af0412173a03ec02500a600b48d7936304120b6c9ab81ab00fa18c403f85a902963c7c389884904a613b41a4407f8e161a7c063407da35e4d8c104802d1505014e01281ab004a4d8c9e39335005a014c035870900ef03ec12e874b0b5209a474a406ba35e06ec1e9817714a2025a032c00b191e32546558c87193e159c1064053a78e00b401293630c16002c021805315ea316c6788ba519ca483c378820680a74f1c086802d004a4d8c30591af035a002c3a080530cee085c0328c8f192a32ac64385c90d2a483c214887c80cb19dc08691af035a1bc416585ba80a7002c5c88bed17962f4c37882cb05c64b24907404386f20d8c1b38b90805b00948d791b10086012c03f802d09da0bdc222874b066e063c06e81ab1de500b68d8804b00fe010c01293630c16002c029806508a63bac016818f001a1a84254857d00d500b68d8807f004a4d8c305800b035600b4035c06b1bee341c0978bde80d7002c15386e90e8a22ec45a887524e21a5c6ee831d19e100b60129363278e4cd451c804300a601948d781bd26c608241e9806b09fa0c9c173839b05fe028c016406b87a2012c8d891af037a0144051815b025a15da032d1af037a0f4c33e841b012e047c16884df05e2042a029c04b2362010c01293630cfa107422d805303561774035807700fa0f1c032407d8e96037475c407780d64d8c20e804b00a6134c070845b089a46c403f8043235e194c03b84e50e5e0e6cc1740778cae46bc0de81a502ae0262035d363083a012c02985dd0fd200940d5845b236246bc0de82090cfa18c4ad68a53034a1b74035869f00ad01ae04a8065825a206a029d363083a12bc8d88043004a0f4c8d7867d031e0034350805309fa25240a3806505d60e6c52f814b1d7d019617d827d03e5014e8d8800d0d42012c9b184af008619f436e83c7025a))) (q (ReplayFast.packedGroup 6 0xcec15282cd000a05ccaf485a70f0253cca5f95630556096c101837b025a05fc70e822d00aa0792004c05901ee020a002c00914720dec0ca8003000a0034178801300ea004400a82df103604b400b84172d3e137444681ff0045005e01a933d08aa067200ac01300ea00340ca80091472000401c801509b604d200ac00306120dec20b8071025a05fc8b780508023000c51c8009032a0dec000801500720c24008831300e2263c0b7815e802b004c03a800d000a000c0ca800914720dec16f815f131e07d426d933d05f214bc22f806701220a22009ca3900120034002819506f60004046816d05be00e4184927502dd00461b58002801b002418c81951472000401c82df032a002451c837b0e2a1c3c4c7815e800b000c0ca800914720dec000813b0522101400c8319131e001401c400980020654004815503210026001819500221d2c000800d13f2002400b801b025a10e43a582df09ba07fc01183ed110e0bdc0dc931502da017c3bf80fc802300044fc80090746004414781d4801b01d4006401182960642006c13703d500260ae8000800b0b7c0af400382ae024c0ca81831d4a06540c18003000a06540c18001001200bc2a3881b019240b4752817d05be3e12004c195030642bc003c781028900160c1982e800700040bd86cd0a8e0212000c00b000a000c01e83750176001c00680110102004c353800902aa1d2c01e969f074200540008028802b001c006801101020124002803d00062b3ca6088b524e222f444187fb0de219a41ba82ad060a04142d38aef15da159c44c86430c76200c9a4955d035a5b9c579400d8092001401e8003000e2b3ca6088bd11061fec3348375032e1a44154860b2f3e02040068029042a06bc0d696e515e50036003803d000a000c56794c1117a220c348804905525e7c0408669060a041421786a52e0a130c0cb84090c1600240aa874b117e1e9445a92710ffe238c47380230426050c579882f0c3207ec57a977707162004b558aed0afa073c57782790ace52d4a3b801f27f5002601e80050056000e0248005001619a401e83750162001c0068af90676002457e874b000a002c334803d002a2bcc00e826b0d220aa4b8883052f3e182c08280812de25b940f68003127a0ce200ec00700122bf400e80110096020200ac00700122bf4152800d15f21c0c3a585d3002a004c1a3969f03c60c2c63489812de10056002803d000e003457c800b0cd25c4430596f10016001c0048afd001a02dc57c400d800a002c334803d002a22f4441871702aa001c0048afd015222cc01480132c820084b884009800e0024576803d000a074c5774009803a001c00284db00122be421c800d15dd0026002871700110086b568af2803b00840a280f1003900860ca8ebf06d6007601e80490ac6001c002837515da2bbc0f084d90afe071c57e816310ce2be42df87030a7600740149467001622d41569271288e009200ec007000a2bbc01e83750ac6078457e80490afe058c57c87030e9601d48d88af30cde2354082842f0d4a03f420b400d8ade089a003c01d028a007401e8007005200141ba874b0092009c005866902aa09fc56083a12d3e1a9c2be800102d22c6425f897280030cbc15b800d0b5610cc218805f000201a420a8020804f012400285670e9600f41ba8157032a053c0138941205a15f42bf80932d3e0dac55f401d807a00141ba802d006215bc013857d270e002c1c5801c8063001401e8375305e024c01688b3000e00a40058ac1000a022402393dd07a605a2016c005007a0dd4c17805d0125001e002802d006600c401b812f000d00de4c78a3906d500ce016803d000a01241ba839100da0d2c1a188c700664f0c45a91b901426112019c6bf01421dc2018c02d045205140ec402d801608a40968195007a00141ba802d0ac6519c15688bd042e1fec40181ad045200c40aa941b2cba026c0aa87030e96001401e83752106055c315830d103500b60248229007a0014096819524190016071803d01f200140e880488057024c01b402586ea255407588c10c161e9c939873c801b088c00640198e960062010c7150041008e3a5808e802f137c057401586ea32b2006c0232eb9002e0168025002a002c2b7814d001a00cc66491cb00de22d493880cb1aad00360128015029a002c2b7802d002e00fc005866f0cea00340404017804a00540a6800b0ade005c0ab802d03961d5c45a927101a604746788ce50b4e604468340178056009400a800b1ae6347c091802b001619d433780168067009400a85851aad00b60c4800a805700ac00a800b004a043c153814d0ade1674b1a886d249e4a5c0cd402b804a00540a6800b0ade167402d402580920094016857d00560e543a595c1006631b2016c00b002a01242b3802509b600b403092a9007a00ec1c5811916de0a941d0840a8077002c00a803d007604140f48b6f0852159c26d82a515be4ff445a927104d2157201dc015001657045b7806d15ed00b6099800a804b2ce40248af7001600542b3848906d20092013c317029e1b040a9855a804b054c0eb400d801a344200bcdb3001a38f200ac01719fa352c5a3838f09b600b4463801506d60a9470881453002497477d8dbf1c1249ac1d140159a96005c67e838f005a210c40f800b06ea1c5426d8c95036a1bc401288b52372) (q (ReplayFast.packedGroup 3 0x2c006800300260e8c1558079001e052c82d40138e9601e41d18e8d1dde003e100837501590036002800b00060b34006800f0da605140ca80191455003e0058003001a0514007832f0002065403a800880235104230813d0035003e0058003001a16bc002400d8e9622cc1d082ab02a9002675f80088017002c0078012801700340ca800b002628ac0018157059a0cec00e80148017004c0058002801b000c0ab80050a96507c005c00b028a0034008401d8e12040ca0f401b8e12507c75f817480333afc17c401789e6030200ac16f2629004e0ab8004802316ac3a582a5013e05cc139941e801b1c0c3a5800302ae) (ReplayFast.packedGroup 2 0x100160014a208002800b00140ef4001800a04b400281df032a1c24000817502ae005a000c15700060004518941e8003000c0008438800b055c005800d0026003c00182a50003065400280010556001c00840018002055400484ed14b1003e005800d0026000c1d182ab066e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39417 : (runProg 6 (evenMask 217) (s39417,get4 s39417 0) p39417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h79 h91 h93 h96 h106 h109 h112 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39417 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,(R Z7197 u16 16),(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),Z4530,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R Z5223 u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,(R (R Z5824 u109 109) u120 120),Z2660,Z2660⟩⟩,⟨⟨Z175,Z3789,(R Z7423 u16 16),Z175⟩,⟨Z1160,Z4706,Z1160,Z1160⟩,⟨Z2001,Z5360,Z2001,Z2001⟩,⟨(R u117 Z2787 117),Z6218,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4094 u79 79) u112 112),Z7561,(R u65 Z424 65)⟩,⟨(R Z1340 u122 122),(R (R Z4980 u79 79) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z5564 u93 93) u109 109),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z3013 57),Z6630,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z721,Z4291,(R Z7850 u64 64),Z721⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R Z5066 u112 112),(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨Z2403,(R Z5673 u112 112),Z2403,Z2403⟩,⟨Z3247,(R Z6931 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7289 u64 64),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z4606 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1865,(R Z5246 u96 96),Z1865,Z1865⟩,⟨Z2695,(R (R Z5843 u112 112) u120 120),Z2695,Z2695⟩⟩,⟨⟨Z257,Z3840,(R Z7442 u16 16),Z257⟩,⟨Z1182,(R Z4910 u79 79),Z1182,Z1182⟩,⟨Z2023,(R Z5400 u112 112),Z2023,Z2023⟩,⟨(R u117 Z2844 117),(R Z6306 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4135 u93 93),(R Z7651 u64 64),(R Z517 u27 27)⟩,⟨(R u91 Z1390 91),(R Z5000 u79 79),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2225,(R Z5587 u96 96),Z2225,Z2225⟩,⟨(R Z3078 u64 64),(R Z6710 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4392 u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1597 91),(R (R Z5108 u93 93) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2420,(R Z5691 u112 112),Z2420,Z2420⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z6991 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7317,Z88⟩,⟨Z1104,(R Z4639 u109 109),Z1104,Z1104⟩,⟨Z1935,(R Z5295 u112 112),Z1935,Z1935⟩,⟨(R u53 Z2732 53),Z5861,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z317,Z3879,(R Z7462 u16 16),Z317⟩,⟨(R Z1231 u120 120),(R (R Z4929 u79 79) u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2047,(R (R (R Z5513 u93 93) u96 96) u109 109),Z2047,Z2047⟩,⟨(R u57 Z2917 57),Z6350,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4200 u93 93),Z7749,(R u68 Z587 68)⟩,⟨Z1435,(R (R (R Z5029 u79 79) u109 109) u112 112),Z1435,Z1435⟩,⟨Z2249,(R Z5623 u96 96),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6788 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z903,(R Z4435 u96 96),Z903,Z903⟩,⟨(R u65 Z1703 65),(R Z5130 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5730 u109 109),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3384,(R Z7053 u16 16),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3754,Z7386,(R u4 Z158 4)⟩,⟨Z1124,Z4674,Z1124,Z1124⟩,⟨Z1968,(R Z5339 u93 93),Z1968,Z1968⟩,⟨(R u117 Z2751 117),Z6094,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4060 u79 79),(R Z7484 u16 16),(R u68 Z367 68)⟩,⟨Z1310,(R Z4949 u79 79),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R (R Z5535 u93 93) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),Z6478,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4240 u120 120),(R Z7822 u64 64),(R u14 Z658 14)⟩,⟨(R u14 Z1506 14),(R Z5045 u79 79),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2321,(R (R Z5639 u96 96) u120 120),Z2321,Z2321⟩,⟨Z3204,Z6860,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z958 91),(R Z4482 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1790,(R Z5175 u112 112),Z1790,Z1790⟩,⟨Z2602,(R Z5795 u109 109),Z2602,Z2602⟩,⟨Z3462,Z7089,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R (R Z7201 u16 16) u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1012 68),(R Z4540 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),(R (R Z5228 u93 93) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,(R (R Z5828 u109 109) u120 120),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z206 65),Z3803,(R Z7428 u16 16),(R u65 Z206 65)⟩,⟨Z1165,(R Z4714 u120 120),Z1165,Z1165⟩,⟨Z2008,Z5370,Z2008,Z2008⟩,⟨Z2806,(R Z6236 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),(R Z4104 u79 79),Z7576,(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),(R (R Z4985 u79 79) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2198,(R (R Z5569 u93 93) u112 112),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6646,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z725,Z4303,Z725,Z725⟩,⟨(R (R Z1552 u78 78) u96 96),Z5072,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2407,Z5677,Z2407,Z2407⟩,⟨Z3257,(R Z6939 u16 16),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R Z7295 u16 16),(R u65 Z32 65)⟩,⟨Z1076,Z4620,Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R Z5251 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2713 u120 120),(R (R Z5847 u112 112) u120 120),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3860,(R Z7447 u16 16),(R Z275 u78 78)⟩,⟨Z1191,(R Z4915 u79 79),Z1191,Z1191⟩,⟨Z2027,Z5407,Z2027,Z2027⟩,⟨(R u117 Z2848 117),(R Z6316 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4158 u109 109),(R Z7677 u64 64),(R u4 Z548 4)⟩,⟨Z1394,(R (R Z5005 u79 79) u112 112),Z1394,Z1394⟩,⟨Z2232,(R Z5592 u96 96),Z2232,Z2232⟩,⟨Z3086,Z6740,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z854 65),(R Z4400 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1611,(R Z5113 u93 93),Z1611,Z1611⟩,⟨(R (R Z2448 u109 109) u112 112),Z5697,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3341,(R Z7015 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,(R Z7342 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z4650 u112 112),Z1110,Z1110⟩,⟨Z1945,(R Z5307 u120 120),Z1945,Z1945⟩,⟨(R u117 Z2738 117),Z5866,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3883,(R Z7468 u16 16),(R Z332 u79 79)⟩,⟨Z1235,(R Z4934 u79 79),Z1235,Z1235⟩,⟨Z2056,(R (R (R Z5517 u93 93) u96 96) u120 120),Z2056,Z2056⟩,⟨(R u57 Z2922 57),Z6370,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,Z4210,(R Z7758 u64 64),Z599⟩,⟨Z1464,(R (R Z5033 u79 79) u109 109),Z1464,Z1464⟩,⟨(R u106 Z2270 106),(R (R Z5627 u96 96) u109 109),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6792 u16 16) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z914,(R Z4450 u96 96),Z914,Z914⟩,⟨(R Z1738 u42 42),Z5137,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5735 u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R Z7070 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3760,(R Z7396 u64 64),(R u68 Z163 68)⟩,⟨Z1128,Z4682,Z1128,Z1128⟩,⟨Z1972,(R Z5346 u96 96),Z1972,Z1972⟩,⟨(R u53 Z2755 53),(R Z6110 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4068 u79 79) u93 93),(R (R Z7488 u16 16) u64 64),(R u68 Z377 68)⟩,⟨Z1317,(R (R Z4967 u79 79) u93 93),Z1317,Z1317⟩,⟨(R u106 Z2166 106),(R (R Z5551 u93 93) u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2947 57),(R Z6490 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u14 Z662 14),Z4246,(R Z7829 u64 64),(R u14 Z662 14)⟩,⟨(R u14 Z1510 14),(R Z5050 u79 79),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u14 Z2352 14),(R (R Z5643 u96 96) u120 120),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R Z3209 u122 122),(R Z6882 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z973 4),Z4490,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z5181,Z1805,Z1805⟩,⟨(R Z2610 u122 122),(R Z5801 u112 112),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3489,(R Z7127 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7254,(R u65 Z20 65)⟩,⟨Z1018,Z4552,Z1018,Z1018⟩,⟨(R u68 Z1853 68),(R Z5233 u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,(R (R Z5834 u109 109) u120 120),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z213 65),Z3826,(R Z7432 u16 16),(R u65 Z213 65)⟩,⟨Z1173,Z4724,Z1173,Z1173⟩,⟨Z2012,(R (R Z5390 u109 109) u112 112),Z2012,Z2012⟩,⟨(R u53 Z2810 53),Z6276,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4112 u79 79),Z7620,(R u106 Z470 106)⟩,⟨(R u91 Z1378 91),(R (R Z4989 u79 79) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2215,(R (R Z5573 u93 93) u120 120),Z2215,Z2215⟩,⟨(R u121 Z3039 121),(R Z6669 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4372 u93 93) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1557,(R Z5084 u120 120),Z1557,Z1557⟩,⟨Z2411,(R Z5681 u109 109),Z2411,Z2411⟩,⟨Z3261,(R Z6944 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R Z7299 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R Z4628 u109 109),Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z5265,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2717 u120 120),(R Z5851 u112 112),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3866,(R Z7451 u16 16),(R Z280 u78 78)⟩,⟨Z1200,(R Z4919 u79 79),Z1200,Z1200⟩,⟨Z2032,(R Z5412 u120 120),Z2032,Z2032⟩,⟨Z2875,(R Z6330 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z561 4),(R Z4175 u120 120),Z7691,(R u4 Z561 4)⟩,⟨(R Z1418 u27 27),(R Z5010 u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2237,(R (R Z5601 u96 96) u112 112),Z2237,Z2237⟩,⟨Z3096,(R Z6779 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z885,(R Z4412 u93 93),Z885,Z885⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5119 u96 96) u109 109),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z5702 u120 120),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3355,(R Z7030 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3730,Z7353,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R (R Z4658 u112 112) u120 120),Z1116,Z1116⟩,⟨Z1957,(R Z5331 u93 93),Z1957,Z1957⟩,⟨(R u117 Z2742 117),(R Z5871 u120 120),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3947 u112 112),(R Z7475 u16 16),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),(R (R Z4939 u79 79) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5523 u93 93),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2929 57),(R Z6398 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z615,(R Z4222 u109 109),Z7785,Z615⟩,⟨Z1472,(R (R Z5037 u79 79) u112 112),Z1472,Z1472⟩,⟨(R u106 Z2282 106),(R (R Z5631 u96 96) u109 109),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3179 u64 64),Z6803,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z924,(R Z4459 u96 96),Z924,Z924⟩,⟨Z1750,(R Z5158 u112 112),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5742,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,(R Z7074 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3775,(R Z7401 u16 16),(R u68 Z167 68)⟩,⟨Z1135,Z4688,Z1135,Z1135⟩,⟨Z1976,(R Z5350 u96 96),Z1976,Z1976⟩,⟨(R u53 Z2759 53),(R Z6166 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,(R Z4076 u79 79),Z7508,Z387⟩,⟨Z1325,(R (R (R Z4972 u79 79) u93 93) u112 112),Z1325,Z1325⟩,⟨(R u106 Z2173 106),(R (R Z5555 u93 93) u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2953 57),Z6554,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4260 u93 93),Z7837,(R u14 Z672 14)⟩,⟨(R u14 Z1514 14),(R Z5054 u79 79),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨Z2362,(R (R Z5648 u96 96) u120 120),Z2362,Z2362⟩,⟨(R Z3234 u64 64),(R Z6902 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z982 4),Z4506,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z5187 u120 120),Z1815,Z1815⟩,⟨Z2634,(R Z5811 u120 120),Z2634,Z2634⟩,⟨Z3500,(R Z7172 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7275,(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z4596 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R (R Z5239 u96 96) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2679,(R (R Z5839 u112 112) u120 120),Z2679,Z2679⟩⟩,⟨⟨Z225,Z3830,(R Z7438 u16 16),Z225⟩,⟨Z1178,(R Z4904 u79 79),Z1178,Z1178⟩,⟨Z2018,(R Z5396 u109 109),Z2018,Z2018⟩,⟨(R u53 Z2820 53),(R Z6294 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,(R Z4120 u79 79),Z7641,Z493⟩,⟨(R u91 Z1386 91),(R (R Z4994 u79 79) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2221,(R Z5580 u93 93),Z2221,Z2221⟩,⟨Z3072,Z6690,Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4380 u93 93),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1567,(R Z5103 u93 93),Z1567,Z1567⟩,⟨Z2415,(R Z5687 u112 112),Z2415,Z2415⟩,⟨(R (R Z3312 u96 96) u120 120),Z6968,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R Z7303 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,(R (R Z4634 u109 109) u120 120),Z1100,Z1100⟩,⟨(R Z1919 u109 109),(R (R Z5288 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2725 53),(R Z5857 u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z303,Z3875,(R Z7457 u16 16),Z303⟩,⟨Z1209,(R (R Z4924 u79 79) u96 96),Z1209,Z1209⟩,⟨Z2039,Z5416,Z2039,Z2039⟩,⟨(R Z2883 u64 64),(R Z6340 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4190,(R Z7732 u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1423 91),(R (R Z5025 u79 79) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2241,(R (R Z5617 u96 96) u109 109),Z2241,Z2241⟩,⟨(R Z3100 u122 122),(R Z6784 u16 16),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z895,(R Z4420 u93 93),Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z5124 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R Z5721 u120 120),Z2459,Z2459⟩,⟨Z3373,(R Z7035 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3737,Z7364,(R u4 Z152 4)⟩,⟨Z1120,(R Z4666 u112 112),Z1120,Z1120⟩,⟨Z1964,(R Z5335 u93 93),Z1964,Z1964⟩,⟨(R u117 Z2747 117),Z6014,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4052 u79 79),(R Z7479 u16 16),(R u4 Z353 4)⟩,⟨Z1299,(R (R Z4944 u79 79) u109 109),Z1299,Z1299⟩,⟨(R u57 Z2095 57),(R (R Z5528 u93 93) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),Z6462,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z4230,(R Z7814 u64 64),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1502,(R (R Z5041 u79 79) u112 112),Z1502,Z1502⟩,⟨Z2316,(R (R Z5635 u96 96) u112 112),Z2316,Z2316⟩,⟨Z3183,(R Z6828 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z950,(R Z4467 u96 96),Z950,Z950⟩,⟨Z1782,(R (R Z5168 u109 109) u120 120),Z1782,Z1782⟩,⟨Z2581,(R Z5748 u120 120),Z2581,Z2581⟩,⟨Z3452,(R Z7079 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3783,(R Z7411 u16 16),(R u68 Z171 68)⟩,⟨Z1152,Z4698,Z1152,Z1152⟩,⟨Z1986,(R Z5356 u112 112),Z1986,Z1986⟩,⟨(R u53 Z2763 53),Z6186,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4088 u79 79),(R Z7521 u64 64),(R u65 Z415 65)⟩,⟨(R Z1336 u122 122),(R (R Z4976 u79 79) u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z5560 u93 93) u109 109),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z3001 57),Z6592,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z717,Z4278,(R Z7841 u64 64),Z717⟩,⟨Z1518,Z5061,Z1518,Z1518⟩,⟨(R u106 Z2391 106),Z5660,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3243,(R Z6916 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z989 4),(R Z4522 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z5195 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R (R Z5820 u109 109) u112 112),Z2645,Z2645⟩,⟨Z3527,(R Z7191 u16 16),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7198 u16 16),(R u1 Z7 1)⟩,⟨(R u68 Z1006 68),Z4534,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),(R Z5224 u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,(R Z5825 u109 109),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),Z3799,(R Z7424 u16 16),(R u1 Z176 1)⟩,⟨Z1161,Z4708,Z1161,Z1161⟩,⟨Z2003,Z5362,Z2003,Z2003⟩,⟨(R u117 Z2788 117),Z6222,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4096 u79 79) u112 112),(R Z7565 u64 64),(R u65 Z427 65)⟩,⟨(R u91 Z1368 91),(R (R Z4982 u79 79) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2189,(R (R Z5565 u93 93) u109 109),Z2189,Z2189⟩,⟨(R u121 Z3026 121),Z6634,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z722,Z4294,(R Z7851 u64 64),Z722⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),Z5067,(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨Z2404,Z5674,Z2404,Z2404⟩,⟨Z3254,(R Z6934 u16 16),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7291 u64 64),(R u65 Z29 65)⟩,⟨(R u117 Z1062 117),Z4610,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z5247,Z1871,Z1871⟩,⟨Z2701,(R Z5844 u112 112),Z2701,Z2701⟩⟩,⟨⟨Z258,Z3854,(R (R Z7443 u16 16) u64 64),Z258⟩,⟨Z1184,(R Z4912 u79 79),Z1184,Z1184⟩,⟨Z2024,(R Z5401 u112 112),Z2024,Z2024⟩,⟨(R u117 Z2845 117),(R Z6310 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4138 u96 96),Z7656,(R u91 Z529 91)⟩,⟨(R u91 Z1391 91),(R Z5001 u79 79),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2226,(R Z5589 u96 96),Z2226,Z2226⟩,⟨Z3083,(R Z6716 u16 16),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4394 u93 93) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R Z5109 u93 93),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨Z2421,(R Z5692 u112 112),Z2421,Z2421⟩,⟨Z3331,(R Z7000 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,Z7333,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R Z4640 u109 109),Z1105,Z1105⟩,⟨Z1937,(R Z5296 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2735 53),(R Z5863 u120 120),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z323,Z3880,(R Z7464 u16 16),Z323⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4930 u79 79) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2050,(R (R (R Z5514 u93 93) u96 96) u112 112),Z2050,Z2050⟩,⟨(R u57 Z2918 57),Z6354,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4202 u96 96),Z7750,(R u68 Z589 68)⟩,⟨Z1436,(R (R Z5030 u79 79) u109 109),Z1436,Z1436⟩,⟨(R Z2264 u42 42),(R Z5624 u96 96),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6789 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z908,(R (R Z4438 u96 96) u109 109),Z908,Z908⟩,⟨Z1706,(R Z5131 u112 112),Z1706,Z1706⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5731 u109 109),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3385,Z7065,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,(R Z7387 u64 64),(R u68 Z160 68)⟩,⟨Z1125,Z4676,Z1125,Z1125⟩,⟨Z1969,(R Z5343 u96 96),Z1969,Z1969⟩,⟨(R u117 Z2752 117),(R Z6098 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4065 u79 79) u93 93),(R (R Z7485 u16 16) u64 64),(R u68 Z371 68)⟩,⟨Z1313,(R Z4950 u79 79),Z1313,Z1313⟩,⟨(R u121 Z2125 121),(R Z5537 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z6482,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4242,Z7824,(R u14 Z659 14)⟩,⟨Z1507,(R (R Z5047 u79 79) u120 120),Z1507,Z1507⟩,⟨Z2348,(R Z5640 u96 96),Z2348,Z2348⟩,⟨(R Z3205 u122 122),Z6870,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u91 Z961 91),(R Z4484 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1796,(R Z5177 u112 112),Z1796,Z1796⟩,⟨(R Z2607 u122 122),(R Z5797 u112 112),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3465,Z7092,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,Z7220,(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),Z4542,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),(R Z5229 u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,(R Z5829 u109 109),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3806,(R Z7429 u16 16),(R u65 Z207 65)⟩,⟨Z1167,(R Z4716 u120 120),Z1167,Z1167⟩,⟨Z2009,Z5372,Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z6254,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,(R (R Z4106 u79 79) u120 120),Z7586,Z436⟩,⟨(R u91 Z1374 91),(R (R Z4986 u79 79) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2204,(R (R Z5570 u93 93) u112 112),Z2204,Z2204⟩,⟨(R u121 Z3036 121),Z6658,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z728 u16 16),Z4306,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1553,(R Z5074 u93 93),Z1553,Z1553⟩,⟨Z2408,Z5678,Z2408,Z2408⟩,⟨Z3258,(R Z6940 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R Z7296 u16 16),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z4622 u109 109) u112 112),Z1082,Z1082⟩,⟨(R u53 Z1888 53),Z5257,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2714 u120 120),(R (R Z5848 u112 112) u120 120),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R Z276 u78 78),Z3861,(R Z7448 u16 16),(R Z276 u78 78)⟩,⟨Z1195,(R Z4916 u79 79),Z1195,Z1195⟩,⟨Z2028,(R Z5408 u120 120),Z2028,Z2028⟩,⟨(R Z2857 u120 120),(R Z6318 u16 16),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4162 u112 112),Z7682,(R u4 Z554 4)⟩,⟨Z1407,(R Z5007 u79 79),Z1407,Z1407⟩,⟨Z2233,(R Z5593 u96 96),Z2233,Z2233⟩,⟨Z3087,(R Z6749 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z859,(R (R Z4406 u93 93) u120 120),Z859,Z859⟩,⟨Z1617,(R Z5114 u93 93),Z1617,Z1617⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z5698 u120 120),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3351,(R Z7021 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,Z7345,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R Z4652 u112 112),Z1113,Z1113⟩,⟨Z1948,(R Z5308 u120 120),Z1948,Z1948⟩,⟨(R u117 Z2739 117),Z5867,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3884,(R Z7471 u16 16),(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),(R Z4935 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2060,(R (R Z5519 u93 93) u96 96),Z2060,Z2060⟩,⟨(R u57 Z2926 57),Z6382,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4211,Z7760,(R u14 Z602 14)⟩,⟨Z1469,(R (R Z5034 u79 79) u109 109),Z1469,Z1469⟩,⟨(R u106 Z2271 106),(R (R (R Z5628 u96 96) u109 109) u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6794,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z915,(R Z4452 u96 96),Z915,Z915⟩,⟨(R u106 Z1743 106),(R Z5144 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5736 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3418,(R Z7071 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3761,(R Z7397 u64 64),(R u68 Z164 68)⟩,⟨Z1129,Z4683,Z1129,Z1129⟩,⟨Z1973,(R Z5347 u96 96),Z1973,Z1973⟩,⟨(R u53 Z2756 53),Z6114,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4070 u79 79) u96 96),Z7502,(R u68 Z378 68)⟩,⟨Z1319,(R (R Z4968 u79 79) u93 93),Z1319,Z1319⟩,⟨(R u106 Z2167 106),(R (R Z5552 u93 93) u112 112),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2948 57),Z6494,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4248,(R Z7831 u64 64),(R u14 Z669 14)⟩,⟨Z1511,(R (R Z5051 u79 79) u120 120),Z1511,Z1511⟩,⟨Z2356,(R Z5644 u96 96),Z2356,Z2356⟩,⟨Z3211,(R Z6883 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z976 4),Z4494,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z5182,Z1808,Z1808⟩,⟨(R Z2611 u122 122),Z5802,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R Z7256 u64 64),(R u65 Z21 65)⟩,⟨Z1023,(R Z4590 u109 109),Z1023,Z1023⟩,⟨(R u68 Z1854 68),(R Z5234 u93 93),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2673,(R Z5836 u109 109),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z214 65),Z3827,(R (R Z7433 u16 16) u64 64),(R u65 Z214 65)⟩,⟨Z1174,Z4726,Z1174,Z1174⟩,⟨Z2013,(R Z5391 u109 109),Z2013,Z2013⟩,⟨(R u53 Z2817 53),Z6278,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4114 u79 79),(R Z7622 u64 64),(R u106 Z476 106)⟩,⟨(R u91 Z1379 91),(R (R Z4990 u79 79) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2216,(R Z5575 u93 93),Z2216,Z2216⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6670 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4374 u93 93),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1561,Z5085,Z1561,Z1561⟩,⟨Z2412,(R (R Z5683 u109 109) u120 120),Z2412,Z2412⟩,⟨Z3263,(R (R Z6945 u16 16) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,(R Z7300 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R Z4630 u109 109),Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R Z5278 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2718 u120 120),(R Z5852 u112 112),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z281,Z3868,(R (R Z7452 u16 16) u64 64),Z281⟩,⟨Z1202,(R Z4920 u79 79),Z1202,Z1202⟩,⟨Z2033,(R Z5413 u120 120),Z2033,Z2033⟩,⟨Z2878,(R Z6334 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),Z4178,Z7702,(R u4 Z566 4)⟩,⟨(R Z1419 u27 27),(R Z5011 u79 79),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2238,(R (R Z5604 u96 96) u120 120),Z2238,Z2238⟩,⟨Z3097,(R Z6781 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z887,(R Z4414 u93 93),Z887,Z887⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5120 u96 96) u112 112),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5704 u120 120),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3357,Z7031,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,Z7357,(R u4 Z145 4)⟩,⟨Z1117,(R (R Z4660 u112 112) u120 120),Z1117,Z1117⟩,⟨Z1959,(R (R Z5332 u93 93) u109 109),Z1959,Z1959⟩,⟨(R u117 Z2743 117),Z5968,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3958 u120 120),(R Z7476 u16 16),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4940 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5524 u93 93) u109 109),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2935 121),Z6402,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4224 u109 109),(R Z7786 u64 64),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1473,(R (R (R Z5038 u79 79) u112 112) u120 120),Z1473,Z1473⟩,⟨(R u106 Z2284 106),(R (R Z5632 u96 96) u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3180 u64 64),Z6804,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4462 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1755 106),(R Z5161 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2560,(R Z5743 u120 120),Z2560,Z2560⟩,⟨Z3427,(R Z7076 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3776,(R Z7405 u16 16),(R u68 Z168 68)⟩,⟨Z1137,Z4690,Z1137,Z1137⟩,⟨Z1977,(R Z5351 u96 96),Z1977,Z1977⟩,⟨(R u53 Z2760 53),(R Z6174 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4078 u79 79),Z7510,(R u1 Z389 1)⟩,⟨Z1326,(R (R Z4973 u79 79) u93 93),Z1326,Z1326⟩,⟨(R u106 Z2175 106),(R Z5557 u93 93),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2955 57),Z6560,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u14 Z675 14) u16 16),(R Z4262 u96 96),Z7838,(R (R u14 Z675 14) u16 16)⟩,⟨Z1515,(R Z5055 u79 79),Z1515,Z1515⟩,⟨(R u14 Z2363 14),(R (R Z5649 u96 96) u120 120),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3235 u64 64),Z6911,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z984 4),Z4510,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,(R Z5188 u120 120),Z1816,Z1816⟩,⟨Z2635,(R Z5812 u120 120),Z2635,Z2635⟩,⟨Z3501,(R Z7173 u16 16),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7279,(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z4598,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1862 68),(R (R Z5240 u96 96) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2690,(R Z5840 u112 112),Z2690,Z2690⟩⟩,⟨⟨Z228,Z3831,(R Z7439 u16 16),Z228⟩,⟨Z1179,(R (R Z4907 u79 79) u93 93),Z1179,Z1179⟩,⟨Z2020,(R Z5397 u112 112),Z2020,Z2020⟩,⟨(R u53 Z2821 53),(R Z6298 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z500,Z4122,Z7643,Z500⟩,⟨(R u91 Z1387 91),(R (R Z4995 u79 79) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,(R (R Z5581 u93 93) u120 120),Z2222,Z2222⟩,⟨(R Z3073 u64 64),Z6694,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4386 u93 93),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1568,(R Z5104 u93 93),Z1568,Z1568⟩,⟨Z2416,(R Z5688 u112 112),Z2416,Z2416⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z6970 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,(R Z7304 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,(R (R Z4635 u109 109) u120 120),Z1101,Z1101⟩,⟨Z1924,(R Z5289 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2728 53),(R Z5858 u120 120),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z304,Z3876,(R Z7458 u16 16),Z304⟩,⟨Z1211,(R Z4925 u79 79),Z1211,Z1211⟩,⟨Z2040,(R (R Z5509 u93 93) u96 96),Z2040,Z2040⟩,⟨(R Z2884 u64 64),(R Z6342 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4197 u93 93),Z7739,(R u68 Z581 68)⟩,⟨(R u91 Z1424 91),(R Z5026 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2242,(R (R Z5618 u96 96) u112 112),Z2242,Z2242⟩,⟨(R Z3101 u122 122),(R Z6785 u16 16),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z897,(R Z4422 u96 96),Z897,Z897⟩,⟨(R u65 Z1692 65),(R Z5125 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2465,Z5724,Z2465,Z2465⟩,⟨Z3375,(R Z7036 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3738,(R Z7369 u64 64),(R u4 Z153 4)⟩,⟨Z1121,(R Z4668 u112 112),Z1121,Z1121⟩,⟨Z1965,(R (R Z5336 u93 93) u120 120),Z1965,Z1965⟩,⟨(R u117 Z2748 117),Z6022,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4054 u79 79),(R Z7480 u16 16),(R u68 Z361 68)⟩,⟨Z1300,(R (R Z4945 u79 79) u112 112),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5530 u93 93),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2939 121),Z6466,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4232,(R Z7816 u64 64),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u14 Z1503 14),(R Z5042 u79 79),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2318,(R (R Z5636 u96 96) u112 112),Z2318,Z2318⟩,⟨Z3198,Z6844,Z3198,Z3198⟩⟩,⟨⟨(R u91 Z952 91),Z4470,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1787,(R Z5171 u109 109),Z1787,Z1787⟩,⟨Z2582,(R (R Z5789 u109 109) u112 112),Z2582,Z2582⟩,⟨Z3456,(R Z7080 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3784,(R Z7417 u16 16),(R u68 Z172 68)⟩,⟨Z1153,Z4700,Z1153,Z1153⟩,⟨Z1990,Z5357,Z1990,Z1990⟩,⟨(R u117 Z2784 117),Z6206,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4090 u79 79) u109 109),Z7525,(R u65 Z418 65)⟩,⟨(R Z1337 u122 122),(R (R Z4977 u79 79) u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z5561 u93 93) u109 109),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z3002 57),(R Z6600 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z718,(R Z4282 u109 109),(R Z7842 u64 64),Z718⟩,⟨(R u14 Z1519 14),Z5062,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z5661,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3244,(R Z6917 u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u4 Z990 4),(R Z4524 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R Z5200 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,(R (R Z5821 u109 109) u112 112),Z2649,Z2649⟩,⟨Z3531,(R Z7192 u16 16),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R Z7199 u16 16),(R u1 Z9 1)⟩,⟨(R u68 Z1008 68),Z4536,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),(R Z5226 u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2662,(R Z5826 u109 109),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z186 1),Z3800,(R Z7425 u16 16),(R u1 Z186 1)⟩,⟨Z1163,(R Z4709 u120 120),Z1163,Z1163⟩,⟨Z2005,(R Z5366 u112 112),Z2005,Z2005⟩,⟨(R u117 Z2789 117),Z6226,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4098 u79 79),(R Z7566 u64 64),(R u65 Z428 65)⟩,⟨(R u91 Z1370 91),(R (R (R Z4983 u79 79) u96 96) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2194,(R (R Z5567 u93 93) u112 112),Z2194,Z2194⟩,⟨(R u121 Z3027 121),Z6638,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z723,(R Z4298 u120 120),(R Z7852 u64 64),Z723⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),Z5070,(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨Z2405,Z5675,Z2405,Z2405⟩,⟨Z3255,(R Z6936 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7293 u16 16),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),Z4614,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),Z5249,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2706,(R Z5845 u112 112),Z2706,Z2706⟩⟩,⟨⟨Z264,Z3858,(R Z7444 u16 16),Z264⟩,⟨Z1186,(R (R Z4913 u79 79) u109 109),Z1186,Z1186⟩,⟨Z2025,(R Z5402 u112 112),Z2025,Z2025⟩,⟨(R u117 Z2846 117),(R Z6312 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 Z535 91),Z4142,(R Z7666 u64 64),(R u91 Z535 91)⟩,⟨(R u91 Z1392 91),(R Z5003 u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2228,(R (R Z5590 u96 96) u109 109),Z2228,Z2228⟩,⟨Z3084,(R Z6733 u16 16),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4396 u93 93) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1607,(R (R Z5111 u93 93) u120 120),Z1607,Z1607⟩,⟨Z2425,Z5693,Z2425,Z2425⟩,⟨Z3337,Z7003,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,Z7339,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,(R Z4646 u109 109),Z1107,Z1107⟩,⟨Z1939,(R Z5297 u112 112),Z1939,Z1939⟩,⟨(R u53 Z2736 53),(R Z5864 u120 120),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3881,(R Z7466 u16 16),(R Z328 u79 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4932 u79 79),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2052,(R (R Z5515 u93 93) u96 96),Z2052,Z2052⟩,⟨(R u57 Z2920 57),Z6358,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4206,Z7751,(R u68 Z590 68)⟩,⟨(R Z1446 u96 96),(R (R Z5031 u79 79) u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2266 u42 42),(R (R (R Z5625 u96 96) u109 109) u112 112),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6790 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z911,(R (R Z4442 u96 96) u112 112),Z911,Z911⟩,⟨Z1712,Z5132,Z1712,Z1712⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5732 u112 112),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3386,(R Z7067 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3758,(R Z7391 u64 64),(R u68 Z161 68)⟩,⟨Z1126,(R Z4678 u120 120),Z1126,Z1126⟩,⟨Z1970,(R (R Z5344 u96 96) u109 109),Z1970,Z1970⟩,⟨Z2753,(R Z6100 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4066 u79 79) u93 93),(R Z7486 u16 16),(R u68 Z372 68)⟩,⟨Z1315,(R Z4951 u79 79),Z1315,Z1315⟩,⟨(R u106 Z2163 106),(R (R Z5538 u93 93) u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2944 121),Z6486,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z660 14),Z4243,Z7827,(R u14 Z660 14)⟩,⟨(R u14 Z1508 14),(R Z5048 u79 79),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2350,(R Z5641 u96 96),Z2350,Z2350⟩,⟨(R Z3206 u122 122),(R Z6873 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z966,(R Z4486 u112 112),Z966,Z966⟩,⟨Z1802,(R Z5179 u120 120),Z1802,Z1802⟩,⟨(R Z2608 u122 122),(R (R Z5798 u112 112) u120 120),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3467,(R Z7117 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3587,Z7250,(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),Z4544,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R (R Z5231 u93 93) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,(R (R Z5832 u109 109) u120 120),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3809,(R Z7430 u16 16),(R u65 Z208 65)⟩,⟨Z1169,(R Z4718 u120 120),Z1169,Z1169⟩,⟨Z2010,(R Z5382 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z6260,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,(R (R Z4108 u79 79) u120 120),Z7593,Z440⟩,⟨(R u91 Z1375 91),(R (R (R Z4987 u79 79) u96 96) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2207,(R (R Z5571 u93 93) u112 112),Z2207,Z2207⟩,⟨(R u121 Z3037 121),Z6662,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z729 u16 16),Z4310,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1555,(R Z5075 u96 96),Z1555,Z1555⟩,⟨Z2409,Z5679,Z2409,Z2409⟩,⟨Z3259,(R Z6942 u16 16),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7297 u16 16),(R u65 Z34 65)⟩,⟨Z1087,(R (R Z4624 u109 109) u112 112),Z1087,Z1087⟩,⟨(R u53 Z1891 53),Z5259,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2715 u120 120),(R (R Z5849 u112 112) u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z277,Z3862,(R Z7449 u16 16),Z277⟩,⟨Z1197,(R (R Z4917 u79 79) u120 120),Z1197,Z1197⟩,⟨Z2029,Z5409,Z2029,Z2029⟩,⟨Z2869,(R Z6322 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z555 4),Z4166,(R Z7684 u64 64),(R u4 Z555 4)⟩,⟨Z1412,(R (R Z5008 u79 79) u120 120),Z1412,Z1412⟩,⟨Z2235,(R (R Z5594 u96 96) u120 120),Z2235,Z2235⟩,⟨Z3088,(R Z6764 u16 16),Z3088,Z3088⟩⟩,⟨⟨Z864,(R (R Z4408 u93 93) u120 120),Z864,Z864⟩,⟨(R Z1627 u16 16),(R Z5115 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),Z5699,(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3352,(R Z7026 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,Z7350,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z4654 u112 112),Z1114,Z1114⟩,⟨Z1952,(R Z5309 u120 120),Z1952,Z1952⟩,⟨(R u117 Z2740 117),(R Z5869 u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z334,Z3885,(R (R Z7473 u16 16) u64 64),Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4936 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5520 u93 93) u96 96),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2927 57),Z6386,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z603 14),Z4212,Z7764,(R u14 Z603 14)⟩,⟨Z1470,(R (R Z5035 u79 79) u109 109),Z1470,Z1470⟩,⟨(R u106 Z2272 106),(R (R Z5629 u96 96) u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3158,Z6796,Z3158,Z3158⟩⟩,⟨⟨Z916,(R (R Z4454 u96 96) u120 120),Z916,Z916⟩,⟨Z1744,Z5147,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5737 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3420,(R Z7072 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3762,(R Z7399 u16 16),(R u68 Z165 68)⟩,⟨Z1131,Z4684,Z1131,Z1131⟩,⟨Z1974,(R (R Z5348 u96 96) u120 120),Z1974,Z1974⟩,⟨(R u53 Z2757 53),Z6126,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4072 u79 79) u96 96),Z7504,(R u68 Z379 68)⟩,⟨Z1320,(R (R Z4970 u79 79) u93 93),Z1320,Z1320⟩,⟨(R u106 Z2169 106),(R Z5553 u93 93),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2950 57),(R Z6530 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4250,Z7833,(R u14 Z670 14)⟩,⟨(R u14 Z1512 14),(R (R Z5052 u79 79) u120 120),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u14 Z2357 14),(R Z5646 u96 96),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3232 u64 64),(R Z6886 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4498 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,(R Z5183 u120 120),Z1813,Z1813⟩,⟨Z2613,Z5806,Z2613,Z2613⟩,⟨Z3495,Z7142,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7264 u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R Z4592 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),(R Z5236 u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2677,(R Z5837 u109 109),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3828,(R Z7434 u16 16),(R u65 Z218 65)⟩,⟨Z1176,Z4727,Z1176,Z1176⟩,⟨Z2014,(R (R Z5393 u109 109) u120 120),Z2014,Z2014⟩,⟨(R u53 Z2818 53),Z6284,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4116 u79 79),Z7628,(R u106 Z482 106)⟩,⟨(R u91 Z1381 91),(R Z4991 u79 79),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2219,(R (R Z5577 u93 93) u120 120),Z2219,Z2219⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6678,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z4376 u93 93),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1562,Z5087,Z1562,Z1562⟩,⟨Z2413,(R Z5685 u109 109),Z2413,Z2413⟩,⟨Z3291,(R Z6958 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R Z7301 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1097,(R Z4632 u109 109),Z1097,Z1097⟩,⟨(R u117 Z1909 117),(R Z5281 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z5855,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z301,Z3873,(R Z7455 u16 16),Z301⟩,⟨Z1205,(R Z4921 u79 79),Z1205,Z1205⟩,⟨Z2036,(R Z5414 u120 120),Z2036,Z2036⟩,⟨(R Z2880 u64 64),(R Z6336 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4182,(R Z7711 u64 64),(R u68 Z574 68)⟩,⟨Z1420,(R (R Z5021 u79 79) u109 109),Z1420,Z1420⟩,⟨Z2239,(R Z5606 u96 96),Z2239,Z2239⟩,⟨Z3098,(R Z6782 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z888,(R Z4416 u93 93),Z888,Z888⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5121 u96 96),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2455,(R Z5717 u109 109),Z2455,Z2455⟩,⟨Z3359,Z7032,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3733,Z7359,(R u4 Z146 4)⟩,⟨Z1118,(R Z4662 u112 112),Z1118,Z1118⟩,⟨Z1961,(R (R Z5333 u93 93) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R Z5970 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4050 u79 79),(R Z7477 u16 16),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4941 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5525 u93 93) u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2936 121),Z6442,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4226 u112 112),Z7788,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1500,(R (R Z5039 u79 79) u112 112),Z1500,Z1500⟩,⟨(R Z2293 u112 112),(R (R Z5633 u96 96) u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3181 u64 64),Z6825,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4465 u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,(R (R Z5165 u109 109) u112 112),Z1761,Z1761⟩,⟨Z2576,Z5746,Z2576,Z2576⟩,⟨Z3428,(R Z7077 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3778,(R Z7407 u16 16),(R u68 Z169 68)⟩,⟨Z1141,Z4692,Z1141,Z1141⟩,⟨Z1982,Z5352,Z1982,Z1982⟩,⟨(R u53 Z2761 53),Z6178,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4080 u79 79),(R Z7511 u64 64),(R u1 Z392 1)⟩,⟨Z1328,(R (R Z4974 u79 79) u93 93),Z1328,Z1328⟩,⟨(R u106 Z2177 106),(R Z5558 u93 93),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2999,Z6562,Z2999,Z2999⟩⟩,⟨⟨(R (R u14 Z676 14) u16 16),Z4266,(R Z7839 u64 64),(R (R u14 Z676 14) u16 16)⟩,⟨(R u14 Z1516 14),(R Z5056 u79 79),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u14 Z2364 14),(R Z5655 u109 109),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3237,Z6914,Z3237,Z3237⟩⟩,⟨⟨(R u4 Z986 4),Z4518,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,(R Z5189 u120 120),Z1817,Z1817⟩,⟨Z2639,(R (R Z5817 u109 109) u112 112),Z2639,Z2639⟩,⟨Z3503,(R Z7187 u64 64),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z7280,(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),Z4602,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),(R (R Z5243 u96 96) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2692,(R Z5841 u112 112),Z2692,Z2692⟩⟩,⟨⟨(R u14 Z248 14),Z3832,(R Z7440 u16 16),(R u14 Z248 14)⟩,⟨Z1180,(R (R Z4908 u79 79) u96 96),Z1180,Z1180⟩,⟨Z2021,(R Z5398 u112 112),Z2021,Z2021⟩,⟨(R u53 Z2822 53),(R Z6302 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z514 u27 27),Z4126,Z7648,(R Z514 u27 27)⟩,⟨(R u91 Z1388 91),(R (R Z4998 u79 79) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2223,(R (R Z5582 u93 93) u120 120),Z2223,Z2223⟩,⟨(R Z3074 u64 64),(R Z6698 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4388 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1569,(R Z5106 u93 93),Z1569,Z1569⟩,⟨Z2417,(R (R Z5689 u112 112) u120 120),Z2417,Z2417⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6976,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R Z7305 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1102,(R (R Z4636 u109 109) u120 120),Z1102,Z1102⟩,⟨Z1928,(R Z5293 u112 112),Z1928,Z1928⟩,⟨(R u53 Z2729 53),(R Z5859 u120 120),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z306,Z3877,(R (R Z7460 u16 16) u64 64),Z306⟩,⟨(R Z1229 u96 96),(R Z4926 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2042,(R (R Z5510 u93 93) u96 96),Z2042,Z2042⟩,⟨(R Z2885 u64 64),(R (R Z6346 u16 16) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4198 u93 93),Z7742,(R u68 Z583 68)⟩,⟨(R u91 Z1429 91),(R Z5027 u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2247,(R Z5619 u96 96),Z2247,Z2247⟩,⟨(R Z3102 u122 122),(R Z6786 u16 16),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z899,(R Z4426 u96 96),Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z5126 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2475 u64 64),(R (R Z5725 u109 109) u112 112),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3380,(R Z7038 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3739,Z7381,(R u4 Z154 4)⟩,⟨Z1122,(R Z4670 u112 112),Z1122,Z1122⟩,⟨Z1966,(R Z5337 u93 93),Z1966,Z1966⟩,⟨(R u117 Z2749 117),Z6034,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4056 u79 79),(R (R Z7482 u16 16) u64 64),(R u68 Z365 68)⟩,⟨Z1302,(R Z4946 u79 79),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5531 u93 93),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),Z6470,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4234,Z7819,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1504,(R (R Z5043 u79 79) u120 120),Z1504,Z1504⟩,⟨Z2319,(R (R Z5637 u96 96) u112 112),Z2319,Z2319⟩,⟨Z3199,(R Z6847 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z954 91),Z4472,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1788,(R Z5172 u112 112),Z1788,Z1788⟩,⟨Z2585,(R (R Z5792 u109 109) u120 120),Z2585,Z2585⟩,⟨Z3458,(R (R Z7081 u16 16) u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3786,(R Z7420 u16 16),(R u68 Z173 68)⟩,⟨Z1157,Z4702,Z1157,Z1157⟩,⟨Z1995,Z5358,Z1995,Z1995⟩,⟨(R u117 Z2785 117),Z6210,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4092 u79 79) u109 109),Z7536,(R u65 Z421 65)⟩,⟨(R Z1338 u122 122),(R (R Z4978 u79 79) u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R (R Z5562 u93 93) u109 109) u120 120),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3010 57),Z6614,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z719,(R Z4286 u112 112),(R Z7845 u64 64),Z719⟩,⟨(R u14 Z1520 14),Z5064,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2401,Z5662,Z2401,Z2401⟩,⟨Z3245,Z6921,Z3245,Z3245⟩⟩,⟨⟨(R u68 Z999 68),(R Z4526 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z5205,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,(R (R Z5822 u109 109) u112 112),Z2658,Z2658⟩,⟨Z3534,(R Z7193 u16 16),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R Z7200 u16 16),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R Z4538 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R (R Z5227 u93 93) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,(R Z5827 u109 109),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z202 65),Z3801,(R Z7427 u16 16),(R u65 Z202 65)⟩,⟨Z1164,(R Z4711 u120 120),Z1164,Z1164⟩,⟨Z2007,(R Z5369 u120 120),Z2007,Z2007⟩,⟨(R Z2805 u120 120),(R Z6234 u16 16),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4100 u79 79),Z7567,(R u65 Z430 65)⟩,⟨(R u91 Z1372 91),(R (R (R Z4984 u79 79) u96 96) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2196,(R (R (R Z5568 u93 93) u112 112) u120 120),Z2196,Z2196⟩,⟨(R u121 Z3028 121),Z6642,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z724,Z4302,Z724,Z724⟩,⟨(R (R Z1551 u78 78) u93 93),Z5071,(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2406,(R Z5676 u120 120),Z2406,Z2406⟩,⟨Z3256,(R Z6937 u16 16),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7294 u16 16),(R u65 Z31 65)⟩,⟨(R Z1070 u93 93),Z4618,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u53 Z1879 53),(R Z5250 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2707,(R Z5846 u112 112),Z2707,Z2707⟩⟩,⟨⟨Z270,Z3859,(R Z7445 u16 16),Z270⟩,⟨Z1187,(R (R Z4914 u79 79) u112 112),Z1187,Z1187⟩,⟨Z2026,Z5405,Z2026,Z2026⟩,⟨(R u117 Z2847 117),(R Z6314 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4154,(R Z7672 u64 64),(R Z541 u79 79)⟩,⟨(R u91 Z1393 91),(R (R Z5004 u79 79) u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2230,(R (R Z5591 u96 96) u112 112),Z2230,Z2230⟩,⟨Z3085,Z6734,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z851 65),(R Z4398 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1608,(R Z5112 u93 93),Z1608,Z1608⟩,⟨Z2444,Z5695,Z2444,Z2444⟩,⟨Z3339,(R Z7008 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,Z7340,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z4648 u109 109),Z1108,Z1108⟩,⟨Z1942,Z5306,Z1942,Z1942⟩,⟨(R u117 Z2737 117),(R Z5865 u120 120),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3882,(R (R Z7467 u16 16) u64 64),(R Z329 u79 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4933 u79 79) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2053,(R (R Z5516 u93 93) u96 96),Z2053,Z2053⟩,⟨(R u57 Z2921 57),Z6362,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4209,Z7755,(R u68 Z592 68)⟩,⟨Z1450,(R (R (R Z5032 u79 79) u109 109) u120 120),Z1450,Z1450⟩,⟨(R Z2268 u42 42),(R (R Z5626 u96 96) u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6791 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z913,(R Z4446 u96 96),Z913,Z913⟩,⟨(R Z1734 u42 42),(R Z5134 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5734 u112 112) u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z7068 u16 16),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3759,Z7393,(R u68 Z162 68)⟩,⟨Z1127,(R Z4680 u120 120),Z1127,Z1127⟩,⟨Z1971,(R (R Z5345 u96 96) u112 112),Z1971,Z1971⟩,⟨(R u53 Z2754 53),Z6108,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4067 u79 79) u93 93),(R (R Z7487 u16 16) u64 64),(R u68 Z373 68)⟩,⟨Z1316,(R (R (R Z4966 u79 79) u93 93) u96 96),Z1316,Z1316⟩,⟨(R u106 Z2164 106),(R Z5540 u93 93),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6489 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u14 Z661 14),Z4244,Z7828,(R u14 Z661 14)⟩,⟨Z1509,(R Z5049 u79 79),Z1509,Z1509⟩,⟨Z2351,(R Z5642 u96 96),Z2351,Z2351⟩,⟨(R Z3207 u122 122),Z6879,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z970,(R Z4488 u112 112),Z970,Z970⟩,⟨Z1803,Z5180,Z1803,Z1803⟩,⟨Z2609,(R Z5799 u112 112),Z2609,Z2609⟩,⟨Z3488,Z7122,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7252,(R u1 Z16 1)⟩,⟨(R u68 Z1016 68),Z4548,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),(R Z5232 u93 93),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,(R (R Z5833 u109 109) u120 120),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),Z3823,(R Z7431 u16 16),(R u65 Z212 65)⟩,⟨Z1172,Z4722,Z1172,Z1172⟩,⟨Z2011,(R Z5386 u120 120),Z2011,Z2011⟩,⟨(R u53 Z2809 53),Z6272,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4110 u79 79),Z7602,(R Z464 u42 42)⟩,⟨(R u91 Z1377 91),(R (R Z4988 u79 79) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2210,(R Z5572 u93 93),Z2210,Z2210⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6666,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z730 u16 16),(R (R Z4370 u93 93) u96 96),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1556,(R Z5080 u109 109),Z1556,Z1556⟩,⟨Z2410,(R (R Z5680 u109 109) u112 112),Z2410,Z2410⟩,⟨Z3260,(R Z6943 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7298 u16 16),Z35⟩,⟨Z1088,(R Z4626 u109 109),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R Z5261 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2716,(R Z5850 u112 112),Z2716,Z2716⟩⟩,⟨⟨(R Z279 u78 78),Z3864,(R Z7450 u16 16),(R Z279 u78 78)⟩,⟨Z1198,(R Z4918 u79 79),Z1198,Z1198⟩,⟨Z2030,Z5411,Z2030,Z2030⟩,⟨Z2871,(R Z6326 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z560 4),(R Z4174 u120 120),(R Z7687 u64 64),(R u4 Z560 4)⟩,⟨(R Z1415 u27 27),(R Z5009 u79 79),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2236,(R Z5597 u96 96),Z2236,Z2236⟩,⟨Z3095,Z6768,Z3095,Z3095⟩⟩,⟨⟨Z882,(R Z4410 u93 93),Z882,Z882⟩,⟨(R Z1628 u64 64),(R Z5118 u96 96),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),Z5701,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3353,Z7028,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R Z7352 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,(R Z4656 u112 112),Z1115,Z1115⟩,⟨Z1954,(R (R Z5327 u93 93) u96 96),Z1954,Z1954⟩,⟨(R u117 Z2741 117),(R Z5870 u120 120),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3886,(R Z7474 u16 16),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z4938 u79 79) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2078 u112 112),(R Z5521 u93 93),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2928 57),Z6394,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4218,Z7784,(R u14 Z609 14)⟩,⟨Z1471,(R (R Z5036 u79 79) u112 112),Z1471,Z1471⟩,⟨Z2278,(R (R Z5630 u96 96) u109 109),Z2278,Z2278⟩,⟨Z3175,Z6798,Z3175,Z3175⟩⟩,⟨⟨Z917,(R Z4458 u96 96),Z917,Z917⟩,⟨(R u106 Z1746 106),(R Z5157 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5739 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,(R Z7073 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,(R Z7400 u16 16),(R u68 Z166 68)⟩,⟨Z1132,Z4686,Z1132,Z1132⟩,⟨Z1975,(R Z5349 u96 96),Z1975,Z1975⟩,⟨(R u53 Z2758 53),Z6130,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z384,(R Z4074 u79 79),Z7506,Z384⟩,⟨Z1322,(R (R (R Z4971 u79 79) u93 93) u109 109),Z1322,Z1322⟩,⟨(R u106 Z2171 106),(R Z5554 u93 93),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2951 57),Z6536,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4258 u93 93),Z7834,(R u14 Z671 14)⟩,⟨Z1513,(R (R Z5053 u79 79) u120 120),Z1513,Z1513⟩,⟨(R u14 Z2358 14),(R (R Z5647 u96 96) u120 120),(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R Z3233 u64 64),(R Z6900 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z980 4),Z4502,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,Z5186,Z1814,Z1814⟩,⟨Z2623,Z5808,Z2623,Z2623⟩,⟨Z3498,(R Z7171 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7272,(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),(R Z4594 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),(R Z5238 u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2678,(R Z5838 u112 112),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3829,(R Z7435 u16 16),(R u65 Z219 65)⟩,⟨Z1177,Z4730,Z1177,Z1177⟩,⟨Z2016,(R Z5394 u109 109),Z2016,Z2016⟩,⟨(R u53 Z2819 53),(R Z6292 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4118 u79 79),Z7633,(R Z487 u78 78)⟩,⟨(R u91 Z1384 91),(R Z4993 u79 79),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2220,(R Z5579 u93 93),Z2220,Z2220⟩,⟨Z3052,(R Z6686 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z4378 u93 93),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1563,(R (R Z5102 u93 93) u96 96),Z1563,Z1563⟩,⟨Z2414,(R Z5686 u109 109),Z2414,Z2414⟩,⟨(R (R Z3311 u112 112) u120 120),Z6964,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,(R Z7302 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R Z4633 u109 109) u120 120),Z1098,Z1098⟩,⟨(R u117 Z1913 117),(R Z5286 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z5856,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z302,Z3874,(R Z7456 u16 16),Z302⟩,⟨Z1208,(R (R Z4923 u79 79) u93 93),Z1208,Z1208⟩,⟨Z2038,Z5415,Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R Z6338 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4186,Z7721,(R u68 Z577 68)⟩,⟨(R u91 Z1422 91),(R (R Z5022 u79 79) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2240,(R Z5607 u96 96),Z2240,Z2240⟩,⟨(R Z3099 u122 122),(R Z6783 u16 16),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z891,(R Z4418 u93 93),Z891,Z891⟩,⟨(R u1 Z1663 1),(R (R Z5123 u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2456,(R Z5718 u112 112),Z2456,Z2456⟩,⟨Z3372,(R Z7033 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3735,(R Z7361 u64 64),(R u4 Z147 4)⟩,⟨Z1119,(R Z4664 u112 112),Z1119,Z1119⟩,⟨Z1963,(R Z5334 u93 93),Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z6006,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4051 u79 79),(R (R Z7478 u16 16) u64 64),(R u4 Z347 4)⟩,⟨Z1288,(R Z4943 u79 79),Z1288,Z1288⟩,⟨Z2083,(R Z5527 u93 93),Z2083,Z2083⟩,⟨(R u121 Z2937 121),Z6454,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R Z4228 u112 112),(R Z7807 u64 64),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1501,(R (R Z5040 u79 79) u112 112),Z1501,Z1501⟩,⟨Z2299,(R (R (R Z5634 u96 96) u112 112) u120 120),Z2299,Z2299⟩,⟨(R Z3182 u64 64),Z6827,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4466 u96 96),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1765,(R Z5166 u109 109),Z1765,Z1765⟩,⟨Z2579,(R Z5747 u120 120),Z2579,Z2579⟩,⟨Z3430,(R Z7078 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3780,(R (R Z7410 u16 16) u64 64),(R u68 Z170 68)⟩,⟨Z1151,(R Z4694 u120 120),Z1151,Z1151⟩,⟨Z1984,Z5354,Z1984,Z1984⟩,⟨(R u53 Z2762 53),Z6182,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4086 u79 79),Z7516,(R u1 Z398 1)⟩,⟨Z1331,(R (R (R Z4975 u79 79) u93 93) u120 120),Z1331,Z1331⟩,⟨(R u106 Z2180 106),(R (R (R Z5559 u93 93) u109 109) u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3000 57),Z6577,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z716,Z4270,Z7840,Z716⟩,⟨(R u14 Z1517 14),(R Z5059 u93 93),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u14 Z2368 14),Z5657,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3242,Z6915,Z3242,Z3242⟩⟩,⟨⟨(R u4 Z987 4),Z4520,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,(R Z5194 u93 93),Z1818,Z1818⟩,⟨Z2644,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2644,Z2644⟩,⟨Z3505,(R Z7190 u16 16),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,Z7288,(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),Z4604,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),(R Z5245 u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,(R Z5842 u112 112),Z2694,Z2694⟩⟩,⟨⟨Z251,Z3837,(R Z7441 u16 16),Z251⟩,⟨Z1181,(R Z4909 u79 79),Z1181,Z1181⟩,⟨Z2022,(R (R Z5399 u112 112) u120 120),Z2022,Z2022⟩,⟨(R u117 Z2843 117),(R Z6304 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,(R Z4134 u93 93),Z7650,Z515⟩,⟨(R u91 Z1389 91),(R Z4999 u79 79),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2224,(R (R Z5583 u93 93) u120 120),Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R Z6708 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4390 u93 93) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1573,(R (R Z5107 u93 93) u109 109),Z1573,Z1573⟩,⟨Z2418,(R Z5690 u112 112),Z2418,Z2418⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z6981 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R (R Z7306 u16 16) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R Z4638 u109 109),Z1103,Z1103⟩,⟨Z1931,(R (R Z5294 u112 112) u120 120),Z1931,Z1931⟩,⟨(R u53 Z2731 53),Z5860,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z311,Z3878,(R Z7461 u16 16),Z311⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4928 u79 79),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2044,(R (R Z5512 u93 93) u96 96),Z2044,Z2044⟩,⟨(R u57 Z2914 57),(R (R Z6348 u16 16) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4199 u93 93),Z7743,(R u68 Z586 68)⟩,⟨(R u91 Z1430 91),(R Z5028 u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2248,(R (R Z5621 u96 96) u120 120),Z2248,Z2248⟩,⟨(R Z3104 u122 122),(R Z6787 u16 16),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z901,(R Z4434 u96 96),Z901,Z901⟩,⟨(R u65 Z1700 65),Z5129,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5728 u109 109) u120 120),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3382,(R Z7052 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,Z7384,(R u4 Z157 4)⟩,⟨Z1123,(R Z4672 u112 112),Z1123,Z1123⟩,⟨Z1967,(R Z5338 u93 93),Z1967,Z1967⟩,⟨(R u117 Z2750 117),(R Z6042 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4058 u79 79),(R Z7483 u16 16),(R u68 Z366 68)⟩,⟨Z1305,(R (R Z4948 u79 79) u120 120),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5534 u93 93) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z6474,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4238 u120 120),Z7820,(R u14 Z657 14)⟩,⟨Z1505,(R Z5044 u79 79),Z1505,Z1505⟩,⟨Z2320,(R Z5638 u96 96),Z2320,Z2320⟩,⟨Z3200,Z6853,Z3200,Z3200⟩⟩,⟨⟨Z956,Z4478,Z956,Z956⟩,⟨Z1789,(R (R Z5174 u112 112) u120 120),Z1789,Z1789⟩,⟨Z2599,(R Z5793 u109 109),Z2599,Z2599⟩,⟨Z3460,Z7087,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3787,(R (R Z7422 u16 16) u64 64),(R u68 Z174 68)⟩,⟨Z1158,Z4704,Z1158,Z1158⟩,⟨Z1998,(R Z5359 u120 120),Z1998,Z1998⟩,⟨(R u117 Z2786 117),Z6214,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4093 u79 79) u112 112),(R Z7556 u64 64),(R u65 Z422 65)⟩,⟨(R Z1339 u122 122),(R (R Z4979 u79 79) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z5563 u93 93) u109 109),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3011 57),(R Z6626 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z720,Z4290,(R Z7847 u64 64),Z720⟩,⟨Z1544,(R Z5065 u109 109),Z1544,Z1544⟩,⟨Z2402,(R Z5672 u109 109),Z2402,Z2402⟩,⟨Z3246,Z6930,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4528 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R (R Z5222 u93 93) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,(R Z5823 u109 109),Z2659,Z2659⟩,⟨Z3540,(R Z7196 u16 16),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39417 ok39417)

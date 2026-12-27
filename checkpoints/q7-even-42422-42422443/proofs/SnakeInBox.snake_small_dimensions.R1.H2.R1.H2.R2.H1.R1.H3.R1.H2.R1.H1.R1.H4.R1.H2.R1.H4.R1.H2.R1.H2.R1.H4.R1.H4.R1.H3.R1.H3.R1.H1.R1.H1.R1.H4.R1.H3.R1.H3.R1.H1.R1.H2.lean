import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s40237 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 855766397941694486) (lf 90117)) (node (lf 56628540153895) (lf 126452763508790) (lf 56628540153895) (lf 56628540153895)) (node (lf 17047216314) (lf 7600977388355065577518) (lf 17047216314) (lf 17047216314)) (node (lf 53332287299617) (lf 846773493613166640) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1646737) (lf 3211601) (lf 855771895499833376) (lf 1646737)) (node (lf 103915460059277) (lf 17046683678) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047028805) (lf 9371864826031473524794) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 7010438364923710062604) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 3473789) (lf 882802289357127728) (lf 1204243)) (node (lf 1080961229026328744) (lf 123158993305676) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62127843418185) (lf 1080990361923141732) (lf 62127843418185) (lf 62127843418185)) (node (lf 974965) (lf 6789122473134578204686) (lf 974965) (lf 974965))) (node (node (lf 14564139161) (lf 16912539772) (lf 14564139161) (lf 14564139161)) (node (lf 33539064422427) (lf 1008908577555300382) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076770979996205891734) (lf 1022418280549646358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884832141374) (lf 6936804515414115024916) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1138823) (lf 3359023) (lf 720660608143589402) (lf 1138823)) (node (lf 7046766631) (lf 1080976069681348684) (lf 7046766631) (lf 7046766631)) (node (lf 1441185969645944864) (lf 954862082686631988) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 843875) (lf 1022438074040942648) (lf 843875) (lf 843875))) (node (node (lf 13624270987) (lf 3277149) (lf 8560280130087163756576) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 11677384750) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 9298239979323086733370) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 7305649320498383061004) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 11543085061) (lf 990893079265935416) (lf 1220629)) (node (lf 12550824083) (lf 14227898452) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1022418279878557708) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7010555459613533536270) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 837764097616855084) (lf 34636831121423) (lf 34636831121423)) (node (lf 855787295844155546) (lf 1144030862041055262) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384969) (lf 846761398985261082) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 882786896194338836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3178809) (lf 7231862355198526914592) (lf 1220741)) (node (lf 15637881001) (lf 1035951066443415559) (lf 15637881001) (lf 15637881001)) (node (lf 97926681079912863791333380) (lf 8486511179185817124916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1022424880303865918) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828891447050372) (lf 3457383) (lf 846766895268331556) (lf 918828891447050372)) (node (lf 97318524477583) (lf 116560312827956) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 9371954907919625748556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211047) (lf 7305757406889440149516) (lf 7584211047) (lf 7584211047))) (node (node (lf 47830836387863) (lf 13691314252) (lf 8117450202418946539582) (lf 47830836387863)) (node (lf 103916265447589) (lf 15435874404) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 1022418280012775438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 8117540248023215046670) (lf 2023655) (lf 2023655))) (node (node (lf 10805772432) (lf 954858787440328750) (lf 10805772432) (lf 10805772432)) (node (lf 139100906021037) (lf 810742497637990444) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 1022421579755667488) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 6493974572352735019030) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335889) (lf 3260741) (lf 8560081971703559094304) (lf 335889)) (node (lf 12550758539) (lf 1135039055815114759) (lf 12550758539) (lf 12550758539)) (node (lf 98531217821732469624815622) (lf 1135020364117164086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 127558583386192) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2214731791) (lf 3482023) (lf 882796791798988838) (lf 2214731791)) (node (lf 3288719377) (lf 16107044918) (lf 3288719377) (lf 3288719377)) (node (lf 44535523139599) (lf 9371981933915436531796) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 6789077437138304417806) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797333) (lf 15033491552) (lf 8560262136579375169606) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 918829986595848222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788998) (lf 1022413882368851988) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1024123) (lf 7231844334202947633172) (lf 1024123) (lf 1024123))) (node (node (lf 55528894275619) (lf 1008905281503756340) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228243487) (lf 8855401020266358947884) (lf 4228243487) (lf 4228243487)) (node (lf 139103053717709) (lf 1022435873675477028) (lf 139103053717709) (lf 139103053717709)) (node (lf 3227927) (lf 7305658333195195957270) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286727) (lf 3326245) (lf 882787995705966614) (lf 286727)) (node (lf 88859811120682653817520134) (lf 139646903238710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228358201) (lf 8265069182209072152622) (lf 4228358201) (lf 4228358201)) (node (lf 1585320401054597152) (lf 1022425978875985968) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 882793493264105504) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 7896161328929044070458) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 6051252709085342334988) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3383707) (lf 972874282441506864) (lf 1812127763)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 9372081023002843512934) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 7305631307199385174030) (lf 974947) (lf 974947))) (node (node (lf 1270031589404983306) (lf 17046757502) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 94905178115550791936065562) (lf 1144016568389681182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48934106603545) (lf 1022424877619511318) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783935) (lf 8117396136133673811988) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1204363) (lf 3244337) (lf 7010555466210603302938) (lf 1204363)) (node (lf 3825606697) (lf 1080977169192976462) (lf 3825606697) (lf 3825606697)) (node (lf 5570601027) (lf 9371783757939645825076) (lf 5570601027) (lf 5570601027)) (node (lf 1859779) (lf 882808887701962812) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3408225) (lf 6789194542823244169252) (lf 1155085)) (node (lf 34637904994343) (lf 116559910174766) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695947) (lf 8265096220299510841420) (lf 1695947) (lf 1695947)) (node (lf 7315693613) (lf 7231916387398939181068) (lf 7315693613) (lf 7315693613))) (node (node (lf 83418980840614172431630340) (lf 11678048302) (lf 7305766440476973973564) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 139652204838996) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1022424876948422668) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 828740402130911246) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636696838159) (lf 963864887183458348) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094124085) (lf 1135030259721961502) (lf 4094124085) (lf 4094124085)) (node (lf 123709622493337) (lf 1022425977399590938) (lf 123709622493337) (lf 123709622493337)) (node (lf 3514795) (lf 8560280123490093989908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 122887) (lf 3391803) (lf 6789149504627947126816) (lf 122887)) (node (lf 3959808043) (lf 1144037459580928096) (lf 3959808043) (lf 3959808043)) (node (lf 117111747289283) (lf 1144013269855141940) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 1044959920871243838) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81604190059559036492267526) (lf 3228009) (lf 990882084149657636) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 126455917625396) (lf 105015105872015) (lf 105015105872015)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 5534689832924518449166) (lf 8523735143) (lf 8523735143))) (node (node (lf 84022336846697872777953286) (lf 13825531982) (lf 1044939574134571070) (lf 84022336846697872777953286)) (node (lf 846777897163571364) (lf 131956831289446) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311307530389) (lf 1022424877082640398) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781975) (lf 6789077440436839301140) (lf 16577781975) (lf 16577781975))) (node (node (lf 123156108083344) (lf 95666437914670) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198964) (lf 1144008871808253996) (lf 138551150198964) (lf 138551150198964)) (node (lf 68725718556749) (lf 1022435873407041568) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211535) (lf 7231844335302459260950) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598057) (lf 3211591) (lf 7969822190140798730272) (lf 598057)) (node (lf 33538393350157) (lf 12080021534) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 1144037459110920246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 5534662810227242549260) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473613) (lf 3391859) (lf 828759093828583472) (lf 3288473613)) (node (lf 7583703085) (lf 113262180548666) (lf 7583703085) (lf 7583703085)) (node (lf 12322920481182758551566) (lf 9298167937122211463254) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 7305586271203111387150) (lf 1974385) (lf 1974385))) (node (node (lf 5972959257) (lf 1106020) (lf 8560280160873489334360) (lf 5972959257)) (node (lf 1515577) (lf 918833285130780702) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 1022421578950361108) (lf 14564384979) (lf 14564384979)) (node (lf 14020088513050675347548) (lf 8560009907512451268628) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 1080962875541815348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 9371954890327439704108) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089185) (lf 1022418281623388198) (lf 2089185) (lf 2089185)) (node (lf 3162395) (lf 792716003158392854) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 972859988790345750) (lf 548875)) (node (lf 8486285992611741450374) (lf 102263507681338) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228325409) (lf 9298086850338686091310) (lf 4228325409) (lf 4228325409)) (node (lf 15101272225) (lf 1044959919931719728) (lf 15101272225) (lf 15101272225))) (node (node (lf 1812062219) (lf 3178841) (lf 891800692518862880) (lf 1812062219)) (node (lf 130304812884133) (lf 117659287601196) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012101) (lf 8265105217603160948794) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 6936696424625011425292) (lf 1958059) (lf 1958059))) (node (node (lf 12013707411) (lf 3506559) (lf 7010609525898806263864) (lf 12013707411)) (node (lf 3691405347) (lf 123159127523406) (lf 3691405347) (lf 3691405347)) (node (lf 101553901350691461298487312) (lf 1022395190134030348) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 811059) (lf 8560009904213916385294) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 9060515870) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 1008918473160097822) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287332377) (lf 1022435872735952918) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089213) (lf 846758099175309332) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1597587) (lf 3391797) (lf 7969840201240773361690) (lf 1597587)) (node (lf 11879653543) (lf 1135023663256404052) (lf 11879653543) (lf 11879653543)) (node (lf 13624729795) (lf 8265069185507607035956) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 103360737443900) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 34637770743823) (lf 126455514972206) (lf 34637770743823) (lf 34637770743823)) (node (lf 1679437) (lf 963882477154910284) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 6936804511016068513804) (lf 16980517101) (lf 16980517101))) (node (node (lf 117110136283283) (lf 12080701492) (lf 8560145037491505184828) (lf 117110136283283)) (node (lf 93091568025198314593337364) (lf 131955757547606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995624981) (lf 1022438071088152588) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 8117414147233648443406) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 1080958477495304236) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 68723570860085) (lf 1135039055815114782) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810643) (lf 1044959918455324698) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 6789095455934860443670) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3350935) (lf 6789194540624220913696) (lf 1171591)) (node (lf 11745468587) (lf 138547391594596) (lf 11745468587) (lf 11745468587)) (node (lf 954873085387358340) (lf 954865381221548086) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 1022438074846249028) (lf 1908841) (lf 1908841))) (node (node (lf 113811198697611) (lf 3359083) (lf 8560081975002093977638) (lf 113811198697611)) (node (lf 8781442908838841073806) (lf 12482723894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629901) (lf 9371954909019137376334) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735087) (lf 6936642382528994508814) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 14228185172) (lf 972885277557784644) (lf 963853893275631750)) (node (lf 846777897163456660) (lf 139654083887216) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307415701) (lf 1022435872199081998) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577798361) (lf 7969669061156398088212) (lf 16577798361) (lf 16577798361))) (node (node (lf 3422855203) (lf 1144009971790233646) (lf 3422855203) (lf 3422855203)) (node (lf 1564735) (lf 9298077842039919706156) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1022413883442593828) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 8117288050842128351254) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3342663) (lf 7231970441589584003104) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 13825064990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466157489704943750) (lf 1135039055815114806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110232232) (lf 5903624713299868942348) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436219409) (lf 3252619) (lf 7305757426680649449520) (lf 5436219409)) (node (lf 97318524526761) (lf 12483067962) (lf 97318524526761) (lf 97318524526761)) (node (lf 13893165199) (lf 1035951066443448416) (lf 13893165199) (lf 13893165199)) (node (lf 13577312605488510992432) (lf 5903651735997144842254) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 15436144742) (lf 10805780631) (lf 10805780631)) (node (lf 3825655833) (lf 112155286749214) (lf 3825655833) (lf 3825655833)) (node (lf 14564384919) (lf 1022435872601735188) (lf 14564384919) (lf 14564384919)) (node (lf 114852565098911132447113276) (lf 7231862348601457147924) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413499043) (lf 102263641554998) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705567) (lf 9297969756748374245422) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089175) (lf 1022424878693253158) (lf 2089175) (lf 2089175)) (node (lf 3490079) (lf 7969822184643240591382) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 6936696432321592819738) (lf 1138821)) (node (lf 1384489) (lf 954875276826345479) (lf 1384489) (lf 1384489)) (node (lf 4094042145) (lf 9298167915131978907694) (lf 4094042145) (lf 4094042145)) (node (lf 15101304993) (lf 1022424879901212728) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476770955) (lf 3293529) (lf 990879885126402080) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 131952938975276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 8855446063959214129210) (lf 5302231115) (lf 5302231115)) (node (lf 1071986468854513834) (lf 720652911562194956) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 14161207443) (lf 245765) (lf 855785089639366712) (lf 14161207443)) (node (lf 12550840499) (lf 138552290541646) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1022405085738827788) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 6789149494732342476814) (lf 2023635) (lf 2023635))) (node (node (lf 18144022454287) (lf 139646903238686) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911211163) (lf 1008922871206674462) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691792317210304249880) (lf 1022407285701640218) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072801) (lf 7231979442191768993812) (lf 2072801) (lf 2072801)))) (node (node (node (lf 172037) (lf 3359031) (lf 6493992592248802672672) (lf 172037)) (node (lf 12416524453) (lf 1080981567239487574) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 8855392017465150701620) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 990895278759051324) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 3506533) (lf 828752496758816804) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 12080037940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 1008918473428697164) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 828739302619283468) (lf 16980484269) (lf 16980484269))) (node (node (lf 7822230218758660702340) (lf 1105974) (lf 990895278289190972) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 126458870415456) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 1022401787338113038) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986798679) (lf 882783597659455502) (lf 7986798679) (lf 7986798679))) (node (node (lf 6509830175) (lf 95666437537838) (lf 6509830175) (lf 6509830175)) (node (lf 8389107757) (lf 9297942734051098345516) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 1022418281220735008) (lf 1728715) (lf 1728715)) (node (lf 3326217) (lf 693636811356061718) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204807) (lf 3547567) (lf 7305703374689027883040) (lf 204807)) (node (lf 11745452195) (lf 1135033558995271782) (lf 11745452195) (lf 11745452195)) (node (lf 47834057990211) (lf 927853678659469366) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243913) (lf 1022438074980466758) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 927837190414786694) (lf 3375473) (lf 8560118003799113007142) (lf 927837190414786694)) (node (lf 1450033) (lf 14362001462) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464460) (lf 9372026966613175435342) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194319) (lf 5682272792713718054926) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910037) (lf 14362402902) (lf 8560280149878373056580) (lf 1677910037)) (node (lf 30239992635415) (lf 963864884028997662) (lf 30239992635415) (lf 30239992635415)) (node (lf 972894631594852500) (lf 1022401787740766228) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1908921) (lf 6493974571253223391252) (lf 1908921) (lf 1908921))) (node (node (lf 12013854883) (lf 837768495663366196) (lf 12013854883) (lf 12013854883)) (node (lf 8523341883) (lf 9371873825534146887724) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1022421580024102948) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 8117306065240637866006) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3408207) (lf 8117414157129253093408) (lf 1384581)) (node (lf 103915728511147) (lf 819230) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973286983) (lf 7896125300132025040954) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 5903633720499123699724) (lf 892971) (lf 892971))) (node (node (lf 10805715085) (lf 3375485) (lf 7305766433879904206896) (lf 10805715085)) (node (lf 132503030849681) (lf 139650460008506) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843434573) (lf 9298194964217533874272) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194289) (lf 7231817309306648477710) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393365) (lf 16107233392) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 918836583665713182) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 1022405086409916438) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104060407996) (lf 6789194534027151147028) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 810740302977712260) (lf 117656670355510) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216607263) (lf 1144009971319881774) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843297) (lf 1022435873809694758) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7305757412386998288406) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 7969849206241004863510) (lf 548869)) (node (lf 56628540203047) (lf 131950321729590) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650796044462) (lf 8265060175009817395246) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401323098192) (lf 1022420481317765168) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1384601) (lf 3244369) (lf 7969849211738563002400) (lf 1384601)) (node (lf 103915728511141) (lf 95669054717996) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 8265069188806141919290) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 7305586270103599759372) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 3506557) (lf 8117450194722365145136) (lf 1543675923)) (node (lf 1080961229026328720) (lf 13691027532) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 1144040757645852772) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 6936696425724523053070) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 17046683653) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 102261292744734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 846759199962005526) (lf 1777753) (lf 1777753)) (node (lf 1720444884832075838) (lf 7010591491709087449108) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1204359) (lf 3457327) (lf 7969714100451206758426) (lf 1204359)) (node (lf 3288670245) (lf 1135019265209892940) (lf 3288670245) (lf 3288670245)) (node (lf 1441185969377509408) (lf 7527109350565335220276) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 811075) (lf 1044959920468590648) (lf 811075) (lf 811075))) (node (node (lf 11476885643) (lf 3342685) (lf 6789149506826970382372) (lf 11476885643)) (node (lf 1433647) (lf 102266258800686) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 9372026955618059157562) (lf 1679563) (lf 1679563)) (node (lf 7584194605) (lf 738667310071709708) (lf 7584194605) (lf 7584194605))) (node (node (lf 46732801155093) (lf 11543814188) (lf 1044936275599687736) (lf 46732801155093)) (node (lf 837768498751226002) (lf 126458065109076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14295916691) (lf 846753702403866636) (lf 14295916691) (lf 14295916691)) (node (lf 135255098540210) (lf 792711605111881742) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 17044242358287) (lf 918828890909671468) (lf 17044242358287) (lf 17044242358287)) (node (lf 846779546229620890) (lf 1008923970718318622) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564384921) (lf 1022420479841370138) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 8560172037099036901396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1351813) (lf 3277113) (lf 7305649331493499338784) (lf 1351813)) (node (lf 1400875) (lf 1080987063388209159) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 8855446060660679245876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 124807321092158) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918828891648401540) (lf 3539303) (lf 8560136017098110894116) (lf 918828891648401540)) (node (lf 105015240155279) (lf 117659824472116) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 1135019264605716556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523751535) (lf 7969840193544191967244) (lf 8523751535) (lf 8523751535))) (node (node (lf 47832447000599) (lf 13825064965) (lf 891817185193279550) (lf 47832447000599)) (node (lf 103916265447573) (lf 16107044964) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 846754801915494414) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023639) (lf 5682272796012252938260) (lf 2023639) (lf 2023639))) (node (node (lf 123156108083344) (lf 963865986695086126) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100905971885) (lf 9297969755648862617644) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555767885) (lf 1022424878290599968) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293453) (lf 6789122477532624715798) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598033) (lf 3293509) (lf 6936804522011184791584) (lf 598033)) (node (lf 6862972516324592599178) (lf 1144046255204073479) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217821735768226848774) (lf 1144030862041055286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282160193960348811304) (lf 1022438076188426328) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3288473615) (lf 3506545) (lf 6936804530807277813808) (lf 3288473615)) (node (lf 7583703087) (lf 16912449590) (lf 7583703087) (lf 7583703087)) (node (lf 44535523106831) (lf 9298239993616737894484) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 6936651389728249266190) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 819205) (lf 990910671452045392) (lf 3825410069)) (node (lf 93696104703966975552176150) (lf 1008901980485435422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713788950) (lf 1022418280415428628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1040507) (lf 720657309608706068) (lf 1040507) (lf 1040507))) (node (node (lf 55528357437477) (lf 98964972798004) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 1135030266232471756) (lf 1022438072698765348) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3277079) (lf 747680006884605974) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 891795194960723990) (lf 548871)) (node (lf 88859811120685952352403462) (lf 139647037456438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228358193) (lf 927837187461464110) (lf 4228358193) (lf 4228358193)) (node (lf 1843421) (lf 124806381568048) (lf 1843421) (lf 1843421))) (node (node (lf 1138699) (lf 3375445) (lf 7969876233336327274528) (lf 1138699)) (node (lf 130304812916909) (lf 112161729380396) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270279) (lf 8855392020763685584954) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 6125039685380314759180) (lf 1941675) (lf 1941675))) (node (node (lf 5570256915) (lf 3408255) (lf 990888681219424304) (lf 5570256915)) (node (lf 3691421747) (lf 139651667968076) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298487368) (lf 9372081028500401651824) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 974931) (lf 720654011073822734) (lf 974931) (lf 974931))) (node (node (lf 1270046982769172498) (lf 95666571690014) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 94905178124557991190806554) (lf 927853678659469342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287348809) (lf 1022425977131155478) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089199) (lf 8560117993903508357140) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1335435) (lf 3309873) (lf 828746999200677914) (lf 1335435)) (node (lf 7046832169) (lf 1135020364721520718) (lf 7046832169) (lf 7046832169)) (node (lf 13356277955) (lf 7600977391653600460852) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1022424880169648188) (lf 1859747) (lf 1859747))) (node (node (lf 42334217707533) (lf 3473761) (lf 6936768495413189017636) (lf 42334217707533)) (node (lf 26941189316623) (lf 117659421818926) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893197963) (lf 8855392030659290234956) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 792710505600253964) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182981059645284720644) (lf 12080021509) (lf 855787288662622268) (lf 10182981059645284720644)) (node (lf 31339638464533) (lf 123159664394326) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 1022425976460066828) (lf 1728707) (lf 1728707)) (node (lf 7852564565) (lf 8560117990604973473806) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551816850933027127318) (lf 1008900883457245228) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4094124077) (lf 1144037459110920222) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 124804905173018) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3440955) (lf 6936723457217891975200) (lf 188423)) (node (lf 3959775267) (lf 1144037459715145824) (lf 3959775267) (lf 3959775267)) (node (lf 117111747322053) (lf 9371981916323250487348) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 1022425980218163268) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370651179753903570950) (lf 3260777) (lf 8560280132286187012132) (lf 81605370651179753903570950)) (node (lf 131403384938639) (lf 131953475846196) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793849485) (lf 9298113889528636407886) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 5682263785514463297550) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517438318590189256710) (lf 14227767301) (lf 8117540274411494113342) (lf 84023517438318590189256710)) (node (lf 846777897163571348) (lf 138553901154406) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 117112149942421) (lf 1022425976594284558) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023657) (lf 6936651393026784149524) (lf 2023657) (lf 2023657))) (node (node (lf 123156108083344) (lf 1035923580733145134) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150198956) (lf 8264979109117012951084) (lf 138551150198956) (lf 138551150198956)) (node (lf 1567305453124878412) (lf 1022438072430329888) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 3244303) (lf 7305631311597431685142) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869320014184452) (lf 3227975) (lf 8117396142730743578656) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 442398) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 131948912345142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 5903597691702104670220) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435957261) (lf 3424627) (lf 7969822198936891752496) (lf 5435957261)) (node (lf 7583703081) (lf 116560715481146) (lf 7583703081) (lf 7583703081)) (node (lf 12322920480632667160590) (lf 1080981565830103126) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129722695761) (lf 675618014800035854) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5973155865) (lf 15435874309) (lf 5973155865) (lf 5973155865)) (node (lf 3825655861) (lf 1008905279020367902) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1022424877485293588) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 6789140490831622602772) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274414891845003001860) (lf 1135006071070359604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 1144008871808630828) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101255887) (lf 846767996055027750) (lf 15101255887) (lf 15101255887)) (node (lf 3244315) (lf 6936804516513626652694) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 990874387568263190) (lf 286739)) (node (lf 1035920284480454790) (lf 1080966174076698682) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228259873) (lf 9298113871936450363438) (lf 4228259873) (lf 4228259873)) (node (lf 1843361) (lf 846777891659677752) (lf 1843361) (lf 1843361))) (node (node (lf 2885902347) (lf 3211609) (lf 8117459193125526880288) (lf 2885902347)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 9371909862027747311674) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 7010483400919983849484) (lf 1859787) (lf 1859787))) (node (node (lf 14161191059) (lf 3539327) (lf 7305757431078695960632) (lf 14161191059)) (node (lf 3691405331) (lf 13825245262) (lf 3691405331) (lf 3691405331)) (node (lf 101553901350691461298454544) (lf 1022398488668962828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 679987) (lf 6789140487533087719438) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 131948911771655) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 1135019264605519902) (lf 103916399648923) (lf 103916399648923)) (node (lf 103971162662587912732344344) (lf 1022438071759241238) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089201) (lf 7969840197942238478356) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1597603) (lf 3424565) (lf 855768596964950042) (lf 1597603)) (node (lf 12416524455) (lf 1144030862511161428) (lf 12416524455) (lf 12416524455)) (node (lf 14161600707) (lf 8486430114392524308532) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 124807186874428) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 7010591500505180471332) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 131953073193006) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921869) (lf 8486466156383682871372) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 7010591487311040937996) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136316053) (lf 442373) (lf 7969876248729490063420) (lf 117110136316053)) (node (lf 93091568025196665124454420) (lf 138552827412566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 1044959917515800588) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 855761999895183374) (lf 8523800679) (lf 8523800679))) (node (node (lf 1318945) (lf 1135001673023848492) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 1144046255204073502) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810635) (lf 1022407286104293408) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 6936669408524805292054) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3375425) (lf 6936768493214165762080) (lf 1237127)) (node (lf 11611234467) (lf 139646903238756) (lf 11611234467) (lf 11611234467)) (node (lf 954875284410613892) (lf 963872580610506806) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243941) (lf 1044959921273897028) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 783705509597364358) (lf 3391851) (lf 6936804525309719674918) (lf 783705509597364358)) (node (lf 8781505959783715651726) (lf 13690830902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472097464516) (lf 1080977167783592014) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 7010429358823966933006) (lf 7449731119) (lf 7449731119))) (node (node (lf 117657945956486) (lf 14362001413) (lf 990899676335702084) (lf 117657945956486)) (node (lf 34638441930791) (lf 139654889193596) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 1022438071222370318) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798329) (lf 8559964871516177481748) (lf 16577798329) (lf 16577798329))) (node (node (lf 2886000675) (lf 1144009971924451374) (lf 2886000675) (lf 2886000675)) (node (lf 4228341815) (lf 9371864818334892130348) (lf 4228341815) (lf 4228341815)) (node (lf 16980386013) (lf 1022418281489170468) (lf 16980386013) (lf 16980386013)) (node (lf 3195157) (lf 8560009908611962896406) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3457357) (lf 7305757417884556427296) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 14227767326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 1144052852273938486) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 6051198665889813790732) (lf 909421) (lf 909421))) (node (node (lf 9731956877) (lf 3449251) (lf 846773492338098224) (lf 9731956877)) (node (lf 97318524526737) (lf 126456320278586) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714383) (lf 1080987063388242016) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510795824) (lf 6493947546356924235790) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 16107044869) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 116553870131230) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 1022438071625023508) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980484317) (lf 738671708118220820) (lf 16980484317) (lf 16980484317))) (node (node (lf 99517413531813) (lf 112159112134710) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638307647519) (lf 9371756733043346669614) (lf 34638307647519) (lf 34638307647519)) (node (lf 2089167) (lf 1022425978204897318) (lf 2089167) (lf 2089167)) (node (lf 3522847) (lf 8117396137233185439766) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 7010483408616565243930) (lf 1204357)) (node (lf 2751782949) (lf 1008918475643289676) (lf 2751782949) (lf 2751782949)) (node (lf 3825606689) (lf 9371954891426951331886) (lf 3825606689) (lf 3825606689)) (node (lf 15101272225) (lf 1022425979412856888) (lf 15101272225) (lf 15101272225))) (node (node (lf 13624254603) (lf 3342681) (lf 1044923081460154400) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 138550008840236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214723) (lf 9298167921729048674362) (lf 5302214723) (lf 5302214723)) (node (lf 1941613) (lf 7969714092754625363980) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 1089566) (lf 8560145035292481929272) (lf 12013756563)) (node (lf 12148170915) (lf 139651802185806) (lf 12148170915) (lf 12148170915)) (node (lf 5704933443) (lf 1022407284762116108) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 6936723447322287325198) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121435) (lf 139647037456414) (lf 34636831121435) (lf 34636831121435)) (node (lf 102816351084699) (lf 116554944118814) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509781) (lf 1022408385213284378) (lf 123709622509781) (lf 123709622509781)) (node (lf 1974497) (lf 855765298430066708) (lf 1974497) (lf 1974497)))) (node (node (node (lf 303109) (lf 3408183) (lf 6789140497428692369440) (lf 303109)) (node (lf 15637749925) (lf 1135024762768031830) (lf 15637749925) (lf 15637749925)) (node (lf 46734412128323) (lf 9298113875234985246772) (lf 46734412128323) (lf 46734412128323)) (node (lf 65427989127207) (lf 1022438074309378108) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 774698310208405636) (lf 3359079) (lf 8117396144929766834212) (lf 774698310208405636)) (node (lf 105015240155307) (lf 102266661453876) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132727140365) (lf 8486511192379956658252) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 8117396131735627300876) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087049461892) (lf 12483338298) (lf 8117540273311982485564) (lf 954862087049461892)) (node (lf 103915996995749) (lf 131956428636256) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972254741) (lf 1022405085873045518) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 891790796914212878) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830169) (lf 837765197128482862) (lf 6509830169) (lf 6509830169)) (node (lf 68723570810925) (lf 9371729710346070769708) (lf 68723570810925) (lf 68723570810925)) (node (lf 1728667) (lf 846764697520144416) (lf 1728667) (lf 1728667)) (node (lf 3178765) (lf 7969687076654419230742) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335879) (lf 3178821) (lf 792721500716531744) (lf 335879)) (node (lf 12550791339) (lf 1144040758115811430) (lf 12550791339) (lf 12550791339)) (node (lf 56630687948871) (lf 1135019264605519926) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243881) (lf 1044959921408114758) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 927837190347636870) (lf 3408241) (lf 7010609516003201613862) (lf 927837190347636870)) (node (lf 3288719405) (lf 15033172022) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 8855446078252865290324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 5903633721598635327502) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797335) (lf 15033171973) (lf 972886377069412422) (lf 2214797335)) (node (lf 34638307581975) (lf 1008900880973791262) (lf 34638307581975) (lf 34638307581975)) (node (lf 990909030104334484) (lf 1022405086275698708) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1777849) (lf 6789122476433113088020) (lf 1777849) (lf 1777849))) (node (node (lf 12013887651) (lf 918833288956182580) (lf 12013887651) (lf 12013887651)) (node (lf 4228309039) (lf 7896161321232462676012) (lf 4228309039) (lf 4228309039)) (node (lf 123709890928845) (lf 1022424878559035428) (lf 123709890928845) (lf 123709890928845)) (node (lf 3326229) (lf 8560027923010472411158) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3457359) (lf 8560136014899087638560) (lf 1646725)) (node (lf 97318390292621) (lf 15435874334) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028807) (lf 8265060181606887161914) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 6051207673089068548108) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 3391869) (lf 855780691592855600) (lf 11879456909)) (node (lf 132503030833321) (lf 113263388508236) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412361) (lf 9371981940512506298464) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177905) (lf 693632413309550606) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877013) (lf 16912449541) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 927843783054671902) (lf 101716906541208) (lf 101716906541208)) (node (lf 16577650887) (lf 1022407285433204758) (lf 16577650887) (lf 16577650887)) (node (lf 2089087) (lf 6936768486617095995412) (lf 2089087) (lf 2089087))) (node (node (lf 810742502000967812) (lf 123154228576310) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551866543) (lf 8264979110216524578862) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555800657) (lf 1022438072832983078) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277089) (lf 7969840199041750106134) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 8117423158830949711894) (lf 90119)) (node (lf 88858040197222780681601030) (lf 138547391594550) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17047216302) (lf 9298077843139431333934) (lf 17047216302) (lf 17047216302)) (node (lf 1585320401323098144) (lf 1022421580829409328) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 1646745) (lf 3260753) (lf 8117423164328507850784) (lf 1646745)) (node (lf 97318390243469) (lf 98967589650476) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 8855364999165921312826) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 675616915288408076) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 3539325) (lf 891809488611885104) (lf 1812111379)) (node (lf 1080961229026295952) (lf 126457528238156) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843418129) (lf 1144052852273938532) (lf 62127843418129) (lf 62127843418129)) (node (lf 958547) (lf 7010483402019495477262) (lf 958547) (lf 958547))) (node (node (lf 32437673615379) (lf 17046741118) (lf 32437673615379) (lf 32437673615379)) (node (lf 94905178124558541550665754) (lf 1080966172666970142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287348821) (lf 1022420479572934678) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 7231952420594004721684) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335431) (lf 3506479) (lf 8117288053041151606810) (lf 1335431)) (node (lf 3825541157) (lf 1008919575154917454) (lf 3825541157) (lf 3825541157)) (node (lf 4765294659) (lf 7822257255745224917044) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 855787289937690684) (lf 811043) (lf 811043))) (node (node (lf 13624369291) (lf 3318163) (lf 747687703466000420) (lf 13624369291)) (node (lf 26941189349415) (lf 112161863598126) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 9372080998813587701818) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 7969732107153134878732) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182836929063844724740) (lf 11543830572) (lf 8560280143281303289912) (lf 10182836929063844724740)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 1022420478901846028) (lf 1761491) (lf 1761491)) (node (lf 8389566565) (lf 7969786151448175050766) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870935) (lf 927836090164428844) (lf 34636696870935) (lf 34636696870935)) (node (lf 855786745484361882) (lf 1080981565829988382) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622493385) (lf 1022421579353014298) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293443) (lf 990873288056635412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1613957) (lf 3309881) (lf 738678305187987488) (lf 1613957)) (node (lf 3154485291) (lf 1135030260460388448) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943860034904068) (lf 9298167918430513791028) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108608413863) (lf 1022435875420307518) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3178857) (lf 855774094523088932) (lf 1171471)) (node (lf 131404458762415) (lf 123157382692916) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947084) (lf 9371981929517390020684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 855760900383555596) (lf 7584211023) (lf 7584211023))) (node (node (lf 30238650327059) (lf 13825515598) (lf 972881979022901310) (lf 30238650327059)) (node (lf 101716973625493) (lf 16912449636) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237843) (lf 1022420479036063758) (lf 121510599237843) (lf 121510599237843)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 15033704600) (lf 1008901982968873006) (lf 15033704600) (lf 15033704600)) (node (lf 103916332548268) (lf 918828887084285996) (lf 103916332548268) (lf 103916332548268)) (node (lf 68725987057749) (lf 1022425977802244128) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326221) (lf 6936696430122569564182) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335897) (lf 3342661) (lf 7010591498306157215776) (lf 335897)) (node (lf 1417261) (lf 11543085086) (lf 1417261) (lf 1417261)) (node (lf 127007486173379) (lf 1035945568885194806) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282160193960214593576) (lf 1044959922616074328) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 5435957263) (lf 3539313) (lf 7010591507102250238000) (lf 5435957263)) (node (lf 3288703017) (lf 17046683702) (lf 3288703017) (lf 3288703017)) (node (lf 12322920481182758551622) (lf 9372026969911710318676) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040714415) (lf 7010438366023221690382) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893717) (lf 1089636) (lf 1044953867785797712) (lf 5972893717)) (node (lf 93696104730989123407757334) (lf 1080959575597105182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713690646) (lf 846758100450377748) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1007675) (lf 7969714097152671875092) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 98965107015732) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 8855446056262632734764) (lf 8523341855) (lf 8523341855)) (node (lf 1843415) (lf 1044959919126413348) (lf 1843415) (lf 1843415)) (node (lf 3293463) (lf 6936768487716607623190) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 7969885235038023893014) (lf 155659)) (node (lf 127005338427555) (lf 918836587491065914) (lf 127005338427555) (lf 127005338427555)) (node (lf 4228358177) (lf 8486430111093989425198) (lf 4228358177) (lf 4228358177)) (node (lf 15101304993) (lf 1022435874480783408) (lf 15101304993) (lf 15101304993))) (node (node (lf 1006739467) (lf 3424597) (lf 8117450185926272122912) (lf 1006739467)) (node (lf 130304007577741) (lf 113261241024556) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 9298113878533520130106) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 6493974566855176880140) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 3441023) (lf 1044931877553176624) (lf 10134659219)) (node (lf 3959857203) (lf 116562057658446) (lf 3959857203) (lf 3959857203)) (node (lf 101553310987325458780586000) (lf 124805308178464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 7969714093854136991758) (lf 974899) (lf 974899))) (node (node (lf 1270046982769172490) (lf 3624124421) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 105016045559987) (lf 954875276826345502) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287348761) (lf 82470016516118) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114718399) (lf 7010609506107596963860) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597579) (lf 3326257) (lf 7010609509406131847194) (lf 1597579)) (node (lf 7046897705) (lf 116557158842452) (lf 7046897705) (lf 7046897705)) (node (lf 13624713411) (lf 8265060178308352278580) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 891816086956720188) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 7010555471708161441828) (lf 9887652990688889487364)) (node (lf 61026184060967) (lf 123156980039726) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663171) (lf 9298113888429124780108) (lf 1663171) (lf 1663171)) (node (lf 8389500973) (lf 7969786150348663422988) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190675) (lf 12080685108) (lf 7969849227131725791292) (lf 99516071190675)) (node (lf 33538661720085) (lf 14362116182) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 124803965648908) (lf 1728659) (lf 1728659)) (node (lf 7852564533) (lf 7010609502809062080526) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551816850933027127310) (lf 94566926286892) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8389107771) (lf 138546787418142) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 1022435873004388378) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 6051225692985136201750) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3473723) (lf 7010510433512864399392) (lf 319495)) (node (lf 3959775243) (lf 126452763508836) (lf 3959775243) (lf 3959775243)) (node (lf 7822338331541218279556) (lf 9372080995515052818484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076843046387410583718) (lf 124807723745348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723237347941498886) (lf 3309929) (lf 6789194543922755797030) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 138550545711156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 8486511193479468286030) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 5903624714399380570126) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 14228168788) (lf 891820483728162884) (lf 84023517546404981246148614)) (node (lf 828761849185206420) (lf 139653412798566) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510599237829) (lf 78071970005006) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023641) (lf 7010438369321756573716) (lf 2023641) (lf 2023641))) (node (node (lf 2617548835) (lf 1080959577006932014) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 9371783753541599313964) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12839492374438441812044) (lf 1044959918857977888) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 3260687) (lf 720658409120333846) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3260743) (lf 8560118000500578123808) (lf 1187975)) (node (lf 90671650296583557193433100) (lf 12482723870) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 139646433263670) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 6936615359831718608908) (lf 16175145161) (lf 16175145161))) (node (node (lf 3288604689) (lf 3473779) (lf 8560118009296671146032) (lf 3288604689)) (node (lf 7583703057) (lf 117660227125306) (lf 7583703057) (lf 7583703057)) (node (lf 13893198023) (lf 8855473100950141190230) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 7969669057857863204878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84628054252200188107210772) (lf 15436128358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772813353) (lf 1144013269854748702) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384967) (lf 1022425976996937748) (lf 14564384967) (lf 14564384967)) (node (lf 14020088513050675216444) (lf 6936714443421567451156) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274414894044227608580) (lf 1144013270325116980) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 34638576082975) (lf 9371981911925203976236) (lf 34638576082975) (lf 34638576082975)) (node (lf 17114603727) (lf 1022420480646676518) (lf 17114603727) (lf 17114603727)) (node (lf 3277083) (lf 7010591492808599076886) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 6493974574551758274586) (lf 548883)) (node (lf 1035923583082487942) (lf 1135009369605242938) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4094107697) (lf 9371900848231422787630) (lf 4094107697) (lf 4094107697)) (node (lf 15101305049) (lf 1022420481854636088) (lf 15101305049) (lf 15101305049))) (node (node (lf 9597722763) (lf 3227993) (lf 8560181050895361425440) (lf 9597722763)) (node (lf 130304812884109) (lf 11543543852) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296258756) (lf 1008908577824047162) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1859755) (lf 7231844329804901122060) (lf 1859755) (lf 1859755))) (node (node (lf 10403111059) (lf 1105925) (lf 846777890384609336) (lf 10403111059)) (node (lf 3959840803) (lf 126457662455886) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461164236816) (lf 1022399588180606988) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111830139851395718072385586) (lf 738668409583337486) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102264984453258) (lf 138547391594526) (lf 102264984453258) (lf 102264984453258)) (node (lf 103916399583387) (lf 1008919572671741982) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691760790363645214744) (lf 1044959918186889238) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089185) (lf 8117414150532183326740) (lf 2089185) (lf 2089185)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 7969849208440028119066) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1144030862645379156) (lf 15637749927) (lf 15637749927)) (node (lf 14161633475) (lf 8855364995867386429492) (lf 14161633475) (lf 14161633475)) (node (lf 107598382910851810972958756) (lf 972880880249536572) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 112709673787531) (lf 3424613) (lf 7231952429390097743908) (lf 112709673787531)) (node (lf 91277957943850287122169894) (lf 138550143057966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 42336231399437) (lf 8855401037858544992332) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 7231952416195958210572) (lf 16175177901) (lf 16175177901))) (node (node (lf 810731505810817156) (lf 1089590) (lf 8117450201319434911804) (lf 810731505810817156)) (node (lf 103916265447603) (lf 139652339056726) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133264076869) (lf 1022398488803180558) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800663) (lf 7969849201842958352398) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846489) (lf 1144008872412823596) (lf 2214846489) (lf 2214846489)) (node (lf 4094074925) (lf 1144052852273938462) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 1022408385615937568) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 7010456384819777716246) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3408193) (lf 7010555469509138186272) (lf 1368199)) (node (lf 12550774955) (lf 139647037456484) (lf 12550774955) (lf 12550774955)) (node (lf 954875284611965060) (lf 1135009369000722486) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731273498697) (lf 124807857963078) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 927820697673220230) (lf 3457387) (lf 7231952430489609371686) (lf 927820697673220230)) (node (lf 8781505959783715618958) (lf 13825065014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990904631520952460) (lf 8855473096552094679118) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 666610815545278478) (lf 16175194343) (lf 16175194343))) (node (node (lf 117657878806662) (lf 14362386518) (lf 1044942872669454404) (lf 117657878806662)) (node (lf 34638441930775) (lf 918828887084204062) (lf 34638441930775) (lf 34638441930775)) (node (lf 990910679573217476) (lf 1044959917650018318) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577667257) (lf 5903651739295679725588) (lf 16577667257) (lf 16577667257))) (node (node (lf 11208532131) (lf 98964972421172) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 7896134299634698403884) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 846766896543399972) (lf 14832804045) (lf 14832804045)) (node (lf 3227925) (lf 6789140491931134230550) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3490125) (lf 846764696245076000) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 14362001438) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 4899528773) (lf 7600977394952135344186) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 666609716033650700) (lf 893027) (lf 893027))) (node (node (lf 10805715087) (lf 3187075) (lf 8560136023695180660784) (lf 10805715087)) (node (lf 132503030849709) (lf 131953878499386) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071970524325265550) (lf 1135030259721994336) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488242360368) (lf 6789095451536813932558) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563877015) (lf 16107217008) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 123151745204254) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804250415255) (lf 1044959918052671508) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980484285) (lf 8560027921910960783380) (lf 16980484285) (lf 16980484285))) (node (node (lf 6641602578041397330052) (lf 113258623778870) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216672815) (lf 837765192095285294) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114521807) (lf 91266109538342) (lf 17114521807) (lf 17114521807)) (node (lf 3178785) (lf 8560117995003019984918) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 7231844337501482516506) (lf 1335429)) (node (lf 3288670247) (lf 1008918475777507404) (lf 3288670247) (lf 3288670247)) (node (lf 1441185969646010416) (lf 1144009971320258606) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859683) (lf 124806918438968) (lf 1859683) (lf 1859683))) (node (node (lf 10403045515) (lf 3195229) (lf 8117540257918819696672) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214667) (lf 9371954898024021098554) (lf 5302214667) (lf 5302214667)) (node (lf 7584194661) (lf 8117288045344570212364) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 245767) (lf 882806687403638840) (lf 14161240211)) (node (lf 12148170899) (lf 117661971955796) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1022408384273760268) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 747675608838094862) (lf 1859795) (lf 1859795))) (node (node (lf 18144022421519) (lf 783720902088310828) (lf 18144022421519) (lf 18144022421519)) (node (lf 855787295844221098) (lf 1080980466318344222) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564384981) (lf 1022413882771505178) (lf 14564384981) (lf 14564384981)) (node (lf 139654890127584) (lf 7969849205141493235732) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 565253) (lf 3424567) (lf 6936714450018637217824) (lf 565253)) (node (lf 12416589993) (lf 123152013983751) (lf 12416589993) (lf 12416589993)) (node (lf 55531042086981) (lf 9371900851529957670964) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1044938474623098940) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918813498284261508) (lf 3408231) (lf 8560118002699601379364) (lf 918813498284261508)) (node (lf 97318524510351) (lf 112162266251316) (lf 97318524510351) (lf 97318524510351)) (node (lf 59929625468997) (lf 8855446073854818779212) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399170220) (lf 8560117989505461846028) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 954862087250813060) (lf 12483354682) (lf 882809985938522174) (lf 954862087250813060)) (node (lf 103915996995733) (lf 138553498501216) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995510293) (lf 1022407284896333838) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 972855590743834638) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830161) (lf 918829990421299246) (lf 6509830161) (lf 6509830161)) (node (lf 103916399665325) (lf 6862999537914772619308) (lf 103916399665325) (lf 103916399665325)) (node (lf 1663131) (lf 1022420480244023328) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 8117261029244364079126) (lf 3195149) (lf 3195149)))) (node (node (node (lf 204805) (lf 3195205) (lf 7969786161343779700768) (lf 204805)) (node (lf 11745452171) (lf 1144040758250029158) (lf 11745452171) (lf 11745452171)) (node (lf 98530627489893313900199942) (lf 1144026463994478646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 124809065988176) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187857) (lf 3441009) (lf 8560136018197622521894) (lf 1187857)) (node (lf 62125695688749) (lf 819254) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097415308) (lf 9371954912317672259668) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718439) (lf 6051207674188580175886) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410071) (lf 15033475168) (lf 990900775847329862) (lf 3825410071)) (node (lf 93694038668630720082395158) (lf 1144008871808172062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1022407285298987028) (lf 1761367) (lf 1761367)) (node (lf 15638143161) (lf 6936696429023057936404) (lf 15638143161) (lf 15638143161))) (node (node (lf 8338730055520019054755) (lf 927840488345157684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228309023) (lf 9371900847131911159852) (lf 4228309023) (lf 4228309023)) (node (lf 139103322218709) (lf 1022425978070679588) (lf 139103322218709) (lf 139103322218709)) (node (lf 3162391) (lf 6789149499130388987926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3490127) (lf 7231979448788838760480) (lf 1253521)) (node (lf 103915460059301) (lf 16107044894) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436416069) (lf 8855355991966666555450) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 6789077436038792790028) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3416479) (lf 8117423173124600873008) (lf 11879587985)) (node (lf 132503030833297) (lf 116561923440716) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843434569) (lf 9372026976508780085344) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175145137) (lf 8117261024846317568014) (lf 16175145137) (lf 16175145137))) (node (node (lf 12416458905) (lf 16912523388) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 954865381221548062) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 1022408384944848918) (lf 14430036119) (lf 14430036119)) (node (lf 1720444884832141422) (lf 7010555462912068419604) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 810742502202318980) (lf 123154362794038) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819316910) (lf 8855274920576303972398) (lf 12819316910) (lf 12819316910)) (node (lf 53332555800609) (lf 1044959919260631078) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326241) (lf 8117414151631694954518) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 8560145016600784257046) (lf 155655)) (node (lf 88859811084653856798556166) (lf 139646432886789) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650796044462) (lf 9371864819434403758126) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401323032608) (lf 1022424879364341808) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 1646761) (lf 3293521) (lf 8560145022098342395936) (lf 1646761)) (node (lf 130304007577765) (lf 11543167020) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 9298086856935755857978) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 5903651734897633214476) (lf 1941731) (lf 1941731))) (node (node (lf 5570207763) (lf 3359103) (lf 7969885249331675054128) (lf 5570207763)) (node (lf 1080961228892078224) (lf 131955086458956) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192777) (lf 9372026979807314968678) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 7231844330904412749838) (lf 958515) (lf 958515))) (node (node (lf 32437673615371) (lf 17046683655) (lf 32437673615371) (lf 32437673615371)) (node (lf 94905178124558541550600218) (lf 1135009369000722462) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106603593) (lf 1022421579084578838) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089207) (lf 828743700665794580) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1597575) (lf 3211569) (lf 6936768489915630878746) (lf 1597575)) (node (lf 7046766629) (lf 1008919575289135182) (lf 7046766629) (lf 7046766629)) (node (lf 5033730115) (lf 837768493448773684) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 1022421581634715708) (lf 1892579) (lf 1892579))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 8560036937906308562980) (lf 7453250302387237781643)) (node (lf 26941189349391) (lf 113261375242286) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893198019) (lf 9298086866831360507980) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 8560027917512914272268) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981044251920580612) (lf 11678031918) (lf 7231979464182001549372) (lf 10182981044251920580612)) (node (lf 33538930286629) (lf 138552693194836) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1022421578413490188) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 7010591488410552565774) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870927) (lf 954857687928700972) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 1144031961552699422) (lf 1548349) (lf 1548349)) (node (lf 15101272277) (lf 1022424877887946778) (lf 15101272277) (lf 15101272277)) (node (lf 3416479) (lf 8560262109091584475156) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3359035) (lf 8560027928508030550048) (lf 1105927)) (node (lf 3959791659) (lf 1144037459110920197) (lf 3959791659) (lf 3959791659)) (node (lf 112713432342723) (lf 1080962874132430900) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143297191) (lf 1022438074443595838) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 43433863667727) (lf 3211625) (lf 882795692287361060) (lf 43433863667727)) (node (lf 131403519221903) (lf 12080414772) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939107644646129676) (lf 9298239989218691383372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 990868890010124300) (lf 7584210991) (lf 7584210991))) (node (node (lf 47832447049751) (lf 13825064967) (lf 990896377800818750) (lf 47832447049751)) (node (lf 103915996881045) (lf 17046683748) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530437) (lf 1022421578547707918) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783959) (lf 6051207677487115059220) (lf 17114783959) (lf 17114783959))) (node (node (lf 15033704592) (lf 1008901983103090734) (lf 15033704592) (lf 15033704592)) (node (lf 1135011022429913260) (lf 954857684640120876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725987057741) (lf 124805307826208) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162383) (lf 7010483406417541988374) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598041) (lf 3162439) (lf 828750297735561248) (lf 598041)) (node (lf 26941055082509) (lf 11677319198) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023109831) (lf 1135024762163740726) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145191) (lf 1044959922884509788) (lf 16175145191) (lf 16175145191))) (node (node (lf 2214731789) (lf 3359091) (lf 7305739412282139934768) (lf 2214731789)) (node (lf 3288702993) (lf 112162668904506) (lf 3288702993) (lf 3288702993)) (node (lf 100949364581849158054887438) (lf 9372081013107238862932) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9372026984762097385646) (lf 7231799294908138962958) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3825475609) (lf 819207) (lf 1044956066809086032) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 1144009971319816222) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419007622332438) (lf 1022420479438716948) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072701) (lf 8117288049742616723476) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 1035926879402246196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148527) (lf 9298167914032467279916) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843407) (lf 1022413883576811558) (lf 1843407) (lf 1843407)) (node (lf 3522841) (lf 7010555464011580047382) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 8560181045397803286550) (lf 286731)) (node (lf 783718705347707014) (lf 954865384510095418) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4228325425) (lf 8855364992568851546158) (lf 4228325425) (lf 4228325425)) (node (lf 1843417) (lf 1022438073504071728) (lf 1843417) (lf 1843417))) (node (node (lf 1812045835) (lf 3424599) (lf 8560172043696106668064) (lf 1812045835)) (node (lf 103915460010125) (lf 116559775957036) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270277) (lf 9371900854828492554298) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 6789122472035066576908) (lf 1958091) (lf 1958091))) (node (node (lf 10403094675) (lf 3473791) (lf 8117540266714912718896) (lf 10403094675)) (node (lf 3959873587) (lf 117661569302606) (lf 3959873587) (lf 3959873587)) (node (lf 101553901283135817486237712) (lf 124807724097604) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 8117288046444081840142) (lf 811091) (lf 811091))) (node (node (lf 10404224882845061103626) (lf 8925921310) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105016045559963) (lf 963882476215304222) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 124804636737558) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089151) (lf 7231970434992514236436) (lf 2089151) (lf 2089151)))) (node (node (node (lf 1335443) (lf 3375413) (lf 846761397710192666) (lf 1335443)) (node (lf 11342766245) (lf 1080980467727859796) (lf 11342766245) (lf 11342766245)) (node (lf 14161584323) (lf 8855355988668131672116) (lf 14161584323) (lf 14161584323)) (node (lf 64328208785445) (lf 1022425979681292348) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 792723699739787300) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 11677761582) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663115) (lf 9371900864724097204300) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 8117360102938608271372) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108257235091) (lf 12080021511) (lf 8117423179721670639676) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 126458199326806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1022435872064864268) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 7969840194643703595022) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551816850933027094542) (lf 1035922481221517356) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 33539064504365) (lf 139646433263646) (lf 33539064504365) (lf 33539064504365)) (node (lf 8265118743802991411352) (lf 1022438072027676698) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3178761) (lf 6493947550754970746902) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3522875) (lf 8560036935707285307424) (lf 581639)) (node (lf 90067113590792198824411146) (lf 131950321729636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 918844288368394372) (lf 918836583665713206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 1022435875822960708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198713999) (lf 3342697) (lf 6936768496512700645414) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 9298167932724164952142) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 6789068429939049660430) (lf 8523735119) (lf 8523735119))) (node (node (lf 83573018345606) (lf 14227767303) (lf 8560181070686570725444) (lf 83573018345606)) (node (lf 846776247694688404) (lf 138554572243056) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510599237781) (lf 124804099866638) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023609) (lf 675621313334919188) (lf 2023609) (lf 2023609))) (node (node (lf 2885984291) (lf 1135002772535476270) (lf 2885984291) (lf 2885984291)) (node (lf 138551150149804) (lf 7896125292435443646508) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101305045) (lf 1022408385884373028) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 7969714098252183502870) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253511) (lf 3293511) (lf 7010609512704666730528) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 13690830878) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466157489772093574) (lf 1144040757645852726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175145129) (lf 639588118269378572) (lf 16175145129) (lf 16175145129))) (node (node (lf 5436088337) (lf 3539315) (lf 7010609521500759752752) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 123157785346106) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13893197967) (lf 9372026971011221946454) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488510992464) (lf 8117243010447808053262) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 15435874311) (lf 10268893333) (lf 10268893333)) (node (lf 3825655849) (lf 102258474139678) (lf 3825655849) (lf 3825655849)) (node (lf 16577667287) (lf 124804502519828) (lf 16577667287) (lf 16577667287)) (node (lf 14020088513050138345532) (lf 7010501419716539875348) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95119098552483) (lf 102263507337270) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216705583) (lf 9372080991117006307372) (lf 69823216705583) (lf 69823216705583)) (node (lf 1761487) (lf 1022421580158320678) (lf 1761487) (lf 1761487)) (node (lf 3359007) (lf 828744800177422358) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 6789122479731647971354) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 927853682350473292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4094107681) (lf 8855446057362144362542) (lf 4094107681) (lf 4094107681)) (node (lf 123709890961569) (lf 1022421581366280248) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403029131) (lf 3277145) (lf 972865486348484640) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 126455380754476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 8486511182484352008250) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 7305631306099873546252) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 139646903238663) (lf 8560136028093227171896) (lf 12013723795)) (node (lf 3959840787) (lf 131955220676686) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 1022401787203895308) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 8560027918612425900046) (lf 2023651) (lf 2023651))) (node (node (lf 18144022454295) (lf 138547525812254) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911276699) (lf 1135020364117164062) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210438467608) (lf 1022405086678351898) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072817) (lf 8560136008302017871892) (lf 2072817) (lf 2072817)))) (node (node (node (lf 106501) (lf 3522869) (lf 6125057710773940551712) (lf 106501)) (node (lf 11879653541) (lf 1008923973335646294) (lf 11879653541) (lf 11879653541)) (node (lf 8338874188302428700867) (lf 8265096207105371308084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1022435875286089788) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552835723) (lf 3457381) (lf 7305739405685070168100) (lf 112711552835723)) (node (lf 91277957943850287122169870) (lf 139649654702126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132727140421) (lf 9371909871923351961676) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484301) (lf 7305739392490930634764) (lf 16980484301) (lf 16980484301))) (node (node (lf 954846693886673028) (lf 442375) (lf 972880879511273532) (lf 954846693886673028)) (node (lf 101716973740197) (lf 15033204832) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133264076821) (lf 1022399588314824718) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800631) (lf 8117423154432903200782) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846481) (lf 810743599364210734) (lf 2214846481) (lf 2214846481)) (node (lf 8389107765) (lf 8264925065921484406828) (lf 8389107765) (lf 8389107765)) (node (lf 14832787659) (lf 1022413883174158368) (lf 14832787659) (lf 14832787659)) (node (lf 3293449) (lf 7231817313704694988822) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3522881) (lf 7231916398394055458848) (lf 1630343)) (node (lf 11611234443) (lf 1135033558861054054) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 1144016568389681206) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 1022435875957178438) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 828753596270444582) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 14227767350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062962225558880396) (lf 9298194954321929224270) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114734831) (lf 8559955861018387841038) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 14362001415) (lf 8560262135479863541828) (lf 1253401)) (node (lf 31339772698647) (lf 954857684640038942) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679573217428) (lf 1022399588717477908) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1908953) (lf 6051252713483388846100) (lf 1908953) (lf 1908953))) (node (node (lf 12013838499) (lf 98965106638900) (lf 12013838499) (lf 12013838499)) (node (lf 4228341791) (lf 8265069181109560524844) (lf 4228341791) (lf 4228341791)) (node (lf 16980353237) (lf 1022420480512458788) (lf 16980353237) (lf 16980353237)) (node (lf 3277077) (lf 7010501420816051503126) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3359055) (lf 7969840204539308245024) (lf 1253509)) (node (lf 97318390292645) (lf 15033171998) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416071) (lf 7822338323837052616762) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 8559955859918876213260) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3219847) (lf 7231979457584931782704) (lf 11879456911)) (node (lf 132503030849705) (lf 138550948364346) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412365) (lf 1144037459110953056) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312604388730732592) (lf 7010456380421731205134) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 16107044871) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 139646432886814) (lf 12416622761) (lf 12416622761)) (node (lf 14430134471) (lf 1022401787874983958) (lf 14430134471) (lf 14430134471)) (node (lf 16980353213) (lf 6936723450620822208532) (lf 16980353213) (lf 16980353213))) (node (node (lf 774711505958748292) (lf 116557158711350) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216672799) (lf 1008901980485500974) (lf 69823216672799) (lf 69823216672799)) (node (lf 139653010866382) (lf 124805710479398) (lf 139653010866382) (lf 139653010866382)) (node (lf 3211553) (lf 7010609507207108591638) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 7305631313796454940698) (lf 1597573)) (node (lf 3825541159) (lf 112159112331340) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969646010400) (lf 9372080992216517935150) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 827491) (lf 1022435875017654328) (lf 827491) (lf 827491))) (node (node (lf 11476787339) (lf 3244381) (lf 8560262115688654241824) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214411) (lf 1144016568390025274) (lf 13893214411) (lf 13893214411)) (node (lf 8389533805) (lf 8560009903114404757516) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 1105950) (lf 972878680488017976) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 123159530176596) (lf 12550824099) (lf 12550824099)) (node (lf 1745107) (lf 1022413881831981068) (lf 1745107) (lf 1745107)) (node (lf 1859763) (lf 6936768483318561112078) (lf 1859763) (lf 1859763))) (node (node (lf 34636831121431) (lf 94566925910060) (lf 34636831121431) (lf 34636831121431)) (node (lf 855787295844221082) (lf 1135023662652096542) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101272279) (lf 1022418280818081818) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 8117423157731438084116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3522871) (lf 7010501426313609642016) (lf 1155205)) (node (lf 15637815465) (lf 123154362826848) (lf 15637815465) (lf 15637815465)) (node (lf 97926090784102505085681668) (lf 1008905279289163828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1044959920737026108) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7010609514903689986084) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 113261777895476) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132458639373) (lf 9298167931624653324364) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 7010609501709550452748) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 13691297868) (lf 7969876249829001691198) (lf 1237015)) (node (lf 99517816152213) (lf 139653010145376) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 1022408384407977998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089207) (lf 990869989521752078) (lf 2089207) (lf 2089207))) (node (node (lf 10625756950164884619280) (lf 927837189676056622) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139100906021045) (lf 8264952087519248678956) (lf 139100906021045) (lf 139100906021045)) (node (lf 120960373571738) (lf 855771896774901792) (lf 120960373571738) (lf 120960373571738)) (node (lf 3244301) (lf 6051252714582900473878) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3227973) (lf 8117360113933724549152) (lf 204817)) (node (lf 12550758563) (lf 1135039056419192944) (lf 12550758563) (lf 12550758563)) (node (lf 98531217785703672605851654) (lf 1008919572671742006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 124809334456400) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 3457393) (lf 855775194034716710) (lf 1140973581)) (node (lf 3288719401) (lf 15435874358) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 1144030862041186388) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 6493929531958414721038) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893719) (lf 15033171975) (lf 1044943972181082182) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 95661135872030) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1022408384810631188) (lf 48934106488855) (lf 48934106488855)) (node (lf 135255501242552) (lf 7010483405318030360596) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1351717) (lf 954862085975212084) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 8265105209906579554348) (lf 8523341879) (lf 8523341879)) (node (lf 139103322218701) (lf 124805576261668) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211543) (lf 6936723451720333836310) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3178833) (lf 7305766425083811184672) (lf 1384593)) (node (lf 95119232770189) (lf 16912449566) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286981) (lf 9298077849736501100602) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 6936651388628737638412) (lf 811051) (lf 811051))) (node (node (lf 792721505079378060) (lf 3441021) (lf 8560145030894435418160) (lf 792721505079378060)) (node (lf 797232803100295312) (lf 117661435084876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192783) (lf 9372081019704308629600) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 6493974567954688507918) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563942553) (lf 16912449543) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399003) (lf 963872580610506782) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804116066455) (lf 1022413882503069718) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529086) (lf 792714903646765076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368103) (lf 8926298166) (lf 1368103) (lf 1368103)) (node (lf 139650796044462) (lf 9371783754641110941742) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555735073) (lf 1022418282294476848) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178789) (lf 7231979443291280621590) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p40237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18cc3b592f3916a23cc47f42bf857e08423eec8f50fb94b5e0be92d691d323f44748714a5bf06fc96f87e0a5e34bb409392ef91261f4e47b87d2a5db11fc2cc52eba5b61ec2974c10302951ef60ba814e831b06343de52e786c24b96486883d91e620f2475c8f311d61c52418c8fd106122564788894a5c71fd4970c8f50f8d4b7e47887f898ab0f641ef8c54a5bb1ccc36484f508ae1e1445f863e9103220496dc8f70f794b660bf92d781fa0222613c3b7075a309a96ac06b03d24b4e40087b0a5a316643dac06b0f6a225a967c1690c024b360358515258f4b1c3d952cb890605a430085990a2a4b2644a92c791e2220a52ac2fd0111200e478880294a7294c52a8088a58b45e420e52c383020222960c24707660e1a95fc2f5257b1b6c16952bb82ba05ac2b152b98a4a10cc23452b7a51e16fc34c852d0a56095c1298034a56b10cc2158554a5671ab41dc876ea5630c8418f923aa55f1d941f588aca51b1cf494652ad8372181a955c567111f23cc44752a9915e21f2953c859109d230647088c0a4271d941f59212a54b1d9418783e907054a8e2338648920f241c423877f8ec61dfc3868382a543469c47c529f8eca0f4c909529d8e3e1a6294dd2330d314a663519220a52f23f44544877921221da90bc621242d4a561f29274a5271ccc364877ca52303dc06a528f8d261c742df528d828e0d9a945c45b0c7d4a2618f8555089200d2943c6530de14a163688782a5070b6c2105281893e134a93fc491011149f6251851f0baa16fa91ec1c7074645cc18f923c8fd323d43f4527b8f6a01aa0e3c69704be09840e34845914a21123d6c7ad10312356361877c8d07235434152798d6a49de2549252a4eb1d8439a87808f4f1e9c47d527389f21bca938c7ad11f21daa937c25b0d314946928888ea4db214c21047838ec61e0a935c26103260e8a934c081010a070a933c3fb060149963678782a4c71d8435683b905b61dbc210926191f623f442a51dd8db24772456c7370f011ea63d488aca4bf04540aa525d8d86496e39b877ca4b316142b152478d5a491c3be52578a42148c01a4303a4162082180c30300fe0c0292ac6d10ec61cdc1fa877ea4a71b6434c525191e62432253c4ab094e00d2927c7630ed2493690e924b8ec61ccc364877e8c8718843215249893e489a923d21d0edd4916313862b042123463d688d10d05490e34188f912122342920c6b523c60a6417a8210a47b0c84257923ca47f02940c8923d895a00d291dc4a5094200d291cc3c10d720a6291bc2bf060948d617486f0917f22fc48652338c5218ac01a52318e6a1df2917c90110e72384439522d8de248ae47d88fd11b548a68bb88d8a44f1aec8ee52258d86488e3b1877ea4430ba4379521f84b60b4a90ed20b120d486e20a835e917f23cc45f521984920ad2469c8d30d05485e22d8642a42b03ec1825213861e0e0a908c68109d1483e28c85608efb1d8c3be520d84920b8c15a520b921223e2411c8e11045482641188e1121d481e10786e10425481602a820f0dc246ca901c06b10861ed646b87b4a40310ac23551ff808608bc0ea81f8a3fb03f40e551fb80aa08c415f820e817700fc14480baa3f31f4c0c6c8f70fed062e0c6800d031547de08981110e4547d618c839ca3e71b6c06180bb0d66026c12e8698a3e315a42b78722a3df47bc828822d20c147be114822b20d947b68f6909f090a425a8f6c4870906426a8f5c04102f202222bdc645091a15ea323c6270c8e1a628f4c1d503ed479e02b8431093e11a28f2c629089d478e118822f0531477e8ef908f08fa426a8f0cdc508ee371a276c4ed086211a28efc485090242228b7d16f23be11b421584d2a3bf1224269516f89da45ba8eec2550d3147660c0849323b1476e36f849f0d3140de81b904f0436411a81bc221044e40da2bdc0550af5476602a82330111475e0878134a3ab16f434c51d3821e05e409a51d184a21aec8e7c4a30d314736040807f00da15ee109803308d915de2bd85770e45472e0be81c0a393015c2468088a38f0a2418351c58c4e1d1439151c3869e0dea8e0c10f068a04d28dfd1b7017a46f635d8298a3770e3c0ca51b981f207028dbc03f0175200647b8800a36708bc8d951b582fa07228d9c05503aa084a000c011000a0004035845d0f5e219e47a8866a363095414f82990746025c07d80bca35f1d8c39b83f70f0946b68d6877111f21eb442388e7070619fc38a51ad8cea19e438a838311d623cc42551ab80fa16ba8d4c5190b0a15828d3c909108d0e2e3b1830f0e6e0e2c8c4877ea34b464c30151a389ee126426251a189ee181a8c0c61f0e5a1aa48c0519f86d6107a8cec319069d466e2c28602a3331a2c3bc5197894616fa8cac6b70ef1215e48984210f571eac42b5193a2ee229a8c8c1470355463e3b786790705463639486ad07761daa8c5c51f0b7d46163b1918a90931d8c8c287ad11f245f442487a71216462e3c087830e0219cc3b5517d870a1c1c8be51899216461e47e8848a30b1d8c4238907070a1c343c05183861a0e0a8c0c1e50c6d45fe27b8602a2fb0e1c33c876a91a723f4469517b863e084a8bcc85322ef242448351758f5224428b9c5bf0e420e8a8b8c5c30a7d071e2df852b0a5a00d20e2c1c500fa071a8b7c43108e145b624c845b09c945ae03e8083060d) (q (ReplayFast.packedGroup 6 0x4b063d48602a33717148cd52b38bc21142945c23703f94a2611f8670a48f1a943b85241911e15828f9c0f701b1471e215846ca3831e7c3d151bf8ec64b728d6c3212511028602780a0a1ab00dc86a518f8ec24bd28c1c761248d45f63b091aca2df1d848c7409f80a2027a8b6c0552481242601f91f291fb00fc8df48f78ec245f247ac0ef259523ce39c928a91e3015c8b7438b87d60e2a477c6cb22d923b63b1933e90fb188443e48e78eca460a470c04b25d1237e31092f6857f015415f48d7847a4b5a467c765258123363b092b2919705cc1bd48ad8ec622b2464c179238122ee07d91c6870f1d941c346318c3e18c2092c039024918fe310863e83d300ec0f441eb807607aa0f3c03b03cd110601e8440887f00f421f4443807a110a058c037016102b601b80ac815f00dc05740b3806e02ca0a6c04b0299052e025814a8293012c0a44129807204a2064c0490191033602480cc819701240654207809a081a104c04d04110816026820484170134105412b807204aa222c03d088907b601d81ec824f00e4093445f809e117a230c04f08c11176027845c88c7013c23147818ec61e02320c6210c81206e47e881a916723f445947b792121eda45ac909117520e648488388fdf24243f7401791ae005a430c8d710c1204646b8810900b235c40247c191ae1f02457c8d711951f3646b87cc910b235c442486d91ae21b2435c8f11191217e478885e901f23c440747e191e21f823eac8f10fa92166478886a82db21640b6483f90b220fa41bc859106d1fce42c87f290eb22bc43a47f1915e1fc2341c8e10d05229647088de906723cc419488d91e62232451c8f31169214642888a290cb2144432489d90a2233a44dc85111352226428888890e32144438485d914a2332415c8a51055204e4528812900f229440347a191ee1e8240bc8f71139202e47b885c849f23d4127479f91ea1e7a3f3c8f510151c5647787148f7323b438a47b791ce1c52127c817049d05b63f3816c80d71ee403547b18f6e01aa3d7c7b100d51e8e3d7806a802f1e8c00b47a58f4a005a3d0c7a1002d131e21e86a70e56131c054829f03be18da427c84f10b2244c91152658ec649921c1c76507050e163b2838487131d941c447698ec21da23b8c7610ee11dbe3b0876e8c67187c31946358c3e18d231bc61f0c6d4d1602893448f7b014c3de529180a24a42980c62726014ae602b92b8a57f094495f5205845e4812903c055240d02ee07d80baa403015c900523984aa48e292fc05324bd4d2e367923089db015c27651e9845e47a28e9c04123a515ee11a857aa3af01048eb420f80aa083a108c0550421084e02a8212842f015410b446d80ae11b2238c05708e111ae02b846a88d3015c234446f80ae11ba10ac055042907de02181f6a2f701548bd53498bb24652060c03f018102f601f80bc83bb18ac0ee44378c5210da09dc041027504de0208136826b010409a40d780a2035a06dc05101b5193e313864e82a3014c0a8415580a605520a9c05302a5036602880d881a7014406940d580a2035205fc03f017d030e01f80c28273010409c414f80a6053a09ec04102791936313864c8c97189c32546498c4e19220fac04303e907f602181fc83f3010c0fc41fb808607ea227c045089d1136022844c88a701142294451808a114222ac04508a946363b0918ca66b010c99a530d8d6a4c32922c0552489479602291e4a67f0fe499f479f8f3e005a050c4770a25027e069809f01421a629a3c06b024a1f4c3d845278d2a098412f87230a4e14a401a51758d2a45d2978c165007a4bc28bac693014e48ca43ec6c90c811e163b186cf09d21e148ba887ca68b028406a534380a2015416853418d52079413752a38e861b64313866725454cfe36687330f094cf6315869503f20a6a99dc49909ee13a299cc17f03954cde28f8722a66b01c401281f8a66741fc78284e321013c1e7838fc903464072812d0251fa2068c787533194fe06e459e52718ec249c2995c6210d9a1cec995532f8d4a4cb639292978492241e1f7890691f74a5c47d532b84061902483c6d1108f1d8448347ad8f5a211a994c7250d4a1dae3b0876aa637189c98d532787be0f644f7498f87be0f944c7532587ca493240fc8e1103d4c8e41e88fea64318440e4531f8082010c8ce50a3a2f2107a52dca5b07b60c2c1b5861f0d9a1cec10190a306be194441f864110b2230a98ec249253d1db63b0876ca30709248c1531b8cce1d04980520b84f21a62483c76b2416241a98bd317226121ee470887aa6330f8c1ec89baa62f18b48935271a4e2211a98ac9050f561072926c761249a1daa978c53b25e14c4e0ff82ce916f079445b530b83ca4c2a988c3230e4522de354861f0e5a0ed4185836b0c660cbc41ac8b711c220d2987c24707564a7a986c03f00860bd4128829aa6171cb430f86a905b609141da863304de207645a88f310394c26185836b06bd4c1e411884c904324244105305843637f2975d2eb00d54c0e15e82c30749435603592eb0165428e02180452146436431690d4a6031b5432552ffa34e214a97ec5c323354bee47088b6a5f3169c2ac47c7809223d43e380caa5ef1b2431f47b391e21ecc03547fd911206fc42887fc8a27144c963d2c700d54b4e03592d303cd4bd639286a50c3e0d341a581df074e) (ReplayFast.packedGroup 6 0x53ac10387e70ffe1e8c32e81e8a9f310fca7bc8650f89509e0419426a9eb05240098204a9e71c642ab54f18d0a1a3c26c54ef8d765012a76c8650fb553ae01d86590ca64b52a74c6530881539e04887c6a9cb04543de53c981fa4f2418254e381f24ce2916c69f2459538623d87b2a9bf021c18254dda33e4984a6dc69f0e520edc3b554d98d121a5c14c54d78d721de2a6ac2250076012c0ae927aa9a71d0439154d18a8e1c8aa67c4a309b1533608d8722a997040c09354c983ae07e219fc33f0269531e8fb8136a98b08bc10754c38f7e02c23e1c06700c601a40f388070fb21f0ca60c125001a02b2a5cc06700c6003c00994b8a97f15cc0a854b5a96a421c2429080a97b15742d754bb821e04daa5ad4b50eae420aa5cc0ad285e049aa5bc105024d52d62419080a967025c05e54b1900e1f62104c357039a0822a57c42b08a152b604680cb015e52ae96d87c8a9530494a21814aa94f023406654a58a9e04daa51c1090312052c3f087eaa943023c05681890fd21eeaa4fc09501e603523bfd177234e1dfaa4ec85510a6461c8bb877ea9371d94a4b94998d062134487877ea92f1c243889495a446524e8c48382a92308dc0fc522da45a1da2a47c4a72881523611c81f6a9170c2ca44c36b065d521e39385c50ed949fe022927ea90b120c30080ef0a25520e46692a1261d2f2e5e583b9193552069798630a8ff1c341c1547d81c6038482d547b8122032a7b8c0ef01ca3bfa288c039007a00ec7b8450b8a16018c28854798da20924423547789063982443c85d110d51d63c78404a8e7395c6fc863d1cc951c63168b36a8df039440387b0a8db1ec442e8664a8d71ab4393876aa8d3417c88786012215237e399924b117e237aa33c249056d471e24491c6a8cb07340f35463850a07daa30c32d1bbe37846d98ddb0c024bc2a2fcd75065a3792a2ec3a9076a2a22a2dc2c301ee0bfa927c725249d2ef61dc83ad076e2ef2a2cc045007e135aa2ac1b928a31e0ca1bd1930c0d311ea1b85c10c1651542eb85d916762d440dc8c4712221ea43038b0728a213dc2f78b16a8af0c649d0c3a327420e7aa2ac60b286e1e72a29c6ad0edd51460dc8b5116622c941f293b2a89f05ec09e544d84aa0e829e2c17f278a16baa25d21d0edd51262718566a88f03e4061544582e2054aa21c7d30fbd510636f8698a87f03cc061543d8da2488aa1dc1a31e0950e64198330a86f17a4a1b541b87ba506aa1bc5f10b62500c0e287870f1e2b841ee8dc11662051c7e3815506421c8aa1ac22724f550ce2c28604a8631a9c61a542f8f821f5aa16c30d07520e12a15c3dd15c150a61d38af528520e141e1830d159550a657a93b71531509e03e8304a84b096c1d25423a4f6508aa0dc1470e7a506aa11c8970b2950861f29416910303ac28a88810161507e08a8150a83b0f84931541b86d60c2c1b0541987c209149f054179222240c3c187810ce61c043b45415828e0d82642c1b9232131f664284f718f930e63978c38988f503c5704c39988e30e2a09c6df0e92119c324541183ca1cb43194c478e56311aa07c3f711594a161fc9284a81b0ec4473540b8e4e1db2a04c2510539501e12882d2a80b094434c4c35887a18da617cc2f09ee30d2293c3190a4e47d28cfc3b7233d500e0dc8b3aa8030e4c39153ff84064a329fec769243a1e029fdc82b110d4fe63a48722a7d31ca435693e8a7ef025401a53f58d5a1da29f9c6cf235d4fc60a393ef88b6159a9f6c16f029d4fae45f932aa7d30eec3b853e786320e7a130c26107414f96328864aa7c71ca43b652a5848e0ecc95253e1818e1b4c15b53df832e066c80147b78f6e23e29eec7b30f954f6e187928ca7b3031c369933aa7af160c22b8564a7ab051c39e92598a3249629e9c69705394f461878384a79f05d40a94bfd87e60fa45fe53cd81f2135a9e5c8370e2908561198214a793020c0e1529b832606441cc929aa78f020422753c5810207229e1c4490aa94f0618c834aa77f0a4434c53bd82e2053a9d5c6cf24ca13dc9d5933aa7771f4c3d753b9877e1de29dbc3ab048e0e1a9dac6e50d314ece39a858527631e048c98604a75f0e3c20051ad8a3e49f42ea819323594eb612a839ca757068430353a986321c8a9d3c7270b0a4e963b693a391f618129d0c25b08094b1e963850ea73f242c3d38768a73b1a943928768a73709548fa539984be098492b5397813246da9cac1f1053122a639387350b0a22a4302539387ca49929c8c6ad07721daa9c7c3f1048e0e1c8c48780a71b49442b148a99152229c3d3917727171da4339877ca71319449c3c4570c914e1628f8554a70748743b553818dc219229bfc1d703e94df62158468a6f7171c96e84f725834b0448153798ed64a841c253778dba1d1424584930c914dd628e8554a6e70e342005371846a083a9b7c1d9041d4db639392dca6d710fc432806aa6d3147c22585d50aa94d9e04e80d2a6cb04549b1c173029d4d868b5935f847a0dea9aec7b1102608122eec5dd0aad4d6e16982d504b2084a9acc17902694d5e12d839ca03f407c2af9022a6ab046c191802b03294d4e04e80daa6a30e9c1d0534fa3ee04d29a6c43d22e3161428c872b22e14cfe3d087c8a5ef05343ee87a2a5eb027494852e9813a035296ec5c725af1aac3b448ef89ee23ba965c30d11d5))) (q (ReplayFast.packedGroup 6 0x1082ad6c7b50b2556ae342868b05a552fe0ba94beab53043409a457f90c2225a2bcc5790afe1c8aad3c23304255696086816f02a1568e0ea81f4ab4303ec8db50cf8566433aacfc31f04be0e72acec1770269566e32793710c91300628184ff1801564e93e85d52b25566635d829e84c3064c1305593803e0c6439091ad0892156cab8c17b23ad559e07d84d6aabb1d3c391554f8d6654d607c84d8aa671acc22384d6aa5b03f499c4ab1887a559a552c737244519ae1db948683fb08e40fe4577876e4ca2293d535156e2a94555866b156654cc5548527153e1e5c3cd8ab5155a0edca4388f922ee4a4c55892a3154e54b49324527aa662aa4a9a8ab7154a2aac3358ab30632557455a87430f362ab42e285271506233447c917725262ac431386d50cce15dc3244527954a2aac3a19535124e24a41de84050a4d54ce3358ab32b2654cc55a86b12a9d54cea9a8ab7154a2aacac983192b2e2ac4949890b0f4e549cab893912a65565e31387492b2156562ac84cd0aad564e54f866b15661e5c3cd8ab5155a299ca9a8ab703720f94550940f22f2467aac8c51d0e452a965528a66aad34e0c3be555d8cd61e5c5594aa5954a55742f485e7156e1b3c553555d954a1e6455a85e9156e1cd43be955d0d4a2abaaaec90b0f4e549cab448f38c4223ca552c55d2a6a17dc254866b15661b6455b8735155a249c49483e5037207143c0890b0f4e5644aae8aa50d664a6c93e8aa9276617040e3928f0d3155763358ab32a4e5572ac8c66b1566549cac88aa52abb4b74aae55919b8212a43358ab30db2549c9138a8327225572a9ac66b0f262aca335d535156e1e3c33589271252563639085b10b76071c1d2558b914a48d2abec7a729b555569c8922b246953ae017820ea7af089ca75538783724262335d535156e19ac2f88aa10e7a2aaa335d535156e19ac34f95908cd755f4ac5958d155a54d455b85f3154e13fc3628aab0cd61bbc32893872b26240c3d493d71552466cac853d7aa6a2adcac58aad2b1a55f455585f3154e1b1427f866b0dde19449c3959311fe223c39f8a67124e24a493e819103262abc91986530e462ac455091ad0c92051c9eb5387aa6a2adc39f8aad154e13fc3629527154a1264aaa8ab525ba240443d88ef09ca4e1c5585555aa6a5552335c73f11b623643d388772b262a9424c88ef09ca2ac422b86270c9219ac3915593ab262aa43a89590ab27128c39f8927125249f40c881932466489c99b8a8306322a7c8c695918f222ad2ac7d05b2102103c833558daa6a1e2c55b558baa6a56262f48ab6ab0f05cc0a9557daa6a55f2ac2c1f12a85560e3d3876aaaef16ec91e556f89321392a9cc6510ddd54d6a9a8aad0f322ad434f86c32a4e54e43be890b0f4e55a63b5890b076e55dc54f5535aa721b0c3be890b0f4e54d455a89110f52243c452881f2ad2560c55285030d421bcc1748a830d721de42e0956f0c0d560e361877d121e207c452890b0f4e54d455a9569269156062ec8778aad30e9c1e083bf15062a7c17486a30de613fc2818aa7154a1adc24f956904ea02a42ec84d8aaff17843bc557d8be22ada8edc62723b555ee32986c1246955e60a38ff6aaef0c643d395710ef6549c9c88a832aeb0954ab9c405073955c6a9383bd27222a0aab7c1b914cd209e11580e9015a0bbc96d8826aadb488c33e8382aad70ba413752358d4648d2ab4c1e5155d1ee634187b8a797522c18593caaacf18c42608875117155962488454aa4f549c5568aaf0e4a558e3cc8ab4aac31244227555f8d860f64a4d555788b64d2c487887b09c9549eaab95272aab1e4455b555185d21072a93d527156a55543808aaf2abe2acc28188d50d861cb454f872b15521a9c487890b114a461c37985d72aa21ae41748a82aabf549caaec7971569556e36186a10a061bbaaacc24707055556aaa9557aa4e2ad2aaad55512161c043cb88d51565555655291872aaa2aa4a938ab52aae2a7c3968aaeaaaf1adc2f09550aaab461c55287270e5e2ad454f86b70bb255463bc9551077e0f0c55182471505554e32882d90de155463838779074e0efc55183d90705553e1df954d8bae1de2aa5c4a32a9312b4227554787ee4642a94c2d92a51551638d8348aa7754ec48755438632550a7fcc45b1ff1550e8ce9541869205e409b553f9166236aa9ad53515462abc1d69328aa6b54d4a6d8a9eaa7b194c318553b914a1bc2a9ad5352a5554e639b8aa0aa6f1c643af5535874e1dec1dc95339506095420291f4aa631ca41d8876aaa5f48a43be552d94ce0fdc550552ba6522abaa94c1df0531549e3928aaeaa4b0eb43b7536f8a4a1c8a3a8c5c50e4e1da2335c66b26de193a08cc11702321d4439155238656079aa90c1512a3f046408b8722aa3b025407991b7017a527c069951b893e1b94a77551984b2083437082ceaa2f541c3d155158d0a1a3c26b44dd89ba1a2426a44d189a2132c34c47fd81de1ff428654ed88ea109409394ed087d544e0bb8136aa23201c43142cb859653baa87c63d040d543607788830a1a137ca4f550b81ce00dc0b0812b0fae1f0493d8005015d542631e820708c620564388814aa0f1f9c10282a301a5541601b80eb0f45540e07380370096040ca80c7af0fa6049aa7fc68b0d2e1362a7ec619038953ee3d8882b05dd53ae026803b039a) (q (ReplayFast.packedGroup 6 0x58c4729847d1cc14c16b1a93051bc959961969464a5ab588471f8dd71ace38ac6f68e332c6a58c40b0862d009a073407792d4acc705a40b08d70acc35884313862b1c7e380c70a8da31ace38ac11580ed047257ec0b0810509020c9409287d724f601341098decacbf03ccb2ec09501a5596e021803f053d596620b8d20ac931a5438f862b053a0a6437a9648acaf04f4014957f0179595620b8e3eaca7039cb28c08f0159593eb278e15083237fab27c4170836380aa48c62b2921593607880e31a9d592e24792b3a566113ab24c34b03f1591e2048dc0ac8b05bc0868136ac7b58f40bb91fd0539590e0bb81caac830d5c610563fac7e359c1938d5cac7f0ca41958dd6ac7b18640bb963b81f2072ab1ccdb91b7a10546db56379c66180471b5635844e08846e75633807a00ec6ed5631890a1204726562f839a4b4a2f0c10f2966178409b562d9b9a34646ad8dc71b6a372401b80eb01660134110816525d5589eb1387aeac57039c0778d2cac531ecc3d787bf29831f4ca6056278fa604aab12c17d0c32072c07e80f90539588e2a984cd08a5588601c803d1ad5587e07b82c306095876010806d01794d1e01c9346ac370d14afd56199cc218047325617809a58560248d3eac27025406b51e3a3c6084aaebc6ed2bad5846b088e11043a37f2b08c22b0442379ab07ce11083238faaecc48b2bb1583620c8d60ac1735c43008d6e831b039c047818cac13041497856079cbe1bb470741078f32041ab02c10f0275580e44b8598ab5305bcad4560181ce023c0cb818d815a06340df55ff8c4e2b2c5648ac7159e106c20886c1249654ee34e953a995312dc29a8ca8abfb11dc3d755fb8c565712afcce1d1c3212e469055f7805202f2afacd9f1b320cac6ac55f38c5a370aaf8c04f0096362aaf7c41b1ac157b60dc8a7cabd7189c3158212abd3106c70555b7abce56dc6e555e7abce18042ff8e62abcf397c2fe8e5cabcb18acaf1c23b03f15786281843d1c99577e6e1853b1b91041e3bb8106abbb18a42a68450abb721743d855d98c4e18a42b6846cabaf0aaca7d55d5925a24c404455d1924e24a404441078f2e041aadec3571af150a6349871d148316fc37ac0412b79041e35c810707820f0c34986950f221bd40228043007e01d403b829b09b6072c16c80450e3a01042ad807b0c4e01e4338803f00860e9c52094291b8636cc68c84bf143e18b46e654298bfe261449d8975125a30e61ec95d0948350a473346f58d72041c1e1810b0dea372c61c94291cce1d5c52054299b96194464b94290eb62902ae7c179027956fe31395bf164950a638b875f2b823884a2782831ae60cac6f14c399b9606ec0de81b90c4e18a461c875b0eae16ac2ce85ad2b823884733846d05120a0c1168c971cb234c46f1836b0656013c23d80371ae649ec09a87e3020204340a48d929873372c520ce630c02397a37ac6b907860f043c8810b148230e437a94292b9e371aae9c06b10ca1112ae7c6270c52099428185090a0e17ec6e4875b0eae16ac2ce8db91b9a11b411686ed1b8a36dc02782891a32325c1b990d4a853042c31386291692573c6e094290bf637243ab85ab0b3a37342368dc50c7a36d434686930bee100c16484f4ab9f0f641f28b84a853042c6e346f587821a4c38e8627037217f42ff86f516922bd494983d91216461cad894288deb573c96586f4aba31b0c3c1890f121622948c386f30cf21a74578830d07051bd63618e650eb6388c208841b0f0648a437a55cf8e3a189c3ac87571c3e155420d84912b9d30e65208c39037217f42ff8a7d259639843ab8e5cab9f4a2470655bf9646194c59052cb8c4e29ec3298a7898731d8c30e86272b6e1d6c3ab944f1b7237346ad95bf1b6e103cae68b490e66492c4868b25187214c464b92cb15e957363768dc6ab7f0a0cae18c96ab6f37242fd8dc6ab67060c8c3942ca3832bcc3298af0992f189c5658ac90ca62b1a521d5c3158129063138af9169a2b3c5a38b510d821a74329928f03062a041eb81b9285a37344268757114a37242fd86ee92b7189c66f8ce50ca63382214c90b230e0e12126c62700e601c4338410787820f0cadf87770f2e041a085cc970499041e52183a70c4e2904085810705b22ce459b8aef16761ccc36483d90d3a54ec911424d8e2e56dcad981cb03c356e43af410b8ec618743138b39166e2b144ad895f15de2cec39986c9061a1cb41ec869d2446243c486890b12264bec45288eb230e1eac31886330dde1bc4214942d0706107c23e822303c203c4085824d06e64702083d5cb0eae2b145778adb07b20dac0838e1eab97388c20d8e10ab93374c3168e18ab83372c710841b1c1d56ceadb933899e32ce43298b3a94870e9c1b487590eb633c4520ca4307b22902678ce6515de0f640834c97ab8205f403a81ca9487189c64b8c950ca63262520ca4314822cea521c6930e3a189c64a8c3f19e256cc9254a418c4e194c59c41078ec618743138b39166e2b1459d873324960c34396869d121e243497d883311d618c4198810725e128f63138a3d1482194c52155c78fce1e8aae2c23903f1570e6dc8db30656356aae0d5b7236956fe3c88b3eab7b043caddc097246556e63138085010619c2adbc07f01fa03e499e55b58a9e513aad9c90b230e50b4ad8c1830b7d56be1e9930f25fe) (ReplayFast.packedGroup 6 0x2c213ac03308ca0842136c26d0cf209d2af0c60d038556ee0e68813100e079c16d8204aa83056c084819725be0522a9dc10502ca14dca61c12725de164a277c4ef268952960bd94a4a94313c423451ab810246aaa37c5f7095216faa21c21b039a07aa8fcc4f125d13ace28e859d0ab121b6a218126800721b493d800308b93ac60df91f9024d325e24484f126f9125604880c8849f2a0453683ef14cd042e085841708223afa085ceb1081a3aca083c6b904ca1c7c34a81070f22042c24a8029020251bc29c824f021e04341d192cb068a325ca6196592942105c6cf54a181ce52840cb819b0802361aa61cda31a4a36140cb80e7294151c665b84111c4d325e12786b9020e1254014946f0a721a549658345192e042a965c299053e03ec05e424f8d72041c24a802928de14e438f824f0eb60d2a29cc6950c56109c05e807f01f607e414c424f892a040408586b9020e1e5c3cc86950e3e189c1329471022a093c14f8427064a0d2c3ac8539259633c2127c49528e20454a37802902161ae408387970ef21c5c34a86270c5202f4040807f01f64acc3388299049e1d7aa38c4950d72041c3bc871d0e3e16d408f546f8d72041cac054618abe3652a2fc4171ac54b5607380b2a597598c686960b024a1f5c3e096531bcf34b43008d2e996f105c2068e16996339143008e42992f0a14b2744958d72041c3bc85d9092914e66d885391ae9093e11c862b0c4e084c12795fa892b1ae408387790c5212542eb845298732cac59c8b1108b632da24ac10b0d72041c3c887970f321de438b85d72596125461c945f192e57ec3af95d91bce386c71783291ad9325e38b92cb1872517c34a965b0e3e0c941a58c9725aa1d6c02b9233011616d4b31862719e23434b058105024a1f443f481b9031130e634a965b0e3e0a648d882d91872550409d4c398e3e189c1a78de7196256fc678946128de2d0c5a38af11606140c1d48c38a8df18b421e8dd707522b9aa30ce2b1bb60cb46b552cb8e3e1d64adc8137069657942f08abd15962b1456095e1158d125622b87170c4e1254a2f8c97064a57eca4895cb19e257b40dc92caa8bf04ec09b834502f61d7a64bc71f0c4e18ac96a85b5192e56fc678834b06f207cc109875b28be093e142824ea8bf1a54b2d87170d261c7414e945f246625e44b495e11281517e05380f7029e0c142c080d10bed4d1e04e9232a5ab35d429c85b51b6114e60b08265020a04943eb87c12ca6583c1428d32892b1a54313862b04ca0a6414f91e301f652cc22b8495064a04ec2f0875b196214e46b58d5d2c1651c2658d45f1c7d125607d961d092a32c26f3cc97157a2b04563843d1ca532c638f83491961125638f875b047a12548f5834f192e58645624cf199e22cda686cdad0c0236aa65bcb3f166e2ce467888de996b5874add44278d2a109a658cc972bfe388a3dcc05100da0b5c18246eb8dd606e45c446eb87a606e45bb463b87b20f7c0dc8b6e8c3b38743008e1e8bc358fc6e98e15065a358a29cd63f03664b541968d991ba604143ad94608a3703846a7424f8e3e0c941a583690eb21d6cb3096112cc658c4b06824f1c0e369c6f880ed020a01349a3424facc65884b06824f1b5a366c6ce853b009a03b4b13424f820a10646f38e0d009a58240de934682171ae408387970f321de434a871f049e042cb12963d0695042e34a965b0215109e14f94910539093e35c81070f2e1a54b2d87790e3e18a41328dbd19620a6414f8db301f632d46e6824f1b86588c6ad834f065a325a127ccb11b66099408386b90d2a596c3cb8299053e03ec65a8dcd044e34346de87910ef21c7c30e86270c5618b42408cb7047a1d6c1828dc9054651bc192834f06f207b42f082130ffe20241d18d971b6a1f9c44e8865039a081c332950f040a1b0431d8dc500ae371c37594c3246602f408684b11af2110422283590022146c21385390f720e0412754c38d1a1a5404a840105ad51be6de8c97065a356c0bc965726b132de6e68db30c5a36f438f8db906920c9c5634cb59b6600ec6de86270c561d6494487572b7208fc8e48db908e637241828dc5064e08946e3816b009e10246e082bf058636d469d946f28c932c60838dbd19620a146db8cb51b9a1d64a614cb5996a370c65882851b6e041c6de8797196e530e20a8db8996f57ec3ad83451b9232cc6ad4cb599620a146db86b9020e1e5c3bc86270c524acc24884891b9a371c6e291b30dda36d431e8b489963041c35c87970f321de434a86270c52099414e9491046e59cc65883450eb21d6c6ad8dcd1b9246cc2438db51966370c95984891b8e58b46e2863d1672140c5a44cb38e3a10e429d85592b7d32c635c8695020e0a7416c8d191b7a1e443cb965b0ef21c5c349871d0e3e189c132834b1b72591c6e4875f0ca24a24126848d092211cc6e28dc31b8e135c21284b901d632c46bc9645021a14bc919843f0116217ca614cb1827e157c2c08cb3196e32c465a86c12a764a4ab23c7970c521d5cb25854f1b9a370cb228481045a35e402596470f7e59b46e35647806e1eccb379646ace71c7cb39834b1b7205740b58d791b9259d62a79644ace70d143ad96719ab605946e4566f81ba037c18282c31a7559b625c80eb016530ce31e8c32acd70ca40b18124acd30564b33c103029158d63168dd6ac63)))) (q (q (ReplayFast.packedGroup 6 0x104482e40a5814a025c26c50eba1d6104c8345769853a5a5ca0357678e420e4c2df5291859e4a4416b42718d4609c2bb2c4dd09b2011491d576381ee0c1abb0c09701815d7e18c975f021e4674a46834aaebf0c64aa181f7010608e409b834aa72b094c9ca4c5198a20f641e98c6298a3323c1ef8c50aaa71b8416795530c9547d612d91f482df561c0a9816f06955d7639b9177234e488c33e929e8e1b4ca447c91a722ee1c943529379070e1c3433e9222aeb71a943928632ad931b1cb6457598946489ababc25b063208340f881dcaeab1ad412a8298aea71b0c1da82e92c495d461da82db048a4d02ba7c3b5151d5d361d6824926524a8494f574b875a1dac47c91a707b21cdc94f867d27055cde47c867d2e6d5d2612886b50d315d1e2468468a50f0b8c94357458ed65d0e90e940ea3bb1ad425491dcae131b4417188570f054e0e9c19222a81b54c4950940cad33194c9955559861a0ebcaac4cb38b0632caa47c627291d46fe31091bea73f1a7c9cf457f88fe15faaddc2252b755a1e0ad9698ad0711d4b4347e582ba1f92b24c1792d051ee603887b8a9a7189ca6946eb8d0e5922001c04f000518ee31d86ea9d630584758548582d252129d3c5c5274d213e39b884eae0b1a7cb8456c98d3e5c12b13c3ab2c4d4b7e08492dead770424b64557782b65aea29cc6870a71540e0ad9502a7db04349f655578d9e555aa4bc5b12aed19ee33d9496a67b1a1c99e573f861e5cfa552c6c315495c962439724ae43058cb90560d82c65832b37c0e52cdd57fe07495fead031224b40560f82be583ab25c0e52c955d0630981c4addb12b4b76566584365992b00c15b2c0132d601f8cb4a8e30da4a38412782c2049aa56c0df2959543e110950eaa470894a91572d81f65cb28ccc3bf23315a1611c9684ad6308d4b58546584365192a99c4a12a65109e343842691e71b2c47954a781be529aa31c23728c551f6072947c9ee303c47b8487d8e6621f2470c15911c10afe11882be9193010446448bb847a22ea551c5271545591e04a9646ac2705dca5d54af891252baaeec0f32c2555fe24795dca6fb1adcabf521389124df2902c1d5240948062449200a3d3010c8f4484f87d6213c909573f848e0fac1c1573d876e0b8c98a94daa73f4e7c5525719863a5c62b80d2a72e01530e0b294c2ae770bd4a045739a54e24143b65737a34e0e0ab9ac5d9058d5cce339867929294b0e11e92c2ae5b08dc1428306ae2705e4a6355118bf65c4a222c4810c5a02f48db84b104ca1114a88972c8a97152c391573182120532b97c04b02be1ecab96c2210c5a07340f454f78db20c12034c06900c202cca7b8440ae57004406657298dca13d2b93c6b50dfd5c960b58598ae4700f442f87b3001610faa5cc0fb2dd11f0ea5c87c2ae430cac095571fa5b65b4224ac19909295c7605280a30d315c6e05a8034ae330c6c01a54c583aa5312b8bc6d9093e1acc34c5715832200d2b89c47d0a6a12dc2bfc57f087d5c4618d831d094d5c3e15e970d81ee027ab85c49909815c2617493912e0f48ac379570585c61bc216ac17703810b3616a869105995c0e36382b6a33346648fa570192261e0ab7fc90b230e4f42b7ec7292ad15bee2df85250bed1fceaa387f3122646bab71d6e309a51356a5784d4adf3240497d8636adef18a422856f58d3a54f2b79d1930c115bc607a92e8addf503caa387f11221044e0bb81372976044c2df56ed805a00c429581950b7d5bae07c96e9812e46dab73cb1f0b922c02b72c24907155b8e35d91b709b95b8636a8648adbf45dc9a556dd83ca42aab6dc1890fd21f42436c10310d9532e0ac94caadb315f40a856d7a5b65a8ab6ac0d502a617ac0e4550981aa034c26f82a32a111f961ba87e502915336aed8660823b0474a6656d389765b4604680df015d09fe13f8698ad9f00f423e927aad9b056c0cb94a2ad97122c044566f812259bab64c08f006e03bc0ad819700961e8c3f481888eab1d548fb56c789e2527ab62d27b112e165ab61c87100d55b063a08648ad7f49ec3fd81bead7b1d34a8f56bb832e06fab5cc1a303110a8630b81c2852f0a5c34582a08ea71d4c39156b78b6a155ab5ac029236d15fe2bf8592ad671184b168442ad63191410956af891a11b2b56c4cd01795aae2ae8152ad5310ac244844cad4f123c2d756a581d612e405756a3811e02bab50c47708b94b7e0ad819725be052ab33c0f503911f9642287e490db05644369666ad3f08cc1bd569d811a037c065569b891611a2b4cc1031d615a5e04a80f301795a5608681509337266c4cc8088ad27025c47e5691821e5292a70c04f29c15a3e00d802301115a3600c802101110cde19b8722a9834b6ca60568b897e02bab44d51f0f795a1e027842526d55a1619b81f8ad0704e419c8722ad0310ac8e384692cff1b7c32540a1844a00ec0b380ef014159f60b094b6acf70d0c8e940998132026c34c56798f66001c093567781de0394780567389221142ad1c22f2b4559be27180caaa0300e4a805661807205942419500acaf2bc456383b11689592e04684b90161591e07991b6ac7f00fc07c8088ac7b11d4212845d087e58b64058868ac4f0f64123877eac4b1cdc1ef836b258a488a163c3c329ad0af615e82c70d3153b629e94ecac1f157c0a5560d820a0cac09255ff84ce) (q (ReplayFast.packedGroup 6 0x60b68ee82550db60bd4baa829d293e47fc1684c2db05a30b296bc5c925ad60de0eb8722b06b60c4577583387b22122c18c3ad167960be34b84ad095e596c01a582d988613e4618582b81825d8404d85be8e8f1d1c39158298be22cfac13d62710316096580843d166d608e19d872297b3461c5ec88d2b0435b9c59e581f958a0ed4549581da2ee2062c0dd6e7266160660218041069d1d26356974a88cf119c3a486df2b35605e1f1943cb01341547f3819d1e415066c0b8a9297cb0b6ca0c4bb7976e2f9416d8c16979760245e5581787722cf2c0ac6cf2445604e8c493d0b0231b6437f467b8ec619eac07d7332e9560063b2918730015f0e94797c30b7d4de69bc979890971b0c34f93828e2b1b6c8e8467f909619fa33dc67b0e2a23ac953867f921a55b233dc67f0cf52fee1f18bfaae735ce44734bbf977e31141da8be6977f0edc1dc8bbea4df1b6c937580d8d5a0ee49c157498db65d22c05c3d5183560261d683ab17cd601e0c981912465537e04094deb00b1b8c8e844c189820e92c01c3950d3160065ec88e8afff0f5c1c157fd87ae0e1abe1c52b0a5a5f0c34c57998d665e62bfdc43308d15fe679b9005033a4212bfbc49f09ad44262ff9108976f0ba41718bb6af0f22ac27f86c52f0d5fd61e093acafe70fec9ab57f18dba1922a02c6b9020e5012bbbc2e32eed5fbe2478454afdb0b8c36386f2afd706e41ee841eafd303d404f57db895e03020c2c79b03095efe0368034af6f1744a67413982f204e2980c1ff260120de41b8904af571b6c2025539876e2b3a9bcd64709e930d604c80c0930f03acb144185830a17a45a844c184aa0f3a21dd5390ebd061eb8c8722830b17a45408c352f6e0eb41eb87270d3e17a40c281870ed623e48d38bd911fe1d849bc818315ca2c2c2e884a30bca16fcbdf8b34830b30d4bdb85e9030a30d41eb860b098106161328185030f0c3c57241858b920f5c393869f075a1dac47c91a71202229443993790706061c0c286810496261c4c1843b0bce2c6a87ec7270ec21464bd54bd98cfe1c441c1443b89f249cc176843a89835edc2e485e9186a0df420087270d3e0eb43b589050f5623e48d384c105d24edc21090fd032e45ac2f2815320091306bdb837d0802179cbed8bd888771304262843b015a1eee3cf87ba986b30d42f48a8107ba2b92bf3c3a507420c641e757e584b60e941d0831f06425d9c34784af095a4a4402a8034986b17a461a8af8a8931004842500f828e1cf4a2481b0986b183c30597b70d3e17a43938c35201e17942f397e50ed6240448288a50f565fa4bf5841d06d22a745858b1b09461b14bf385beafd3060c393869f2fca1dac47c87ef11fe223c54e8a810e4e2cd458d8ae50a32051c39e86c50362159c2719704afcf48d43289536afc712143d9500f986a182cbdb85e90bca179c8075415afd24212807c72716162c6c59a84a30d76146426984d9242602dc35d84a3166a2a0434f876115ca051c39e900f0ed623fc447856708b62d343139759168e1b8430f840511d64e6c1858acea01f2cd45408ae5028e26244c283a7076e5f8cbf39497159e064492f8319273648cc94d87230dc22d1c3a5900f169930d6bdb85e9186a1c9c34f85c90ed2240445285e7282a5fae1748a9cafd30e3c83c5415a4e62c6a61ad7b70e4e1a7c2e4876911fe20f448092fb0bd2179461a8ae52fd22cd45408acf06161cf4a0a57e995ca0dac5678c35877a5e3c29781912a86077c61a8b46afcf0edcbef8aceafcb0ee454e57e3876e0ee45678a9d2f1e2be2bf0c71b0ebd5f7e202939aafbb4a849c857db8b9213e48a35203a4060dd2becc36b06615f5e02a80570c9d204634b829a8fc7081440887e2afab0b8c36397bb28ce066421057d381da53eabe8c5e516615f3e1f093e0aaa34e449309550af9b06740df57cb8b922b9aae3c36106ca0c4402695c7040d4b8e06592e3037d5f2608281248a8700e401e8542aaa30ee4aa857c78ca21d7abd5c6212f555f168fb813a8f4b204c3d257b9af72522a988c03100664c42bdbc7992f6d5f0e12e825900695f0627c970aaf7f145c39e88eaaf7b12bc2569719006a07c41a457bb87aa09241c353d187a64f42bdcc8350c6d5ede2f48b52af6b4b7c20f57ad8d8a5eb2bd9c6e509521a62bd8c45109b95ebe0148136a0f7105420d907aaf5b13e437757ab8e7223aa9f2c823114a0ad437881ff27c95ea636e87450c951136247844caf4f1ecca8657a58d121a5c14f57a385d2108226ac4dd09121352bd0c043007e0a5abcfc4b30de55e761d58a9aaf3700b4018819499871a8434e8cc2af33127c26c57978832102c84251cf8d66473abcac08300fa0bfa91fd77f03e248fc94d57938d5e1a0abc8c17929755e3e12a8319077a0e8a9cdc3bd273549ce3629272af1b0fecbc5c25b07413e7629e8f9caf1313242678698a84b0feca125787914a1bca807c65308b6403abc2c5d3058d5e0e04c80bcaf03522c57250e5a222439420c9064aeff4b2c04b829eaa7f54fc378577d81f6030abbdc6850d1e134abbcc48f08a15dde36386f09ffb1d043254f319e6241e40ce8ffcaeeb10b42265773959e0ed454e54cd890a5332b6ec3b52db95dc68f482cf05ae5d8e11b9762916b22d446c576f859e0b3437292e8aedb03f40e0576b847e0c1a875d0eb081e) (ReplayFast.packedGroup 6 0x627e35292930ca6627c48759518be216baca7c65315e51d1636e87452fad424e0ce909309c64262ca6c6672d81652e74b92011d29652639b83df2611651e3939382a67f4cfc065594587920a7ab65c6bb2501561691987230a56147cac28034a5c70234971521b80ae5b2a90cd21b243110ae24f842b09e962862e198a0a26b44d47ca853b227555661ec9558b25706e4c955943912a1662b95c06b0f6621c43e5972b08bd65061f7983b8da2211a9edc3e927b521f692588bf10f949c639a9222a4871c1c3b552178e72485a0c3c693095e061a33dc5190e6a19ea8bec41505691c4630f983a8e1f187c352924326510e2693883888e071c3c38187090e2245f2c9fc7252e95524e1ec8847908e64fc3839492b27f488c3808846b27b0fac552593b8d3e1daaab6c30d2ad964e61ec947eb26f08ec0fb5935863e097c1d25933813202eac98cf2d20de06747fb52178d96485ac97c7332ad164b639a9568b2570f748cf5929916245dc912573d87b65cf2c2ec0970069493e352924e87330ef41cc57378e261c2c38283ad07b25cccc2e97370ed5649ec4c8af8b24b010c020834cae270d24b89834e87330c64c0c8398b2471a84bf65921874e4d22899cf930a7a44cac8fcf0d03523f3a8dec255077a46f2004c00903cd647602694f4a543065c20f48cf8766233c950932887330e64bc753cda79a46d2b9dc6b52e75610e3b29842b1eb18140d685c131e91a0e25185d109a50ade363868300920ada1ccc3992735646e34b84d2b233181c47d939cb22f0eb41ec938284df09cc074826eb22b0894bad591391f245dcc8259118b862c22c87c781321b0f941ef8a6ab2170fe41fa8a6ab2131aec269558bab16243ac83c3e30f0564161ef88acb1ff1b44c7f5903a43a1e0ac80c6a50ea163fe1f78782b1fb18342df58fb892e16fa1c3c24707e20e1aa3fc7830f0219f4a3f58f9921e4a1298bd317217d52663b186cf09325262c7bc80510851c361ec870ca45f1a742e4843d245e4b5ac7ac183232d0c0e3618782856f09241d682e326520c0c15b57bb8ca623ca8cdc4ff0ea223ec8cd522fa45e5f029eec65325511a0e17186c70ec21a7430f83ad07aa0924994890111f2241441188a50d06469c3d5921928ce5fb4bbb97bb083a108411080e509c21974a3d816727b963ce27f97eca83b06e4a0e58f18e6e603ac77c6db239d63b634f8750a74b06e41d693a4a47f135c2f14399873248fac75c04f009a5ce2c74c6b324dd639e2e89196b1cb4e8ca4351fdaf2a47f2c71c901114a5b22aedd5db0cc54ec60dc83e527616386245846ca34306e48d0527385c649cac6fc09d032963763a1875eb1b710e42aa542fa85e532ac6cc72527214bf627b92fcb1af1cd446a570987c65c22c6ac4ff0d3e180c47d8768b1a70964bd948e986161cbc47458d185c61082c67d21d25ad605e90e9816b19b0dacb9e562f87ca2be2a7ac21b2c5d203e3f0880f29e9632e04680c8b1930a24a5c54f781ee5c34a7b80d8aa3f054c0a787432a3d631e247804500a203dc96158c58782535ac61c17723ad61b60b2810530d9630607d8306b17f54e462658bd84062d32a2cc4a328b162ee014807d02694ed612d93b4b1735d6c979939cb0931b6c12882f5309162de2eb82c6aca74bacb2958638db6094417a9863053962d6452884cb1670eac54e5849b0920b42c58c1032a0162be60a974d19bd5f76bee930eb15b527c14d58398e3e60e2bcec3ad2f39564e0139592b02b1cd4c0a54318e5650c2b9cc7332e714b5e39392d6afef1accbfb4cc38d3e330aa08c6a9282162ae30d952cad0b075cb425517809a545aa84c2212a11628635398a0afe31d14bf852a58d5a4a92c54c5c315fd629e328989c96cb0f9c5b258a581d64b1ac50c43d3141628e4808873314313dcb85589f914a627636284ff0ddd4aa636086ee904b4aa44124f35a106067479a54a9820652a2c4dc249070549ce3509272b1330eb45a9589785ea0b42c4ad2f30ed1624e17a9726b123094c107588f87522b32c46c42b089d622e3ea94cab1131b6427a588789fe1bcac42c5030d421bcac41c6c30ddd620631386e123a161fe27f8cc6aadf13dcab74367809a012c1b358738aaa155c2259872b0fb2004463587b830649f2c3cc7650da2092434158778b862c1a615c503185561d6247855ab0e704cc044576984a25da2c38c4390ab561be12886db05ea0b3ac36d3bb025161ae56283c315255cfeb9f92a712264abac34c4ff0c056196123986498231b44608580f861e0facc07586784a20b42c32c6c3109d618eb4b82d0b0c309dc143869898231b3c60856e58da25b92c2fc25505fd6176b999382b0b716f494d58598dca50129fcc62727f1615e08b8154b0ab61541c152a587664a94c2ad2a10ee151663599458b0a71a7c3b45851847a47aaaa1c319069e043caa15439a87223fa9fcc52527f1613e123884eb09b00bc0ca538989321bbc9c484e4b097547c0aa5849ad2e0a6ac23d49f09b16116361939eb0870924468579389525d2241ac765048e1264bc9481d903a4d02199c1e5282220d4199549587de1b441249494b0835c740ca48d18da61264468583f8d220a72c1ec6cf0ef95ce63648642920f0ecc12386ad120d50f61f7943caa630ec4b9c47b7861a1edca98583b8d3a1a0ac1cd1e90691))) (q (ReplayFast.packedGroup 6 0x2e824c3c98714160d04afd4a0b94162d1a52ec481090e393a505c98714ba282c636c17932b12fae3138b4c9467189c31595a6941746c43cd8a0b14652ef6313862908da17bc2354a338e3a1d6c2ac8a33174265942f18bbd2be61d648d88987074e0da434686930d2a1c7c34386ff09ae0b6414498c907960e9499883d126292ef6349868727992e865948b530b8a2cfa4e9c46b1c95261e51991b10dd21a5438f86870f2e261c0bc961b13a60dec10c823d0466474c14c83a3177a65ec7158dd717421ca43168c6d17d65f7464f49d3930e586c8d8879714661ba43ac86270c560c941bb8213260a2e845a38dcf16a61a5434383b9153a0a7c4e999ac974338ac6eb8ded090218b4a21987d0cc9261e8d887970eb628cc38e871f0ab2261c1a78ba12392337c61e8ddb1ad60cb4c5f4c3d8c5a30f266fcd05076e312261ecde10a7635725d0cce719be30f41db96351c55261e38e875b0ab246c451987590d261a1c313862b236657ec11c832503ee2e84a3182f52c62135c4c38ce118c630546578203338237da4c3c6930d0e135c66e89872fd635aa4c3c2652c425fac6f88e4f1c9a01341108165130d5fae38e8559336d33766948d2f0a76344a5d0d9a7236128ce3ad87591ca646c41b4871d1cca29745058a33010a1e6cc4b83a732b235d42ac853b19be318c66e8ce7265224143d597eb1741625e52e8a33010a0dec0398a0b0eb2399472999ab331266fc1a29896b37f1d6471f86950e3e1a1c8e199ad053d66ae3ac8e3f14ba28cc042807314161a5438f862b03ee37948e18a9d04d666ac69957d38eee0f3a52ec68d0d0e1d648d8823d0dfd28ce3ac8e531cca11fc01e91b10dd2189c31582131bfa01345058a5d04ca66244e999cf074e5f4c1bd9959064a0d046ba8de502ca14eca7a8a3301ba0222be9c04d08fe00f43ac83690c4e055c0be817902e637346ba8d950a76337c6708c6319ce66fc100835b2fa64c52ce7c6270c56084c3ac8dfd13a667440bc9897b39e35d24e9c68d0d2a189c028989713a5674634386952cb61a3404482fd2e4d662650587590e3a1a5438f86870ab205e4cac837b1c7e0d14c938989053e1bd41d14a5d94161d6434686930d2a1c7c3438a5d008205e4cac8e3f324e0e741d18989253529763ac862b03ee379431382131bfa399472991b10e3a35d42ac853b19be28d45198bdd337e079460a8c3d06f2022417c998894171e5c8d849d39416297410189d2a36318ac8d8823903ee041cce8879cb2f365e45a859d1a36257ec1a2871d25f2256c8d895fb068a1d6438e8e531aea1d6c97c8e65339f14ec59459cd9b6258246ba51b196a265e48d8575fabbe356a8d8c7591ca65d7c6f28b510e3a2d1c594869d0c5e46c4ce681070eee65f42ad8343159d67361d38ae506d21c743ce8b530eb64be42aa812106861704567830b287146c63ac8e532ebe2ca44c2871d0e3e1a1c71f99cd0f3a2d4cc93875b0772155454e85db23616736343954caebf1d646f286950e3e18ac29799cd1c7e06143ce810732fa62cc5678af92ebe0e8ace6c52f339635d429d875b1cc9672e1a195ceb39357cc6e659c78d2a1a341678041074e1a3434986950e3e1a1cc93929b07452ef61d38bbd32f567166eb86950d0e030cb4b826505323514a32830501ca138c3ff82a325c203328e4ce371c5614ec6b34e0da3923832ce1c13d26b2176cafb59c19be212e468e59bf99c2080c63159bd82e65a3c9b159bb97f20f745b359b9ad1a46dacdbcb47165210f458559678c56659acdacddf1a3612e46ed59b39a5212ec72659b18d261a1c31492b309b2113acd7c7a7265166b634a871f33571bd41d19926b353565422759a78d1a1a1c3ac86feb34b349471584b91c65668e6998d952c0236c2cd0cd191b6e099c6d957bf8c5618a403a97beb33f07dc1a0829cb33b36746cf841b1b2d666e6bb8d39033a365acccc2350421665e6d98db9064e36f2cc8d991082e1bf4711599584624912cc9c07900ea0bfacc8c6fd1c7d65ee5f78c4d194a0eaccbd8dd6b31f08941148dd0b31b10e42ac598b9bb2385c1958d68b3131a3434386feb30f39642ff8e5494ab18ac021823714aa07dacc2c6270c5215cc2364dcf9b9e18b46f859838d56171c3b759818aa265c298ad315265157ceaf98db2b2ff58dc6de597d953a07945a3597b9a0a07945f759798c4e2d343298b46b12b625431858db91b61e9c46e88a30e3a1c949ce86310b82636acbbc0f3011147266b0853b1c0d33ee11a9244922f374c70f8db91c3a00ec0b484830b32225c93d804f009a245c70d8de9046a4722662c627010201fc33846f78d261a1c31386f709a6331237bc69d32ee33ec5f6850305d21bdacbbc69d0d8255ec377850317d13316662957b17a565d639299738d825552c7bc37531ee5192cb8c48f2ded572eae58dccb2df1c5c3af860f0f3965b63af859f0f3965ae38b85a70ebd58e6b279638b2d318ac1419967846e07dab03d6071ccd57366e695cd1b6d65966f1862d1ca1594e6e18d291b4e039c0b09652b2c700340935347822a4d1a4adc18512b565860dc8a80b2bf175425186b309a55ce694988bf2e711306260839eb2bb0eecaea595b85b60ba44e65439a8721dc2cacc34306f5655e336866f011165569498af2b2a71b6402b8051093e13d2aabc4992aad) (q (ReplayFast.packedGroup 6 0x1e7267ed9810ebd2fae095804f08f64eea5d7cd79034634ea41dc6950d1a189c8d98d028a17189c31586950d1a389c28582d10426020c03f8cfd06162fac0e0873b06d61a543468e2705a207fc37b8881074e1ed46a08db906be066441d8bb5335e2eba285cbeb0a16367c1b581c50f6a4fea6cfc79b32f1142e19286f71102256c7138d9f079e0b243da92cf0a1607141b593fb9b724d0ecb08b3e8a170c943da836b0bf2099434a86871bfe388c6f495e504020a6cb4b949f0962137c70e80f10a164fec17752cf864a1bdc3da86e9259e5794cb752cf91021bdc67e86e9064a0f3c3ce81830e3a1a54343829b31ce5a5a6cfccfd03060c9437b88810d2a1c7c1d283c899fb0c9434a868d1c4e4d0c3da86270c564b3cad48cfd05a2084c04191d706d6367a67ed3cd1b4a0b2467e53cd808218ac314809d021e00d2967c3251c4e1bdc440862b259e510c04181f927994b3e19287b50d1a1a5431382d305a246cc96754438d2a1a3471393430dee22043da950b288651daa85c627029e542c02191b32466027467e550bb31657d41c798dea8ef527c192868d0d2a189c315801b0052035403f821303f24cf416795f5071e0f32a21c3251c4e1bdc440868d0d2a189c06793cd23660b3c3da83c903820e3ccce53cd864a1bdc44087b533164b3eafa838f07914b1e3468695059e282c724529b8e521daa713c95b156d1bde4408c4b0f2e1bdc1df8107153a2d4417484011c091bde1df81070f6a1c5c38f9969069a380c3af87770f32660454e997916a22be45a386f7316a4c3a625c1070f6a18ac0fd8c4b1ba62b3c083997c9c073314bb54c4b86d62b3a505c6270c5627b611a82129103312c71387b51c2a10041b587b514161c7c34a83a31c2a220434686930d0e27b494d4a0b8e3e38543138349069646cc505488180a601544404c4b9896380c08397729c0754e45a94de59afa365431e8d8a99fb366c6bb83571b3d312e4c4871f17d6256c34a8c4b074633f43b3992699fb1c7c34a895b17d6312c1d186270f6a0d248d9868d19fa2ffc652810732ce340e20082ce99ef385c6f783571b0d312e6258cf719fb62cc083989899ef1c7c34a8cf72ae62ffa67bc7b50e3e64941a5810f24660274313834923661a3434a82d132ce041c5a94ce1ab7a36d2625c7b50e3e64941a5810f2466027437a8627069246cc0ef868d0d2a0ee455b8b47153a0b44352973b05b22d44cbc86c12a7e5d6a505d3ed1101261e1b581e51ba5256e313862b0546085c6708627317922066c283571bd91ed63da8a330eb2282c9828987110265c4b7b84730f36256c6fe8de51cca3984026803b0bf2184c6e6816901de49ec0c2960291031ed44c3871d0c5222043ad88b7089e176c2ab81790e3a475cc7348b7810a021c1bd48818f6a0ddc1bc879b0eb6312c2e789870c52113c2448473010201cc19288b70f6a17e4505804514661d6438e86950e3e1a1c2ab8c6d026248cc0458cf7053e0c1c4409927338e55ca440ce3f1c76375c7018d251c6612ec13386ed110133de34a871f0dea0e8cc938e2f1bda67147194c4b8f6a261c02286930e3a1a1c22585db0aae04c462597bf016a1362625c989011122de3cc87b5930e1ed424488b68f6b1ed4083898714661d643138c4b116e0204043848f0f2e0c1c5a691b128e6180467b8be919fa194c1748e10916f1ed40838d030f2e2b94cbc8a9d159e22dc5a34d03930e5bdc9e687b498971ed44c38a330eb21c7431492c72dee113c959937d189634249678c6f82fa0dec03f91b49897261cb7b8629089e4df41d381070872189c6378d0317da1aa4a218c4b0e5a0794bdc5443930e5bdc9e6c629089e4df4959871d259f0d0c3ad8556a58f1ed40838a330eb2189c04080870f2e0c1c8da8d092b9a341a8d8d1c91ca934268d88dc49a0b137c90047b58eb63414519875914164c144c380450d1a1a1c31386290f3a1ba43da8489240252bc22784df0a5e12c437f823d11ae291c68492c70aa613349678ddf1bee34b46e38d6f009a039c0b4950b168e079486a52cf91ea36cc6da803b009a356c68c816531494b1e11e86930e3a1a1c26c855701f647aa684c629089e12c402286930d0e37846fc8e5d1b9200ec02680ef258e055cb3180890aa603ec26c4a47948e121c2428e5c948f51dc73247b597d61e746828a330eb251cc68491c908f2013c3748a330eb2282c98289870d1a1a1c31486ff259e1ed422984b1148e49a48d84a4782d218040778a4725991ed623c804f14661d642979269236205a430080ef0b32291c3da52cf808a18a4b7b844f11ae14bc25888f523614726730863d1bed46c66da863d1b9934263ce86e914661d645059305130e18a472d8df31bba121c026803b1a125bdc2298081096239548d884cd1a5603ac8da92cf1b8946c65d08e589a13282c6ee803b0eb2396c2438d0514664c144c3852f146637cc0268d09010239548da8dc502d2180407792d09a131a4c38e86870c52113c2ea927d0aae1bd426c4d05930e1c5c38e862900e6014c02b844f0eb61e742c099530bed282e505875b2c361c740c2860b0aae2ca2505c2390eb618ac0fb81072c36077c4c3843914661d6434686870c4e1e745a38a0b19be342463986ff05ea307c10183db19c310146f74cdf8d4a1c94b7c939c9417041c38e85c10aae) (ReplayFast.packedGroup 6 0x5646d393471b112976726862b01e203940758e071a9234a46519463196e38ac6ed82652cc9033e5198121007237c402680cf1b120564a3889d30f5e39340758d290e3e18ac07880e501de381c6a48dc3047a518c651817d2385274eab98e4c901b08f4161837b28b60ff49b3978e819f1f240b98e031c8254fc0678e0713a620346948e151a920b0c0698029029d20363e4953f019e381c52e847300f6274c11e817300a637c4026880d024200e438f862b28c6376c8e181cd043622ec10399571ca618f4725848b2a1538563e4953f019e381c52e847302e637c4026803901be054c2d08e4f02ca548a52ec9d3047a66f24e9c6270c52020407b80fb1a92393469494a709be138c4e940cf9be2013401c868d0d2a189c31482d9043a510c1688e1514ba020406780f508d6370c7268e4b02c257f252ece151be2087402680392b7a370c0b08a5d0f5d56f60b986950d1a0b64a2182d1029e00a4b6a5443ab7a037407480e31a5259746a44a5d94ba510aadecdf102e600e43ac8e5314ba389c0b28e4f2b3b15c40a95573890658c43ae8e4eaa7f380c720878f05461012701ce031c0e104cba08dc2aa731bb4a215523a8e21eba701c1731be2013401c87591c06394c3ad82212a17393c0b287af1c9a03bc0758dc3237234a2a3bc0ef037d51c611094438eb2394a9fdd3fb1a9203dc16193671b4e065c8e58dc2a7f706749aecdc3258f05f4bb64e27809a08843d742059ad6307c6f8871f0c4e0da41028cb10406376c1a6832b1591210642083690e2e62ac3af4c298f36072a420c0fd040a0a8c11f86fd06090816102816702d6370cc558e4e840b30a44208e27043e0134315922b32ce518c1328d29006e1ebc3d192db0fce081400780aca45701346ed9633039a4d72420c84106ae47f69f68d889c4f189c2398c9f2c6121061b48cb110820d5c6c48d6b1bb60cac0e681632c42087c02687171852380c3d194f50fce0994103895b1ca618f47258e2709161d7a713c6270c5215f42364e038c4e11cc52e8c9f1ca529762398a5d08f6367ecc28e4a99631c7ccb4834b292121066b58163043e376c0e6832b040a1f9c4208374985303746cf8ddb039a38547038cb11c06370c3f38c291b1205c40e04e1581e23932701c7ff1082367c6ed805f043e32c46e18e031a92037c6948e152b4200a47138375064a0cacace8d6a9c4f0d5c9de8d889c2b09941449465064e38aa701ccb11b861ffc6cf8ddb039a037470182652a460b546b54e0380a232c46e188411b3e376c02f821f0d2a1c7c7018e4106a610241ba8e2b064a0cac6b593cd074a0f12701c2c323e6179c8fe4d9f9b3e381c07180e9082a35246948e2b051e591a6cfc62b28c634a40758e4c996f0254ad04cb1882e03840738e2b1a9234a4651c0950175327e11f86fd0ce131360b081249897659c13280ac9853087c1ab8204983b0b5c60f82d297eb0f7c5fa4baf90ae492a5b6ccb728e238524ccc19d1a71261e5d787b5832e066469b450b983a261c572850b0f6a189c31589990426282c03f808327f61e6c0e483dd16da2eac1b599611b71266628583d10d1a1a5461499bb05ae312c60e8ae50f6a1c7c1ee8bcd13322db41d2836b268e36041ad8de898971a3434a805100aa0b5a614cae507b6142a60ecae50a160f6c60e99bb0a1530764c3850b07a21a3434a86270c5630748d982cf05ae659c17a82f105e6518c028939b27f656e493f86930d0e135c572850b0f6a0f4c6148c81081257e260ecae50a160f4460e939b179930a664f8987194a1c94352862715e60b6417a8ca30ca61b04378922b327530763da871f069a0d244c3850b07a21a3434a8c1d00aa307c16993cd074a0f2a60ec7b50e3e0d341a489870a160f443468695059e0b5c0288c1c979b0f741e98b88930f041c572850b189a261c5e683bf07ba2e225e6cc4b15c9261e572850b07a21ed434a871f0c560e7464f8bcd07b62ffc65881fb130e30a2658c68d0d2a1c7cc1c834932ce0b3a626c50b18930f4c5724c1da79a4c0c1e54bf3abde358a4adc6fd1c05245e360922c8a17142c57248819962370237bc34d079d142e2858c1f110265a437b895b0f6a2adc60e85f9030a2fcc70b8dd31bd20b0c10d879b27f63314adc87572eda245cb3b8e1c97e7307444086f70a162fcc1b5879b27f6380c1de8ace983f189c3158231042530769a188810a16256c37b8ab70e2e1ed43ce86fd0ebe189c31582f70426307416c83a7084221543d38c1f06d654b46dc4c1f989a4ca46244c1db2d21ed438f834d31564d0c9f68c1599c236e25f9c50b12b61ed43138bf3030a307460a879b32d6537c9444c1d8dee22041e48bf31102142ccb486f70f6a1a4c38e871f0c4e0d3460e93fb251256e43ab84910c161554a5d85be983b220428586f7183d2fce440850b32d21bdc4ad87b50e2e1c7c3ce86fd0ebe2fcc1a69981183e2204285996912b630741ff8e491bb218b47204c1f85ea0f2a5f9c2d9074e0f1c17a8c1d183e2fcc1b593148a17389c6cf92c70a1610029fdc7b532dd142e4408e271b3e4b1c1c7850b259f182c947450b9102142c71387b52686367c963838f0dee0714ae58db91b6e365c3ce8757141619b41148dc91b8e36d40788483009a0d5c6bc93ed1ab600e4c36852f2dee577a6cfc6f70ca21a343438d9f0dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x3e416a4e1981f2381e0bf81c09c071a94392924c9be3039406286272402471c26f850d0afa21fc4c394e69bb701bc0e54dc3808a1c7438f862700ae471ca5791750aa615f408f4da7808a1c743148085010601bc03e817f2dee113cc39871d0896155c0bb968f0269362639286a5312935ae3148097099a4f1cb564d4980a604544e94c718e3a18a4638844f2d6e1a4c343957f0c2205fc687d63b09b1327e3138c9e98e31c740408085091e57842ab4c6b8e3a18a424899a92ce5044e04081c0819752ac0564007800e35ac6ed8da7021e31c46a4811318d6032c34986870c2253946e184d31b12067465a8d0e9bb731ac694c71d0d2656c2687cd2918e235240898c6b1ca2576472699b31c96138ca564c7198d601440038d6b279a4a3a52ec55f25bd044e7278c6b0e3a15540038d6b2c8a36240af8e51019617e434986871c9a134c0898dc314ba03bc638810f040a32d46a481bf1a5266ccb8f87f698e331ac947411398d61a4c00381131ad531ae30580ca8fcb1c5c38e805300ae16020a6c05127ed032e0a680071ad6032c6e1817718d616d46d3868d0d26070c93495a501ea2ef46c48e4d09ea35243f28e4a829b001c6b580cb1b8605dc63585b51b4e17bc0e1926901f203d45de814d1c9a35247258d890fcb138c0d18a708197001c6b591fd14ba032c7278e4d0f9b180453b40cb98d616d46d380071ad605ecb3a854f1b12056c52e87cd1a921f9406585ae8fcb15742f794a3293e023c69440cb800e35ac63596751b122974ada8325294a040404384931ca6032c3ad8e188197189c315822d0fca0d5c06547cd800e35ac63594a50202576472585b51b4e02440c487ed0f9a59bc7264c6b838a370c0038d6b0e3a1a4c2df810f1ca21a1c72684d30bfe32d4cd98b0098970a6c1e74a5d800e35ac0cb819d1b4e08146a4492f8bfe2c02420d7af236d1ef62a799ca89671ddc3ce4495821a1ef2156c3252b51081602893cc829b05dc0208053021a599c8ba40cb842637c2003c007019638640908229044a381c6588dda800f39340658e1902c6001c6c48103040a34a415681250fae05344028a5c855b032c70c862b064a0cac1948ddb1c560a3c0fd4205800e3624081804b1c9a032c70c8163024200e4687868d0d0e18ac075814d024a0c9419583291bb632c48ff95e503f6381c6f88e532c621bfc132810706ae1bb486a8c6b29f631c425982ad054a1c3a0a6c103009639340658e1902c600e431386290fa21f5c3ee927b08e658c423b8e4b08da15740a68357141637c2003ce4d019638640b181210072014c625892f10861f5c42080071a9201243d78801092a376c195960d024a369c080801303ce274c69482671c0e08141ba49d38c5618a401f985c892b393442080391896032c70c8163000e352402487af25b624bc3eb805302421a3434a86870c5618a40218cb11c0e125419281250202003408280351b4e025c69480ad04ca64dc8f48e530dfe37c416886ed05562aca24ac0cb024232c470380491c32058c01c862b23fe57940fd8df11ca60994aeb40079c9a210449787d71896014c0658e1902c600e431584951c0e001c6ed8043268e369c0828125064a0ca48ff95e503f638ac6f88e5304ca0a3c7138d2925b6274a003c92f0fae12547038e4d1082312c02980cb1c32058c01c832b2c1a04946d3800700264d1c3d7803f100234a413381e6892b014c0658e1902c604846588ddb065658340928da7020212549a348418196386406e80f101ca03ac0778e071a9234a46e18841012a37c416080d2925f3934402892f14bb03c40728a5d1c0e35246f88d9f846232de1609244925f00e47268c4b019638640b1927b009a37c40658e19196e47fc6ed832b125d32de090871f0c4e46cc1a64c4b88e6120c23b8d9f1c9d274e04780e90159125603b814e819f0b0c9b340cb819e200401c8a331be2013452e80cb1c0e087465b8dc302c2104c720849505460aac6a4965f1c0632dc5198df10196381c10e804d13a600e46948c4b2ca5380e0658e07146637c401c804d019e200452e821d196e370c0b08e4d0826390424a82ab1a920a8ca9c935309be52143ad8e4e892b3934a9c89d30f661f2c349868729f610641328c4b1c5634a4b238d49092a369cbb0838f09a61ddc1e54cb7a396032c7038a331be2033c4008a5d25b603e407a8d291a92312c04680ac989718ac1328267291a376a065d35d196e35247018d29011a033c4008a331be2297402689d31c9a4b6c01c81611896376cb68821b0f661fe43e580cb03424b1c72040cb819613dc0df52c7a7f606646c493651b4d380e65b8d49047a033c4008a331be2297402689d3007218aca3180fb1bb6086c701828931920bfc6d382a30122472c6e18161033248ae3d987cb0191380e31594631bb608f45198df1019e20043e981210e3e38ac1a7832d2cca0994ad080971b4e0414092815911963622626c105189932de0678801146637c452e87d300a232dc6ed92c71b860584701803f012a48cc0808ca31c56385619681249c0700e45198df1019e200452e8cb71bb6086c4e9804d258e370c0b092db1a52380c132965325aa66cc2da8e509c07376c10d80f7047a0bfca2d830705463904915879307be142a65bc051047a033c96d862b008657ec0fb9463064a099469494c12ca2) (q (ReplayFast.packedGroup 6 0x154ca5796451a1208246bc4c719b9a12146d982271b6a013401d8cfb0f62204c05481cd0d2a08f48f584891b8a3424a878c71054631b4acc82fe99f766046e4816b02be36e46bc823d23d612246848c7108965912638c6270c52114c2a98dcb09762c121e3cdcd1b8e12146ad83c71a3203ac67d8c7102c605946dc98c71b9131c61178db31b3e36d40e6804d1b9a089c01d80450c521ebc96d87d319fa365cb518c71296d33f66cf8db501ee014404e93471af2545c1ad80cf1b8133ee1e3822f0d1a1a5434395cd0dfe668414d8a9898e314bc607c4b108a50f1e6ad83c702c605946dc875b1b910f1e02886290c56011404a80350202356c6e38dcd045e36cc113871d0e3e303c0788db71b3e36d40e6965f05460b0c614934726060f1c09287d10fae1f9c402950f03ce37141328489295e6614aca943e878f356c6d98325065a570c6de88bb05121e5c1e34c299b8236cc6cf8db5039a040404a80f31ab61c7438f8d79023e0d6cc6495071b7a1f4470a4c0fad2e37341178db3044e00ec6e38485181e49ec44b80510c5218ac0228095006a04046ad84cd185265c429795009853372c6ad84851b9217ec29b8598981f1c74314804f009637146bc8489295e6614cd4422f9b9a01443498687181e36e41168c2918e2356c6588e4b0072058c26c80f3196e3724cb8848f1b8e36dc07895cd1b9a121402286270b3a16b48e380891b8a08bc0278d092bb532de38b85830ebd31c6607871719f930a660787172afe1d7a607cdcd1b8e18ac11c95fb2c3607dc19283411ab6303c6e48165185231c4266969698e300e413284850d2a1a1c68c829d01d653047138cb71b6930a66e48d5b1b9a1a34349871d0d0e18ac6e585571c9614dc26c95bf28c65c9a607c051008a1a4c3438629091e55fc0c0844f32ee1362605c3472bc9166e3158265326e6682159c44f0d261a1ca9a4113800e0acc089862709be48046e284e31b8d0ace00382b30b3637143148489089e12c4a578627238e015c38e8dc72bb215f46e48d790906302c26695951b961bd42fd8df11b2d302e258852f0d261a1c68c84d92da2154c3df988b1ab5166e0038627181e0314346869309ea2c4c349868d018a13d431480070b3612442279673181630a42ea8da69853001c24886270ce22524314844f0ca21a4c93f963f2a9e66c42e08e50981703143468695047e08d47048df305a20aac553459b818a1a3434986870c4e302c0bb859b09ea396c58a8b130ca62c5c69486fe98170314346869318e213d472d8c0b01f239343138da7162a2c4c3298c29162d302e0628c711ada00e472d86930d1a13d460580e5009218a467d844f091e395c0b284850c4e2c5458986530cae49a42fc851299f734ac01c8c0b090a1a4c34680c509ea039402486870c4e12c426c96d12afe2c5458987bf1cae195c0b287b298e3189c607d201238e17ac0e24c0b8e3a189c3148e550912471ca57844f0a5e57642be84b11b1e166c6b79595299634b43eb87c12da1166e34986272402471c3148489089e17aca5786870aa654d472942b3818a001c02287170d1a1a4c343862708ae31c46e38cfb09ea39841599981162a2c4c4a48653162e1d7c3cd86ff24d2235a159ccfb1cc211ec34984570d1a031427a86950c4e166c7218c0b183e46c46fb82d705663032605ce431cc2031434686950d0e189c37f8e0b05a60abc6058c0d0ca6303a2cdcd6f0d261a3406284f50c4e18ac2cd82bf23622c522cdc0391cc201240628e0b2c9a08ac687859b1cba05943d987bf1c9e38aca808d8f23fb04049b14e4f8c5214bc29b84531cbe12c426696d11a59166e0be86930d0e18a4247957f32e2113c29784d91c5603e46c781c90b36561a687ce61045600e434986870c5238740b1806b1136393c8dc848f2afe05fc687844ea3731c5c3af4e4f8bf2186430d8e5f1cba14dcb924e2b82b262c267dc45719f6037c3148491089e0314346869309ea34b42668da7129258fc11f82351c56382c1558df699f7115c0628cfb1c9e46e40468e2aa373031422b8e4f19f618a4248844f096203343e492db015e38aa729cda7038538ae3148491089e1a34349869509ea34b426689491b4e2a9c715963e9c9f124464f4cfb89220a8c67d8df70556327c7054c7188ae0314346869309ea31c408980071b96115c3148b131c9e194424892b31ca3362458c4e4f8c4e2c54589868d0d0e37346848653162e307c37f4113800e044c7268da723713936349871d0c5235ac266844f31fa49a2089c00729fa1a4c343862909b2369c089844e9c83398c2af8d929a5303f46144c7188ae11dc0038d2918e23902725c71d0c52114c227848f0aad31c62e0869308ae1a3406284f5000e1a1c313862916262c5463884d9089e2bec248848f097634cc69786530bf62c5c3cd8b1098e31704349871d0b7e1a4c22b868d018a13d44a485c10e3a5bac37a8107163231c42ab8b0d0b8a184c5884c71800e31c4cb84e418d261a3406284f501ca012431386291b2e39046a48d7916262c544a486f513a6356c08081591c96123ccb8844f0a5e12c4a6595010fae086432b88851b9a143c37486709c97356c2e0871d0aae372429b8b0c9c83170407286930d0e18a426c8d19089e023425d80af091e1f146e488890bf61432694c5c11a5138ae11a82d085ab) (ReplayFast.packedGroup 6 0x2c1458186530a2923d608980ef000e18a4343869309b2113c248847308a614bc3138e671a662f0c5828b0301661734cba85148fb3044c12080070c521a1c097869309b2113c244849108e6021c0428e4b0e2e1f643af86270c56586c10993048fcb346cb0d8d208fb3157447a862b0fca00dc3ec89d3ac3607e41a38d21082e349247ad6952be11f960b480ef0d261c743d792db0b7e08143f28e591a565b4c6a547e58aba157ca0f8d151b265b4c69b4241800e18a4343812f0d2613642278489092211cc229852f1c96044caf38e5d1a5a398472a8169006e039c0278241045e56b2120c22d044e3874b0d8dde845f15742af95a51b1d04be089871d0e3e18ac09780ef01da146c72f8e5d1c160254a3180bb1bbe38cc11785571ade0d3c29b832d158104be08980072bce1c743138241148e1f94725855709625bdca578073025e39947338e611cb635d429b8b2311ea08d422d8d490a1a36c444187d52cf923d629b94c32a7604044e98db0825f001c38e87e50aae52bcb7b8e4b0962044c1208693025e23d42df4a41963a2c8c22d8b0c91eb01cc38e85572bce1c5c3138d4913a61604af8810111ea290472b8e551ada14dc5918b210cae5982520c0812dd2041c03989d32cc6291c52086272b7e33c43ca850b0e6a29745a48b4116961b0c395869d322e06445794a5d88b6297432985e7162529762f38b1694831a3434a86870c4e18ac37486ff28c6632417a826922da166c0358889113a14548e4866291eb189c5978b2d1656194c3cd97d0825f001c38e87e50aae52bc08996630482291caf387171cc635cc72c8039009e04bc6d78d490b02390447a412f800e1c743f28557295e3964089812f2bce2904b558a5c855b06641564a5d8226001caf38241148e1f94b318e4b0962397c38e8557295e396452e85971cc52976448889525c2543467e8d5291eb189c59788f5165929066c98e4125bd23d632b96c48fcb04bc1208113251e52ec6a486f50a5e587425887e500ae0154313897112d22564a3991b1046a194c47a412f800e0904022871d0c520214041806f00fa5bdc22798730aae04bc9ac91b88483044c00380450c5618a4248967318d6113c120806f026604bc0bc95b9006a02dc64f8797079e593a199c72d066509060038627048248042f791c6944f120c28692c90b2509060898a270c52001c248844f096259cc2978a411caa2974120823f1c36106c7044a41944e18a40038491089e12c4b39852f18d6044caf387170e3a189c5208d290ce229746d58d490dea16046c7855f0f3628da694c1b300e2090411f86f5333929065138113000e31acaf38a4094bb189c69486709483060c0898629000e124422784b12ce614bc02286270c5629046d386710dd22974029810d2e3649fa6d3c241047e3626af48e1c9483044c31480070922113c25896730a5e2904694c6e911e9290623c804f02d2189c3388219047616644488897112a4b8493d950d19fa00ec69e4a278c52001c248844f18d6044caf386930e3a289c5204d0f8836387a67ec1992cdd289e72e805100ae0934ca98d511cae138c3cd8a2694bb23d46d58e5514ba363a67dc7d91a6634bc6988d1b02d217f411395ac996f05a40ad8d9098db157cad64bd1809e01346f94bc39cc212ec6994bc187ca380a401c1671c3d1ff671784171c351f6601d80371a35166e10c92452609146e077851a878f189c31587af260a2db415f964e856734d46b68d6f055b138c3fe4269807200ec6ae42359cca518472d4209897609a45e84113800e044ca7e82090c26394a104c62901020aca089c113000e34ec1048491193e1d6400381131a760ab46ad8db902c6371c01c86290412124422784b12ce614bc328871d0c4e36dc0788229046a19c43ab87971b9231ac2ab84831a32166c2e083c71b6657941928a0b1b6a01343d792db0fa602c40068128878f1a5438f868703be0cac1a6829b178636245e042359b7236dc1148dc701e2356c0b180390c5259cc2978491089e014402286930d0e18ac11a823b1b6a36ccae1804d078e3724abf84d9012a00d408081290fae1f6493d95bb23c20d5ccc28d78878f01346db80f11ab600e42c1848318d6166ca7a42ad8c520824248844f2ce6014402286930d0e18accc085531b92371c26c848301e6025401a810d025e04c46bc927f2bca057c10c8241046a08fc6d98db91b6a36dc01d8357039a03c4a8b422f8d261c7410285be841337341178db3044e00ec02880450c4e18ac6e38485078e66046e482091b6e573465b80f118da200cb978d79021a48cc04a99a12b4e36d4156946498db03c41028d970f7e220c67d8c6d1b9533ee31485532c46114c68c84b1011e57fa636d9811b9217ec28a84b109765a5c68c4209878e660438b875f078e0144314862b008a371c10480eb1a32025401a810d1af266046e4822f1b66367c6da81cd01ee3734242823d23d612246e2855f2a1108261178db31b3e36d40e680f7078e66046e482051b9a371c24282270076014402286950e3e18ac31482091a32025401a810d1af2057ca8b835b06ae37046dc82c3047a31b418283a318e31e4c20042099b6a0134cc08dc91b9a371c2428db3044e00ec3148cfb24f61ec444b881318e236e410484530a5e154cb9285fb1b9508260548db51b9a089c349868709b2))) (q (ReplayFast.packedGroup 6 0x35f4afd81f7064a0994a6096010fee366c0df819d033e34fc1208dee846b019403082190c5628cc6af8d1d260a57ec0fb832504ca5844a6087f7037e28cc98299691bda10346f782190d2a1c7c313862b057e232c9b2930506820e8c6cd83fd03320b0c69f4003816600040328061043246e452381130d2a1a1c31596191aea000cafd81f7064a0d041328e3f046a34cc14e94c10fee224c0df840d1c92112cac3855d0b2d112e6ca99a3033a3554120c0f7019d08d68dc8001045f000c315946314665842059c0012372586c001ca33260900068dc8007025e291c08986290002397400185532c4605e469794bb1b5a5aecb228d90800700041178e572372164c0598113000e04bc72e80ef1cca291c31496631ae200e4a7087af0f7e220c3e982350a5e114c25884cd0a1a34bc26f8002846b00046b881132cc646e41178593000e04bc72e80ef148e205c6d682351ad634ba11ac0010226291cb318d711cba03bc8dc822f0b2600e43d787d32a06049c8fe8d90845f02cc0898007025e000472e80ef23720da452386270c52480424494af09be113c2a985db09621334b31850d0fca220c4af87b281670004003812f148e044c313822f1a5e02cc8e394af0afa14bc2a98d912a06582a059d1b906d208bc3f280011a5e044c0038e5d01de291c2c98e57046a12c412096f7016636b4b5d96a31b221efc3d996452cc50906003812f022614bc2a996632c161ebc96d80af001a5402059c007025e291c000822f1a5e46e41b487e50b26395c11a84b102263974077862b010a021c22594bb2cc6582c3d792db0fa602bc059800d04ca04940fb83251bc209acbe99636846b044c003812f1cba03bc3148453089e14bc2a980852cc6582c3d7806b2a06205c96d88712a023644686800d002a507c057855d09ee5a82117c113000e04bc0008e5d01de46e452386292c461334b31960b08a6113c29780810912164c40b94b31a190006003812f0226118c08980010c0246e40038a4708e6164c11a81690c521f6401c806b11360904229852f045e1652120c007025e044c3008169099a090469647d98226000430091b9000e04bc52384730b2605a41b486292c16154cb11817908a61f643f28d2d09622216b6b87ae800346e40038a4708e6044c31480010962114c442892f0b2605a429783690fca4b42497c12f000e291c8dc84730c52000425884530a5e154c442892f089e02140408593022605a46b59697017a00a44e98039102e56b46d4855d0abe05446bb49d382d235b46ac8d3519fa650c3e5492f8b26044c0b4822f1ade00e4ad648858226146cb4b962a8003001c097811308c604bc0038a47237208d423980010b26044c0b48369125e274c3f288850f5e01ac96d88892d46289c6b68da90aa65e42513ca270aa6586c0bc96f70fb252ec04080870a2a138c6cc8d390dd21bb46ce83071b3e0c141328d9b05464f5a513c4df1ade356428a84e30dda34d497a8d60910b164c089816906d21f9403588891136227444249d3800e18a4b1184cd1ade35b427196971a6924be0978007148e46e411a84730002137c2c9811302d218a401c87af00d64b6c3e98889113622740018885099a114c29792d0910b044c0b485c10c4e34b4695851509c61ba43768d111a3e182c07b823d060e367c182859704ca041c68e82a308b64f5c3308cdf19f1000e0978113000e4b5405796d104ca022c0068127024a14bc19283b52dee020406a97d31a8900062c9811302d20da400380450c52000c29796f708a601cc266962b0fca1ebc03592db1112143472a8d2d2d4636ac05796d10002353c2af93471b1d1f9601c803b006e1f94689459394662f42001c11302d2000c2c9822f0a1a650c441422f8aba044c0b48e55009e157c6c78173283e36ac40b822f1add164e003811308c7037428d962b012a5ab2001c1690b262244433800301de03b428d8e551c16118c6cf91c88007164c44b8a2700063952239c007025e044c3138629240212248e394af09be113c2ae852f096213342ed84732c562212239c12f000e18a4244844f099a52bc2a981130c02582c2398d2c910b05a42c98a27113634b401b895f00d508d60898169000e189c3148e612c3203bc11a92010912471ca5784df089e157429784b1144d08d608980071cc203bcb0c8169148e18a472d804f110a34cc01b87af00d64b6c44482352dee114c04084b1015e5b44286808b1aaa137c06a4235822605a4003812f2c3222146998e6101de291c72d804f006e1ebc3e991b90a5e154cad68d750aba08d4093817311eb04040a848859cb6013c0898007025e3984077961902d2291c3149623099a35d422980390a5e56b43d782350fa63524b3e8db0902f0414a8047d99ade52ec6d542418b6a0902239c113000e189c8e394af0afa14bca818d8e8483044c003812f01ce02a43138d0d0482395490084f11b850906082808f006e18a402794e12a021efc2978c0f015d04be0978113000e1a4c34386270c5213642278491048211cc7328e631a5e12ec4978b051606194c3cd8b0688e7044c12080070c521a1c097869309b2113c244849108e6021c229852f1c96579c0b487d90b26224c44b92db102e221447a888501de29744e9803709763964027927b045a089c710961b1bc5274e3158d2b009e274c67d4a5d8c4e) (q (ReplayFast.packedGroup 6 0x2547198113081a390a0dec095022506ce03080dd06b6541a031c06300c2217433041138586034a003c7e302910006134800080070864115822d044e112c6ff40018006001c000957f3302392c343869309b1000e0d98113037a000c003800132e214bcabf848f055a66146a4998708e6013cb3e87d708c617fc1178e0a88c7001c00099710a5e06f408982ad1a9211ccb3e87d708c61f24abf81b3091e6614cc3804f02ea014c0b08039008a397c23b8cfd24f6354c10c9976855b001c0d98113037a058401c8003000255fc28687d7055a397c7078d9300965764cc3847724f608ac1148e670eb23882156c0070a1a1f5c0d9811300060004abf85ff1c16363c02595d9330e08be1568113037a058401c87591cc21f3c117450d836606f4003800132e214bc089850d0bfe532c6c7450d837a001c00099710a5e55fca658d9288c7001c00099710a5e06f408987d32cfa06ccabf99811c9612c41e394cb08c611cc6a48d8f0bfe364a239c1b3000e0004abf81131b5617fc6d744638002345ca728d14878f4b6c3e99963015d06ce0018007000255fccc08e4b0d261a1c26c826908c611cc0d98e611c22164c1148e22836711cc00183c7036608b41158dfe878f11cc24283c683671a34343800308c61bfc00081b30c1e28f20d9c1bd000e0004cb8852f04d2044c23986872afe6604725869309b2058400184b10366143440b8e2b0aa61734cce45938b26013c23b87b48f9f000c313862b0432084cb0847b5822606f40b08007000265c429788171c5636c46a48d948b9b35246bf45938002576472d455380721214376851511061f54b3c450d8226001c000957f330209a43438e4b0d2613640de816132e214bc40b8e2b1b5635246c744738eb60002231c75700010f1e08980031b110ab620d8e1c84d3000c089823581de03b470541bd800e0004cc081130006358420d875b1ac5000e00380012afe660472586930d0e000c26c412b833a52b2001c007000255fccc081130256000c6b985ff1add000e09580033192001c00099710a5e55fc08981bd046a17fc6a98daf2cfa57643e8998725c233f211ac113000e06f428d81610256000cc64862b28c60004cb8852f2afe123c6ef8d4f1b560124aec8c9f330e3984113847b102d06f608981610256000cc6480fb000e0004cb8852f2afe123ccc080450e3a1c7c02880951b3e48cc080811f02ea66140448bd1330e086411f81bd2a0211dc23d8e60837b06f4095c0033192001c000957f3302392c25899710a5e044c09580ef1cbe35bc6d5967d0fb621442e5412b8006632400380012afe660472584b1022606cc0958d6f1ab208d469a819904d21f3c97088890fea06fc033850d1be2138c6b642698226066400380013302189c67e947b1a0a35b211ac62b28c6001c0009981025635746b78003319209a4abf8e4b0962123c08980450e3a1c7c02880951b3e631c9198d5f1ac6047c026821b02ce66146b684772f4d04ae00198c9000e0004cc080450e3a1c7c0958051012a48cc08f812f82ea5672095c003319203ec3159463000e0004cb8852f091e044c022812b258604bc11a82ad1aee18aca3180070002660407d8045091e4b0c00198c92bea36ac38f834d0d1a1a4c3138175330a022427a823f0462366c6d48db109c630ca156c10503323ac211ac11302c2001c00099710a5e123c6a08d391a9e34f469b8225330a352c0278477102d04be003800132e214bc089813f025d04ae0898161000e0004cb8852f00a6015c11a812b025f040c75887b5133104ae00380012afe660472584b10226362c69b8d7708ee0ab2001c0fb0c56518c0038001091e660408980450d1a1a4c38f834f000604acc6392c30a36014c02a805709ea04bc11a83c71b1634dc6bd8d8509c60cb44ee43c78226001c000957f3302392c25899710a5e040ca658eb10fae1f6c0ce880510a2354c69e8d3f1a8a59941dc85cc846b044c28d8007000265c42978d4f1b1e0674b43412f8d261a3402b84f500aa011c02981130a360584003800133021c7c1a7957f0c4e661c0978ddf1c66353c6c7832d033a52a44f3845b13b904be003800132e214bcabf81130bfe11dc6f18d931bf6086c715412b8226000c0b0800700026604315946304d265c4297957f0bc204ac3eb812f037a08d42ff8de31c420894aec8e59009e0ace23b927a846b044c00181610c56518c003800133021784cb8852f025604bc0de87d704d2123c70e8ddf044a576464f8c1f17a23954730822f88f649ea0dec1bd022504be089812f01de08ba097c007000265c429780030226058431594633302178409587d30faa123c3138b6d057e08bc097865133224a22117ce1d082e38ca097c113025e001c000998104d255fc72584b1090a389c1e3950d2c2904beb2a8e228007001c000998101f6123c08980451ace000c02992c328bd000e0898007000266046b38d5728be044c0ad8007000266046b7957f1ae617fc07d8e4b0962123c02298c7258634d402b819d1ada11dc1594001800e04bc31480010922113c2ea9672800346e400080031cca08845198df8800700048dc822f000502ce315961128c64c12001c0010006088405991b90226118c6fb86010469118e51991b888971a54343862b1ba2667cafd4235846a019403082190c56357cb088d1d260a) (ReplayFast.packedGroup 6 0x154c4be81230cf615fc98685770b9a1c9c4cc895514265d2c50149558cf6048c2e6857f04a215dc4aa88f922ee2ffa4fac04100865e841a882d913c30da498a49558e4e00fc021993b25ae0e9c1d695991419154e33d81230786154a33dc923024615dc33d872b0e4e2554508861914a125b61b48c2092ab048c4aa85cd13fe613c3618a510f2e293a4aac3a707564c7c508467b9246048c2e6895506324c9c33d83ab127519ee491895502460c642e6867b126a613c49d467b8612048c18c896d0aee173436186cf0d92281433d89e113f2280c4fa92a31401281618c8797142527865e185cc92db27842bb85cd140a285462a83ab309e19ec36186cf0d9228ec52f8a2b2546295a4aac5cd124627840919819126a0f7c1d3857712fa186449d984f061e1b2433d896d27f22552610c3df05d24b1492e4c1587be2f0e98792a7122622b24f0c93517864e424eec737075a603a091c9e10246248a299d2c50f05048e4f0896500ee01e41bd89dd182a243c486890b25f62294419883d126a01dc03a807900f657542e687370d3a1b0c2bb872b0c3e1d8c151803f00860114185836b329223a46108533024642d43188eb527ae0cb4074962498431a740208043008a3dac7c283310c5a0e9c5c682d92f4130562e68bffa4ba24d25c6c6c30de12ac625184da93c325944f083b503ca15dc395861f00ee01e41bd89350aee17343b180410086011439b836b27963dac29990b493d718543ce49e184ca259403a8079171a27ac5ff830713d20ba44f08ab0981f01dc03a807900f657524f0c9e90aee011421e879913c2140c8804bff971a1e5c4f54ab19562276a5c6c9650aee1cac2e6939111f245dcc8289d494631b0c91a49dfa7d24bcc8c045778aee25924e9c1ff26351ffe0258e2a8aef2ffc2bb89d3008201149ce85c10ffd184639292dc8aef27dc60789f717fe24344858833230e18444d38577182a283a308c61131b228c2308d30f171a0794185872d076a52222bbc6110afe28c42bb89de982b173401f8043261e269c128930d145e1b0c34e993f1462154c35c83c3074e0a6c4ef82d92c49303ec8285cc97ff24d45e1d9130b992e364ef8a0f171a4c7a558c6b7007e01145584b8d93be0efc5074ab18946176426d49d393a625f252ec2d3240e0b32523c51f0b9e16fa51ec5cf1467010402287fe944f012c97b49dda61a25d23dac5d509b917363da85cd1309274e02080450a3e175c2ad49998d4a1a7c527492fa7461dba465c69f0edd224e1eb979d20dd214681d832d20c520760208045324a2036390855a8fff147c2ad47e5875a623a2e6c793008a0104759873f0a3e15643ab85cc8fc7406ca1d8fc68b9b1b8c03a8019003a007c03c807b0f1e17342f984690c92084c9ad929104a20c1a3ecc1b912b91f5611384812a051ed63da89848f9f411484d862d21111ed63da894c8f931a7c8cd47b580ee01ec2f499510bd21e444ae891b037201dc03a81c30be225f44aa87270b8a16149d293a7213a1e3c49d83a70b6a5e2a30cc3bf263d18461e085528c1b1a9435689ac8b9b01d400c85938be603522bfc3bd263d032e04680df0196632a1d7d411075e20722a9c2510d72596a22ec42500d65a0c438852f297a11722a4c4893119146ea58960c8a1b0f941eb8bfe88e70394b6744638a921c8a225c27b272d111690e990085431cdc568426983724e9a11ac32b1f2d06f63538ab0819f06f411780cf038a35e20dec22f019e35e411a800108721a4c3438d8f01ca34dcb4b861909a5033e11a80cf01ba06ce00084390d261c7434384d3296616fa067c1b3019e037400084390e3a06f42ac817f054106f6067823501ba1a4c38e81bd288e52cc08398fd0bc506f600084390d0e1a0c0e280ce8367033c16a8234819f08d411780dd000210e438b86930e3a1a5438f86870c56033c6cb8dc701ca03c469d8db700a202546cf814d2d2e591ca318ca31b6a047c26982651b6636f41d181b32b6a3724134823d2b9e47ac29784451b9a06f42468dc11b8a16041bf835b0abe314a134d997182a2ae2067c22f1b8e08d4117805f00c2037431580e501e234ec6db814d040a518c0678c28836708bc6d98d9f1b6a073406e871f064a0d2409694650ffe06cc4068dc0829b00fc3158629029908d62258269046a03a406f80eb045e037400084390e3a1c7c6e38d8f1a9e382c72e8d9f1bee46d470e8357039205dc2ac8d6f19620d3429d8ddf06563082225c23501d608bc6e380e93156382a156c001087218b46e795c906ae35ea134c23501d608bc3098dc6846b345411a8d2b055a08bc68c80dd000210e4349871d0d0e57643068d2f09b634c42aa8d2d096e14d40728d1123f22e341348d16855b08d4695822f1a32189c314926908d613c4231426981ba06940d18d271a2213c469680d901e20b0c68f4235846a00042128d15045e346402f84390896344469680f11a3e367c68e82ad04d217e430686111a62337469784b70abe15fa156cd131a2a000421c871d0e3e05f40bf8cb11a4233742ac8d1b069a0cacb204269845e09a468c42359a2a08bc68c82350abe34bc30882ac88c73444225c0e51a590ab61178d1902ee09a606e81c8846b00042128d2d045e34640bb805f01ba000411a8d312a224c84697423582ee5782117d62b046a03bc06e851b1946)))) (q (q (ReplayFast.packedGroup 6 0x139c4838619024601d403c830505c629443ac862d2219139e483812300ea011403c830505c64402152c4f90d42303c0208043008a1d8439482a50ed61da415384bf218e0cb47d042a7808200fc0218e75065a3a8a152c4f90d421b4c24c80751342173400c812301ae007403c890111f221ec45286f30dde194415384e71a9a115c46897f1054a084478e42a789f21a84091801d00f20a9c15588d1041e37d24d0c5f304e6241c4d085e71491268630c899f8bf21e724bec1a103523f024b2c78f20a924b61e497a0920f241c496495d8c3225f24a6c4a309ad241e139812300ee01d400e807900f6083c1bd931b120e1e4c5048a5b14a5241e09182730f2627423bfd3e91202207c9a089648e1f083cbd446198f22173211ac235222e0cb47c545cd84e6261225ac2730bd22612139c9650e1e186412483e30da2048c03a807912ba0c1425a97a1074e1dfc46c884f007e010c13986b905361a5c4cf869d2fda1e642e6803f008a1adc26b44b58c320df4387899f05c60f8c091807500f2257418286d10ef6010c02283ff215a43dc25a88d9120e26b44d389fe920f1a743169776896b186438786d122ee589c25a46198e1e267c17183e3024601d403c895d060a09cc368877b008601144a68619120e28444d083ff13de42b487b92550c5a562a4a6c70f133e0b8c091807500f2257418282730da2010c4d797a124720e9c4a6892c935f248c4968965133e1c3c1f19751103226a68bb8302934f0eacc2749a38d3a0f8c36892872452492a4cfc95d12e9263e25d910092bb1e5c139c27312f92536b1289ee920f048c03a807907860c14bd04235864e08d23a4c6bb007e010c0228c5287eb170491642738246249c49a874904e61c9c3928a2c84e7241c139803f008a0fd4c2285c109b912d609184b5133924fe0918075007e010c03c86bb04aa0c1414d4907927e0f8c483493f84e6048c4de874913824b5c47c917724ba26e2483c93f0e92253413986c30e4e17249cf8934908f0fbc526474982461d2442388f922ee30a44de925513e5211e51985c1273a25923a4c84704e61b0c51985c1120e635c0918041008a3acc3a449078a061a7c091890f121622943d386f30c221dbc16c83a72f42272416e89ac908f28f44ae4749938649544fc427392ea09cc387c123124d09ce4c78273124512d692a899e84e71d2413989e3231a23e48bb925513fd09ce03b807500f201eccae82450da2268c3b1807700ea01e403d93290e1e240497d8273096a4604aea4273a65223e48bb92551202207c4d182450d5609cc0f289d48e93263c09189a7108e1d244ce4847931e268c4d386ab0da2241c4d68a11048a0ecc4234907931e268c4d386ab0e4a241c4d083ad252d241e39289071275269e091892712ca0f8c3688319324a0da40208043233a0e9c4d186ab14021c94701931527060b6c39a89a7135e565c4d4498f8082010c4c789b7077a46724dbc98f13461aac5008123136e27644dd8a110da20f8c39293830e6e27ba4ecc9a30d56048c98c8a4d139264fc4dc49b78082010c02283a730320d44390875b0ab20eb4507498f93461aac4c789b713b627641d6947893b31ad44f083a72cb609541db89d893c328044ed89b70da2263c4d186ab27061cd439b89f90082011475989f693b71c9439489e2936f263c4d186ab1402048c4db89c10e5227241db9329249a23e44e59177234e189c4ed92230d9e26fcab691dd1375276e0918041008a1cd475989c29347048c4f089f513d22814a2c89bd13b6268c1f18a1f0d4a048c4de86d1007e010ca068a0d04aa0a6c1db82d92c4a27ca509c6d5329927a64fa89e1140201040228a2f144227a44d886bb149e1a9450a8a130e6a3acc51c4a15824627341fa8a0294271ca409189cd0da250349c18a13074e0954b2d49f593c228040918a15178626f450f89a307c61c9435289f5074e0ef4a3c8a0c93eb4c7c4fa83ad14192f0e0218045140a00fc5e18c3318a75e9426b4c33874e0ef461986790ce61a94508884f13fd30ce0918c29138228b49968a0e98530114020851f0baa156a5e1cbc3134d2936124983a942b2784091807500f228844d883050086293c39289990246273401f8297237a0e9c94b8a1293c3280409180410086285452689cd149e1c944838a13233a0c641d3992505b60f8c4f04a4d949a048c02080431852467418c83a7324a0da45e189bd143e0b6c1f19314985330a45e18a0c98531ab41d98247328230a2423c3ef108d30a6091803f008a26f498c97f7108e1b3c4df4749939226ec4dc87250e912ffe1d9884697870114caf4a4d945a1c9409189c107720b6c1f18907262a283c1b48319324928560918a15136e278c36883b907c6640c9944a1582461ca41dd8a1513924e440f288ff1066522c4dc4a158da2463447c9177320d280649a897514021c9c0918079003a083c98d89cb0d922724352873707be2774c06924d137626741d382550d6a596a500c72724aa242c3d392d7140251644ed80410086287c4ee9329141a0e9c8ce4a01a4aa243441e86d107ea01e4091801d041e1cdc50a86a5140228ee1019948942b1c9c1db9382940b1acc35a89a294034c6c52649fb91aa255690e98528cf71b0c1fb939e8b9b27ec28189f28aff63ac3304577a34e45dc1f8947e8aa7243c45298828247) (q (ReplayFast.packedGroup 6 0x495a4e0c019246526fe00c91d8806b006401a4089803202224dec15f18d9263e4de898f221612e4881498f897e263a4deceaf1d5612dc75449bb8bd207124dcd0f321e2138c78f49b78dae5eaa4d9c71d30e200024d8c725248d26be38e8719309526b6c81993a93571b3c39a877d23264bf24d3c15d02910ade1ea82b68567013c15943f387e64ffa1e3c0e7078d26960bd94c6934330f4000499d807664724ccc6b53091265635a986286671aa419949458db2251249fc69d127d24ee49d80008e93028c3a4407b89f201ea239c04908e50ebe12383ae930b1a94c9f497587be2f324b2c5c5322100760ac801c89570414b354075863201d2020c4ab0081044e07b811292bb0fb4bea4945893e4de249fc6c1250d24ee0908cb2926b1ca4a98492d8d1260ba493c6a32ad5248e1ef975c923700f4b4147b980aa1ee2476c3ab2b5d22a62e288a891a71a84be048798032124c11f92d8803b040c092400589725c8c3df80af000a004400e481d850a52e2159c0ef0565205625c82728fb31d0cac8477f8d6e476a0e4c019300e4a3a0e1c05100ae072425484f50db225e44b0877f0392262402b80510952074c3ec9293121e242c97d87a7102a20740e18980903b262448f87d9252624443d4881d1282140c48d85c312a1207602880570392074c4c484a909ea1dfc3ec9293121e4bec48587a7102a1a3403780230042462c0ca89810a3e1de41df9767026a1c8c3a68556902b4b744a0869f09a610e4a9e89688fb3072402b8051095213d436f89708eff072402b8051095213d436f89710e0e07244c4881500ae014448f84a92e521dfc51b89c711da0fe4486883d27fe27f23bfc70100ae01440e4898911aa243c45284a92e521dfc4a085030d425fb4494477f8386260439289688387072402b80510952074c26c8989123e5ca4037806d0046008402993490efe0f040e1819508061f640dc87e2902b17bc0e447a583323bba25ec51d0b3a155a0e9c6850d1213d20e4c989123e07240e98940841706840d48fcc83a7128c0368021004e01ccb7184510a3e1e942fb41c992c22524367876300ae0154013805100e612c427b8499089e20740e4933b1e763c746a68f3910f221ec2fb84bd084a11d4469890f0aba074c9f992852526118440a820a839313dc40e84b100a6072480484bf2c3a3a120e4c4f7103a12c4037806d033a587449184bf03924222491c06f00da072474c481d80a2014c40e491b80a2014c8098f3f033a181a483ce9d2132221625c908c903b404c79f806f00da015c0e490928fb30fdc1f889f08f4b015c029859d0e8616023bfc06d004246da3b4cf3f033a404a3a4c01904be5c5215ec2bd29ed1c3e1e583cf07260d32369cb8116f2171c5c344f3a3e613ccb86446382f6118ca634619809a1e94103460d806e22122f6c197029517361db83b91509139e01b80eb0f6112d623e803d01de059c3d743bb806e037c3d142a7837250dc18142a58836104487c427381ce5a8a091c47d090a453a068c039006e39c2053c6c5114a21ec27c938880f7126436284e480f32d4c2e38b3e80ef091c1d597fe80eb0ef41a4404582e6547a021c03b2869010612e80d1014d00fe28184f91905007e1aa9668803b00f425c847d26d5006e3428691053d00660918927003e257400c801b05c6280cba68a4e80370f544ae83ad049200744cc801b0ede4ca43b585c10e0e1c9cc4d91a710a610741b4881d1459006600c893a803f1e4c2e6401b803a23e448291a70f560e0c20e830906d2649200cc273130a006400e8041008646741de812300ee01d403c807b2ba20b6c4914019803e17b403b801b029e007403a8041008646740e080190246034c1de999300f201ecae88935123625141ed80c71e423bfc76f838f032e3bca00fc077003a01d40208043233a070409183bd332601e403d893512361f64ae883db12c9007630c8123003a01e448385cd054a194400f8a5f14a2194c3878a56803f007c01f89a1142e241c5108123137a1a7c60794db12022294bf684ff096a286a01fc123120e17344d08c0f09ce183401f89b1133a2694a6d89010f2a2294c7989aa807f303c3948123120e17344d0803f139a26fc362970509fe1e544e2403f981e0eec15382dd048a00fc02284dd0b821dfa153c4e7024601d403c8907060a303c30c8043149e656c1e796dc854b241c00f8c0f054a0a9c51084e713624c2c52742a7854a007c6078619054e288c27389b326162942273c12300ea01e448383050c3224fc49642a7b1c6536a152c123120e007c4d08c0f0c32273c4e689bf137a1ca43629555133a24fc1e48748803f2684091801f137e241c51486c70c3228ac35585cd181e536c1718901114a1bcc28187951449007e0918907054a273427c86c50c32273c35584990b9a303c00e804300f2007c153890110f6229427286ef08ae194427397f10422272c31e90a4803f303c0208043008a431c7d0832b223a1d642e68123008a268400e807922aa1c3c091801d003e011403c807b042211ac4e590e10c7a4532153c6ab0e521dac3b484bf054d139e091862d13910a96152890712e90a9603a89a10032048c06b8619008613e415284e71e2a031c4ca44e7920e139c0918075008201e418282e31efd139e6078907024601d403c832b09ce0c1417190e889cf) (ReplayFast.packedGroup 6 0x2bc434e865315e6192c37086df154663cc574499f8632355456888ad12261eac48788a52ab6267a2edc3191aaa2b4457783ed15ee1e4457c88ad12261eac48887a90f2e2bd42c185db15d634f44cfc99f15cd34f628185c30c05267e18c83ed15ee2b442ec9349058e0e9c54482e9140a29b22edc3191aaa2b4457783ed15ee1e4457c88ad121e22943cb8af50d860c74c5b85d715121a8c17486f30a062b9c35b927d140e533a1f6c31915a20fb457c8d550bb634f447c45db8632267c5778ad107da2be439b87611aaa0c7439083091ab2176c57587270bca639c2f38a6d02aa2bb40c18ae90f02051c28c890d1222223c47587f1201e36322edc5db1ab134f68bb88ac8bb70c644cf8aef0bb62b441f68af90e6e3554390871b0b4e155c69e833908721d7c578879b0ca21a943928af5325218c26acc31915ce4b5c5758d5d0632267c57785a70e421c6c2e085571a7a0ce4b7695610ebd355e2248034933f0c6418d8d5515a20fb457c88ad12161e9c486883d121e22942fc87370ece1c7c38d83091ab235742e38d5715ce16f40e28d6115e21c949949391151235ac55186d1133e35b436a91cf04864c046b8c90d107a243c411917d06bd35b657982170406413420b835e9ad71c7c38a951b31022bd4574989f15e5358657c85f90ece3584551879d0e3e5d2457898d9151135863288d3f2d922bcc3338af49abb4e745784d5986320fb42004d578b8a171c575927d15cd0fb63c7831915a2355418e8a6d0bd217c40aa8aed028e2bbc53681c503723f1a1f4c73515b10f9e1f383ed07d22a821f3ca6707ce29aa6aacd5507ae0f4c5354d55863229b41ee8ad09aa70ce48e943b38766091c3569243070535364e2922697ff091c5ff4d458dc250126a0c2470766213a69fd3eb24a934f639085549a731a4c34684f49a6f00e4b144d3582b253b2699c4850a1d1f1623a842509c6592c22f88710f891ede3b087b691cf0f541d488e69a574aec20f815b02d2158a694cef3202a06747d74d278b0a4694c6b4d218a321cf49f84d058056341268fc1d90425346e09f9025032e067477e4d17a11212fc74c4d13a2924314316913c946f021409a8a3698cb1cdc399873518c9344607b808884c7098c73a80ef1ce1098e07580e71ec5076e0ed82631a0b00a41914cfd8aee229c3024cbb8ca632ea67dd1890605305e8d2830283af075c0fd4785818e1e12604cc1709f2302266fc50309ee2c5a66ecb3b160213e45884cb38e5618ca63ec26b0c5a2a5263ac4ff157d00fe01f8c7d193100fe01f8c7b09fe31d25fdcbfb301632725fdcbfb07de0fac5fb4c6d8e6e0d7a635d0870c5a41f2633c087010616ba630c62d090251b2199c651066531562819436987b42fc888832b1f1930ce25684af006930a618d81f68e8f14943a34c0fb02649725e6c30d07520e0a5e1c4ad030d23ee30388fb0edd297e39185550872000252dd6ff3279295eb8980830472531c1a54a5380fa0dea528cb3f16a2140c5854a4f8d86091c17483d90756589c508949b11b25e7a526c3df0e6e0eb41878a4992465ccc47c9524948f0ee41239492947b1a8428192a88d5f1abc910495592aa635a51cc6c9230528dec3a855694670f649119189285928be1a195a8945b10bc2284a2b84a26242514c3490636083a512c1032cd5288e0af84790abe165a510c3df2146641250fd6a5097253e2407c1092d71003e1169914800f087440787cb019200340078006943705ec2a896a6942f051c92c48e991d2242a2b0c5830ac1285663392a318c1284612386c305d2609c1384a0f8e0e64ea473c42125fe239a502c3dd037210824dcc4a1086d24ce3a689a486b31a7ca2598d685ab00ec01e82a58d4a2812136c03700760ba4136410b86b2283c085879b12e5042e2f2895312d624cc2f485cf0b4e147c2ab93850bce48042f295a512d600f4000810b2752284416a82a508b6250a16ad27d148e5e3cbed42a585aa00f4000951d0dd200ec4a1874b0e9e0a948219091212a5cb43769058854b26e403a9545216e52e41c782a493735cb41a38a151372106c8894a158832105c8734a118bce48044b58037007a26341a283470c26250c22d994b1d6e105c760410b8b9e169c28f85570bca56940988a1124fa281c309810a9423184c2e785a70a3e155c2f295a502624e140858a07148e12bc05e80812a95281e04b8194821700dc4c68345068e10040858e971cf2157c74d498d806e00ec7508ea50abe39ea499c5e912560edc499498384720dea499c69f00761ca4a6d88ff1066522c503932513191ce61d683d92446242c8c387a70eda1c1c8b74359941e25ac508894b0bca254c39c845b13064d2cb9c890d06b224ca4c1c5e9130528462f38942941f1e644bd4819ac4e206449348f38e565bd245fc8f3117e4d2a506c147271a46ba1acc88f0a3243f41ac856694131ca4a454a058e4a18da00cc01932ad280e00c9584830f00640c34a018032486a4ffc01930e527f600c985a93f30064be149f780325f924fac0192f7927ce00c971093e30064b8c49ef80324b0a4f4c0192b19278e00c939893c30064a4b49db8032523a4ecc0192359275600c933c93a300648ba49cf80324b6246bc01911ad273600c92b0838f00640e349cb80324ada4e4c0192479129e00c84a6938b006491d49c38032))) (q (ReplayFast.packedGroup 6 0x39ec76e8fd9097601241e387ae933f39444cf94cb0fae1f047418e6920d63a3cb698f009d07428478896d31d3d267e728899f1db53a06793819f1dc139d60248eee90db06744364c099cea3022715cfbb033e40d260ac16302c205647e14a2b833a06845158fec964730545914d1188fa110a32ecf7f221a4404874865d1fd1158e7b18e991c56158c7e644ab80a23442239d05b20ae41447ac905323de405477f8163095611cc3eb465d845a197273ace750332065c7644e759e8a068c7664e599ec6477c7ad8f451ce23da47b0815d1cb113b627697f090331eb440c81a1033e3b62735c35706e939a6242822d0ffd396611680049caf08dc11e83508fa31f443eb92e10f825a7427c96d09ca7394c07380ef1d55394e74680eb20b539467288e571ca52e2e28184ff171539367268f0a9caf03ac0728e6a9ca73a6406f8f0a9ca3039c07780e11cdd393e82d90611f8212143ff499f809200e473c8fd31fa23f0cb698163133d393610590809c973ca42088f329c835b4c242804b02ba08b49754e2fa1da104487f4e2b80723c047858edb1e22058c025801d045a12149dd4e1f82ce056c7a44b5f87aa2d7a606c63d1819386e02880f301113856a3e8f711e4536666cc9109221d366630085fd221535fe6cc8d7f1d9138467bc8f7d08223d62707c1b911d9382e9948725290138267b18f4f033a3b526fdcf871d723ca42b18fee9beb3d247ad819d1d9d367637097d69b1705846ce4c099d963d540ce8f429807362c7c34c018dd230046048c029be3038c7854dd19fde106c7e64dcf88ee45826e1c19d1f712fae01c822b01da05845f54db19b6217fc30091689b63459c2fe91649b5f099c54a4dad80923ba23e1ce9f01d2411c7e98e9f0446099c3e187fe9b5307744e14da7a42611a4219855a937b012c4de4563811a158a6cec16502b23f3a6cdc15b02d23d426ccc19d03423d326cac62b0e3e07dc1a64d93ad7a05426c8ce791d2a197624087fe83db19740f64d8d80e207da6c5c40f1f3536164d9879d0e7e1d7c2d684bd2a4135fe0cf8ed29aef15f40aa48619ed21ffc7e9443f8d664a02005c1612cfa205c3eb800b10c210fa4cfc99f0f7d1e8e02580390ffe1e8c29787dd0b5e1574470417f82fe5a9a6b8c7570dfd35b66dc8d5b0d2a0d2c6de83a306522aec45981070fc935ae343869309ad358619e84629abb105482e4d5981d61e8c3d992e10f7e5a7427b80ae9a7b34f46ac822b043a43626accd3d219a08848764d3d843e08b411490d0982b088411690489647413c10f906c955f07548fd4a5186520cb48594a2b80923a047ff90072002023411696a525b612d2506c04909c611dcb9549f382ea28024cfc22d2fc52546500849327012486073804f0c1922e639a8a0c873b1b7c1ce89db0e365f5a459d45d15760eac54248199f6a406c0ce8ef68f5b1eb40d3819b034a3b6a3d6c7e30332065c77240078556001a380ca6903722b1231fce8b1ce239e47478e8902b20d5c10f832b31ed18d6047808d1de1176e74184e31cd10056978853b001a005450f4563a85e02b2253c53d097e2bf2233c47d00090fb61f6879708ce62dc592446786be0fb43cc87971676158c16385c10f222d4495789110f52119c58b85d9160e468453e44679aaa0d7c3cb83ed0f322cec2b1879116a24abc486888f0e6e25e418d831d0e360c2425398591566092436894951ae2080c5a484670dbe566c59884572351158e3cb8ae087db0d7c3cb879115c22a6460a8b5082870d7c3cb85db0e02050c5708c151531050e38085db03be0d7c3d6881912221ea4486888f107a243c45288c125f6176c36187010e361c7c39083370676077c1af8d5506360c2439b8367326e47a40fb87990ebe021c04182190b060fb44908a9515261a742b18a8d2cfe050c54b45638d8613fc379860908bb106420d91148287194c31f98832ab618cc31a8cb32c7a1424283870508ba050c2b148198e02176c0ef835f327a1eb63618a87048e0eac40c47018bb61e5c6aa88b915c21c0448583028e031e5c45c8ae115ba1a746aa81df0bb61e6456d82c70b821c6c38f8721066e22cc3d687010e661cd43198adf15b21944a09875f15aa160c27f8c168f5b22cc45c8add0f2e2b842ed8d55244a243c48888a50f521eb245cc35f03be0cec3cb85db058e1ae445c8b43255e242c4a885d9160d254645994312a9a2c9245cc5db06be1e6416385c10e361c7c390833706360c74c9e890f12224bec45287a90f5a2cdc4b485d916061a84aad85030ca25fb43af8aaf0b0661a458984a730b11eb616385d903be1e6416385c103e61ae438d871f0e420cdc18d831d1172250458087ad0ca2194c3af8b050b0661a457d89db0dbe28ac32547ad92821a743199777313a549c3d68afa9173176c0ef833b0f321ae418d831d2862553434e8b1f12a2556c281892d0ca65fb45918d451551176e2ed88ad8f222b923d6c9f330b1176e3cb81df06be176c3c88b5107da2a722edc7970676077c18d831d058e17043c8879916a226245a3869d2e6a2c2c52885d7125a2ca4a18843d1172228c43a88dd11a65fb458d9859156d0fb612383ab261e1eb4493435f86320fb457b879906320fb457b8ad11aaa1c6c1848aef0f221e5c57c8af50e6e22b4487890d114a20f42ed899f0ca21d7c1b4835f03fe) (q (ReplayFast.packedGroup 6 0x3bf2369c2971dee0cfa323c64716ed12963ea841b1d750a1e2d6874d0eb616ac3ab82650dd262ac3c784a50da620641438237067e5cb413b8e1f095618acaec91e316da1f1240cc7570eb61d34c55878f0f16129436985ad0dd2206413d828d0f7250a49a791f713ea1a6240cc7570eb61d34c55878f094a1b4c2a885a70b5616b426e8d91269e118c6c98a291dae355440c8d1315b928a611887d105e628a2406c2311a3d1b4e2a885a70b5a14bc13282830512358426e95d9092a57c460f9305251e4bd43e285639dae1b4a264d1d71df912963c5878f0dd2169c2d598ab0f2216b43a6875b0eae26cc78884c9046e618413b87b916ee5344aa4842d299212944f844c98f161e3c374852f04ca0d4426497a51d9e462c76b8d8525ea396472887010ac513264d980fb04f60a3404c87d10f721a6496584c9101a36a42ad4f11936616ac14582790d321ee44e68b77901a4cda4e6d4d12a9210b44e684a516ed3bf626083c89b231a1c34a829e86ff31ac1bf46d39cc2033c6968ddf0da636426b0cd61269d11a6bd484690066083a77cc27b051a1a6277bc6870d2a0a7219fc17b23ee0cfc2314ef1adc602f222ec45d0ff1393e34493d29bf71a14c1f45639c9e034483a8dfb0652158a774c7e515e53b9614a828101321a6425180bc9c3f4ddc2184c159c3e305276cc11d30813b5e3748cdd19be13fc57d4ed5891611ba769c27d277d3b46a6884dc9d4b123c2274e2f82f64d3a4cfc99f1c5d1f160008d091a76371c6e287c51a31191e14097891d4910c6bd497f10862191a767c6bb09b12dde4f883c892eb25d45b783d916ed08d611a8ecda156438c1958f7a85273fac888835b21a509fe149827e90231a2440842358dda08d2473c2e311cd10de01a89c3086d3b2e635958e9d7b120423d914c98d731ac88c840d222913f627e8f571eb60c9c7ae4e599d7a39647c8832b21813b260ba941e9d570f840dc90549d073a0c7b14ea79d563a9a75ece5906520c9c7b94c27984e0eb4ca74235846a430a75dcf7f21d20cac8574e83a0ce0cac822481782c2205a72cd0b91f0e0cb488a47c383f2532474140e98f8603a2635c411082e44aa282c19f033a3cca002c52f000a39648338c6b0a0936b60278dac982b30547a2815d1eb539ee73d819b032e3f9a73dd029033e3eba739cb8b1721394e027804b201530ae3748c2d09fe30aa4cfc4130836446a068c99f01a12d8e7458e7a8cbb197420d87d48f8703b472940e99ca603c40748e9883db2d8c3e186ed03da419a727c0d11ec537d601c803b006e39ca3e1d04720da41847b4832b0f852dae1cb872296d36724cd08a9496c747bc73b905b1c9e3a325b0cdf5044a08b4865481990324464800835721bd206640c8fef06a63f8a40cc35506b6435a3d6c8190f5924d649a8b9116d62e045b18ba90d42503249ac5030bfe2d845bc8b69126a2e4a75cc68b32351b4e0ad81671fdd0dfe84c902120ea42041bf86d2823f047c4e04eb78c524c4275ac1a52031385660a8e149d63417c37690a090c3218473b4eaf9df206747db4e6b8dda41ec7354e699cd2445420c90e89c2b54043ff81051f5521868ef91ef10c214123fcd05b20ce105483a420b9dd6082c800412381de06fc3fc87fb0f660acc091405f8096017a3f1c0ed1c291eb63f187ad1de206a47d54e779cee3d8a6f8cdf11c293aae20d84131f053aa67bc84171ef5387e0b08e1e9d4f3df42088f789d4b10e400082950502552434c4ea3871a1c8a750c223045240ea6f8c0f11be13a2e1158223045239f485e4011807a1ecc3df84bf2d1600449b54e7b9cfa39ea727c0eb1c9d075e0eb81fb1d0718ac3914e7da3fe34f273dc225045a42c273bcf590dda3da2430c8610dda393a735d0510dda41b2720ce4101de1bb4242822d0ffe105c7f24e69882e106c87941eda0b647bc7e68f632136411419597210fae0bb4174880503da5352720d07b082e43d23eacfef1f0e448c88e90b90faa3ae2218c43108d136460008e5f097e34d601d862d0902574a65dc103097e34d23d1ca2b1c95142623d87a287770eec97094a68a0b477c3ff8fcc80bf013c0268fe0800b0014635906d044e40ea002d1df000a017c2828508800b477c4308e59182a36443ff8004997332ec65c4df5a176089c8924005800a3f22284ce89208203ac002450581d614242828e9f1d2a18b465c4c6b844a08b4823486da92208dcc1b81f890a331ac81f47d180aa08c404445078fa22144283832708223e323e8ce1f01de1f44428cf81081a3e0a280d1df090a11dcb40909489fb2144194832b20790f1e1e38f8b044e3daa1e3c225045a3dd2095c501090a13f476b8f53025639da068c3c71ece03447668f451ce23d6c7208f688087010c24282351ee9010e70f83c7008621b47a383271e9521b6283832729aa3e5476887fb0bfe5f32021cf891bea3b3c7c58f6b0bfe06fc02480430ff51f4628387d1082e3d2a3e8d4d5108639ac20b8f768a0f105c7b643c781ca03bc766405b80b6141c24284fd0fa20cac75e8ff5078e3caa3e8cea71e2e3f6c1e3c19d25c5016e1e3805b10da1f447fa82271fa91f46a6587d70fa23cac0218f128fa31f4c3fb819d037e1f442ff8eba90db0894116836d1fb621b478b43c780721ffc1e3832b1fe63b8473e96d300924baa1e3c7ff0072) (ReplayFast.packedGroup 6 0xa1c32386ed06fe133426584730c7e09fc9988701184e3b321bfc6bb0946272a16bc0b925d20dfc34a95eb0dd60b5c90a437f8d763b6408e959f1a990ca64f8834a85230eb461242879d96267c7359060813317cc00e800500be02640bd94bb0f1e51343ca87910bc646ac99c875b2b4a527c3d6829106fd09e6766832d065242a204cc0050f2a1e443a6875b00be00743c7878b235652cc2f991ab278a527ca2685e3017a4a3c04d80992d1218fc13f828d2b561eb414382791d951b76039806f0b5d18fe1a583510e3e09fa31ac1f100690a465c58e7309f22e5213bce911d1a1054747400786ae001a04fd05f20f21054835405f803a0014307875b0f22017c343871f0d2665c4213834b09ae05eca5d863480bf001449980050c1e1e448d5878b0f0e1e3c99c805f0bc61aec8e885b50be6027cb44842e80bf017c35d94ce80bf001430791ab267200743ad87570f161e3c02f97f104225aa413b405fa3564ce463397ef00be09de13b986106a217cc76b8e5918d61f3c56342778be60a4202fc6e90d2e393cbd28305236609da00ec00500be1d5c00e8289020e65c434686950c1e1e3c8d58c670eb64ce431f85012c8a57ac167965f0be610ba31fc28f020e1a4c38f87d5012e16d4778401d80be0014cb886930d0e183c00e84d70a02041c31a401d800a183c02f810732e21a4c343801d29ca135c31a401d80be189c31498e12be200143078c670eb657ac8d5878f020e65c434686950e3e1a1c3749339129a178cb18801d05061ee41a681c93289007660a80cf000200f413289d52c225734192927b1d4e34dc3eb801d1a2918d62f1928e80bf183c02f450182f652ea277c04b1b59048e0918ebd2d7d02c673b80b110c214f484790570dda4222276c48f2ee91296027804b1f9505fe68d8fbc80bf00148d5874d00be05fc14a94b30f165d6476c417f8f161d3402f817f0d7616ec39183931db105fe2f9800500be46ac97480052356017c99c875b29ca1e443ab97ef0f1e1d342dd872307260f240bf8ed71aaa1e8c8404469a6ee11a4bf8405f8f1600148d58ee50f16017a217c7ad02ff29c45398a7514ee1f2453f405f80be05fc35d894c82ff00143c885e302fd09f6145920a84f31ba4600893507aa00fa107cb631d1642a411390ec82ff00143ab875b0e9a1e443c791ab0dd205fc63389a50faa1c84107828b04f20c1434c8211101a09de27782d684234ddc276420f902216fa0bfcc671da616e4c1187c281633ac484c405f800a1d5c8d5875b0e9a1e440bf8a1b091e5fbc2d7806f02ea083ca5797f108a200cc63384a129de084402f842f0e460c2435d869904861ba418280311a9a055c25883a704ca1e3c75b91970b82027c3d680b126621a7c3b788f9234e0d7c1c1929f16bd02c60748d3d1bea18fc31a958f01621404975420f89463b4a002c27d0b6a09f42ea878b0f1e083c3ad827d0a9e185400285f30b66186c13b84318e3e2db46b642778eb609dc34c828d0da509de13d86d2841f1e443ad827d0a9e0014147829505021e3c3c5820f0e3e16d43ea420f8b661a620ecced7067d001613e8545000a47149bb87570b5a5ea40ec82770fa208c4179820e84ef09dc13e80050eae5ea43ad86dd0c4e18547278297298a53bc601427784fa151400291c50eae5ea40ec97f10e8a4ddc313854d094a09dc1458279046210c44ed97b329d5129635d91e709ad09de13e80050c4e16b42a28d93238a1d5c2a687910eb6153c30a852f04ca160c66184a504ed04a63e98128894b0e9c2e0878f0b6a17cc0e28beb26621dbc48187a91aaa3b5c8198ec52002180cb0042778c2a5ea48ff85f3038a2fac3808ed7094900166c2878b0f0e1e3c002827d0a9a15142a786e91b521d6c4368351069632c4c30827703e20c743dc89c490db1aec4368c529b5309f46c280050a9e36a43c5875b06a232c42d998609b5309f4c5587870a8a153c436878f0c2a1d6c2f982870e023b5c72c428789fa30ac1434d8584fa15143c380051dee1c8c14b96850baa1854601c5f30c361b4a5f5c0e910c119761f38a6c8253200409480130206079c7df40058be609f42ea878b04fa153c2d9865d0eb60014141828b04f24a741a6400584fa18542d6854d0eb61d5c19281c50b663b543c587870f1e15142a7852f01d236146c987231da63b5c0028d5521f6300c8a18beb22913616ae68ed71b11197613e86150eee07142da85b30f161e3c2a6854f0a5e1d5c3ad85ad07920954260871f1b263b4c34c828b01d23b5c32e80049ac3118c19e8e2e9a273aa420d84191f012dde11f84aa945306ec48d427d8be609f24e6d5d91a711fe6537850314ed186e30d81c48da73b5c323ce690ff10cfe6358287a0ce4204204907484fb169c0e282870e9a09f432385510da60cfc343869309a6587437a918a867f1d3436985ad269e118c8fb833f0632536440cca072315191e13e878b0f1e0a1c3a6875b0b56169c4d982911032191caa5918b023a281c9138ed68c8f1d6c143878f04fa3b2a148ce4f1d9e3b5c765427d8f1e0a1c3c885ad0e9a09f42a88d610d0e1c7c34a86930992134c0988347053632d48c5427d8f161d342d589b30c8e16ac4d9878b050e1e443a688190a8e5344514827d0522608c34c9335139928a64088ecf089e5d9cb76481993661d345bb47d5869a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35541c249e38eee267a4eac525232d0a9e1f282a688cf03ac23349ad8d8626b24c3c179338525f61189236926b1a9470548618d42293a2f6c15b0bd91c361d6870c8e1f03e438744cf8236133a02fc68d00bd1da60b08d9a8c1b1b1c9f24547807261b2284c0e70c1913b635298da889b1ca4a1c4187b01225f476f819f1dfd03fe1f889d481632bac57785c515ed026653f8a770b8a29ca00ec75b0e86167400e8501251e358200ec6e9130e16743ab8569016238643a18791003a03fc04c81072ec103fe391811d099d00762f7949f038615c42b685690e86168c2ce85a10aba465c2df84ed095a061c00e8861086e3b5c49a40b18162267a06dc6e90f3902c62d1859d0eae036c0e287910bde14944f187430b4215b42b88ed701fe02c404e844d023a50040ca444d8002581c6c78d2d1caa32ec6b740ffa3ca1134a0096ec8163070c07f80890432305407485830162151c5378a8114e629dc28484130b86305a2a3ce090a8e1da4253911d0836440206dc5ef0a4a278c3a185a30b3a16842ae85bf251e13b425784ad0e4617c42b6857103861d5c0c381c510c21a3c324869701d202c476b893501b64d1403f87c31a3e2044167838d078924d660a8279126a14224f9c37f078d278e37494cf0be21adc3ce450d87c214324edc3d72c5d275667d8384933f1ba44c3c5f10f3925361c783fe8a133fa47bf91050a12443249ac41b1ba240ac79480912945241e6788a30910b355418e831b2eca5fbc76b913d1d8a129c7cd486d8e6e2ae2430ce7d041d099e73c82671f7d203e048880e902f17fca3b480d8bee12a48c547e39d4240e411290508fab527cb2f96972c8e127cc2c47cfa44a48a45c6459b920e166c68b47b985e60bc4044414386a2050c1a540e181c2039c73645658e6a1df492885648f6b30cc8c547a5910a3a723d1d52f0de5026e04d8a948e1f57dca8946d387960f24147834c8c2f185ca71463f8d3e5c1cc9d461ba60e519a2cdc4bb096e3a522b1c1c916d515364f8834e8a8f3a140ce8e6e8a8b3cac0ce8ff48a0f0c7c01a44db97322ea42e48b90899f025c1c98194899b5e7454483b915ed047e05b811f0d760a0434c44cb930e666a239c0512a3a025408f446f8d763b3c2a684d688d31aec14e44378fc637c213cc279086e06646e144379df6065c7754431843e4372217c2c323e5103e2ff96be879b205c75343c79e0e3abc0cc81971dcd0dfe29e84b715f90cee144977c85af42647b18e99094e4222169cd2905a606640cb8ede85a73bfc0d18fc0850f2a1c9958a8284f33f3478581a3204105fe0bf8d1b0f4a409211ad7e7079508467e881a91e1d07668408fcd034a408205ad055034a4052002c5f30009026e3298a96800f05740034099b2e207b200ecdf10161001600e80b50a02076405a801d0c1e1e443ad87570f0e1e3c00291ab18ce5ba42da84dd013665c42dd93a90796026204dc3cf23565ba499c86e918ce0c1c26e99710b761c8c323828726fe026c37682791c21076600e80b50a0200743078791016a00143ad878723561ba463383070dba4ce42f186d307960f3c38785bb0392608a05ac01d0c1e1e443ab878b0f1e00148d586e918ce0c1c05a80d901aa00b4015825d2d360b3cbf88212816b46ac99c93cf085d010ebb383cc803b0014374874d003a010c2a8854f03b207b42318e2f23ee0c6c2d58eb90b5a1d5c3c7878b016a01c403f89c52dd2462a05ad6473372630403680b505a6271421b846908dd07b6343869309a5076600e80430aa2153c26e41d7881e414a095c6870d26136a04cc099069503462e68a9b076a2b32021c01d0f221d343ad85ab000a1e3c3c581d90422010cb74806d01a2175428f89b30ab6133c76c40d1812e567c2ea89b31b4e047402d4043800a1d6c3a68791003a1e3c0ec82110b4e071419f8757000a00743ad874d0f221e3c3c581d90422010c1a580991cae169c0e293c1063a637ca72852f0baa0d2c0688d5521ca390468940438b4e084402181c5067d016e4e28d57086d010e0e294e502564bd4945809b0f6a13f47288c150a5e153402d8042825704ac0eb85b509b9075e2a381d682570714a72959f03f61ed40748c150a5e10e42a6921308920004a7f97f1023a026c0f6812b00a2027401a412b85a6016c10b812b078e141a108c3cb0e1e0e4c10896e900fe08d2108c3cb072608441e7423583ee18ac99b4211842215142a68d6b275108464d98ed083b349f400e41d783ae22cc11a809b98ea2b1204ccc2906a1007600280992ec2030404d801d0a9e462a04cc0050a5e1d5c2d3875b0e9a1e4400e854f0f1e1e2c04c861b067e169c76b40998dd20f2c1e78d61068e1a54aec97e729ca08140e295f100be0c042cd85632b99017e34a8c1c803b169c3c8874d0eb600143c7801d038a16d40ec83cf0e1e0cec4d99336803b1e3c2d387910e9a1d6c00281c503b20f2c00e86952fcd00761e583cf063264d4bf393a90faa36344f1400580be001404c80b9003a1e543ad93390422513c499871f06920a14b1c42118be6084208fc71f0e3a047a108c6e900be001404c80b90f2a4ce436e8c670f221d343ad8757003a1e3c3c582d708620dfcbf8821113e653bcb2f842e86ff02e499c86e918ce1b7416b843106fe601490a437f88620dfc23984cb29de597a239d44d2c72) (q (ReplayFast.packedGroup 6 0x10b6679843d19790bde3138b3d1672380c59b41298be20bdc0e180df05ee267c2d085a303921d5c09442f781be071417b805300a216d4265891e85ef16742f180df133e1684b7b868d0d261c7c34385a30eae1d6c37f8d6b32d215b415c956710820d32094c68d0d0e10b437f40df81be1e5c2b440df81be04a42d185a10ad20bdc4b082b885ef17c417b85a10b4604a406f856907960e9c17a82b9138e291449e8a4b265e28fa2b4c0df003a2cea06fc5690f2e15a406f81290b461d0c2d08525275215b42f881c30b42168c09485690e86037c29293a90ada008405d80270b3a178c1e797592ef254522b6c2b9079d15a606f81290e86267c1e083010a4a4dbca00838d0bde1ddc4fb42f78e8614949d483ce81bf17c406f879705ed0be63d6891e85ef037c09482d90b4616841d382f72a5a0f2c17d82f505fa0ae42558a010806014c49e8a1307b20be442481830f5a262c997899085f329644cb81b9175d0bde06f81290b461684353952d05ee0bec17a82fd057212acb46968f0806266c02981950f590bde16c8743074e4dbc184856d0b8a1c9ca0588f9120a469c3d5870316ce15a417b82f90112266c03b89b48e072e245028c568adb32945f78bb51c1e31ca267c2f705f20222216c3cb05730bec17e808881bf04a416c859d003a0e9c15c801d0e86037c9b78b510b060e9c3bb8a2a81bf04a416c859d003a0e9c06f82b999ca322c5ce83e50571037e1d3801d02520b6406f859d0b0617143938885085a63c457040df9a1632845d880df057306e42bb926c825317c45b0879705722d842ce858302522c7c3a1852527520e9c1e791dd165229cc1f284cf0ada2c340dc84db15f915b61d397590d7e1e0c48587a726522c82267c1b907ca332c26793930e2a244460987a90fe2031cc7a44cf8372332c656939309ee5bca094c2b90b3a2c7c15c852516c2168c2ce8743003a1a9c0e289a507920f2c192982304ca4dbc200951f066a3054628856d0372133c3f194b51ebe5fbc094875710a2231c33290868adb2df45cf8b73130a2e6a267c1b907ca14942ce83a70d66133c2b691770aee284ccaa46a78a4a16743a18a3507920f2c5e1974917d5136e35585c709ee23ea15ccb610f2e0ae216bc3e133750ae62928b610e8628545c585ef05724ea45b78b3d05ae0f9438188ff11f220f48bb9393249630c4666931b03fe652462f42d796de28545c58b3d0e4e0b5c1ef8b7485af2e4435585ef172a1b3c1d393830e6e2dd215cc59d171617bc50a8b61074e0b5c26d83e505721c9c353939312161e9c381d2d716011a9e5cc8c82857332fc64d8ccf0d9e0ae460c86a719f21884925890f106a2f9c60097488d4f15b450942b989321b3c12480c7057233e431094990d4e33d215cd31b142607fc22b82b9104a13aa26dcb811752136c5268b7485af2e2c2f78a1516c20e9c67f8bab19a2330464e872705ae1aac1eb87030ee223e4c218c1b18025d245f492a518d12e2e50a8b61074e2e2c5b78a77167a2c449c98b9392161e9c5b8d329166d2dbe59f8a1596c2160c2ae8c0316de17bc5b881b917f22e4c4539177281e4e4c9498a1519ad2e4e2c189650c092dc65b785ef18060e9c2c18b930e4e521c47c917714e264149bd8b7097272e4c5cb85c322fe22ac43998a117592dbe601852516c216743a1858309461acc5c58b6f07ca06e45fc8c1731d20714608878312221ea430285c1232e2c642b6838f308e4cca60bc1b907ca0e9c60b84ce97f306e41f28bf8899f128c1d3858310a6229c20f860506d217048cb84d90a02133c3694c17a2ee15dc9c98c8696df14941d38b6f27520f3cbac86d514fe521c47c9177252629ea5b7c3a714fe521c47c9177234e25d4c82947f16dd300e54081b90b3a0e9c2c18ba131ca2d4a600c6890d1e35c25fcc5c50c0a1ea4a0b4beb991e339cc578c629733277462f4b8b8eae1accc084b6787aa626a5b1c6c9325d2d863a1879d0eee2d849b79767063e0c8425784ad038600d25b0c59d0f3a1d0c3bb801d074e160c9b78b51164a2cec515d5ed0bde2bd41ec8a7d07da2c5c5158acb272661dc48595b313a928ae53e8cfd15e9278e1b58a20933f167400e83a70b062c9459d95ed169e1714c724885803a2d42216cc99085a06e45c24871a31250f22b4cbbb16ce4a945fc44f380566132216cc8b31ca326216bc5c90b8a330206fcca107e22ec200ec0df003a16844cf82d70dd2189c944875b0eee1574a96833b0bde189c314846b1dae000421c9631007a398472f8e1d1a5a371c72a822d02ce12fc117887085af000421c86930d0e1ddc26940df8bde17c42ce89e30ade15c400e89a52a5a15a4132828b05120a0c21687570eb647c42d085a308aa070c3dc937309e63b5c06f82d71c9628ac5378a730b8629da216c4d909ba10b4bbc4569933e278c00e85a10eea2d8419d801d133e278c2b789a50dd21684180877523e22d842b481c326e62d8ca00888496c726944fb8885878a355476b8885228d2d8625095a1326600b4bbc977a8943128426c4b5f9d460f2206fcb6122423cfc76390c922ce454c7d2804901be12040b1832b1a6d128625097b085770aec1628698949f45acc2c9426803b278c00e4a31884a11d42304a1b8eee178a438c04f0f5e01ac4058871084a53a423045ed821217b21c2c30906be) (ReplayFast.packedGroup 6 0x129c343877904121332253ce371c7617f46de42098392142c04f82f50806579c4288dc0813f000421c843f251e1a54343977f013e07cccd386ea813f14e404b842680230044104809f1392064425394d70ef21e5c342869b0d6e191c59f8b2b16762cdc58f8b01152629dc3b185190e6a1b0c174861f0e5610f41f2877d0f9e243c486865119e24bec47587410c964604184875f23d22b141bc83772385191e3bc86b72ec21e5c09b808522d611545498b3b1602158e174898e894f1de428f94d70d62129c18c91992752534c1e88731167e2a4c3c0890f114a241c59d44a7967e2a4c59d8ac52ea62b6a04fc2090022535c3cb87790d6e2bbc59f8b3b1602218454940118412465404f80111392064410485630ef21ae425387030f4a04dcbc886468e07064438187a5a7821d3c2dd93a88e0704dcbc8916b0e0642744fb913a894f1de435c84a70f4a65843f18b288f4b1e9443887e38b0a1f8c5618a91076a41e2438ca8f15ae2b04ba98b248fc71614c5447c7ae9e2b023d2c1b90bfa57b43008a731a4e29d2253c7790d725d84b0284a732c22b3c59a87a5076a41da253c7790d721f1c74d8f65213a129c84584550102021c45b83070e051f1e0dc95ed0e022994205d75314d5074e1f183e11501027e00889c9032208243bc851f26fa535c9c286b10aae15242fb840b0f8e4ea43a7954503a65d8c04f47c7a3ae4d64323d16b013f191c2fd8601013d102e2a486b10f8e4ea43a7954503a65d8c20547c7939206448eb935922d6102e381840b22751c0e32387e30bfe3574834463b861a0ea4c00426f8fc6267a008c2090ac61de435c801104de324c5d3887117c509be3bc86b70d721c0c3e381b907ca09bc200863b210a0eac64485c318f11f1e5bf8ba5171e21845ac426f97c22f6c5e786c30a06170ca2840118ef21adc35c8703002209bc5c48b5d12ea1f1a137c1b90f4a09bc438c3d70f8f0eac31d426f991e09bc64047a597ba2f4c137c5850b864272008c7350e061de435b86b90d1221fc00889750f021e94487890d0306207c44685bf10e21c8438c971303be29b41d58247124e29f2008c7790d121ae435b87030e6a21fcb7684530d360f943e387810306243c48689130b7e4bec40f888f0f56145c39087192e26295c0ef91e903ee00ac060801115d6285c56840118372231c1d5824720e234ac20f842120f241dc8258e9104de08a42c58585009a0042463ca8f152a50c4545487f90fe29f45378a6d10c2299243fc1b911661f8c83c463b880241bc31d912e8f4b1cd43c0890d121622348c38871276e2df45c18b790f4a45c2438cb57152a4d345aa47c78e6a0f943c0890f114a06e4b77840115c21f1c84190850d860ba42fd86f28f8f10045e28bc70b8642123d2cb7d170610f45bc47038ef21adc28f880d270a155c2fb810f0a92065404e81d28ac71e5c104450d833a3cf2104c2090f3910ae393993a84ef147c2ab4209841209dc59e9419167e2cac53b8b93252909de4cb827684f71ab4523427784ee082413d8c91193a326c5c0929512161e9c9948c9484f709ec1048b3d08562d6c5d58ba307b249d427ac90b0767461c3d383b28857082413b827b167a10ac9a18401112510aec198183101a2a4c5958b1f252a4874a35427b8d6a09dc10485f7133612a436c87032e92272c121818304f62bbc35a84a90db2272c0c19833175614349a1906e84f733a464d8cff1752306439a88712ff909dec1a820984f6082413b89c9133e06440c986e913c216f42fb84df0db2102c37d95a12e1e27f4937869909ea39444c888c72f2a1d24b6c909d1d3a3c3c3d28fd1011a21fc0d487c6881727244fb809f20be1d3c2b1979684ef082413d84cd133d08263f1827b138e27242fb86d90b7a278410486b331d2473c26994cf2cbe10ac3a442098db20644bb080d127521d3c3a082090df65c3c9e093b509ea5e548e38555026d0826205864704ee17ec25d820907722a2a4fbc4191b31271e3f1827b0999082684b8e9b041241724dacffb033a3cba13dc27b132f47742fb427b84f6265c4cfd13b20f2180489c499b8bee5e4c201499784f61ad44cd86970d1e128c25792cb132e0bd44ca97270cce46ca4cdc27b2e92265ec93885107fe264646390849317089c630424f8a1a093a463c40d229618048a3488584a600d213dc27b0fc71f8c2fe85ff226d18ee2fe863b2259102e2fe85ff082e447a13dc27b12ca102c28f86b50aae17dc40686d9021e6102205c0b1075a2c9a204c885081610248284885a1ca105482a485187b20f8c551427b8e2a17dc20197170d221ad4a67827b2e4e1d6419f85ff0bf643ac841484983e25c4a41ad42726bd1e9626f90990906394427a8465238e1e9428748258e4a55a23f1d0770bf641d23b8c3ad15dd1c0e35a92528d4f1a9c2e285c719551a9e66385c319c5168e0008d351236377202fc6950d0e189c3158217236662b402f45a199be2c1a2b6c001097e12dc69645699f623bd40ce901688eb091c1c441298252067c0ce8f36825340140d08eee8247000424084751cb5037e09480df0be21ddc0e140df8252037c0838001007a16842ce96f70e3e189c314801d038a15a43cb928f039217bc3ab875b169214041e2846b0ae20d346ca95f1019e3054cb491e90432572c68495ed2806048a2b4c7770251))) (q (ReplayFast.packedGroup 6 0x3314305800108721a4c51597af1de1200e5f688031b91261e1a199cb1456294c4c34c15809e01246a54c13800211f423f8e5c929b25342854c038a6a4bb24a6c3ff16de300a41dd6632ce1098e000822f04c637246e380151a311bde0008d1d1bf237dc00a8d5e86ff1e6c3cc871f06fe65a437b91b9069a09341e4860b03911bde00084390d261a1c3cd871706fe22ec26b871d25f21e5428587990bf21d64b18860b251e060c369856d15fa25045818b0903921c34be546d38002398c72f8d73002a34c21bfc71d000210e497c87950a161e6434a86870c1607b4369928f182646e437b829b2bca0ef441d894d16de35a4721837f1c8d304e305928f0f2a1e6c313862b0eb2569c60946d3800210e430581ed0f321c7cb0e86d3000210e430581ed2d2e1e543cd85f90d1a1a54313862b0eb2569c1688c13080a074c6014c138d1a1a549d782cf03a639146b4893b1c91304600084392ebd300e0008e451ad258246d24c01988e29f2369c1c90da5286e2a78a1a96cb041cad2868d0d2a1a1c05d86ff0f3a00143c785f32bd64a445b24473ab0e11ca147c28f326d2ff6000803d08fe2fb4a114be79b6636f468c8c7d1b992ef634a868702f2586c1a18bfc8cdf000401e942302d22f9a336c6f517b616d4515412da3721c5c38e879d0cda19bc5de85810bee34e40a6812d1c352ff61e7935f053512ce0bc868d0e3e0d0c1e784c905121e3cb9384b297f717cc3ce4bf5899648aa5f7c6950e3e1e3c1d286d297db05ac0b48db897d7663c6ff4be99b922f9e0af8d7897c701340258d7c8def1c7c31599370ded2f76662830497b7008c037813697a717bcad24bcfb1924a3a003c6950d1a0b3c2da84cb0cba385c6c38def1c0a001c6a34bc9979236e40ae8d789793056c0b38d8096cb2b84313862b042e2d9467b4bc7a7da0d3212cc25905fd1296027804b1ca61294300900c96cb2d945fe8ae0974f08b410f8225214d2d965708b6517092e0e5c1937d174d2f164ea85f68ad349dc2fb40b59cf602d47e041a38ad22f1478081a31f852f160cc81971dc11cbe39786fb0d312eee5dd8bc51d6a3f121e3c17f078e12dc13c4bc5833e066c7d94bbba0de3fdc0cb902c97631acca6748cf890a120c6e744a7920e233c2539068972f189c254944086af043c503401d803a00121a9c0fd2c8508ee11d8b9685270d4c1498ff706ae436a5d7cbbb1792080c5f64431845a10c25d6c0fb17590d562c085490aa90d4e149835506a63f7a5d6c44b2f052eae3229998974f04f409d807d2d69292e20d90ee8ed3180483742a98a3a160211dc2a904750aae86d90ef05563cb214ac76914950a0614082950d31266e7d491690a76456245dc2891176266cc604a4b9b16292c0af8f4497472e9c5d19165090245425d4c6ed0a292e9e2418ba6859b501c90282cc920f05a44834ba788fa12148ab4ba388fe121c8aa4b9f809601247714b9d87be1cdc973925a94a329447ae816520ed29460b481611f250c9e80c860120610abe5288f6f064e3e0a11dc2af1e350786ae7813d289e0784be241f5847607d25b7c3d916dd2e6e11992069733120c2cb44d189a230b25cbd0cf1e3d13462fc8c2b185d112e07d844b09a12e560bb934e94a701fc5294b91a2ee469cc9c4b8f80da376a5c5cc5531ad2e268ae855f20250fbe1f79701313513de27b987e88e33b542384b83818262ec0614471a56a11c21f1c3e325052e0637096c096eb06146574b73aabe02a424b84d896df0f8c5fa44e187b22294411824905c65fb4c3c84e12e052d8617a92bf30de5d24b4b91b310212d76329893496b70dacb9e444d86d611325acc6df1ff92d5e5888cdd2aad148629093c296ab175c9c24a5fb03a5d420dec72b037916de16387411a8a36742db8bc294b31d0437080a78d42029a31dc5190c7528ae38b8a2a910f4ca43b586ad15291ede39487b68e5f096cc2f463b8e5e18ea332c4850cca221c28a4a4d87825132214c3d908521e0a050c4e301410eee02483ba800f038c0034a05940a43ba525c7691b163d92523c71d331a0002522c001087235aa51fc9c30aad28d64f485be94571c7c38e8a5e942f08e40fa499b847e1d7a0ecc99b03b1285663b85c7191926464c89023210606947e74a05a62e42fc6d78ebe93fb1a2434786fe93ef1dd437d879c8a7314e4c8f49c79bf65c9a4d3c68b0d221bfa204c1052db65f220ebc40920de075c831499f82e654824cdc99b0336065c800499ba066067c7dc499786aa269a4c8d3df1c55263e4e193c3006908464c79134825304a410897f8906f20dc3b5498fa26614d429b8f8e87131ca4186838892eb3e7489f490782be05ac7e148cf82ce056c7f848c79e823cfc3008f0e84130fc410445a19dae16820e9c3e703a521fe35b94ce83a7074c55147a59b3251a43d2905a90e31cd4428c73715b11f8e4678b4e8f4b17ec82e47038e961c8a2a9cacb169e0ec457a42098aa60c0a04fc209013e17ec2fe90808dd711ec8ad46479b62426c85085fb213d14e60cf81a11dd9129e0ae8fce85ef31943c04209813e45142ff9082813f452c8a386012109004610480110d0e1de42fb879d0392000421c871d0e3e1c5c52f86870ef210fc04f84cd1c76606c6de409f8d0e07243bc850b013e0bd45fd983505ed082600886870ef21e7400885f70392) (q (ReplayFast.packedGroup 6 0x200c00a895f24f6225c59b8b3d0e4a1a943138b39237218a4ad4800b1b922facb62855d2d5d002e1d38001007a1c7cb5f84cb264a0f24b2f94250a1500262e0800b016658e405991b912b602cc8dc86fd05b21c7c1a595e50bc21a541d18a470ca2200c00a8265020e078ccbf800918220a4461d40099826000401e822f2c1634342a98105024a1f5c3e988050012089430e400980121eba0f1c627187e310461b8c43188a1cac48b400b8eee291c00a800108721a4c343923f01661ddc00a8a47074e46e431585e317de12c4285811f051e002a08fc6fd0f39002e05981e3045e304c5de800b023d078e38f834d148e3044521400b977a304c00084392c163434005853b1a1e383208fc0b310060054000803d0c4e047c59e8b371672257c5e096be816702cc13182050c4e18ac0bc95a72c2e043cb3d961b000252ec297866d1b2239440f1883b32fe1d6426441e39b22000421c86930d0e135c00a862b0c522c0459b8961152666d4cd2803503c609ac0458d191a5e05a437b4263802a000421c86930d0e098c26b834f145612ca1a7c2630166586c000875907ea20ec1a7997f1b2213264d0961918fa154a1a7cc132c3605e4000803d0e3e189c3158343145e1ddc26483cf069e033c5f482bf04ca4c145f1898687eb000421c86930d0e098c26b80b32c36005434a871f11020e8c6c883f50f221e5c2858b0115de2a4c4308b3a934336445f3800087eb005413180b311021a5438f83a307e922060bc83690e3e0e9c1a1877709922cdc59e834f07a20b6498a43f5ac36364400084390d261a1c26b8b0117966692131c015000210e41318dc91b8e0fd451581ed2b6e32a46e543f584c602ccb0d8015000210e434a871f0eb267241fa83a31b7a2bc41d683ab168a041c54a4263802a000421c8263145607b4259d5b70e39098e3ac80b3002a1a3434a871f0c4e18ac2e084b30746098c08387910f2e2e0cb23850b06ee569cc6082d116de0ffc4408cf11c91098e1178c130166586c00082632c6e58642a9862d168a0eb457845539bc218046ef4263802a189c59e8b3712be2ce49ce88f9234e098c2979835000200f471b85531c7e195c9684263802a2bbc059961b02f2189c315813d2c8a0c945f495a715b660d49878262896702cc3ac801507eb1ddc259434f8d2a1a1cafd8c4a823f306400040b3816656dc0598001087207b452380150e3902ce2da811f002a0fd43ac80b3148e000421c86930d0e18ac1a7946332ce135c08385e2869f65fc34a871f0746304c52380010872189c1a788b3020e178c774965709626724117960b2c32343432b89a1001515f62be8152930f1ebc96d893b80025944b368daa9077379c68c40b38d0e00540008439148e1a4c1fa87770eb2047c11e8c13107600f434a86270c56178c522956719460a2405d865d079e08d417f8029011601241bc82bf0546053c05980cf17e90fd634a871f0eb224ec1d18987002a0fd45778797306124ee3ac83a70eee291c00a862707ea2c7c59b8b39167a1e4c39586a516c6142a38ec001304a2c7a00cc00108721c5c3498687148a559c00c88ba8cbb34ec6a786011aa1047e3ac99a7002a1a5438f862b023e19741d1893b0e3a08e40fb81070f3a17c4ac3465d82e61ddc3ce84738be2054a08fd9a70eb20fd452380150d1a1a5438f86270c56047c1d1893b0e3a08e40fb95a7020e1e742f8878f11023bdc16784730f5a197238ec6950e3e1a1c1a782991165047e34686930d2a1ddc3ce85e30be21e3c5228473046a1eb448f811e87eb0054000862719e2305a1bfc22f1b8e03c46db4015802a46e43cd95b9259e2fb496780150f2a1e6c3cc91b906fe000421c871d0e3e4be41a595e507ea36444ad963887eb46e438f834b2bca17842858cc50ca2025c00084390d261a543138ac715922b34565969315823bc439586c905b20fd2601c4171c412fae6e48d79144637120a4c14917d6086c1ad8dd897d737ccb078df8929b35ec10d8d7c802b00540bc8c028da7364434a871f23ae1b4c1d184cc8f8f36cc10d8db48def304c000803d0f5e4b4496d8e5d2d4a34ba369cd91000210e4349868709ae66946eb8b03157a079454545539b7a05a471b42639bae26746f640158bf2304c2a986270c560054ad386f7009a1a1c0008439047207dc13282630d26135c41d860b0da615b45828ad304022faa00ac7990bf20dfc00a800108721a4c34384d70e3a4be438f834f1b2200042e687c7168a10f458440159826000471b8e331a4a00546b345538e2e1c74313862b0eb2154c4a682390f8607dca3195a7182635245f18001007a033c41d80b30f5e1f4c192879506fe10e4346871f0c1607b4b4b8c1b30ce55d260dc50b0d1a5a5c65a986702022dbc1ff81251ad124ee71b8e3f1276359a4a6c55306fe000421c8687129a03ec34194b2929b1c7c1a7869514a65a4a2a9c7590f2a1e6c3cc837f0bf21a5438f83a3129a154a60ccdc91ab658246cb494d8d1a1a54313862b28c6569c681894c8aa7261c34a871f07460004313834f0aa63ba4b2b8653182f67347324987800238dc6b396091b450dfe3cd837f130e46e4adc8c03a59e2fb608781370b9e28aa5f5c001007a49ec86a8897180634ba5decbeb331e088c6e94987930e0dfc3cc8bbc97d332dc5f4498786fe1e6c4c391b92b72) (ReplayFast.packedGroup 6 0x814a5d89cd0b3a16ac23580130f7266543ce87c5000a2cc45a48b1708b61ff2075c00b00061a1c0348779000e00540bd9491000210e434981350da600a407d8ef080d3001c00a805f0012002c001806881bf037c11682211bd1037e711821f1bf902ce0008e331a4a20546d140698a9e1c7c31595b50692518ccb38107148a178a00ac0090016000c02f80070eae32c42f0871f069a000421c8ac70e026722009c71f06960d240bd8a548017000c003875b2c71000e0008439002a000c0058bcf0255002e0098007000665a400a833b0eae017c034856d0032002c0028793160d01a60008e5f1bc6399c698862d09722c0a009c0151366001c00c80030eb6017c8d58c670dba01a4cb4801280d3041c3cb830680271c7c1a681c90791002e9478205139a17da001c6870d1a002c37f837f002a000421c81ed00be189c314800700326384315875b2b82572c00980690a5e037c2b68003016603ac083811f16d20d1c0fd411f800228a4cc340eb8f3a001458340df80260054000843903da5874a14406982f6572cae086870d1a1bfc00084392c6207b4313862931c218ac8d58c6700d21404083999d03ee2ef4420856d16d202cc2ff99870376248469640b38c4e32e465e40138016001c3ad95cb002a5704343868d0dfe0dfc000843903da017c31386290032638431589b318ce02cc2b6800300d2041c0fb8b6900262fcc29e8a190b4501a63ce800500d102ce003801900be00544d991ab036501a6353806919b5017e3078006802b001c00a80198b3e037a00ac015000e56d41a387bd02f6153c09b80290c2a46ac63385af0926286c52291b700ea2d9200ac009000e002c30a80df002a32c400c80050f26017a034c42d0001017e000843916762d0caf699c88033002438f801519620d3400386150eee142c3ce82d9074e000421c86930d0e0f3c1e4828905ea0bf417d852709ae1b442f185ab0b5a0ae4aea96251271004e0b08012802b16d400c81df06fe1a1c346800b0dfe001c004861501be1ddc00084392c6217041d385830c4e0054002897716762d245a18b4f265262e4cce89030cae1ea402f852f0f1e0f34302405f8eee178c5f78a4480331a1c346800b0dfe001c004861501be1ddc38f834d002a001460083c8802b002c3bb86870d1a1bfc4f580068027059c6b1400b8eae001a004c75b000f00240038015000210e43498687001628ac5ed86f509ae12ca005c5b5000d002600480070b6a56da004c007002a16d45238001087207b438e4007a51e001c00480b32372194400a800b047e1bf464f824d091a004c00c895b023e20ec00084390d261a1c26b8c130b82200c13281071b22077c02f8dc91b8e365c6e280eb097259b4047842521aa1efc0348a1f10b262e42c284f72d41017e2138107000210e4349868709ae178c098805f13a1047e60a8d9f17a1006600980b323721c5c0058c9f091a1bf466295b9000e002438f862b28c60d240f095a9026a14bc06795f10052307c05e84b1003237243e38dc51af2157c5fe40198aa60064112821b1bd10066401800112361ff2009c00b016646e44ad80150166002400386950e3e0e8c00580132372170432881071b22077c00c405fac3e2db200ccb3731722cf2009c71723721bf416c86510e3e189c3159463166e2ce45778b3b06921a743608ac503c21bc41d784ed1526041c59e400b800e02ccb1c40078e2e02cc3bb80092372302c2e08803002a000401e871f1826001c11f86fd193e047c4ad95b9049a22ec5ee848d04ca0064a1285f10bc60f243c795a50a5e04c406795eb2be22704045800b107624ec3df87e10f661f1c4a68d0d0212065c0a4400ba37219440008439167a2cdc58086f731720894afc400781661ddc00491b91816200c00a800108721a4c343837f177a001c1e7800b09ae178c2978131002620ec2338d891b8d004e4af89610dee022c4e0400b816600243bb8007079e0c948dc8c0b177a0dfc6098803000200f4b23800b0cba012493d8843002636e41ba8a0b27da3382009cc13000200f4024927b0fda1ddc686819907960df40c5400b816600243bb80072372302c5de837f182617043288803002a000401e8b3d166e2a4c4af98b90c5e1ecc441800b1b92371c6db92d105d210f428a400b95262cf4356895f0c4e2ce460983a7000200f434a96bf264a08d43c7850a800f002405991b918162ef41bf8c1310061a5434382650536002c0928325000e04c40a6865d002636cc4ce8a0b1b69004e6098001007a01243d7880124f61fb46868553033202440f380130311001e09280b3001246e460580750d2a1a1c14d8777002a5914096878f0be6527c02f8006824b304c1bf8009016646e46058bbd0d2a1a1c14d800b04ca194440186270c5256a40928dc91b8e365c6db8d79009606fc297866f0aba157cb578dc4837f3724000803d2b5235e4b9788830fd6012c38b80b30eee200c00a85e303c212c4374880f29f6143c69d82a309be5772092cc131a1a1ddc000803d0d2a1c7c31381b907920df41d283d10f1e142c0c587eb0f66013c46f896e801709940598777001246e460583a70b8219444018015000200f459e8b3712be26c43528725317249ec3d788f910861fec40091a700160c9403a81e715de07440e7929f30aa0dd41eb81bf1b71002e000803d0166)))) (q (q (ReplayFast.packedGroup 6 0x207c43d88a5230e1eac2148b2b0e6a256c4ae918b163e25bc57781cd0c7620ea4b7c95d0eee1e443cb8b3b167e29dc1f284290606243c45285f70d861dd44b083c1038e2a4c5cb896e92bb1ddc3c8879716762cfc53b83e508520c0c487887b114a2cac4ad85f71216461c36187750306257457783c10f7a2a4c36f896f99e248d24aed42d276e61aa4adcb3b0d1e12a42518b111602337435097ad00f6555c32884572d822ce2214c3031216461c486883d121e229443d86c3074e258429285ef0e8621045888385158a10a434784a316022b6c35097ad00f6029c39b93090c7a2ce2214c309074e16fcbb3818308522bba1c2cbc32b620e124a8c3bf28ad25362ce8004927717c400241cd8d860f640e692348ad704342b58150881f11dc2074933868a568a493c2c903aa4dc2491c33d079916be0c088b70b5d24860bc89828aeb0754b58418982120622075c47701d515ae2ba856b0965246e08a93bc922f2aec56796e515711436286901085bb091416e860c92131ac42d6417f82fe0e3c79848fda3fe619a46fc3e131a122164f695a70ebd1ebe8d981d5240e5b02075c08d0092039c01b80eb2d7d112e37286e1240105be3d7844b02dd22068248f19033a3f7242cc3ad3276240447c89051046469c3d5895c8c374d8cbf043d587aa186c5b3485189d221ecc7c41cd90c20732424d62506d664f41768b9d1226296c3d597b490831d0c315483b95260b1c56248158e4a64ea33ac69d0e66194c3e79529196510ae1d6842a8ce70c341d483d90d860dac4918a5b173a214c95045318e860c643154509880a0e820e6c6c30d460eac123811f05d24edc493841d0de61084112848502ce14220a2c3f70e6e1d84394830b076e0dac40a974327224ca43b5876d0ce619d49118b9d121a244c0a28833107a23ac3d5948b066265248cf8223039a07a429894b1024d20561b583b70e52589420e86732b062152407c3ab0ff5200e18191790ff51ff68c387a7141e2d9a3fdc1b92f45149e5518527156a0eb43fd88f92a551fee5518527156a0eb41f38b91156d149e5508a670a4e2aac55183e7156e1fec55692af1216461c9878a83121a223c41e93d528362aa4c5b8a9e8a4f2a8c1f38ab707b21fec55687971566149c1ff8a67038a06e42f78aa709fe42021fec51d0e86167425e83cd0b020cf4ad443e78be22a8c5508a6707ce2aac3fd8aad028e1cfc29383fd038a06e43918fc68ff7562455195632a4e277455047eb8e825f1a3f0c25711091f66119976e8fa7312457c47c7875a211a3c2c3f90f0915a68bb829b31ae2b62000c0010ad11f1600097e88e5f000439747bd8002600a225c00108951ebe0008bac85030004140478980022e523aac001133d1d4e0008b608e8f00043a947238002612a38fc00131a51c7600098ee8e07000438147178002212238ac0011df11bfe00092788dfb0004aae46f78002610237ac00116bd0aee00082ba8dbb0004a00427d800209f2369c00118691a9e000952084ff000413f469980023b6234ac00123a91a4e0008d4c8d1b00043a346878002295a337c00112650af600082bc8cdb00049da465d800263a232bc00130c1118e00084628c5f00043ec462d80022692315c00126dd18a600097128c4f0004a8f461d8002492230ac0012f891786000982c8b5b000493745ab80021c522d1c0012e39166600091d08af30004c02456d8002546a2a9c0012f65153e00091ce8a970004ba4451580024772285c0012eb113de000854a89db0004b8b44cb80024ea2264c001269d0476000811c866f000419b44b380025922246c0010ea9119e00094c688bb00042bc442f80025472165c001059510b600094ee8233000408c442780025342212c001266d0fd600091f687df000448443e980021a621e6c0010e450ec634f9882875f1094230439d80024e6ca8d84048713116c955437f90e21df21a7c77d069b4a4c39a8b2e86771a7c3558b0685fb120c2cc92ef29950bee000878916d50ae636d9892855b00e4a7d429b87ee2a92148c1a11fd90a3e35a939b136e0e62146c40117750a2601781f684d74c8ca0d4263a03a408425c8e86849b00049d4934e846b0f748c8422f84f210bc0ec421ba2ee64145704205a44a2a941f441fba44a49c442841ed94d20edc53f41e780d242fa0f1c001063255749e041d193b6073e1ec8a6c83931c9c42541bfa446492c39b8ade83670f94181418b8d861b3c58b416f851a5df20a6c185165101160008044829312145d4412d87620e22095c6d107dd0496c2b816e82470eb4c194013810a004a004c6c70011047e1d58a10820f176443f40eb8092356206fc3191405033eacf839c8167039450640698076262a02fc4791379005616c845c8027021c4a8400b8d5a2ffa004c3d52419001e53f83ad14d9000e0ef88fc800300040e286130003002c004871f000603ac1a4996704ca18aca3180070eae004c02a80df00ae048c000803d008e014c0678bc90f5e1f4c00a92db00a229143e2805f2d22183c034856d25aa28742ff8d2c80d3300c71d405f800200f40678bc90f5e4b6c49d96590165005602b805500a61c7c3138cb1069a17844eb89e513ce0ab46f28e231c7e28946ba40138016002438f800301d60d24cb38265000e00540bd862b28c61a1c034877900be1d5c3138629251e) (q (ReplayFast.packedGroup 6 0x1f8601089768f730084468438580420e123dac0210fc10a3e010828e8f47008451f4749804228d23a2c02130a11a4e010898e8023008400844cf8042133a32dc0210f71196601087b48c9b0084bb2432980420ca22a6c0210a99016e010805a8bfb0084349458d80421d222b1c02110f1037e01080de88c700845e1439980420e6220ac02113fd0dee01089f8860b00844fa42f9804227ba15ac02113d10a7e01089d884eb00844e741f78042235a0e3c021038d072e01089ca838700844e441c1804227120b7c021138503ae01091ea806b008401a408980420222039c5fd0bf63c2a038c02113c101be010873f04e901b62c681bb0c09015e21285e280ab118c1a540538d861e8a028c69d27b9011e03d880c804f1b4415a841518d9008e1f8926480431d140e189810f2e008402981c103862604013879100464cd435c806d00e200941ff8305247100961288299053e0b140b7402380a6009401081c3130201bc0118143316e04da012c0211272070c4c0805700aa1e443cb87990e9e26243ac897912c2193492e896912e2243c34e86531a7e2294c4e89292ab625242b689408043070c4c087971272072c4c4873700da00848db892500a607041e881c31302015c02a804700a201c44bc830724ba0ba435186c32ea6243c48589130f9e24c440f88a5230e1eac32881cd0de60d7c01283690eb61d3c21187990c9a18ec4b089710376180432d91071e4a03ac7564025804a01c40fb8348804f070c4c0879712f201b4010802700e201cc3bc94d70d6e24948db83071282113c2b140538382008c01091bb123e0be4036807300de01c4aea805100a624e41bd836b03450be60e081c313020efc0e5840083830704037806d0b6a5784028805305f107060e18981038224f4037806d008e0144029807100e61e5c4bc8659171e1e444c483d90606243c4858913103e22948c387ab039a249416395d5285a060c17c465983861e644c041c1923e070c4c0805100a61d143d681c10f2e25e20e0c1c3130207041e085b529ad0706036806f03821ba4028805300e224520e1c06f00da008c010805100a601c40e58989038625e448f81c107ca0c0c48587a729b624c432c87ad032a4e6c48ac925060e0ba40c346598396100432c81c312f2072c4c4891f07ca0c0c48587a729b624c4036806f0382014402980712f1e249418382e905a519660e181cb0ece1e742fc89791312247c1f2830312161e9ca6d8931063224443f886c3122a01bc023802303060e3c2dd85e70bca0f340f1894912b224e43a08137046a051c4b8852f036e06d422d88bf0cb2196c2b2d2d10ac9070e0e1874580de01b40e041c3923e015c3a2879b00a2014c4d887ad07a2072c0e181cb13121704927896893631e6c0e585b503851d165098970839717a42f8895900de01b40e589610e8a25c402b805100a6247c0dc85f31292116c7e58f0903521e3c83f49a58d9e09ea4d0d2c10edd267e35598a30ea126768b18277270a56949098b8893171b14c4345078236141c0ca42db85b62a624c3c2e30a4d24fe24f893e92ef27c41e641bd8ca606f24b7c5030d5d24fe35d83e8916b5a6445a893e92bf1cfca0980050ebd25761af842484bf097c0ee495b8b0a458a426c7e510991b5e36b854e925b1b4493848d18022630c13b48518b864eca426caf70e130edc1d68aba8d0f1b3c063885085631aac36787610b8e4b7448088f9120621cc43d91770f52468c99d926527561df406582b10e122342282c84d121e51fa08fc6a3048e0eac5b9811e84173934282820a8c7706e40044635845208b43784429b0b22294bf6852686ab140c15342dda0aa3c840cc9028819f14741aa407b8bae49f428e87430b3a12f49ba93ed0a921602004c791167e10a44b08a770f2e2cec1f286c3019e2cac938890d107a00245778adb28362b1403d8b390e8209d64f084ca80f701ec3cb8791167e29dc0678b2b16761b0c1f29271121e21ec452895b08524d245808b5730b22a4cabd8b3680f729dc3c88b3f0f2e2cec36183e5019e2cac938890d107a01ec562941b15b501ee3cb8b3b08524d2458086a114ee1e4459f86c307ca033c5959271121e229455697770ca249cc588800915de01ec93589610c761d0436f8ffd2d821094265868705ba09d4314852d0c6a2a4a31dc797167610a49a48b010d4229dc3c88b3f0d860f940678b2b24e2243c4528cf12eed002653b8791167e1e5c59d86c307ca033c5959271121e2294411842926922c04350863b155a49ccbbb8009162219440ff8b5919e118ee3c88b3f019e2cac39a8a770f2e2cec36183e524e2242c21493491602218454986b92a9a2c7c31d8ac5121e21ec452895b0b6e616461c40cf88524d245808a770f222cfc1f287971676210403d886115261ae4aa68b1f019e2b6c92e890f25f624b455682510b6e2ce433a8b36925b497448788a524e617bc58840cf80f61e5c59d8791167e29dc562867315b501ee3cb8b3b08524d2458086a114ee1e4459f83e512c22bbc1af8321063e2b1456d97530e6e4974549890f121a1ae4496887b114a20f498480cf30b235145888b392f5a18f403d40cf967e2b6c92e890d107a243c452975315260954556840524e628ec58880cf167120ee4278ada88531ddc4af8a770f2e1e4459d8b3f07ca0c0c487890b1226) (ReplayFast.packedGroup 6 0x187659a86c3004a0d3c48887a9121e229459781b90c3a2a4435c86370b820b1c3bc8ac3074e278c56c463786aa4ab457f84ff0ada2c3a30ed57b165916de2db825b166a0dfc48788a50bf21b0c2fb877f172e2bfc35c85030d5e2a422dbcb3515b20dfc4859187004a2bb4187867300ee2b0c2db8a9086ff1b0c1bf4569804a254c4ab85690c07171c28186a10d86229c46c88f90c06181c37986ef26da121c0b480ed0456508a306c6d107c22cc454c8acb1686297c93845dda79e4fb4a79407380e63cf42ff8f0c8b53148c19083cc8a0f141c3c88af68a0f141c2d2c79315e9141e28380250372171c281991915e1141e2f48aee8a0b56949e789af0aad0f061e09348820f17642d3827724fa0d5c08344c78b4e1772054c8a510e61a8426286f301520b64a04442d81964cea205c3e10c1907c61fd82b4839f0eb43fe412b87ae203a075c483090e457a012c02514fe0bec540800711f245dcc828a6a804b009429380eb14d20bec54081cf14da0c341d4812a83db101452641cf85f62a0401285270da21e64c858783121e22940f68a6507821e5c9a48a7d14de1fe4c914025839e29940128a6d01d629a417d8a8107b2556495389130f2e0c0c53e41cf90f20bec54086c303e2094401280eb14d2102c0e78783121a20f4535840126266522205c79914ee0bec54086c3004a29b40758a6905b2073c1d485050f0622944859885230e29bc5e6856d0cf2262c53841f1804a1afc3708a7b0dca29c436d8a7d05f62a043cc8a770e661df44859187121a20f448788a510f613fc0758a6914da0c3453583eb07522f34ca497330d02627431e84e4804b102c53283c101d629e40128a7d0db6242417a973b29b21f5447e402581d629a4396840b14ca0f04535836b05f62a04c86830b0d721a7492e890f121a4bec41e877918da07fc0f8802503be18cc328865314f61b847fe41f1881629941e08a6b01d629a4185836b05f62a04c86925d121a20f463681ff121e229434e879914ee1b0c35c825b2fea07c438d8a712aa613fc9ee8a7a8817096c0758a6905f62a041da8a790e5a07945359753291629f441786b122ee496c367855314e107b60758a6905f62a043cb840b14f903ae0758a65058e182c3cb8a7701d629941e182fb150229f436181ed0a4e0b8c535925d121e2294c42934914dd07b617d8a8114fa29ac92e81ed121d07c617d8a810d861b942b6976914de0b64c4241ed90e64bec0758a6504a20b1c2e083c30d7262dc2ec855314e629bc5388a790932131a075c79914ee099417d8a8101d629bc3cb8a7d0d860ba4c4288d922ee497453540eb94ca1adc2ec887905f62a049dc8a6d023e2184537400781d6001c53283b9085903ae0758a6f0d561d9c53481ed2535001e3b381f1000e10b69948a7883e303ac53792d714e60c6453c861114ee179c28f8a71079a07c43a08a7a83e34e6c1e88a79077a5e3c30e8653051e29f2075c2fb15021d9c2168a770a0e29e4392932927220e9c0f6800714ca1aec12a80eb14e2127c276866d23b629f429389a314f503ae18c978f14f21a9439285c105f62a040758a732a86077c0f885e524d6064453a80df006a1cd49a58719121e243497d888f0c6e10e429a89b908ae483a075c31914f201d40ef81f301d618bc53a40eb8d760bec540934b121e4bec31b8439156202e428f85550b4a16a4044407584aa46f403a919d2b3203ec11e80eb0b4a4da230ec31905f62a0492588bf121e29d497d862f2eb6077caa1442d885a141e9ce8a78885b10b453e82fb1502171453984a324fa060c0918a6d0cba29e417d87670e4a4ca49c881ed2fbe2992216c5f905f62a04c7694db14e629a493e8183024629b41af8a790e4a4e44532862f073a17da1b1d27d0326564c01042fb856e1e4453f83b903da001c532939b07f629e43c685270d4a1e4c53e82e30f2a29dc17d8901114a5fb44c587f90c3a29c217dc791056e07b453f83b914ca001c9cd879314fa1e5453b978f05f663b428f8a7286630c3c1c142b78be629c43ca8a77056e29943c88a7f0f2629f417486c509fe234431f42b78f261e5453b879114fe0adc1988a79265224143d58901114a1a9418c83bd2fe6149c9cd83d114d629f445a82e32d9229ec20e898b0ca20da44af8a7086631e4453f8a690f2629f4a6d89030f5223fc41e88331202229434f8795038a29dc39482b704ca246448e8a6b16b60c2c1b5948b0a4e0cc41fd842d14e625342f98a7109fe262c1b1860931aa104c2e0809e86c70594c4e898b044e121c17693d70ffe508c39e8362885b1e4c3c8879514d229fc53e8b5b0a4e1ca4a6d89030f5229dc2e2842d0b0a141a216ca770f2229fcc6a860314e215b43fc42b794da1e4453f82b70a4e1b8c46b8a6907921ca43ca879314ee29f434f993b120223fc47c890510e620cc8d387ab14d60f4c1b5948b253e10740ef868105b20a5ca6c80a9085a29bc3fc85c7098907060e0842c91af1e4453f857914de1aac3ca873f0f2629dc53e85c71196140c48088ff11f221ec44691a70be229d446b84250e460c246aa83830f1e17cc33e89a114e240042af956e91af29bc539934d14f10ade53688d70f2229fc48c82b714f1235e3c98a7c8c3b29fc00383b90c3a2992468c72514f121e63cb8a7c8a0f17c453a413987ea04e2010c0210a0d))) (q (ReplayFast.packedGroup 6 0x5fb437785270ca20dcc58a86e11a8a3ff456a849703fe652455f82c707861704054437386ba1a840e4890f114a4f7458941bb86e606ec20f4359804a07149c3426d8ece0d7425883850aba09b42f480051622171c1ac85e312b62c321acc26d0bd22c442e3835d070a1574002899d0b6a009439f878f038a1c8c0ec426d870a2c6cc6b890f12164bec3d392d7161a09b43508b1b06ba1cd40298b110b8e2e2c20c8358870b251c4a18b0f0bca17c45888b1b004a180c8bb940f15a90d762588ed709f20d741b3c5e9163507ee0fd94da86bb0d7425884f916321e6476b435d89f212c476b81fb25ae2c340e4890f25f609b6a6d8abf0a3e173c56a85a7270a10e41368ae904f72614589426d89962c4c3a087252dea2c520fdc8f922ee07220e6d39315a9072692e86c3004a0f949c9927115b217bc56a41bf804a073436183e5037e214c8bb81fa837f0f940e681bf03922ccc1dc887110961c9459641c987ca1cd4136975306ba0ee40e4859f04f50d761f286c324e2242c8c3826d261e051cba989110fe22434447883d0d460ba439a8053037e0d74328877b159a2bdc1af8385074e4e840c18235082e0d945ce81ff0e26159c807836716b22c621c2c1bf04da5d4c56683e50d8649c44859187261e2bdc1ae865105d210741b48b450ca62d2c3a0875f0996160c28b88b884db06fc1ae8ae307ca1b0c938890b0f4e243c460881f0d460ba439a8053090a0ee4a6d93290842107413681b5036e08b41ba8843115e15fc93d41c9877207221b3c41d06ca0ee431e8b4a84f70f943619271121e207c1ae86a305d21cd402984850772212c210841d04da1c1438381b5036e08b413d8937240509ee938890d107a1cd445c836725a106fe0df859f07cd06fe3b382e904ca1ba43bd81bf0a4e0c043cc82ed048b101421941bf87560ed4122835f074e1d9c1f281cd06ba194417482650d861dec13d91c112a206fc0c189110fe21e64176863b0b6e08d456f865315b909ee3708ffd23d20d241b484230f3218ea122c3e5039a0d7432886c315862b1c39a92710ca62434564883d111e1d0412285270dc24e0455c8ffd08ae051c0ff85670e264a32122c3e50d8607345619271121e1a8c1748245070a102c36f8abe839b1dec37482e906ba19440e6802507ca09ec329924b12261eac1e983a90e860f9c0dc87fb08460e9c1da83690ebe16743378143158d0ea658c83a906d2108c2f5933087a700941f2827b2496244c3d5835d0ca20ba4374877b0ece0ee420e8369075109ee01281cd06ba194413d94130a620f4c1dc859f0bd62ce22cfc3e5100514c61ae865104f6504c01283e505d21b0c1f38303121e244c45287ab310a1fecc908b0484f709ec0e6853115d109ee1ae8651039a00941f286c304f60eac123949d07a61fec1f34531839a2b54ba98531157d0f4e58c941316950e169c9920917c907360129393121e207c452890b230e244c3d581cd05d21a8c4c587a706ba194413286e9070a0f9c1e9836918421794a0c43e78f3200221e9c77b07531d0ccb6438595b61e6457183b9231a51ac55c8ad7063218ba0e6c385126e073456843858e860d7432886a305d20994361925b121e242c452918713164c3c577859f0f321d7c266896c86bb1a8c1748b8d11b245dc92e835d07ca29aa1aec6a305d22e344d488d885db002459e424b8bf20f5c0dc81c50f1e41ba049c09316620bb43c98b3481270d741768aed16660eb4125809315b10d76176879116690c36296803485db047c59887970bbd047e3618aed05da047c1028b331522350456c42ed8d862bb4561839d061a0f641d4884915b10bae06382e30d8a13fc4c588d9104221dc90897ce856f142c1cc424b91f20d72049c3d3061e2ccc59a8839234e4c749e8929f261e0f9c049867d04961cfc1768385120a0bac3d58b2f083e1cec1b08197056d0e1634f94db2a4a10ac56185c1163a147c1c2842485db2ccc176835da6522cb2176c369000a1e54595873f0ebe194454883d3061e2ccc34f890105d62294597989d147a2c3c2b68afe85d7240445292fb0e7e2ccc34f800512a6255c175836906d60dbc1b88b2d0e4a1d7c32886f10dde24d431982ed08fa4b4a175c639120a1eac48088a505462ccc34f895312ae107420f82eb05da0d740ff82072f52204c3288b2d0dde24d4012847d036a1ec21aed6cd06b910ce01281c51d55081630e939b07a210cc487820481bf49ac06f4433914a4bec30e8b2d0d3a4e6c1e886c315b218dc1ce8b2b2f0a2ccc392984508660ec4378975b0c620b640ef84b7237a2bfa219cb2d2f1e19443298b2f0dc21d04bab8649099604742198193006918de30e939b0ef610122efcb330bbe2bb230ecaed023e2ccc2efcad9130a2cb208fcaed023e0e74595411faf0a2a444308aff0d6e177c08f43c1878255f448543c1a4ba2b621cec77b073a0dfc48788a507822bfc35085032fda149c2dbc5b70c390f061ce837f12261eac4859187121e229440f802512ae0f0457681cd15222b64339973515850f061ce863707822a4231bc39d0d5e2bfc35b837f12261eac0128ad907ee18dcac046af86fe243c45286c312dd18de1d387fa8ad30fc4005439d966615a457f869f004a1dec2fc83e50606242c2fb87a70ea2536c58e8ac324fa060c596870d0e4a2bb49c8839d1521) (q (ReplayFast.packedGroup 6 0x29c59d869f001202a459f873f000a132ca0c88cd05d20f744808905114a1eac20e83690ebe1944bbb81f10a4d036e17680db163e1c9c0678adb014e2cec012867b3051036e3a180cf00be2a4c176851d09962b1406d8eb30872277c59b40db85da017c06787430a3a132c5628009177e18bc1848adb014e2cec34f81210899033e02f8a9300121704067874301b61474317859d097a16a4265830902424d645628bbf0ebe0ccc59b40db819e1d0c0538b3b00be2b6c00482ed163e1c9c29285f1004a132c59f8bbf0e6e0fdc42540cf814e2cec06780151602170406d925f135e465a06dc0a71676033c58886c505da047c58f872701522cfc0538b3b000a1cfc56d8a771656051c02f8a9300120bb4a0c82e907ba555406d95510ca20f3c1b495370995047e0538b3b019e005458083630152109439f8b3e81b73fdc9338fe4819f02a42f98b3e8153017c54980a7037e2cea02fc0a716760bb40548b3f019e4e6c02f40cf81522cfc0538b3b05da017c0548b3f014e2cec3618adb0e6e0f44911890b0f4e243c45292fb05da1a7c59b8725273a10140678b3919e24f74b7a86f10c6612dc16c81df237a2c02067d78f06320bb43a086e12eae04742fe84252dcd02a656d80a716760bb439f80a907a20fec29398cd158a5e3c2dd84ca81532b6c9cd8ac506d60bb49cd8ac50e52095456d80a716762d6c1db94db0a4e23fc48286e3106620f43d5948b05f6077ca0d83dd165610742fa82d9002a501c1678b01085e204416540a794ee0bb40548aef07ae1e4c59f80a71526269458885ef165613d494a40a794ee1e4c59f80a915de0f5c1768771014e149c12886ff16222e4c93240a9815217cc0548b3700121454a0c8a7705da2cfc99488f90bde45dc94a8b2a81532c443c98a7700120bb459f83e524ca242c3d380a928322dc2054c0a70a4e096c38e86db14ee0bb435a83990151029e53b8793167e0bb405380a9958a051456d40a7966e0bb453b8793167e029c577831910822cac94a890b0f4e0a8c0049329074e55d4a0c40a78f26092417683ad167e1b4441d409d8cb6094435d8469053202e40f9808880bf07ec5624015802a09b4012809d00be029c593894b129e02a414d8ad6815315748bb86030bca2c7a053c09d0bca029c054805f04da12641ae84b1019e2d141768b4b12ca06f2067c5c90e4e48bc5a0873313f5029e02f809d0e86009413680a906ba126436286870a4e1b840538901121e4b5c8d78ae280bf09b4126801500be02a204ec09d004902b60638526813b02a4126801504da12641ae805f0d0e149c04e80ad166502761ae80a904da093400a805f09321b141bf890f121621ec45287a709ca0ec496b84570ca22e04520405f96a62ca49178b46802b036c2e7805f049a02a406d85e5166a184c2d3835d004a09dc9c293ed242600543a08ae5169a051c22d900a802b147c012805f049a09b45a980a90d8a0d7421283f5013a032c56793590dea1ca41db80150c7d032e265840080bf017c25880db0b4e173c067405f84da02a41ae805f16664d2caab890f169622943a080a70dc20d62056c4992696555c343890f07522d2a02fc0a901b6169c2fc852f09321b141ae86a1023e1cc43a088d500a6042c487890d10e621ec452883d09ca13a41d8804f01c611ec11585cf270a02b421c92d100be130c0b5808d078202a4362835d2aae116456f82e307be2e741b2831306221862056c6a106ba02a406d811f0e62014c24c86c511aa243c43d84e9114a0ec4272887312261d0408585a70b9e09dc9c281210872130c046822b01c602a41ae83c12aae2b7c0df82e3015a032c3df814729c20dc40da816c87832cbc3298b2c823f0f0c08f851f09960f0456143c38b4e4d2c48788a5076219443af860b084a09dc0bc833909910ea652c8526819f1d0c067827681b709b412680da819f4fb4067439d8aba17da1c9c3f526b10d669398526849b17a41ae80a906b217c44a6873f0d8a1a843c7851f084a00940e2809d04ee15642e085b50872234c0ec88752b0e238c21d409d82224fb410581d925d2027403e824d03290d6613684b106b2182c2f1435984da0d742588393164e17a4176896506b10e4e2f480a906ba0e4c58f85c706b10e4e91785c906b22cda1b9c1bf151d0bae2f8809284db02a41b9826d0ef21e643b382ed0d8a0d7435082eb037e0724487890d10f6229441e933b2ade49ccaad898b018a115c293865105b20e4c1ce87351356555c5c08a41152e0b1cc628ac915e628cc0c1918b0d1e619c0ff994915bd0e4e3a1801931ba0e1629280450b010bae054837304da1de43cc87910ece0bb41ae86a1004a0714cb082eb2132149c2e185f71652006442084bd07fa01ec5aa81110726112c37b43738ba61d9c17687910b8202a424c86c506ba1a841b98385037e07241aa890f10e621ec21684c4870b1d9c17685c1070a21cc1d443858b821a84b858385168d0ea645592ad00490e1621e85d716510dce05486a10ece0bb4175802484db1dcc3cc80a906ba07143b382ed04da06e4012426d8eea1d9c17687910d721a2435084b104da00443a18525108260ac2df811b0b3615242c093ed0c3609dcab2426d8b061d6c30480152f0d02a61368b1901521e4458d40a984da2c641ae86a10d8606fc0e48a8d121e243435c88a5107a) (ReplayFast.packedGroup 6 0x1946c1806111c21574b3487db0096016403580c91c02036c71282411b423134b3e9577064a0db429785f90b5e384a06dc0f700ca360cb348103132e0d6c7098deb058226fca628e3d044e3752064c2290456384c044c75d1c7901860328d83009601640cb819d033e36846a18e2504823804076806b043a08ac1118deb1c7a249c6ea400d80ba36ec43287db00ca360c0068d65020614ec093400d8c4201946c1885b10ce0374716803d10ca01746dd80891b421f74970886310ba201c025805901b601f40bc8e1302b238f4030806b044a087c1148dd51bd638040ea864517560afc15182c11c4a350c0cf8997001a032206ec55f14610186312861f00c203b40738e011a465ba440e826503d2375206dc03d10b601746dd808901b6037471c805d007a36ec42d80890b6a368206ec583087217049c240dba9763682044c7dd00ca360c02586250c4617b4084855f0f3e38b4048808f1a865b1c691405d807a0414044852f00ba38d429d8d6502ee52ec06d8da080bb041442f87bf10ca216c01e80651b06012c02c86250c4638c470380dd01fa03d407c806b1c02350c691805d0452088cb25808d1bd6384c6ea82650f3e24cc0818d6480c7219443180651b06012c02c86210c3e122c500821900d603940788d431c022ddc0318e3c820b11f4718408990ca1f6c0328d830112532c6b2408990b600f40328d830096189431180890202043c3cf826b1b41036e42d80651b06012c3128623021209b2044c03d02ee219409a861300ca360c02580592c860d4c06e8e0100d608a41118e13068a3752032c08902e2019471486210afa4fb4a22812f1c5a35942ae8e3508f20ebcb16811e811336ec9f68d6500ca38a4310812f1c6a11fc29d811f10b6219443387db2cfa049c6d0810124be35dc2ae83af1c59019671880db00ca36ec300812f1c6901960448da127da35940328e01288a4ef4018802f0052045c0828e3d021a04547098329100a578c3eb8112820b51142ae817100ca380471886230c42187c11584850dda197c462886708c215f471640dba7da38c40328e010c42187c0829445277a045c06d88af100a045471e822b090a1bb432f4115805200bc0188d65021a384c194822902b6578c6ea40db820a4ef408b8029005e00c4a2280891b424fb46b287d701b638f40868e130652578c089d60d1ba90436294874681b7225c08294450aba4fb46b2803900ca380471880f100b208ac24280db0b2e38d2082c0651c0236ec20d80451c2502269f68d65007201947008e3101e2016448d936529ca497c6dd8e131c6a157430082290906022444c8897100e2174159927b02b60564716804d1baa38f42ba8dea811301642cb40659c6201946dd80891c6a120c30081050aba04346dd8e311c6a18042418e3500b2188c31085971122219c2308d771c5904362ae8e35022a04346d08d652a7638e43058008820b01946dd81051a86055492f80291b42044c0b0410582aa36ec08a8da103320092044c0651b7601147098e3102ea123c0448e3d0ae204640a8408982ea03bc02c86250c4608b424281051baa08dc04484ab01f6350c6918049006e541404680db11ea1e7a082c22d0076036c76495a51b42359428d815a80cb011470981631c6a123c2b18275020a38f421882371baa4f3c01d86210c3e019406d806310dd058e07e8171008a384c71880590c4a188424181630fa202246f58219047e08dc0268e3d1baa056401d88c5113a217403587e709ce03941038d231a860a8cb2e4163890605c431186210922122471e8e2d02b2231443396ab08c10586712819b0049057623f811e82b7189430f832b03d50566310861f045a121c330411f8c46187c29d8442820b08c413a40db8ae638b4027805900ca11ecb61406781de38c2032c6230c4215742b98e2d08f6118202ec21d044238042b18e3c80b301646dd815b1b0605846b2810d02ce384c0b48e3500ce055c31186210c3e56942b594bf0aba14bc2a88e2d2d6638a202cc06700ca188c30f80591236360c0ac815d1aca384cb09811f0a5e2024432816c80b30164709816b02c6057471a8d65092a360a02ccda100ba0164312862301b635940b281051c6a06f4462826d8f3e09ae048808f1a8610bc69141bd8eba38f403380650c42187c33040db80ce188c31080db10d206f46c195a52b52157419c846108ba38b20dec15f0eb638d206dc06700ca188c30f88011016036cad495cf1b0614bc0b6c15f088638d42a88e2881b7189430f8325068a036a08fc6250c3e630c464832501b707ac6ea40a99afe3d7a053c07d2dd1017e38d833d0991002600485f1019d0026067805f014e2cec00480db0796047c0548526823f0bb402f8aef15b65d3459b40db8012017c06d8bcb152629dc59580cf15de029c59d82e907ae1e3c877878722d61a9cabc8ada81b7036c2f980ce81b7029c59d8a77002a2c4458080a716761b14067805f15de0bb43b885790a4e216406382e30e0e0f52067c05f15de029c59d82ed167e033c56d83eb0ee2296a067cadb166e029c59d8b3f00be2bbcc9e890b0f4e24344878737061e060c36182ed0ec2187c3929329273a23ac1c085c10a2e63ec38840a98af22c042f9801480bf0bb456d805f1526033c06d8b2b14ee02a4562826b27d102a656d80db14ee033c02f8a9305da))))) (q (q (q (ReplayFast.packedGroup 6 0x281c23788b281ef00e42f3803901b612a402e8acf01ee462c0c1811309da10fc56384490e1a163455d411380ba2b3c004803901ee17bc5618abd0b8e046206dc03900ba2b3c2e080db159a044c08a80f70bde2b0c08cc11915921d0498d842503fe0c24012805d159e2ae4c86990525ca4a3208cc05d159e1cd401c86c925261ce44858abb0f4e14544668a84822b179c01c41138072179c06d8acb0b82002407e8ac10baa2af4012810580ba0d5456740fd820a2b3206dc0390952017456785d90ba62af40048797159607240df86a10a06243c2148a84807300e456680db157a00543cb8aca81b700e456683e700722b342ec84a30d6e01745678abf0d9e1de43cb83a71596072427f81bf121e242c542887b230e631455d8ab9263a303c94f852703061a046a289d509ca2b2422d8ac2807300e407e8ac30226179406d87430baa49f4317859d021a14846828020822703f45618abf00ba2b3c55e85e500122b1c2e38611120223e4481887b22ee1ea49d580248203179400440fd80ba0e743cd803980ba2b3c5658abf002a2af407e85e515864d2c48788c125f6174434f80390a3e49f407a85a70aaa2b1c13b84392f7618c408793590fd62b2201cc05d159e2b2c55f8015157a03f42f28ac30e6a1a7c3678ac10e4e55a401c870881db10e4341403980ba2b3c2f28ac30d9e1a7c39a8ac10e4e55a41d3934b0ba2243444781c3004a060c01c8ac91a422ae201cc05d159e009401c869f125618e455c8519269624443f8890d111e20f448788a50e6a1b3c45c8147201e1fcc2c485870362014cc41841b01da031c11595c681fb2b2c00a8abd157e0174567800901fa2b1cc4f872515921d040868101158104361b18424820b017456787270203171443689fa81fb2afc5658009002a2af455d80fd11662b1c55d8abf00ba2b3c00a8abd0d3e627c56498810a4e63fc48587a70ea22b0493e8183122d03f602e8acf0d3e1b3c423852701fa2b24c408a851a822ae207ec05d159e627c56340f98ece1e7202ec5f101f22b0439f87930f2a1e445658acd000a10942f9805d053e00940e287010f1e2aec1e4870907ae41ba07dc5e9001103e63bd8185001217c456187930f222b2c56685c531da240c3d48701286503de0048ac101b62b0c38088a881b71e5c56085f101b617bc55f40db80122b3407b8abd01b610f456340f7959a128c0048acf0b8a03dc55d865d004a1c04293939307ca5084a0e80c712161fc454281ad0f4e101412a818326a2502a07bc72713ba2ae207ac725158d03ce8418fc70abe41fa077cb09002a2d3a075c64f2e8e192a073c527130e0b6a06ec6fb0575036e2e4899e81930f94a2a408d8ef60742044c0f1029101ae0e3917280cf11e407540138102004a032c6b50bc1018e14b8a0480c31eb401240599236016202ec015157901661cf8321277900f61578c3c80730fdc55c401f8372002200bc4272ef1002e56f8ae5150e1b24005400d801a38a4310801f1c6a005c01c896b1aca15443a0862c802f005c01e97411b7638c42ff801f1c6a183c0044017ae8236ec71880651b0636840848197002e350c0488060802f5d046dd80651b0636840cb8e3101de003471480170116023c69180f300c617fc96f95410aba017471897411b76016440b87f510ce03bc0068e29003e38d424780651b06012c311862108ee103c22f82190192137c70d8e012bba060416182c10525018e00680671c51005e0328d830212012c3128623002e1fb40314067ad5a38e2031d7411b7601946c181970311007e00f97411b750186072800d1c5201946c1804b00b2189431187a100c21f7c26f84e3029638b42ae921280c31894311933e803f38c40328d83004a06746a1842f1a46007c0068e2900ca360c2ae855f00bb325c716401f8c02120c02c803700c2226c5cc400d80ca360c311861f001a007c71a847f02ba11042218d65096214bc29a8e391c6212e469196970e1e350c6dd860b033a1f3201ec5b51c71007e718801f1aca003401e80651b06012c02c86230c42187c23e8d11088214f425c8e391a46017470986171b7603bc3ab8e3d045a533202ec6230c3e003423e84410972348c00f8d651a2214f471c805d0c2e36ea02ec08901de0604311861f001a11f422084b91a4600f40328d83009601643108651299a0864110822b044e37ac7008dd501f628043d7401f801a188c30f817b0eae38f424084430a5e007c709848d026d007e3ab8e3d045a007c6dd861f0c46003424084430a5e1104258817b007a01946c1804b0c4a140409b8da1020238c425c84b51a461e84b4b80911a85007e30f8623001a1d5c71e8481088614bc22084b10e1e348c25c8e30801b041402e8dbb00ce00f4432800d1c6a01946c1804b00b201ac00f80c91c01007e0328d8300960164432803d00d608640068e35003e35940bd880b1c62018c6a184ab092638f471382271bd6375416094c480c7003471a801f1aca05ec42f87bf10b6219c01e80db1c5a018c07d8d23011a5a9206dc6230c42039a00fc03d10ca01746dd8061001a38d440587f710b61f7443380651b06012c02c86250c461884081879f01ba01ac06d80c91a8638040468d2301f6007c70982f91c62122c71680e789c6117a00fc0651b06089410f801f1baa37ac5578e2481bb01740338dba81b7) (q (ReplayFast.packedGroup 6 0x242f986e903a2078629380e7060209120e8c5ef0f32007c0e285f30dd20c94254866d0ee61dd40e8801100e21d6c3a68c670f8613f20eac30f04061b3490c40f58e6603d2095c84f15b901de03b92ff0255074e43f854883a31e640f096050e3251ba0d4c2550d721e642da85f70aa607b20adc15b1f863c040d49064837b506c57041b1964a005457e41a1837e2a420cec3b50071066e2f38197802a05ea0c4c373164906162f280928303179c00a417b961606fc54541798e6a014a0bbc3a729ae22ca00fc01f004905d60b7803482e34d4c782838f1e0505be25185d10d7602dc26c416d933605b48ab853d1f4d05b629b85351f4505a611d82aa82cf0da41d3841703ad0596371921e82c7075c872840d0826438a0b0c1a103363bca0aec319178d056e740819d05210336073818681232d4c01287350f02244c3d589110fe2243441e890f118221ec4bd80cf0f3a4cc44288b270a3e056c57b8ae3028e551ca0d81af0306024401c80c528ae5e3c26583a715361d041f1842114420b941738b4b0a4e0b641b886c911de1b6c12d82d1019a07fc3e5864329c221f20adcb53004a1cd43c0890b230e243441e837d02b62d2c2008ae3061e4f6c98783f303fe2a6cc37852682b74c6c0ff93db15c5056619a83cc80ab1d343ad805482a32a642b68b168297005c54741498b42002209bc4af006904c600b8b0a825b02343e94127af16096cbb741238c5e1cfc008411f802e2a6c2e38a8a823316743a184bd27da0aa2023c5d7008d045647f890d2715044e445888d22ee23fc9c5410f8f1e5bea083c6bb094101fe03f87d8820b05f44c140fd8c161e7204dc02526ca026c01293650a7103de0258e74815f39fc760855f1d85029e89685371f1902963b1873711d246ba04dcf35200501ce15a84ca80870ce427b40178046005c02180518f362a62021c023002e17a454e85e7151a17945488043151204343a08a97013622fa021c023002e17a454e8025152a0df41f8810715361c9426689ac802f17540118a9524fa0024012801715321a740218a9d00a217bc54684ff097a16743a1862f1aa61d7c086865104122a22028c02300862a7400b8a99004a00242ea8a9524fa17dc54898d7121e242c46087a700e62a240c8819300a204349ce874d0e822a6c3498a9701361adc38f828680e7008c00b8a9900862a7493e818300e64df41d38c0f150d01ce54e818302462a6a021c023004a00243c38791021a13341e58042802f008c00b87931539010e1258a88802f657c22486b3004649f42ea877b00862a3436c97990bde168c07b8021002d010e3bd995f08921acc0128009004649f425185d509be17dcc238043151219741b18527015e136406396eb00e5010e367802324fa060c052871d0486010a052c5272dca2a1a028c023152a635c48788a524fa060c0868741150e2a5cb7785ff00a1010e1c58a868047008c053804280e701cc4634043b2be1124359804324fa17545d880a50042005c31780f781ee000200bc74d002d03de2c684f306ae1e8a057c56f002d029e3cd8023a4fa128c28f85d5004602bc35b937d020e4ee426387bd23ae029ca7840af808602bc1dc8b53037e2d3a07ac6530f9d02be01180f50baa0f2c309860f004a17942f385f924fa12c42978277270a043c9f683572426637c0ca8e511e62022c2e5889f114222543e080af1d823b0c5118e7e81eb175402180f50bce03dcbe88b51169e1cd40c580a281ef03d4307810d270a1d0421c81bf16a62d745a640f5968e06fc5a140238086175493e8183004603d49be80f7020a03f45a38af1181e2b72082c363021a18bc3a69741002103f635181130c5e03f443886c3020a028c57141138d460c240898b5315f21c9423a41138612041456880ff00490416361873730ca028c57b40f780864df40df83b916a503d601180430baa03d407b800881fb2d4c5a38ae515f21c94187847481ef010c0df8ae515f20ba4cb088ec81eb002493e851f06c60e3c1ca80f50d6e03dc1e68695038a17dc372874d03a6027a07ac3a7037e2d1c5a993291202229408687412af62d32011c04316a2008c2f7802516621cd407a83a701fa2bd40828b43169e1ab40128b510e4a5d1457041058baa00942f784a30d6e4ee4336860d0a4d03f65a8927d03064e3a07ac04326fa1e72011c04316a2062c58b80f5004a008c5a7856901ee2bd2011c02516a249f40c1937d074e03dc57a802323120e1a07bc363108103d602185f681471aa4412405f8e9a1092021c05f007217a400485d50be249f40c184a30f221cfc212810d023a010c459819501461b5c07a800504ee1e2413740f596862d3c57a86a9048e04b202fd27d0306017c3c8873f084a0d7c6aa87930fc62d0a02fc5d50be2001413b81330bd200243c8873f084a04340e2805f099a09ba06dc1e52f0102e61f5830f0e6e292202ec5210d764e5402e82570f6a04c43d1405d8d764e5414c829d03e602dc05c816f082900e601c84a900ba2b3c06d80f5159a1e5c56581c9037e242c5429187318a535cc2c8abb074e149c98e8ab881eb009407b8acb022a002407a8abd0b8e041207ac0db007212a43b380f71596045400480fd1582462c28f805d159e17bc56198d7121e4bec34f86c301ea64b456383a70f7255c42ad84392dea2b243a0811d021a) (ReplayFast.packedGroup 6 0x1d3c3ad862b03ba5a7c0be80570021018e00c814300961c7436d884d116e1e4c3a7875906461bf421284550a5604dc01a83e92b8a1bec20092bd012a04b4031404b8032050c42688b70f261ba43a7875b0eb20ffc127912b226244b4241810321de03c411580d706461bf4315852b0eaa3fdc025815f020a153cb93844f142e079c89341058dd21b6436a8b9b2572436c894863d12d6576a06bd131225622dc5298033005604140ae86d90daa035c10a846b1e5a436c0b4912909c630320aec54f017e113c0fe8062820b00ac89890ef045644ac078912d090622dc52986e904ca1ad4b9386ff053207bc36a80d7020a24848d999bd173e0a547c681690559040e00c879307fe21343ad824f225a44ac0a188b714a64d7c37c86fb0e8a07dc0b983e91f1a41bc7fb81030c02552c97891268287294c3ac89a7047a05740a1825304b1057600c8759134e4d7c0b98157116e07dc34b8691109a1e6c3c9874f0eb6047429686fd02ba0ffc12781db177644ac896902d20de099438a8601031a3afa0aec6970d160aec0a5cbbb14ee04b489587692259050e11e8a5306461bf429587b5006a097417f41178646100408d8117027f2eec0124137886a14b409b412f80321332074c22d04422202055c019079d02160bf812880d31be437d85a2809b2bec00a8b16806f1d04b7097fb099500c618c862f2f1e170493e84250e8200dc01896470182030c01684af010211b4b9485f680630c642e0803704b618bc01885530bed00c600c85c12f1e0c6431784250e621d0428f803728ae0e9c004806d003e096cbf383d1038a0a8c93e83250a5e0df434d85f709be00c43ce86fd0e061d344fb86e923da47bc0748069094e0eec0268fab1fa63f0476d808f104e099c2788347094a38547a2404d804a051c026901f15a6471c131406d80322ccc5488b3514722cba034c62702aa05740418288809b012c0478109010a01343c081191222244c3d487ab0c0e18140368069083d0216084808f00961dbc47d8903120a1ea43d5860500da107c21080698b1608a4a8284e70fd221140c7814706e9013600c8bb5028e31ca018c3190c5e147ca2b842524fa14bc0188e870032012c09f8741064a1e7437e87030e9a27dc3748e9f23da47bc2538e9b01d2157c2a38e971ce2471c1a38e9500d23a22018c3190a3e18bc73c85f717a604bc31381550ab20214018844e806f0c6421287410a3e49f4bc7813d28ae10141d39935074a085c34586910da6071437487410e62007c37e87030e9a009401b83e502320b644d340379646101416b8e93210652d48269065210e05ac5d7804d006e050c05595db0a4e080c57241438032332462e8c0707b6498a09ec0190f3904ee193902e8233215c3c040ff8dbe5b02079c14b1515013e027804b0acd01ee0eb816302ce104452540778a0e31ea023c31b0e2d00663c8801907ce1e6400f81c5004a03cc02385f70f2e210403b814921020e341cb81c30b82311c00a82a7161501de2ec84a32ece4d2200cc0ff008e1e643cb87910bee1494420801900f604642ce85550236281c0e940198f32011c2fb874300ee185409e81b102921e6402385f701fe0f9c00f81c5027661dc7b181970a6e535c00c9096827b01dc3cc80470bee210429280ff26aa465a09dc79901fe007c0e280f3289103fe3cc801f038a03cc3c88797080204ea03bc799008e1e442fb85250e86118c065884106121e5c01280f3038a007c09d82c70b7e060c00483ed06be01dc0cb8a9d26920e9c07f413b808e1e642ec81492101044612383ab0eca1b1427f82e925321a8c46d88e5230e206c5ec87ab276e0e0c1388499093612742108317062a1eec13940f3804a0f741f288ac814b00941f0852680bf00940cb942a808f017c3bb805f0bae02943cc81c50be6011c254879701e61c04b02813d0276573c5278111274210040eb40f380be16d402f85d7014a59143cc81c50be6254420080610f32017c2f98009028617bc0e280f28287029402f85d70cdd0296023803902861d6c0524177966204d60d08b34814b17bc052879900be07142f9804700720024079c125004a16d42789457080204b4049899103b2180407940a58f32017c0e285f3008e16d4052840128ae00e2052c039004a04943d6405f808e017c163803880bf12a405285bf0e42011c2f987970f3207142f780390352017c372877506f5029602385f30f2e1e6400f81c5014a17bc01c80250126276c163840124be3f1c0a38ae1150e06fc572405f8f32017a052c5f30bde011c3cc81c500721e641df831900bf015400840478f2e17cc023805f0bde2cc202fcb51004a0f9439a8781121a20f40de40478f3217cc00f81c5064a12a42f780a5008e175c02f81772f3604d4c2c852711ce5c2457c41358f32175c0bb851f002e60ac1e2817b1d221ee483c84bf1d4a41c202fc0a50bae17cc3cc80470bde1ba419298c50322005c0d486e5026a0e3c1cb805f0f7104d637481a904b61e64004817b0a06007c0e29771026a416c1749081321a2a7209ac799003e0714192916b26be04d474141a98f32078400440a58bde17cc25481d130b202940d498c4814b009429383e10d8e1e6400f88e7038a024c2018af915d636fc28c80a515a107463cc8009003e07142f9832503a251741e2934902f6140c83a41d18f32))) (q (ReplayFast.packedGroup 6 0x128c0b78ecf0fc2527c2dd87ac80bf17a40a6818b10e203bc0d8990d020d012eba085e70e9e17943aa85e9014e527c0258401025a05cc097806280975d0402f802b0eb6179c053949f086e1d3c2f287550c1607ac1bc8467052a1e6c2f4875909960ad428b85bb00e20f4420283a70682012c0128177029a06240c58085181209e41699271011214dc4879213117223045c08ae115ba2b54bdd8ade811312c42fc8683174614440b6869b0dda0224115866511061cac43587b30cc6264c53193250209012e1e885e700961b4c35f85e9029a062443880ef020f0cecca340a78eb61d3c015860b03d60de423385e70bca1e6c2f480a709960ad41e8840502ee05340c5927112161e9c3cd85e900561d6c3a7860b03d6132c0a6818900e20e9c2dc85e70eb2041c0f08b8109aa03ba053c60b0bd210040968173025e44bc0a680a70311041e2f385e50bd2132c03883a7029a06240c5834f12161e9c0f08129016f06fc0b3405f8eb61d3c015860b03d61e6c1bb80b7060e6304040805f09ba114451684cb2dd9017e2f285e70bd2017c07781b1029a065c0c588710e4e603454c40b78eb61d3c015860b03d61e6c2f4837706f202dca6f9215020e179c0f281ec816f1d6c3a7802b0c1607ac3cd83790cb6179c0f484a30d76119cbdb84d311765cb405b84470a9907b69cd812d03cd07a6015875b0e9e182c3cd85e903d607949cd812d03d107ae212833904ed07a69cd837903cf119cb7680c388a6030c0d841e58802032c1de807083c701c40f141e18e4e221a08fc5b908c5006600c811e81a3006406840fd803203f2077c01901dd076e00c87e483af006442641d3803228520e8c019304106f600c9418816300640584099803202620d4c019098101e600c807883430064449418f80322e820c6c019324d05fe00c896482fb0064998417b803225ea0b9c019079505a600c8bf082cf006454d416380322b8a0afc0191665057600c8af682970064593414380322d2a09cc019163104de00c8b08825300645a74127803225fa08bc01916a5041600c8a60820700642f140bf8032329a054c0191809026e00c8c5a8123006463f404d80322ee2025c0190d7900b600c8b44805700ac3a78103017e0114081802500561d6404d804b0bd21e4c2f8878f0f160ad401a86fd0b66294c45b8391015246d43d6859301b200b416794a104665fc468f404b8032040c015874f020a0e3437e84250a5616c42dc804d079e012cc84404d809a026c3a78103005604141c6862b0bee1e6c21283a715fe2dd439a80911579013604d874f020600ac082838d0c5617dc3cd842507a20064258804d029a03bc0d898cf24c9041600c809b008a040c012802b006a16cc30580fd14a646d43d680d90a960f3a04dc019020600ac2f3809a820700641e4802a81af00641e440cd80322df45c38b8516f61f245bf40c3818603348a085371f31033629d85351f3d030e4ba914a817f16ec36e40a984fa4d8201ac1c7326a1d241d284ad095e0c8401a409b813614541e7409b80322fea035cf5d1f2618047c8404b916e1142015c01900d600ac2f4804b109a1d6c0e2809784de0022035c02b0bd231bc00c802b0096213404b81730b6a01aa04bc5b10032012c426802b0e9e1bf475b8d050c4e0084035c78f027d015e2da878f008a04fa015c01900561d3c3ad80fd00ae0e4c13b405780321d3c02b8183005603f402596ed0272213400c80fd0f3a1d6c0a688b708a208445758b25181e2b5a02bc01900561e74025884d0bca01acac38056812300640c580ef06765bf2035c0190c261e72031d9310049015e14680248097012c11c80912b3e07e2025c02b0eb6294c04b81c323a609dc035806300ae25f402586fc80c7009441a807f00c6294c0e180bf047a0c1c8e59365013617a42bc81490415026e00c936514a6472c094879d041617e452991cb26ca474c14a803901360534c86993101520cb429b82fd1fad01fe00c85f300fd02fe00c92e90b2601fe2f3879c80d7025c0e1802b14a61d3c08e80630eb202fc12d806b2b3e4d5c093807f006a45ec52e8b8108ca4ba205fd47503864d9c8e593650e9e0474031959f006a14ac37e839b2d260a5c0668024812f00640158a5300c6182c07e91b50b6a1e3c022859300c10246015806b80ae01c437e405780320c8418f8063006a12b41cb805680c7006425782610326015e035878f01f9012e390852d0a5649ac12f803480571e4c3ac8a530056018c4d389fd00ae024404b969300961014acf95c48123269c52983a1136e024204ac485090e1baa048c9a70a9e5c9c061406d8456576a031ca530df208f439785bd0b66070a02bca530f361e4c3ad8759138e015c8da8019019e03442da826e80af00643ac89c701a200643c9879b007200ac3ac89a707460c849ac83a107a201c44fe806b0b821d3c3ad80570bc6156421c854914260e14000869b00c60bdc632890b00da1e9c3b780911611018e00c8b53168e277c54e40578e3a1012015c01900561e4c3cd852d0dfa00bc4268a53236a045a025c71d0a9602fa015c14314a61d6402586db0e3a018c0158057312602fa02bc01918e2018c02586db028621343cd87930eb6015c37d86950129015eb9d871d0db6546416781fd0466347c02b4095916e4d7c0fb81730295015e00c879b0f26) (q (ReplayFast.packedGroup 6 0x45c0b18027008201a4b9f816680831e4c0118527004e058c00b811702861b24c278167025a01040ff806110f901063c980230a4e058c08b8017004e1b24c278167080261ba013c7930046149c1d3812f0d6a0bd4128829900d246cc2d58994804704b400b82490046045c0b186d10e6e4954187884f121e2434411883d03aa009c4e981428047005c01183ad263a4a9c4828913265249545a34023802e2b941d682490f8e1b44352812a8043008c5854017802e008457c401780e6024c00b874100ee2bca00bc017001201043cd8af48083006c0208ae900e6024c0ae934b12161e9c48788a50e6a1b3c00b80090c161a7c00a81fb037e2b9c01c8a8906be022457587272ad20e9cb76834b008e0fd40ba408986be010400a8ae702ba1a7c0398093002e00242d3875f00ee2bc43288af326525ddc8c78669074e149c099809c80ff1e6c0044077802e00242f48af90f362bd40e4890f1182010457497bb15e101ce00b81008083005c01fc5e70011008607d801780422be42f9802115f2057439f803f002e1ca4393803912ba2baa01fc15d0d4a2bc200bc02115f21694574802115f21cfc0ae824d15ce00fc0208aeb002e10942ea927d0d76046c27988190c9901062e298ed31aa24042c188a5314e018a010c02111f245dc044877b025a1e02010c15d00422b9c3088af0804301dc03f877b0bf20224039849f0db2153c01085d529fe1d0c2ee80170a9607140208025080e023421782813261022603b807f0e621cd4399809315e61674333806280e72ba4367877d12161e9c0ae8af1265201fc2ea807280ff05742fc8aeb01621c9c15080890126255428c85850226045457a853f111e10e48d4845701162b9c35984a300fe135c544964727ea622447c96df15d1022e575808901260a840ae87270bf202c408a888f24b222a435593fd033e0092044c2a110820d7c04488f922ee17bcc1e8ae881130a84575815d25ae521c57388b300ff057457587270bf202c403f809312aa2bd42d585270da22bc4222923080ff2bac0ae884106be00e403b85ab0a4e605c335407782ba17e43bd80f880e717e4020c3a703ae07141af80410849019e467809500ce4592036c2dd02c2405416e8161034e3bfa035d2dd231a521c0794021a4fa17540868425002e24fcb7682570041010e572804300d3199c15c40438d6a09540348553008501a62d588c3107e22f441882f5169a1cec08b875307a201a40ff91b326125d541de803880d326544cc83a7077a077c504803880870bd436d8b4d0e762c6c365811700d2619ca4f973b074e0ef401c830b0b560dac58586ab008501a60ff864100c3194415c40438e5226640ef8837065d001e003851f0299001e08b879b16a205342d3860b0aae048400380390e52536c1db88ff106601845724007829a182c2d385550872045c00386510e96132c0c68935168d001e0a6860b0b4e155c2aa800700861d7a003c14d0b4e2b9430585550872045c3cd8b510d3e1d0c3a08b35169a1b045a387250ca65bd4cb989351162228c54e818d0fde237447f978f0de2060c00384190469018e00d875e807f128c01f8507012100fe34f86e900c617a439f84a9094600fc2f8811f03ae01dc06681b911f617140e940638bd2128c03b850716f2128c048851f0e7e313c23183dd03725374611406186165f62022c2830599010638d874d0245006e3a7802b06ee5d040258041008a047c00d85b50b620cdc0ac80630f261e3c2f98069293e0182034c297004a08bc3d681490d760af2031d78f027a100435a80250f5a10bc15e8296803700ac020801b0b765e3c29297410e9e1d6c0f5809300960024296852b0f6a047c022802500c604f437f85f680c71e4c3c7878b0be626440e585850d7606c200dc06300560de43a7875b03d6047c020804b09961bf419b81590b7e0c7400d82971aaa065437b80690d7604f403f878f03cd018e3ad874f005607ac08f80410096018c26586fd0b7e0c745034063823e1c84292852d0a561ed403186850f16000409e4063850209fc31440578632037a020c0410eb61d3c01581eb0a3e132c09781592e82015c3a7802b008a1d6c02081eb0b6a147c21283390ab21754265812f02b2012cba083250a920e14146812f14a20024049806b02761024045808f018202ba020c0410b621d3c01581590996012cba083790eb61d64081812f00c603f4036871d04ba269c3f095a12a66133a036c3ff049e44ac837912d0c020022031c02b06f25d0402085b50b621d3c0ac84cb025e1e3c313813e80bf100432e840480831d6c3a7802b2e82012c02f8793012e1ba43ac8089099601cc292852b0b7616e40388045038e0e9c1a08295080a043c4db865d01ba114c2888ba30082591c1f7972905a210dc8e6863900c629dc04c86470f4a03dc0364063810a0f1c0e8817f15f901060e384cb0a560c64020802500c607741648c09010a27cc13c409786860fd42598525002102263ad874f00565d04025805f0f2605cc09780110a4a032c096801f20dd017e025974100561d3c3ad813d0f1e01cc0978173012d012e02f83a70056012c3ad874f0c1607ac3cd85e906f2179c0f2939b025a4e6c23396ed008e018c0b780c280c70c343f0405f8056012c3ad874f2e82182c0f585e50eaa1e6c2f485e703ca4e6cb76805f004a) (ReplayFast.packedGroup 6 0x9400683e5000e215442987a722ee4612007c069004a00341f28051000e2a54994890111f2241497d91770fde1eac0079265252a10840358303281e4a14037816b00e6165444c889110561f7417780e3035a5cc40d74073890e11fc49a406fa652240c3d4806f0c1203c4177882d1112143c699847d126901a6012800d0bca1e6c0348a9480e31d0c018880c80df1aac2e3892e80a301c4003806f0e4e64ec0284071800e01bca438008801b003454e406f801a2a7447c9177004a0f949329295009201ac2f285e717a901ae0378bde80930f9448287ab12061ea447c87ef22ee23fc4468727000e06e42e28bf903664a14035841f084216442c7878101e208a438582ef0a8620a402494fa80df17bc5eb406b83721714303406185be0b8403084ea80d30f940038725265226b447c8be122ee4a52024d72f009206ba030c477259900ae015817280bf00340674011800e004202bd78d07f60594b7892e914a601ea008c01127c500ae26580aa80331c94425400d801a0012008d2613255003607d85f9000e071400f800d064a02ac543836b0056418a006c03901f617e400f873f000e132c28f800d274e2a3a006c3190d1a2a42003c005076e0eb41d3803906be0034bc793ad030606441e8802500ae1cc439f800700224a54487890d1222244c97d88c1107a223c3f887ab002e1d04202805f0d4a00640308adf2dde051c00f84170832179c3cd8361162a2d24389900f02f10186bc78183004a009c03096ef035a03140348ad50a2a12a43728ae10ca646fa034c8bf2f76194415c8ae080c363ac3648025003e10640dc85e70f3603d458b8ae1242e22fc22d8d21028e080432a856480bf00341db800500720e9cbc7819100ae1d041d6835f000e00940089295121a223c398818315ba2d04b7781470d92007c20b8b9d0bce1c4c9f78b12804f06d40a081aa80330094bc7819100ae1cfc39883d1030606dcb7781ad01ca038c211805306d22b84147830500bd005e16a8962800f0e9c9d683a72f1e064402b873f080a010c003813c8023001400683b700720e9c1d6835f275a21041028b310d6a26dc15b400d876e001401c83b9004e005c0068025038a007c0088061152100460de83b9153a0e9c2ae873511520044547858300324ec2006c017077200141db8039004e2a740068a8f00c22a440188a870306009400f96ee80c30edc01c83ad06be2102006c3b9076e00e41d6835f001a2104548400d802e06f41dc8005076e00e40138a9d074e1cd42c28519001a04840f1401787720edc00280390bca2a440138a9d074e009494a890d111e01c42f384cb151a1e6c00b81890e822a1c6908a96804f0e9c03740238e4a1c9c59040178a5e2a640c080f2801b171439381130a81002e03c8131031d00160058017004e001409e8117001a1d2c0b18023255e149c4859187261e0ae40b3400585d6002c00b8027004a05f40e283d700121e4c094855d000a1cfc093817b0f161e3c2f9908301de04e42c281110296059c93e86bb0d31009e3cd800b004e179c0774027801617a408b879b025206fc0b386bb0392243c97d860b002e00b430f869d004e052c395806102721384293806901da18c2034c6533102050a030c02d02961cac34e96cb087252bc47986310286194407f40278016009c2f38138804f005c00585e90c16045c3cd812907b206fc0b385a70a42137c0e4890f0d3a187c270852700c2009c0b140618d3a0e9c0ed805d05b20bc417980f5082a050c38c851d0a461b84075820d0381009ec3d8c0e8017002c0048027008317a40034027804e002c03f4027802e009c5a1898515c1009e00b83ad0392242c3d3932908562c8400b83ad0392242c3d39329004e137c00a8b03002e0eb40e4890b0f4e0f648c3987b11ed009e00b8041004e09ec56a4041801600242f3800b06ce0022013c03f0017018400580270082003401185270e960ae2030c02700821cfc0064027802e01842938027004901860238017075a009403080d70495018600b80470bf200941d680611196240c3d4800b0af24ab42f98ed680c3011c39f8025001615e400b83ad0b82171c2e285f115fa001428f824b124609da023c6e90bf204f2020c025002e0eb40dc80410b8a521c47c89030aee1ea45a8943305d501065928041002e17e4005813d0af20cec58385c72a4a240c3d491a10be62c5a020c017075a17e41eb8527027a092439f842506120e0c953890526522d0a013c1b9075a073c42a88de801701042f480090016009a020c017004a276c0238041153a1794049929512161e9c2f38061153210ac00a80f280c300944ed879b008d010601289db008e1e6c020404782e6005c1d68009038a007c005906e8083005c01289db0766242c09e8007252a0612005c5f90f1e04f400687410015009e0b98017004a071400f81a080431ca4035400d8f361e4c013800d0016008c29386db0b3210043a9400b825a002400b812f001601042e285c701e6091c19892a712264abc010818e808302e4a418a9c801b1e4c01185270cce0ae450984570f361e4c3338027025a005c0068a9d15ca5f743928b46801b04bc0b9800d002e01045439737134a1ab456a9413012621c402387b70071011e03180550b060c24920867e80830024c7880b90e4e171cb9f80f2804f1e4c0118527002e)))) (q (q (ReplayFast.packedGroup 6 0xbc013806d12ce5d049cd805d001e049416c828504821f3c02981190a66038403784850c6a4b42023cb35040a04d201fc19b008900560028015022e02dc020939b007e0054202403f802a045c020831904b6019c05b81c927360ef448783d100aa00b497d804700ca1aec0358143007e19d416c805d029501aebc797570dc21d0408e81c0808f00540234041800a0054040807d02be01040238143002a045c09c88bf0ca600b2020c0810082149c03b8005002a620403280478bce0112020c005002a011c363806b0072002402081fb05c658940b1407780ee020601c81fb000a005403fc041008901de0028015016e045a035c06b00fa0104003815f0392243441e803900ee0092035c06b000901f6002801500f717940224079807201dea0d8162801b00140df81fb00720ef40064075808600ea039c9e302c501b6006816680d70054022400184aa00740004043800a005637480148007010c0014037806e000a033c6e901f9019637480ee8003000400140618dfe000a02dca1300050166032800280af16b4001404f928a000a026c54f0005012e28a8002808b1ba409e403d8cce000a01dc793000500ae3cd800280531b6c001401d8d6a000a00dc6b30005005600e873f0052006c15a8015005500a601483fb0a4d007601485270e7e0fec2bc81f10056006a00ac01b0bd207142f88025056a00242f485f3003e4e6c00180150bd2000c00e80290e7e2bfc01d80a9013602fc039814709fe3f3201dc0030dba1c8c4c881d90bf6134427f801118b1006e014801b0dc6149a00dc03b0bd207142f9803d0036052419f403b8096567c2f480290e7e000c02286e323ea096c00d81930be624ec2f88063038a034400f929100ae4bd483b888524be07d42bd903d20c641d478189070c7241cc01d82250165012e01285e900525e349f3944d0096513418093e70372039c0278007009a0ed40b4404f87421a44345902721de414c0d281a700b21f14771404b86022fdcc0f8bb707ba43ba022c0290a4d00f6acf93ad064217f2014c2a300520c0401e978f106a17a49e494df284e000c012878f2f1e51340d48045003a2ddcbf0404583521eb4190814e807b1e3c01482a3060200f412a828b0f161a5201ec0290546509c39f83012736132441a878b0b7a195c01283e1007900a600182e305460094014878f1376061c05a85f326a500a63c7802513760a8c014806d0be2497a014c0290bea036403e84728053054c0aa807d005100fe34e80f4806b0f7464240338bd2053200bc01702f500be0038814801f0ef403a400380f20234002800300d602242e78035071a10943a0810b004a2b848c584af24fa01842f385a7270a484c28285f90a3e00fc02586130e06022c2538067028e55240408087146e035405e802f034613bc72881f906de003c968805a8007018404685e70b9e169c13b8ae1004a1414044800523ae630c03e92e900661d0400140338a3e04a421286dd072e001c1ee99308007022404685e9000a000c2f385cf0b4e09dc8eb98c3011601f4a598061270a484c57080250a0a020c28f8191146e113c01981f9131a051c39e92e91ca213bc0ab91d3087217e401f804f0ce2084c1328067008a01fc02d92d1206e03a4112854480b73f3c776850d1fe2028480640459ca213bc1d393af010a056c1058ba70a26176c25d90d4800701845708025011a173c28285e70b4e4e149098277011200148eb807d25d213bc0ab80830a3e064451b98c323a6064c2f484a3021a014403d86710e62042c033804f04ca142c76786e70546000c9d780450176061c21b820f29f5000e04685e7000a014404485e915c2009403085cf0a0a169c9c2921300f60434398827723ae013c28586e709463b3c290858d0326064402d807d0872567c03f82c50005013e09480770b9a013a046c51f004a0014570813d0e7e16a421281c5011a1b741cb8129000e0f74a01906e811b0c7c62386588113147c00284cb0e7e022409e408b80c22cc2044c025000a02241de8077074e147c26587410bce2b8439f873100f6013e09486ad0116341c680804f0145022e5a883dd028e04a4027940f2706380c48687050712334a044c04b000a147c265873f0632173c2d3938508721d0403085e708e214141a481df00ff0094570812900f6051c03f940f1a0e33640038ff880ff04a448792fb054a2d0a03dc06115c204a46778ced19d6001c1ee8e0280f300fc59240618be2179409e404f8d9e1b2466a403f8252001c03c804f0252018401f4079825200fc2e287270eda23e4027821b176501862f88ba52bda4e9a027c03f0bf204f43c78129007e171439380070eda240c3d481b90c0a160c2fc942b038a027c6238004807f0404598803f01f600945a881290e4e4a54486890b111e1e9c9c892d700ee2c1cc40815116923484570403f8a4e0404598803f004a2c5c06380fb16a200941fc892d12161e9c09492d70a321c9c58b873507f224b4486888f009e244c3d5890f10f6208c368812912e6001c69595690cf219dc9f080610f0901de006812880e7615c92f942480e3060c038406f936a41da035c60b038500f601e8351007100a601480d280d3001c134405f800e64ea028c7410219003e7d68fbf03323b72006c025001a06e4034805e801b009400683e5000e0144007841e80a3) (q (ReplayFast.packedGroup 4 0x2400782650016003448587a73306514c99485c11606006c478804e801f0054005800500061dec006800100d9002e0038005000600943a185e5001214942658039028a002c01088f90bde45dc0e6400b800600943a180050a4a132c01c81450e5200342f2800904ca012c005800f021a2b541588ad2801f000c0128743000a14942658039028a2b5a005c0070092521a001c005000e003c18c8015001200940e2801f00ea0044001800b10822cd4572806907ba2ca4a0a880c8023003c002831910821704007801500ea007c0128009000a2cd400b806900da2ca446688f90fde00c457281830469003e007800d00760034008802b000700140068003014a149c12a8025000e00240e2801f00c22c6c06384db02e22f1458540118022005e002800d04aa018430585f68023170401280390bca00240088ae4801f003401d8039001e0056006802a801f2a743948007001200845a388ff1066036a006c043002a010403d8047008a003401998d712161e9c011805e801b0104002800d2f1e01b40df807e801b010403d8047008a001400a800d000e00fc9cd83d100fe003c39a8018801f0604581400d830601ec01280450b4e14bc02080470bf2019c00280150d3e01fc36198d70e6a243c485891125f622943d387f1002e00340df800707ca) (ReplayFast.packedGroup 3 0x14001800d0076045c0258139002a00243678255003a05ec000855d0e8614942658039004a05f41f29393121e2444489887b0fe21eac003800b0a4e142406393d9074e06b40d7813713c606ec20f842102122f1411482e1144e170427d80c88017000c00a800102fa1d0c29284cb0072003401d811700b2058c1d389e2800f00340c185bd035a015c0564001802a003401d80008007001c005801500061dec2fb8003002a002400786ad001600340088017321e2434485888f0f4e1d443b599830e0a006402d803d0e82115c2b080628033001458e805115fd005e001800b10e10046001800b00220d34c874011802a))) (q (ReplayFast.packedGroup 2 0x4d348d49433026e115c2e0804e8023000c007815f000a009403a81170002059c0068139302a243c486882310f620f45f2852700f200a412d804d026e00440a1803d0e8200dc009806280230034477802b0011003e2f285250e86002e00284cb0072000c03a81170002059c0be819d00e5001e1fb81628003) (q (ReplayFast.packedGroup 1 0x57c39a80110bce00240be990f121a2444446883d111e1ea43f880010296147c0058163283600d40388038800300342f38009000601d408b87350002) (ReplayFast.packedGroup 0 0xc03a8117004a001c0028025000601d408b802d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40237 : (runProg 6 (evenMask 217) (s40237,get4 s40237 0) p40237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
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
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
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
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h91 h96 h104 h109 h111 h114 h122 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s40237 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7259 u104 104),(R u1 Z4 1)⟩,⟨Z926,(R Z4350 u91 91),Z926,Z926⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5247,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2472,Z6453,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z170 68),Z3690,(R Z7455 u104 104),(R u68 Z170 68)⟩,⟨Z1110,(R (R (R Z4750 u14 14) u78 78) u79 79),Z1110,Z1110⟩,⟨(R u4 Z1834 4),Z5531,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z6755,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,Z3877,(R Z7661 u104 104),Z387⟩,⟨(R Z1230 u96 96),(R (R Z4842 u14 14) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2042,(R Z5853 u114 114),Z2042,Z2042⟩,⟨(R u57 Z2914 57),Z6935,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4044 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1455,(R Z4972 u79 79),Z1455,Z1455⟩,⟨Z2239,Z6190,Z2239,Z2239⟩,⟨(R (R Z3234 u47 47) u64 64),Z7118,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7301 u104 104),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4498,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5317 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6518,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3746,Z7484,(R u65 Z214 65)⟩,⟨Z1128,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1128,Z1128⟩,⟨(R u117 Z1903 117),Z5582,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),Z6799,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,(R (R Z3977 u14 14) u78 78),(R Z7719 u104 104),Z440⟩,⟨(R u121 Z1280 121),(R (R (R Z4862 u14 14) u78 78) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z5986,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2944 121),Z6973,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z713,Z4134,Z713,Z713⟩,⟨(R Z1497 u125 125),(R Z5020 u79 79),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u124 Z2276 124),Z6253,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3319,(R Z7146 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3581,Z7403,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4655,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1735,Z5398,Z1735,Z1735⟩,⟨Z2635,Z6570,Z2635,Z2635⟩⟩,⟨⟨(R Z279 u78 78),Z3789,(R Z7525 u104 104),(R Z279 u78 78)⟩,⟨Z1161,(R (R Z4789 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1945,Z5692,Z1945,Z1945⟩,⟨(R u53 Z2807 53),Z6841,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z500,(R (R Z4004 u14 14) u78 78),Z7772,Z500⟩,⟨Z1325,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1325,Z1325⟩,⟨Z2159,Z6058,Z2159,Z2159⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7027,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4214,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1535,(R Z5082 u114 114),Z1535,Z1535⟩,⟨Z2348,Z6314,Z2348,Z2348⟩,⟨Z3376,Z7190,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3637,Z7432,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z4715,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1789,(R Z5462 u91 91),Z1789,Z1789⟩,⟨(R Z2690 u60 60),(R Z6666 u104 104),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z339 4),Z3830,(R Z7606 u104 104),(R u4 Z339 4)⟩,⟨(R u32 Z1190 32),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1981,Z5782,Z1981,Z1981⟩,⟨(R u117 Z2845 117),Z6906,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4024 u14 14) u78 78),Z7825,(R u4 Z557 4)⟩,⟨Z1364,(R Z4925 u79 79),Z1364,Z1364⟩,⟨(R Z2210 u47 47),Z6122,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7074,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z873,Z4286,Z873,Z873⟩,⟨(R u32 Z1561 32),Z5161,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2391,Z6382,Z2391,Z2391⟩,⟨Z3425,Z7220,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3496,(R Z7266 u104 104),(R u1 Z10 1)⟩,⟨Z941,(R Z4366 u91 91),Z941,Z941⟩,⟨(R u32 Z1607 32),Z5261,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6466,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3696,(R Z7462 u104 104),(R u68 Z174 68)⟩,⟨Z1116,(R (R Z4754 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u68 Z1848 68),Z5542,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6779,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R Z7673 u104 104),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z4847 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2050,Z5868,Z2050,Z2050⟩,⟨(R u57 Z2920 57),Z6939,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4048 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1472,(R Z4978 u79 79),Z1472,Z1472⟩,⟨Z2246,Z6202,Z2246,Z2246⟩,⟨(R u128 Z3244 128),Z7124,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,Z7334,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4538,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u1 Z1668 1),Z5339,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6537,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z228,Z3759,Z7501,Z228⟩,⟨Z1134,(R (R Z4774 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5665,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2760 53),Z6821,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z464,(R (R Z3984 u14 14) u78 78),Z7734,Z464⟩,⟨Z1300,(R (R Z4867 u14 14) u78 78),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z5998,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),(R Z6986 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z722,Z4154,Z722,Z722⟩,⟨(R u32 Z1501 32),(R Z5040 u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2281,Z6266,Z2281,Z2281⟩,⟨Z3337,Z7168,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,Z7412,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4670,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1743,(R Z5407 u114 114),Z1743,Z1743⟩,⟨Z2660,Z6594,Z2660,Z2660⟩⟩,⟨⟨Z302,Z3795,(R Z7553 u104 104),Z302⟩,⟨Z1172,(R (R Z4794 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1957,Z5707,Z1957,Z1957⟩,⟨(R u53 Z2817 53),Z6884,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z514,(R (R Z4008 u14 14) u78 78),(R Z7785 u104 104),Z514⟩,⟨(R Z1336 u122 122),(R (R Z4894 u14 14) u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2166,Z6070,Z2166,Z2166⟩,⟨(R u121 Z3039 121),Z7042,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4230 u114 114),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5101 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2365,Z6330,Z2365,Z2365⟩,⟨Z3384,Z7194,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3644,Z7439,(R u4 Z157 4)⟩,⟨Z1090,(R (R (R Z4735 u14 14) u78 78) u79 79),Z1090,Z1090⟩,⟨Z1813,(R Z5493 u91 91),Z1813,Z1813⟩,⟨(R u124 Z2700 124),Z6714,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,(R Z7637 u104 104),(R u4 Z346 4)⟩,⟨(R u32 Z1197 32),(R (R Z4815 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2001 u47 47),Z5800,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,Z6910,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4028 u14 14) u78 78) u114 114),Z7844,(R u4 Z564 4)⟩,⟨Z1394,(R Z4940 u79 79),Z1394,Z1394⟩,⟨(R u111 Z2216 111),Z6134,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3179 u64 64),Z7080,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z887,Z4298,Z887,Z887⟩,⟨Z1565,Z5177,Z1565,Z1565⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6406,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3441,(R Z7232 u104 104),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R Z7278 u104 104),(R u1 Z14 1)⟩,⟨Z966,(R Z4398 u114 114),Z966,Z966⟩,⟨(R u32 Z1612 32),Z5266,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 Z2487 111),Z6486,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3725,(R Z7468 u104 104),(R u1 Z186 1)⟩,⟨Z1120,(R (R Z4759 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u68 Z1860 68),Z5552,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z6783,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,Z7688,(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),(R (R Z4852 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2054,Z5954,Z2054,Z2054⟩,⟨(R u57 Z2927 57),Z6944,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4100 u79 79) u114 114),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1478,(R Z4995 u79 79),Z1478,Z1478⟩,⟨Z2255,Z6214,Z2255,Z2255⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7131 u104 104),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,Z7357,(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4582,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1698 65),Z5366,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,(R Z6545 u104 104),Z2581,Z2581⟩⟩,⟨⟨Z251,Z3775,Z7510,Z251⟩,⟨Z1143,(R (R Z4779 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1924,(R Z5674 u114 114),Z1924,Z1924⟩,⟨(R u117 Z2781 117),Z6829,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z476,(R (R Z3988 u14 14) u78 78),Z7739,Z476⟩,⟨Z1311,(R (R Z4872 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2143,Z6014,Z2143,Z2143⟩,⟨Z2999,Z6997,Z2999,Z2999⟩⟩,⟨⟨(R Z731 u47 47),Z4174,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1507,(R Z5052 u79 79),Z1507,Z1507⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6286,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨Z3352,Z7177,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,Z7423,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4686 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1762 u114 114),(R Z5421 u91 91),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2666,Z6614,Z2666,Z2666⟩⟩,⟨⟨Z323,Z3801,Z7576,Z323⟩,⟨Z1178,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1178,Z1178⟩,⟨Z1970,Z5737,Z1970,Z1970⟩,⟨(R u53 Z2821 53),Z6891,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4012 u14 14) u78 78),(R Z7803 u104 104),(R Z543 u91 91)⟩,⟨(R Z1340 u122 122),(R (R Z4900 u14 14) u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2177,Z6082,Z2177,Z2177⟩,⟨(R u124 Z3086 124),Z7048,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u1 Z819 1),Z4250,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1553,Z5136,Z1553,Z1553⟩,⟨(R u109 Z2376 109),Z6354,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3412,Z7198,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3651,Z7445,(R u68 Z162 68)⟩,⟨Z1100,(R (R (R Z4740 u14 14) u78 78) u79 79),Z1100,Z1100⟩,⟨Z1817,(R Z5504 u91 91),Z1817,Z1817⟩,⟨(R Z2715 u114 114),Z6733,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z353 4),Z3854,Z7645,(R u4 Z353 4)⟩,⟨Z1209,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1209,Z1209⟩,⟨(R u111 Z2021 111),(R Z5838 u114 114),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2881 u64 64),Z6917,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4032 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1400 32),(R (R Z4954 u79 79) u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2222 111),Z6150,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3183,Z7087,Z3183,Z3183⟩⟩,⟨⟨Z895,(R Z4316 u91 91),Z895,Z895⟩,⟨Z1569,Z5206,Z1569,Z1569⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6418,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3465,Z7243,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z7297,(R u65 Z20 65)⟩,⟨Z970,Z4475,Z970,Z970⟩,⟨(R u32 Z1620 32),Z5296,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u128 Z2496 128),Z6502,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3730,(R Z7475 u104 104),(R u65 Z207 65)⟩,⟨Z1124,(R (R Z4764 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u53 Z1874 53),Z5568,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6787 u104 104),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z3973 u14 14) u78 78) u79 79),(R Z7699 u104 104),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R (R Z4857 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z5970,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z6960,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z707,(R Z4118 u79 79),Z707,Z707⟩,⟨Z1487,(R Z5014 u79 79),Z1487,Z1487⟩,⟨(R Z2268 u60 60),Z6238,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7137,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3572,Z7399,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4606,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1712,Z5378,Z1712,Z1712⟩,⟨Z2613,Z6553,Z2613,Z2613⟩⟩,⟨⟨Z270,Z3782,(R Z7516 u104 104),Z270⟩,⟨Z1155,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1155,Z1155⟩,⟨Z1937,(R Z5687 u114 114),Z1937,Z1937⟩,⟨(R u117 Z2788 117),(R Z6833 u104 104),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z490,(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z7755 u104 104),Z490⟩,⟨Z1317,(R (R Z4884 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2150,Z6038,Z2150,Z2150⟩,⟨(R u57 Z3013 57),(R Z7010 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 Z768 32),(R Z4194 u91 91),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1515 32),Z5071,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6306,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3359,(R Z7182 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3620,Z7427,(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z4704,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1776,(R Z5443 u91 91),Z1776,Z1776⟩,⟨Z2672,Z6638,Z2672,Z2672⟩⟩,⟨⟨(R Z332 u79 79),Z3826,Z7586,(R Z332 u79 79)⟩,⟨Z1182,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1182,Z1182⟩,⟨(R Z1974 u104 104),Z5749,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2835 117),Z6901,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4016 u14 14) u78 78),Z7813,(R u4 Z548 4)⟩,⟨Z1355,(R Z4912 u79 79),Z1355,Z1355⟩,⟨(R Z2186 u122 122),Z6106,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7070,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1557 32),Z5147,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u109 Z2382 109),Z6366,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3418,Z7211,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3682,Z7449,(R u68 Z166 68)⟩,⟨Z1104,(R (R (R (R Z4745 u14 14) u78 78) u79 79) u114 114),Z1104,Z1104⟩,⟨(R u4 Z1827 4),Z5523,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6749,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3873,Z7653,(R u68 Z371 68)⟩,⟨Z1218,(R (R Z4825 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2033,Z5845,Z2033,Z2033⟩,⟨(R u128 Z2894 128),Z6924,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4036 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1436 124),(R Z4967 u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2230,Z6174,Z2230,Z2230⟩,⟨(R (R Z3209 u122 122) u125 125),Z7107,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R Z914 u114 114),(R Z4334 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1573,(R Z5221 u91 91),Z1573,Z1573⟩,⟨Z2454,Z6430,Z2454,Z2454⟩,⟨Z3471,Z7250,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z7260,(R u1 Z7 1)⟩,⟨Z935,(R Z4354 u91 91),Z935,Z935⟩,⟨(R (R Z1603 u79 79) u96 96),Z5251,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6454,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3691,Z7456,(R u68 Z171 68)⟩,⟨Z1113,(R (R Z4751 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u4 Z1836 4),Z5535,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),Z6757,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,Z7663,(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),(R (R (R Z4843 u14 14) u78 78) u114 114),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2044,(R Z5856 u114 114),Z2044,Z2044⟩,⟨(R u57 Z2916 57),Z6936,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z599,(R (R Z4045 u14 14) u78 78),Z599,Z599⟩,⟨Z1469,(R (R Z4973 u79 79) u114 114),Z1469,Z1469⟩,⟨Z2242,Z6193,Z2242,Z2242⟩,⟨(R (R Z3235 u47 47) u64 64),Z7119,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,Z7302,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4506,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5328,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6526,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3749,Z7490,(R u65 Z218 65)⟩,⟨Z1129,(R (R Z4770 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5583,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2757 53),(R Z6800 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z456,(R (R Z3978 u14 14) u78 78),(R Z7721 u104 104),Z456⟩,⟨(R Z1282 u91 91),(R (R Z4863 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2119 121),Z5989,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z6976 u104 104),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨Z716,Z4142,Z716,Z716⟩,⟨(R Z1498 u125 125),(R Z5022 u79 79),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u124 Z2278 124),Z6254,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3323,Z7150,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,Z7404,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4659,Z1023,Z1023⟩,⟨Z1736,Z5399,Z1736,Z1736⟩,⟨Z2639,(R Z6578 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R Z280 u78 78),Z3792,Z7529,(R Z280 u78 78)⟩,⟨Z1163,(R (R Z4790 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1947,(R Z5696 u114 114),Z1947,Z1947⟩,⟨(R u53 Z2808 53),Z6843,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z503,(R (R Z4005 u14 14) u78 78),(R Z7776 u104 104),Z503⟩,⟨Z1326,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1326,Z1326⟩,⟨Z2161,Z6061,Z2161,Z2161⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7037,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4218,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1544,Z5086,Z1544,Z1544⟩,⟨Z2359,Z6318,Z2359,Z2359⟩,⟨Z3378,Z7191,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3639,Z7434,(R u4 Z154 4)⟩,⟨Z1070,Z4719,Z1070,Z1070⟩,⟨Z1790,(R Z5472 u91 91),Z1790,Z1790⟩,⟨(R Z2691 u60 60),Z6674,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z340 4),Z3831,Z7633,(R u4 Z340 4)⟩,⟨(R u32 Z1191 32),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1984,Z5784,Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z6907,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4025 u14 14) u78 78) u114 114),(R Z7833 u104 104),(R u4 Z560 4)⟩,⟨Z1365,(R Z4930 u79 79),Z1365,Z1365⟩,⟨(R Z2212 u47 47),Z6126,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7076 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z877,(R Z4290 u114 114),Z877,Z877⟩,⟨(R u32 Z1562 32),Z5164,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2400 u78 78),Z6386,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3427,(R Z7221 u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7272 u104 104),(R u1 Z11 1)⟩,⟨Z943,(R Z4368 u91 91),Z943,Z943⟩,⟨(R u32 Z1608 32),(R Z5262 u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u128 (R u111 Z2483 111) 128),(R Z6470 u104 104),(R u128 (R u111 Z2483 111) 128),(R u128 (R u111 Z2483 111) 128)⟩⟩,⟨⟨Z175,Z3707,Z7463,Z175⟩,⟨Z1117,(R (R Z4756 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1853 68),Z5547,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),Z6780,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3882,(R Z7674 u104 104),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R (R Z4848 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2051,Z5871,Z2051,Z2051⟩,⟨(R u57 Z2921 57),(R Z6940 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u45 45),(R Z4056 u79 79),(R (R Z622 u14 14) u45 45),(R (R Z622 u14 14) u45 45)⟩,⟨Z1473,(R Z4991 u79 79),Z1473,Z1473⟩,⟨Z2247,Z6206,Z2247,Z2247⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7126,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7347 u104 104),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4546,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1689 65),Z5352,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6538,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z244,Z3761,Z7502,Z244⟩,⟨Z1135,(R (R Z4775 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u117 Z1913 117),Z5668,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2761 53),(R Z6823 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z3985 u14 14) u78 78),(R Z7735 u104 104),(R Z466 u14 14)⟩,⟨Z1302,(R (R Z4869 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6002,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2954 57),Z6990,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4162,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u32 Z1502 32),(R Z5041 u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u124 Z2282 124),(R Z6270 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3339,Z7173,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,Z7413,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4672,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1749,Z5411,Z1749,Z1749⟩,⟨Z2661,Z6602,Z2661,Z2661⟩⟩,⟨⟨Z303,Z3797,Z7562,Z303⟩,⟨Z1174,(R (R Z4795 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1959,Z5715,Z1959,Z1959⟩,⟨(R u53 Z2818 53),Z6885,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z515,(R (R Z4009 u14 14) u78 78),Z7787,Z515⟩,⟨(R Z1337 u122 122),(R (R Z4896 u14 14) u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7043,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4234,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5108,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2370 u14 14) u45 45),Z6334,(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,⟨Z3385,Z7195,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3645,Z7440,(R u4 Z158 4)⟩,⟨Z1093,(R (R (R (R Z4736 u14 14) u78 78) u79 79) u91 91),Z1093,Z1093⟩,⟨Z1814,(R (R Z5495 u91 91) u114 114),Z1814,Z1814⟩,⟨(R u124 Z2701 124),Z6716,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3837,Z7638,(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),(R (R Z4816 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2003 u47 47),(R Z5803 u114 114),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2871,(R Z6911 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4029 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1395 32),(R Z4945 u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2219,Z6138,Z2219,Z2219⟩,⟨(R Z3180 u64 64),Z7084,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z888,Z4306,Z888,Z888⟩,⟨Z1566,(R Z5182 u114 114),Z1566,Z1566⟩,⟨(R u111 Z2432 111),Z6409,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3445,Z7238,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7279 u104 104),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),Z4406,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u32 Z1614 32),Z5275,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u128 (R u111 Z2490 111) 128),Z6493,(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩⟩,⟨⟨(R u1 Z192 1),Z3726,Z7470,(R u1 Z192 1)⟩,⟨Z1121,(R (R Z4761 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u68 Z1864 68),Z5558,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z6784,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3886,Z7690,(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),(R (R (R Z4853 u14 14) u78 78) u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2055,Z5958,Z2055,Z2055⟩,⟨(R u57 Z2928 57),Z6948,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4107 u79 79),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1479,(R Z5000 u79 79),Z1479,Z1479⟩,⟨Z2264,Z6218,Z2264,Z2264⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7132,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,(R Z7364 u104 104),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4586,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1700 65),Z5368,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,(R Z6546 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R Z254 u14 14),Z3776,Z7513,(R Z254 u14 14)⟩,⟨Z1146,(R (R Z4780 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1928,Z5675,Z1928,Z1928⟩,⟨(R u117 Z2782 117),Z6830,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z482,(R (R (R Z3989 u14 14) u78 78) u91 91),Z7743,Z482⟩,⟨Z1313,(R (R Z4874 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2145,Z6022,Z2145,Z2145⟩,⟨(R u57 Z3010 57),(R Z7003 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z758,Z4182,Z758,Z758⟩,⟨Z1509,(R Z5053 u79 79),Z1509,Z1509⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6294,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3353,Z7178,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3614,Z7424,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4690 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1763 u114 114),(R Z5422 u91 91),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2667,Z6622,Z2667,Z2667⟩⟩,⟨⟨(R Z328 u79 79),Z3803,Z7578,(R Z328 u79 79)⟩,⟨Z1179,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1179,Z1179⟩,⟨(R Z1971 u104 104),(R Z5739 u114 114),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2822 53),Z6892,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4013 u14 14) u78 78),(R Z7804 u104 104),(R (R Z544 u79 79) u91 91)⟩,⟨Z1346,(R (R Z4903 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2180,Z6086,Z2180,Z2180⟩,⟨(R u124 Z3087 124),Z7051,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u1 Z823 1),Z4252,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1554 32),Z5137,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u109 Z2377 109),Z6358,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3413,Z7200,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3675,Z7446,(R u68 Z163 68)⟩,⟨Z1101,(R (R (R Z4741 u14 14) u78 78) u79 79),Z1101,Z1101⟩,⟨Z1818,(R Z5508 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z6734,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3861,(R Z7646 u104 104),(R u68 Z361 68)⟩,⟨Z1211,(R (R Z4821 u14 14) u78 78),Z1211,Z1211⟩,⟨(R u111 Z2023 111),(R Z5839 u114 114),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2883 u64 64),Z6920,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4033 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1406 32),(R (R Z4956 u79 79) u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2224,Z6154,Z2224,Z2224⟩,⟨(R u128 Z3198 128),(R Z7089 u104 104),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z901,(R Z4322 u91 91),Z901,Z901⟩,⟨Z1570,Z5207,Z1570,Z1570⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6422,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3467,Z7244,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z7298,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4486,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1623 32),Z5297,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u128 Z2499 128),Z6506,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3732,(R Z7477 u104 104),(R u65 Z208 65)⟩,⟨Z1125,(R (R Z4766 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u53 Z1883 53),Z5570,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2753,Z6788,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z3974 u14 14) u78 78) u79 79),Z7703,(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R (R Z4858 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2091 57),Z5974,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2938 121),Z6961,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z708,(R Z4120 u79 79),Z708,Z708⟩,⟨Z1490,(R (R Z5015 u79 79) u114 114),Z1490,Z1490⟩,⟨Z2269,Z6242,Z2269,Z2269⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7139 u104 104),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3574,Z7400,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4614,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1717,Z5380,Z1717,Z1717⟩,⟨Z2622,Z6554,Z2622,Z2622⟩⟩,⟨⟨(R Z275 u78 78),Z3784,Z7518,(R Z275 u78 78)⟩,⟨Z1157,(R (R Z4785 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1939,Z5688,Z1939,Z1939⟩,⟨(R u117 Z2789 117),Z6835,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z3994 u14 14) u78 78),Z7759,(R Z491 u78 78)⟩,⟨Z1319,(R (R Z4885 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2151,Z6042,Z2151,Z2151⟩,⟨(R u57 Z3014 57),(R Z7016 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4198,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1518,Z5072,Z1518,Z1518⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6309,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3372,Z7183,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3632,(R Z7428 u104 104),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),Z4706,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1782,(R Z5452 u91 91),Z1782,Z1782⟩,⟨Z2673,Z6646,Z2673,Z2673⟩⟩,⟨⟨(R Z333 u79 79),Z3827,Z7588,(R Z333 u79 79)⟩,⟨(R u32 Z1184 32),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1975,Z5770,Z1975,Z1975⟩,⟨(R u117 Z2836 117),Z6902,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4021 u14 14) u78 78),(R Z7818 u104 104),(R u4 Z551 4)⟩,⟨Z1358,(R Z4914 u79 79),Z1358,Z1358⟩,⟨(R Z2187 u122 122),Z6110,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7071,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1558 32),Z5148,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2385,Z6370,Z2385,Z2385⟩,⟨Z3420,Z7213,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3684,Z7451,(R u68 Z167 68)⟩,⟨Z1105,(R (R (R Z4746 u14 14) u78 78) u79 79),Z1105,Z1105⟩,⟨(R u4 Z1828 4),Z5525,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z6750,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3874,(R Z7654 u104 104),(R u68 Z372 68)⟩,⟨Z1221,(R (R Z4838 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2035,Z5846,Z2035,Z2035⟩,⟨(R u128 Z2900 128),(R Z6926 u104 104),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4041 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4968 u79 79),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2232 111),Z6178,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3211,Z7108,Z3211,Z3211⟩⟩,⟨⟨(R Z915 u114 114),(R Z4342 u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1594,Z5228,Z1594,Z1594⟩,⟨Z2465,Z6434,Z2465,Z2465⟩,⟨Z3472,Z7252,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7261,(R u1 Z8 1)⟩,⟨Z938,(R Z4362 u91 91),Z938,Z938⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5256,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6458,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3692,Z7457,(R u68 Z172 68)⟩,⟨Z1114,(R (R Z4752 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u4 Z1837 4),Z5538,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R Z6758 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3879,(R Z7667 u104 104),(R u1 Z392 1)⟩,⟨(R Z1233 u96 96),(R (R Z4844 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2046,(R Z5862 u114 114),Z2046,Z2046⟩,⟨(R u57 Z2917 57),Z6937,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z611,(R (R Z4046 u14 14) u78 78),Z611,Z611⟩,⟨Z1470,(R Z4975 u79 79),Z1470,Z1470⟩,⟨Z2243,Z6194,Z2243,Z2243⟩,⟨(R Z3237 u47 47),Z7120,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3542,Z7303,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4526,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1663 1),Z5330,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6533,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3756,(R Z7495 u104 104),(R u65 Z219 65)⟩,⟨Z1130,(R (R Z4772 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u117 Z1907 117),Z5586,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z6801,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z3980 u14 14) u78 78),Z7728,(R Z461 u14 14)⟩,⟨Z1288,(R (R Z4864 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5990,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2951 57),Z6977,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z717,Z4146,Z717,Z717⟩,⟨(R Z1499 u125 125),(R Z5025 u79 79),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2279,Z6258,Z2279,Z2279⟩,⟨Z3325,(R Z7159 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R Z7405 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z4668,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1738,Z5401,Z1738,Z1738⟩,⟨Z2649,Z6582,Z2649,Z2649⟩⟩,⟨⟨Z281,Z3793,(R Z7533 u104 104),Z281⟩,⟨Z1164,(R (R Z4792 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1948,Z5701,Z1948,Z1948⟩,⟨(R u53 Z2809 53),(R Z6850 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z505,(R (R Z4006 u14 14) u78 78),(R Z7782 u104 104),Z505⟩,⟨Z1328,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1328,Z1328⟩,⟨Z2163,Z6062,Z2163,Z2163⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4226,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5090 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2360,Z6322,Z2360,Z2360⟩,⟨Z3380,Z7192,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3641,Z7435,(R u4 Z155 4)⟩,⟨Z1076,(R (R (R Z4733 u14 14) u78 78) u79 79),Z1076,Z1076⟩,⟨Z1803,(R Z5476 u91 91),Z1803,Z1803⟩,⟨(R Z2692 u60 60),Z6682,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z341 4),Z3832,Z7634,(R u4 Z341 4)⟩,⟨(R u32 Z1193 32),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1998 u47 47),Z5785,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2848 117),Z6908,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4026 u14 14) u78 78) u114 114),(R Z7835 u104 104),(R u4 Z561 4)⟩,⟨Z1366,(R Z4933 u79 79),Z1366,Z1366⟩,⟨(R Z2214 u47 47),Z6129,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7077,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,(R Z4292 u114 114),Z882,Z882⟩,⟨(R u32 Z1563 32),Z5174,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6394,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3428,Z7228,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7273,(R u1 Z12 1)⟩,⟨Z956,Z4374,Z956,Z956⟩,⟨(R u32 Z1609 32),Z5263,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2484 111),Z6474,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3710,Z7464,(R u1 Z176 1)⟩,⟨Z1118,(R (R Z4757 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u68 Z1854 68),Z5549,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),Z6781,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R Z7676 u104 104),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z4849 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2052,Z5895,Z2052,Z2052⟩,⟨(R u57 Z2922 57),Z6941,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R Z4061 u79 79) u91 91),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1474,(R Z4992 u79 79),Z1474,Z1474⟩,⟨Z2249,(R Z6209 u104 104),Z2249,Z2249⟩,⟨(R u128 Z3246 128),Z7128,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3551,Z7353,(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z4566 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1692 65),Z5356,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6541,Z2576,Z2576⟩⟩,⟨⟨(R Z249 u14 14),Z3762,Z7503,(R Z249 u14 14)⟩,⟨Z1136,(R (R Z4777 u14 14) u78 78),Z1136,Z1136⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5670,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2762 53),Z6824,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z469,(R (R Z3986 u14 14) u78 78),Z7736,Z469⟩,⟨Z1305,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1305,Z1305⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6006 u104 104),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2955 57),Z6992,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z729 u47 47),(R Z4166 u114 114),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u32 Z1504 32),(R (R Z5045 u79 79) u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u124 Z2284 124),Z6274,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3341,Z7174,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,Z7414,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4674 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1760,Z5417,Z1760,Z1760⟩,⟨Z2663,(R Z6606 u104 104),Z2663,Z2663⟩⟩,⟨⟨Z304,Z3799,Z7567,Z304⟩,⟨Z1176,(R (R Z4797 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨(R u53 Z2819 53),Z6886,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,(R (R Z4010 u14 14) u78 78),(R Z7797 u104 104),Z517⟩,⟨(R Z1338 u122 122),(R (R Z4897 u14 14) u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2173,(R Z6077 u104 104),Z2173,Z2173⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7044,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4238,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1551 u78 78),Z5114,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2374 u14 14),Z6342,(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨Z3386,(R Z7196 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3647,Z7442,(R u68 Z160 68)⟩,⟨Z1097,(R (R (R Z4737 u14 14) u78 78) u79 79),Z1097,Z1097⟩,⟨Z1815,(R (R Z5498 u91 91) u114 114),Z1815,Z1815⟩,⟨(R u124 Z2709 124),Z6721,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3839,Z7641,(R u4 Z351 4)⟩,⟨(R u32 Z1202 32),(R (R Z4817 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u111 Z2014 111),Z5807,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2878,Z6912,Z2878,Z2878⟩⟩,⟨⟨Z569,(R (R Z4030 u14 14) u78 78),Z569,Z569⟩,⟨Z1396,(R Z4951 u79 79),Z1396,Z1396⟩,⟨(R u111 Z2220 111),Z6142,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3181 u64 64),Z7085,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z890,Z4310,Z890,Z890⟩,⟨Z1567,Z5186,Z1567,Z1567⟩,⟨(R u111 Z2435 111),Z6410,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3446,Z7239,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,Z7295,(R u1 Z16 1)⟩,⟨(R Z968 u91 91),Z4414,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 Z1617 32),Z5276,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u128 Z2492 128),Z6494,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3727,Z7472,(R u65 Z202 65)⟩,⟨Z1122,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1122,Z1122⟩,⟨(R Z1865 u104 104),(R Z5566 u114 114),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2748 117),Z6785,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3894 u14 14) u78 78),(R Z7691 u104 104),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R (R Z4854 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2056,Z5962,Z2056,Z2056⟩,⟨(R u57 Z2929 57),(R Z6953 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4114 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1481,(R Z5005 u79 79),Z1481,Z1481⟩,⟨(R Z2266 u60 60),Z6226,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7133,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,Z7365,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4588,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1703 65),Z5369,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2583,Z6549,Z2583,Z2583⟩⟩,⟨⟨Z258,Z3778,Z7514,Z258⟩,⟨Z1151,(R (R Z4782 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1931,Z5676,Z1931,Z1931⟩,⟨(R u117 Z2783 117),Z6831,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z3990 u14 14) u78 78) u91 91),Z7744,(R Z487 u78 78)⟩,⟨Z1315,(R (R Z4875 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2147,Z6030,Z2147,Z2147⟩,⟨(R u57 Z3011 57),Z7004,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u32 Z764 32),Z4188,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1511 32),(R Z5056 u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6298,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3355,Z7179,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3615,Z7425,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4692 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1764 u114 114),(R Z5429 u91 91),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2669,(R Z6630 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R Z329 u79 79),Z3806,Z7580,(R Z329 u79 79)⟩,⟨Z1180,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1180,Z1180⟩,⟨(R Z1972 u104 104),Z5743,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2833 117),(R Z6895 u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4014 u14 14) u78 78),(R Z7806 u104 104),(R (R Z545 u79 79) u91 91)⟩,⟨Z1347,(R Z4909 u79 79),Z1347,Z1347⟩,⟨(R Z2183 u122 122),Z6094,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u124 Z3088 124),Z7053,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4254 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1555 32),Z5139,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u109 Z2379 109),Z6361,(R u109 Z2379 109),(R u109 Z2379 109)⟩,⟨Z3415,Z7204,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3677,(R Z7447 u104 104),(R u68 Z164 68)⟩,⟨Z1102,(R (R (R Z4742 u14 14) u78 78) u79 79),Z1102,Z1102⟩,⟨(R u4 Z1822 4),Z5521,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),(R Z6742 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,Z7650,(R u68 Z365 68)⟩,⟨Z1212,(R (R Z4822 u14 14) u78 78),Z1212,Z1212⟩,⟨(R Z2026 u104 104),(R Z5841 u114 114),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z2884 u64 64),Z6921,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4034 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1418 u60 60),(R (R Z4959 u79 79) u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2225,Z6162,Z2225,Z2225⟩,⟨(R u128 Z3199 128),Z7093,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z911,(R Z4326 u91 91),Z911,Z911⟩,⟨Z1571,(R Z5208 u91 91),Z1571,Z1571⟩,⟨(R u111 Z2444 111),(R Z6425 u104 104),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3469,Z7246,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,Z7299,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4488,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5302 u114 114),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2507,(R Z6510 u104 104),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z212 65),Z3743,Z7479,(R u65 Z212 65)⟩,⟨Z1126,(R (R Z4767 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u53 Z1887 53),Z5571,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2754 53),Z6789,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3975 u14 14) u78 78) u79 79),(R Z7706 u104 104),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R Z4859 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2112 121),Z5978,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2942 121),(R Z6965 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z710,Z4122,Z710,Z710⟩,⟨(R Z1495 u125 125),(R Z5017 u79 79),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u124 Z2271 124),Z6246,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7140,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3575,Z7401,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4651 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1729,Z5381,Z1729,Z1729⟩,⟨Z2623,Z6561,Z2623,Z2623⟩⟩,⟨⟨(R Z276 u78 78),Z3786,Z7520,(R Z276 u78 78)⟩,⟨Z1158,(R (R Z4787 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1941,Z5689,Z1941,Z1941⟩,⟨(R Z2805 u114 114),Z6837,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z3996 u14 14) u78 78),(R Z7770 u104 104),(R Z492 u78 78)⟩,⟨Z1320,(R (R Z4887 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2154,Z6046,Z2154,Z2154⟩,⟨(R u57 Z3015 57),(R Z7022 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4206,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1531,Z5074,Z1531,Z1531⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6310,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3373,Z7184,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3633,Z7429,(R u4 Z149 4)⟩,⟨(R u117 Z1065 117),Z4708,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1787,(R Z5453 u91 91),Z1787,Z1787⟩,⟨Z2678,(R Z6654 u104 104),Z2678,Z2678⟩⟩,⟨⟨Z334,Z3828,Z7595,Z334⟩,⟨Z1186,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z5773,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2843 117),Z6903,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4022 u14 14) u78 78),(R Z7819 u104 104),(R u4 Z554 4)⟩,⟨Z1362,(R Z4920 u79 79),Z1362,Z1362⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨(R u124 Z3098 124),Z7072,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z859,Z4272,Z859,Z859⟩,⟨(R u32 Z1559 32),Z5156,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2386,Z6374,Z2386,Z2386⟩,⟨Z3422,Z7216,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3686,Z7453,(R u68 Z168 68)⟩,⟨Z1107,(R (R (R Z4747 u14 14) u78 78) u79 79),Z1107,Z1107⟩,⟨(R u4 Z1831 4),Z5528,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),Z6753,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3875,Z7656,(R u68 Z377 68)⟩,⟨Z1224,(R (R Z4839 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2036,Z5849,Z2036,Z2036⟩,⟨(R u128 Z2903 128),Z6928,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4042 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,(R Z4969 u79 79),Z1447,Z1447⟩,⟨(R u111 Z2233 111),Z6182,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7109,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4344 u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5231,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2467,Z6442,Z2467,Z2467⟩,⟨Z3475,Z7253,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7263,(R u1 Z9 1)⟩,⟨Z940,(R Z4365 u91 91),Z940,Z940⟩,⟨(R (R Z1605 u79 79) u91 91),Z5257,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6462,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3694,Z7459,(R u68 Z173 68)⟩,⟨Z1115,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1115,Z1115⟩,⟨(R u4 Z1838 4),Z5540,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z6764,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3880,Z7668,(R u1 Z396 1)⟩,⟨(R Z1234 u96 96),(R (R Z4845 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2047,Z5865,Z2047,Z2047⟩,⟨(R u57 Z2918 57),Z6938,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z613,(R (R Z4047 u14 14) u78 78),Z613,Z613⟩,⟨Z1471,(R Z4977 u79 79),Z1471,Z1471⟩,⟨Z2244,Z6198,Z2244,Z2244⟩,⟨(R u128 (R u111 Z3243 111) 128),(R Z7122 u104 104),(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,Z7333,(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4528,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u1 Z1666 1),(R Z5334 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6534,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z225,Z3758,Z7499,Z225⟩,⟨Z1132,(R (R Z4773 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u117 Z1909 117),Z5661,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),Z6804,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z3982 u14 14) u78 78),Z7733,(R Z462 u14 14)⟩,⟨Z1299,(R (R Z4866 u14 14) u78 78),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z5994,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),Z6983,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,⟨Z1500,(R Z5028 u79 79),Z1500,Z1500⟩,⟨(R u124 Z2280 124),Z6262,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3331,Z7165,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7409,Z88⟩,⟨(R u53 Z1032 53),Z4669,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1739,(R Z5404 u114 114),Z1739,Z1739⟩,⟨Z2658,Z6586,Z2658,Z2658⟩⟩,⟨⟨Z301,Z3794,(R Z7540 u104 104),Z301⟩,⟨Z1165,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1165,Z1165⟩,⟨Z1949,Z5703,Z1949,Z1949⟩,⟨(R u53 Z2810 53),(R Z6870 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z512,(R (R Z4007 u14 14) u78 78),(R Z7783 u104 104),Z512⟩,⟨Z1331,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1331,Z1331⟩,⟨Z2164,Z6066,Z2164,Z2164⟩,⟨(R u121 Z3037 121),Z7039,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4228,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R Z1548 u96 96),(R Z5092 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2362,(R Z6326 u104 104),Z2362,Z2362⟩,⟨Z3382,Z7193,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3642,(R Z7438 u104 104),(R u4 Z156 4)⟩,⟨Z1088,(R (R (R Z4734 u14 14) u78 78) u79 79),Z1088,Z1088⟩,⟨Z1808,(R Z5479 u91 91),Z1808,Z1808⟩,⟨(R u124 Z2697 124),Z6694,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3833,Z7636,(R u4 Z345 4)⟩,⟨(R u32 Z1196 32),(R (R Z4814 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2000,Z5788,Z2000,Z2000⟩,⟨Z2857,Z6909,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4027 u14 14) u78 78) u114 114),(R Z7838 u104 104),(R u4 Z563 4)⟩,⟨Z1367,(R Z4936 u79 79),Z1367,Z1367⟩,⟨(R Z2215 u47 47),Z6130,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3158,Z7078,Z3158,Z3158⟩⟩,⟨⟨Z885,Z4296,Z885,Z885⟩,⟨Z1564,Z5176,Z1564,Z1564⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6402,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3439,Z7229,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,Z7276,(R u1 Z13 1)⟩,⟨(R Z964 u91 91),Z4382,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u32 Z1611 32),Z5264,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u128 (R u111 Z2486 111) 128),Z6478,(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩⟩,⟨⟨(R u1 Z180 1),Z3719,Z7466,(R u1 Z180 1)⟩,⟨Z1119,(R (R Z4758 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u68 Z1859 68),Z5550,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z6782,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,Z7678,(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R Z4850 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2053,Z5923,Z2053,Z2053⟩,⟨(R u57 Z2926 57),Z6942,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4062 u79 79) u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1476,(R Z4993 u79 79),Z1476,Z1476⟩,⟨Z2253,(R Z6210 u104 104),Z2253,Z2253⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7129,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R Z7356 u104 104),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4574,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1694 65),Z5359,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2580,Z6542,Z2580,Z2580⟩⟩,⟨⟨(R Z250 u14 14),Z3763,(R Z7506 u104 104),(R Z250 u14 14)⟩,⟨Z1137,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1137,Z1137⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5671,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2763 53),Z6825,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z470,(R (R Z3987 u14 14) u78 78),Z7737,Z470⟩,⟨Z1310,(R (R Z4871 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2136,Z6010,Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z6996,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z730 u47 47),Z4170,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1505,(R (R Z5046 u79 79) u114 114),Z1505,Z1505⟩,⟨Z2290,Z6278,Z2290,Z2290⟩,⟨Z3351,Z7176,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3596,Z7421,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1044,(R Z4678 u114 114),Z1044,Z1044⟩,⟨(R Z1761 u114 114),(R Z5419 u91 91),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2665,Z6610,Z2665,Z2665⟩⟩,⟨⟨Z317,Z3800,Z7568,Z317⟩,⟨Z1177,(R (R Z4798 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z6890,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4011 u14 14) u78 78),Z7801,(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1339 u122 122),(R (R Z4899 u14 14) u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2175,(R Z6078 u104 104),Z2175,Z2175⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7047 u104 104),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4246,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5129,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u109 Z2375 109),Z6350,(R u109 Z2375 109),(R u109 Z2375 109)⟩,⟨Z3390,Z7197,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3649,Z7444,(R u68 Z161 68)⟩,⟨Z1098,(R (R (R Z4739 u14 14) u78 78) u79 79),Z1098,Z1098⟩,⟨Z1816,(R Z5502 u91 91),Z1816,Z1816⟩,⟨(R u124 Z2710 124),(R Z6725 u104 104),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3841,Z7643,(R u4 Z352 4)⟩,⟨Z1205,(R (R Z4819 u14 14) u78 78),Z1205,Z1205⟩,⟨(R u111 Z2018 111),Z5813,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2880 u64 64),Z6913,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4031 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1399 32),(R (R Z4952 u79 79) u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2221 111),(R Z6146 u104 104),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3182 u64 64),Z7086,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z891,(R Z4314 u91 91),Z891,Z891⟩,⟨Z1568,Z5192,Z1568,Z1568⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6414,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3460,(R Z7242 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7296,(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z4470,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1618 32),Z5294,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2493,Z6498,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R Z7474 u104 104),(R u65 Z206 65)⟩,⟨Z1123,(R (R Z4763 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1871,Z5567,Z1871,Z1871⟩,⟨(R u117 Z2751 117),Z6786,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3971,Z7695,(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R (R Z4855 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z5966,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6957,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z706,(R Z4116 u79 79),Z706,Z706⟩,⟨Z1485,(R Z5010 u79 79),Z1485,Z1485⟩,⟨(R Z2267 u60 60),Z6234,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7135,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3570,Z7398,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4596,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1706,Z5375,Z1706,Z1706⟩,⟨Z2585,Z6550,Z2585,Z2585⟩⟩,⟨⟨Z264,Z3780,Z7515,Z264⟩,⟨Z1153,(R (R Z4783 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1935,Z5679,Z1935,Z1935⟩,⟨(R u117 Z2787 117),Z6832,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z7754 u104 104),(R Z488 u78 78)⟩,⟨Z1316,(R (R (R Z4883 u14 14) u78 78) u114 114),Z1316,Z1316⟩,⟨Z2149,Z6034,Z2149,Z2149⟩,⟨(R u57 Z3012 57),Z7005,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u32 Z766 32),Z4190,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1513 32),Z5066,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u109 Z2326 109),Z6302,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,Z7180,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3619,Z7426,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z4702,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1765,(R Z5430 u91 91),Z1765,Z1765⟩,⟨Z2670,Z6634,Z2670,Z2670⟩⟩,⟨⟨Z330,Z3823,(R Z7582 u104 104),Z330⟩,⟨Z1181,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1181,Z1181⟩,⟨(R Z1973 u104 104),Z5745,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2834 117),Z6899,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z546,(R (R Z4015 u14 14) u78 78),Z7810,Z546⟩,⟨Z1349,(R Z4911 u79 79),Z1349,Z1349⟩,⟨(R Z2185 u122 122),Z6102,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7068,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4256 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1556 32),Z5141,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u109 Z2380 109),Z6362,(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3417,Z7206,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3680,Z7448,(R u68 Z165 68)⟩,⟨Z1103,(R (R (R Z4744 u14 14) u78 78) u79 79),Z1103,Z1103⟩,⟨(R u4 Z1825 4),Z5522,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z6746,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,Z7652,(R u68 Z366 68)⟩,⟨Z1215,(R (R Z4824 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2032,(R Z5842 u114 114),Z2032,Z2032⟩,⟨(R Z2885 u64 64),Z6923,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4035 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1435 124),(R (R Z4965 u79 79) u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u111 Z2226 111),Z6170,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u128 Z3200 128),Z7097,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4330 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1572,(R Z5215 u91 91),Z1572,Z1572⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z6426 u104 104),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3470,Z7248,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,Z7300,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R Z4490 u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5312,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6514,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3745,Z7481,(R u65 Z213 65)⟩,⟨Z1127,(R (R Z4768 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u117 Z1900 117),(R Z5576 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2755 53),Z6791,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,(R (R (R Z3976 u14 14) u78 78) u79 79),(R Z7718 u104 104),Z436⟩,⟨(R u121 Z1279 121),(R (R Z4861 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5982,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z2943 121),Z6972,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z711,(R Z4130 u91 91),Z711,Z711⟩,⟨(R Z1496 u125 125),(R Z5019 u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u124 Z2274 124),Z6250,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3317,Z7141,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,Z7402,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4652 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1734,(R Z5397 u114 114),Z1734,Z1734⟩,⟨Z2634,Z6562,Z2634,Z2634⟩⟩,⟨⟨Z277,Z3787,Z7522,Z277⟩,⟨Z1160,(R (R Z4788 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1942,Z5691,Z1942,Z1942⟩,⟨Z2806,Z6839,Z2806,Z2806⟩⟩,⟨⟨Z493,(R (R Z4002 u14 14) u78 78),Z7771,Z493⟩,⟨Z1322,(R (R Z4888 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2157,Z6050,Z2157,Z2157⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7023 u104 104),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z780 u14 14),Z4210,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1533,Z5081,Z1533,Z1533⟩,⟨(R (R u109 Z2346 109) u125 125),Z6313,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3375,Z7188,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3635,Z7430,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z4714,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1788,(R Z5457 u91 91),Z1788,Z1788⟩,⟨Z2689,(R Z6658 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R Z7599 u104 104),(R u4 Z335 4)⟩,⟨(R u32 Z1187 32),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1977,(R Z5778 u114 114),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z6905,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4023 u14 14) u78 78),(R Z7821 u104 104),(R u4 Z555 4)⟩,⟨Z1363,(R (R Z4922 u79 79) u91 91),Z1363,Z1363⟩,⟨Z2198,Z6118,Z2198,Z2198⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7073,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z864,Z4274,Z864,Z864⟩,⟨(R u32 Z1560 32),Z5158,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2388,(R Z6378 u104 104),Z2388,Z2388⟩,⟨Z3424,Z7217,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3689,Z7454,(R u68 Z169 68)⟩,⟨Z1108,(R (R (R Z4749 u14 14) u78 78) u79 79),Z1108,Z1108⟩,⟨(R u4 Z1833 4),Z5530,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z6754,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z384 u104 104),Z3876,Z7658,(R Z384 u104 104)⟩,⟨(R Z1229 u96 96),(R (R Z4840 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2038,Z5852,Z2038,Z2038⟩,⟨(R Z2908 u104 104),Z6934,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4043 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1450,(R Z4970 u79 79),Z1450,Z1450⟩,⟨Z2235,Z6186,Z2235,Z2235⟩,⟨(R Z3233 u64 64),(R Z7112 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z917,(R (R Z4346 u91 91) u114 114),Z917,Z917⟩,⟨(R (R Z1601 u91 91) u96 96),Z5234,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2469,Z6450,Z2469,Z2469⟩,⟨Z3488,Z7257,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40237 ok40237)

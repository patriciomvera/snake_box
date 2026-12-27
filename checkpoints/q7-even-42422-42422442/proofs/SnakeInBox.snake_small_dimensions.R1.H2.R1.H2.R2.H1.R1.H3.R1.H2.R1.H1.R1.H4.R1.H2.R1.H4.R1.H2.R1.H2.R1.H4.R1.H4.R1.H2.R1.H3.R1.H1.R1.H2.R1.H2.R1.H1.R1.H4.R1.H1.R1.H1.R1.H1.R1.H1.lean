import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s25673 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008895936929988632) (lf 1153055656166457382) (lf 57349)) (node (lf 128104447402149) (lf 7527091320773662916632) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 8456634426) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574767) (lf 1098976173398310924) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 110510650499205) (lf 100066497347638) (lf 9002839868166017318962) (lf 110510650499205)) (node (lf 61026049810471) (lf 819741997492781086) (lf 61026049810471) (lf 61026049810471)) (node (lf 941365585509941392) (lf 122606552645644) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1040507) (lf 8560036929110215540756) (lf 1040507) (lf 1040507))) (node (node (lf 114358941237384) (lf 123156241973344) (lf 114358941237384) (lf 114358941237384)) (node (lf 135802102669479) (lf 927833887852838952) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 1062965522482430002) (lf 2056415) (lf 2056415)) (node (lf 3211569) (lf 12752126000) (lf 3211569) (lf 3211569))) (node (node (lf 14765490330) (lf 1008885487811117072) (lf 14765490330) (lf 14765490330)) (node (lf 1153027620231151800) (lf 927851479636181038) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 8560090965708674318344) (lf 6778560549) (lf 6778560549)) (node (lf 3211625) (lf 8707655926492527198244) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1335443) (lf 107212987596830) (lf 9002839863767970807850) (lf 1335443)) (node (lf 8560081976655523119240) (lf 7600923333064909127704) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028331806735) (lf 105560633147456) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913457) (lf 1099008059235991564) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476787339) (lf 113254932701242) (lf 1062952878501363768) (lf 11476787339)) (node (lf 62126769446953) (lf 7527136360068471586846) (lf 62126769446953) (lf 62126769446953)) (node (lf 974937) (lf 950367283447365652) (lf 974937) (lf 974937)) (node (lf 3195139) (lf 8707664924895688933396) (lf 3195139) (lf 3195139))) (node (node (lf 10268876933) (lf 8264825971336519286800) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 8264961094718503436332) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843421) (lf 17181696190) (lf 1843421) (lf 1843421)) (node (lf 3506497) (lf 12752191544) (lf 3506497) (lf 3506497))) (node (node (lf 1351843) (lf 7600977371862391160848) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 927841584031416374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 9932275724) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 1153022670682914852) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 107213926809644) (lf 6789203556619568693296) (lf 11074183301)) (node (lf 1417261) (lf 927825093638864920) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 1008916276150272072) (lf 44535523156041) (lf 44535523156041)) (node (lf 958579) (lf 8781442890692871716878) (lf 958579) (lf 958579))) (node (node (lf 43433863553039) (lf 927848738507571264) (lf 134153170813044) (lf 43433863553039)) (node (lf 1466419) (lf 8265069173412979130398) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 1004399484933111844) (lf 2023647) (lf 2023647)) (node (lf 3326221) (lf 9003074038853966594068) (lf 3326221) (lf 3326221))) (node (node (lf 31337759301641) (lf 756683907872915472) (lf 31337759301641) (lf 31337759301641)) (node (lf 67623924949035) (lf 8265042159511796252716) (lf 67623924949035) (lf 67623924949035)) (node (lf 1013431976714764496) (lf 882780298318807048) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490125) (lf 129755526299716) (lf 3490125) (lf 3490125))) (node (node (lf 88859811120685952419553314) (lf 6715326495137909162008) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 15570108428) (lf 128108474212521) (lf 128108474212521)) (node (lf 734170311808974864) (lf 1153051257985663012) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 1122313) (lf 94568939765804) (lf 1062953977476120624) (lf 1122313)) (node (lf 103915728511141) (lf 7084324430306089467934) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 123152819290196) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249001705) (lf 96766955749396) (lf 17249001705) (lf 17249001705))) (node (node (lf 927828394321764486) (lf 112161125466188) (lf 1153051260938453072) (lf 927828394321764486)) (node (lf 7852204069) (lf 774711503340535848) (lf 7852204069) (lf 7852204069)) (node (lf 14564270233) (lf 140752455024682) (lf 14564270233) (lf 14564270233)) (node (lf 3178789) (lf 12752044070) (lf 3178789) (lf 3178789))) (node (node (lf 972878684850651272) (lf 1008885487811018768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 175926222979120) (lf 100059450884142) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892515) (lf 855774098280972296) (lf 1892515) (lf 1892515)) (node (lf 3359067) (lf 8560036937906308562980) (lf 3359067) (lf 3359067))) (node (node (lf 57727649128487) (lf 7084324427007554584600) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 927851479636181050) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 792726996127137804) (lf 1941613) (lf 1941613)) (node (lf 878294296514854936) (lf 1153019372282200102) (lf 878294296514854936) (lf 878294296514854936))))) (node (node (node (node (lf 1106053) (lf 83571339714584) (lf 8707655929791062081578) (lf 1106053)) (node (lf 101716705222821) (lf 819738702581776408) (lf 101716705222821) (lf 101716705222821)) (node (lf 100344827939109294114947140) (lf 900825486107148352) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438094895) (lf 1044936275599491084) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 110511187435657) (lf 918841538581725238) (lf 140750106279986) (lf 110511187435657)) (node (lf 26941189365777) (lf 819741999237611550) (lf 26941189365777) (lf 26941189365777)) (node (lf 696403) (lf 14161526796) (lf 696403) (lf 696403)) (node (lf 1711434936395595868) (lf 8707628896098669903892) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 82814444134824463330082835) (lf 10939777136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010591510958326464662) (lf 92367433367592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 116011094704184) (lf 1728667) (lf 1728667)) (node (lf 3506485) (lf 129754184122416) (lf 3506485) (lf 3506485))) (node (node (lf 10551960965571011592206) (lf 7527136352371890192400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 581699) (lf 1008918473160097838) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1044939576282251272) (lf 15638241445) (lf 15638241445)) (node (lf 3178861) (lf 846774597486788644) (lf 3178861) (lf 3178861)))) (node (node (node (lf 872488965) (lf 86868935335966) (lf 140750106214442) (lf 872488965)) (node (lf 1400875) (lf 864774699795087384) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 7600977402648716738632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1153002877996924942) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 909820593553129611) (lf 123158389325882) (lf 8707746009480191049784) (lf 909820593553129611)) (node (lf 91882494649641645491191848) (lf 864777998329970718) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 778263) (lf 14161313828) (lf 778263) (lf 778263)) (node (lf 3350935) (lf 855785094202720276) (lf 3350935) (lf 3350935))) (node (node (lf 3691192343) (lf 711647909048991760) (lf 3691192343) (lf 3691192343)) (node (lf 35737953443865) (lf 1008900880973905964) (lf 35737953443865) (lf 35737953443865)) (node (lf 1040479) (lf 1071979320820219984) (lf 1040479) (lf 1040479)) (node (lf 3195205) (lf 134152767569976) (lf 3195205) (lf 3195205))) (node (node (lf 3020234789) (lf 918813497277120528) (lf 3020234789) (lf 3020234789)) (node (lf 5302198343) (lf 100064014319670) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 828743699054886924) (lf 15503777959) (lf 15503777959)) (node (lf 3441021) (lf 1098981674178215972) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1006706695) (lf 864785697394393132) (lf 9002812845468741419056) (lf 1006706695)) (node (lf 24741897609229) (lf 83571340115992) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 927853680941187148) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 104466222268430) (lf 2023543) (lf 2023543))) (node (node (lf 81604190059559036492267526) (lf 1008913531800387648) (lf 1099005865178857576) (lf 81604190059559036492267526)) (node (lf 63225610002451) (lf 86868935475230) (lf 63225610002451) (lf 63225610002451)) (node (lf 2023575) (lf 1044951123033391140) (lf 2023575) (lf 2023575)) (node (lf 3522833) (lf 93469494558756) (lf 3522833) (lf 3522833))) (node (node (lf 10330573028832560988180) (lf 7084324422609508073488) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1414197357163397146) (lf 8265060173910305767468) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 843877) (lf 6124985639985762959368) (lf 843877) (lf 843877)) (node (lf 3457359) (lf 17181573200) (lf 3457359) (lf 3457359))) (node (node (lf 819747502366670982) (lf 7600770210677578252312) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 100063075008566) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 765702099425329164) (lf 7315742763) (lf 7315742763)) (node (lf 819744752043212816) (lf 6789167522324991524902) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 40134926082057) (lf 10939220014) (lf 1153029268558086192) (lf 40134926082057)) (node (lf 846773498580123812) (lf 774706004842872862) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912858317001) (lf 14161084424) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248985273) (lf 129752305074196) (lf 17248985273) (lf 17248985273))) (node (node (lf 26939175854093) (lf 112161125810252) (lf 1153051262549065832) (lf 26939175854093)) (node (lf 1499191) (lf 92366493302824) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 116011228856368) (lf 761883) (lf 761883)) (node (lf 3162407) (lf 97867943788586) (lf 3162407) (lf 3162407))) (node (node (lf 3959676955) (lf 7084369458605781860368) (lf 3959676955) (lf 3959676955)) (node (lf 175926222979120) (lf 1008906378532012078) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851)) (node (lf 3375457) (lf 6567806592340562624548) (lf 3375457) (lf 3375457))) (node (node (lf 26940786647049) (lf 819738698689396760) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1008918473160097850) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 104465013489676) (lf 7315497005) (lf 7315497005)) (node (lf 107212584632344) (lf 1153022670817132582) (lf 107212584632344) (lf 107212584632344))))) (node (node (node (node (lf 1597573) (lf 878296495940796446) (lf 8707664936990316838954) (lf 1597573)) (node (lf 128105521160357) (lf 918817891968040984) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306960662733) (lf 8265060184905422045248) (lf 130306960662733) (lf 130306960662733)) (node (lf 131407344877774) (lf 114361826410508) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7379382255801213173892) (lf 1008913531129298998) (lf 1153029268692303922) (lf 7379382255801213173892)) (node (lf 35737416622097) (lf 900806791725006878) (lf 35737416622097) (lf 35737416622097)) (node (lf 1990867) (lf 17181696012) (lf 1990867) (lf 1990867)) (node (lf 208914994790492) (lf 6789194534027151147028) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 12013723795) (lf 684626311284719632) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 918828887084220460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1062965522885083192) (lf 1810525) (lf 1810525)) (node (lf 3391803) (lf 101167015591986) (lf 3391803) (lf 3391803))) (node (node (lf 999886538786652302) (lf 864770300809052176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 123151745450030) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845)) (node (lf 3375473) (lf 8707664933691781955620) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409392645) (lf 92369915854888) (lf 8781532978078582079530) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 900803495874592792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967695) (lf 918844283602698312) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488242360368) (lf 17181032462) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9887797105876965343236) (lf 13087146042) (lf 8707908139066776682552) (lf 9887797105876965343236)) (node (lf 106114751766673) (lf 900806794409476126) (lf 106114751766673) (lf 106114751766673)) (node (lf 103367511432038938879508502) (lf 1540179) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3211529) (lf 104466222317588) (lf 3211529) (lf 3211529))) (node (node (lf 10268893319) (lf 7526983229984559317008) (lf 10268893319) (lf 10268893319)) (node (lf 12416639145) (lf 7600923344060025405484) (lf 12416639145) (lf 12416639145)) (node (lf 1826975) (lf 1099008066416705644) (lf 1826975) (lf 1826975)) (node (lf 3375433) (lf 15839232108) (lf 3375433) (lf 3375433))) (node (node (lf 774711505958748292) (lf 1008885487811330064) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512007) (lf 864791189650931766) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 11006148620) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359103) (lf 1071961175925571620) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10134560903) (lf 900827139401121836) (lf 8560118009296671146032) (lf 10134560903)) (node (lf 59926672416805) (lf 756691601904173086) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412305) (lf 1008918474234003532) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523800631) (lf 8781587005880947834894) (lf 8523800631) (lf 8523800631))) (node (node (lf 113809185431687) (lf 107215269642304) (lf 140753461821550) (lf 113809185431687)) (node (lf 133052920774802) (lf 86869875228702) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973385241) (lf 140751649669156) (lf 5973385241) (lf 5973385241)) (node (lf 3424537) (lf 12617809956) (lf 3424537) (lf 3424537))) (node (node (lf 101715094462601) (lf 774698306382430224) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935550622) (lf 8265069181109560524844) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892581) (lf 101164197019656) (lf 1892581) (lf 1892581)) (node (lf 3391829) (lf 130857722298476) (lf 3391829) (lf 3391829))) (node (node (lf 1035927981061849222) (lf 711652312464211992) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 100064014762038) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 103365099159564) (lf 15906726091) (lf 15906726091)) (node (lf 878307490117713936) (lf 8560081975002093977638) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 79791760605869320014209030) (lf 109964249595950) (lf 9003074054247129382960) (lf 79791760605869320014209030)) (node (lf 1062952877763674276) (lf 864777994169073694) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912858284177) (lf 1044951121154342920) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248886969) (lf 6567779561946705330196) (lf 17248886969) (lf 17248886969))) (node (node (lf 44533509398541) (lf 113260637438030) (lf 1153055660864077932) (lf 44533509398541)) (node (lf 11437512781245968695318) (lf 92367432925224) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 614427) (lf 1098994319367241776) (lf 614427) (lf 614427)) (node (lf 3326247) (lf 127554758180906) (lf 3326247) (lf 3326247))) (node (node (lf 1269899) (lf 819734302656217104) (lf 1269899) (lf 1269899)) (node (lf 106115691389105) (lf 123151745237038) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726437) (lf 8560036922513145774088) (lf 7315726437) (lf 7315726437)) (node (lf 3490145) (lf 8707628904894762926116) (lf 3490145) (lf 3490145))) (node (node (lf 57727112224777) (lf 918817891967942680) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 1008919572671742010) (lf 13893197963) (lf 13893197963)) (node (lf 130307833233612) (lf 801737494051029004) (lf 130307833233612) (lf 130307833233612)) (node (lf 107212584730648) (lf 1098982773824061478) (lf 107212584730648) (lf 107212584730648))))) (node (node (node (node (lf 1597575) (lf 878301993499017246) (lf 846777896424374314) (lf 1597575)) (node (lf 128104984289417) (lf 83570400378904) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472298815690) (lf 8265069192104676802624) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 62129856946281) (lf 17181425676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7379454317793767399556) (lf 107215269134394) (lf 1153051258925187122) (lf 7379454317793767399556)) (node (lf 35737416605713) (lf 1008893184392511518) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762089264516544363790356) (lf 140751649488910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14093884496544902529118) (lf 1153018271562596372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46730922074131) (lf 7379382255796850196496) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825655849) (lf 94565516558380) (lf 3825655849) (lf 3825655849)) (node (lf 6241820749) (lf 140752455139384) (lf 6241820749) (lf 6241820749)) (node (lf 3375425) (lf 129754318340146) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 900799095949033488) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 123153758814254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 1153051256106614792) (lf 7047274535) (lf 7047274535)) (node (lf 3506545) (lf 855785095276462116) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630814725) (lf 918841537642201128) (lf 9003074050948594499626) (lf 4630814725)) (node (lf 128654404575394) (lf 8265060162915189489688) (lf 128654404575394) (lf 128654404575394)) (node (lf 8781650092566125297806) (lf 927851482857455688) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 6789167509130851991566) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797121270329483268) (lf 900827140743299136) (lf 1153051259327840312) (lf 9887797121270329483268)) (node (lf 97318323159184) (lf 8265060166213724373022) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777815) (lf 15973638254) (lf 1777815) (lf 1777815)) (node (lf 3178765) (lf 140750240251924) (lf 3178765) (lf 3178765))) (node (node (lf 10671546503) (lf 711647913478176784) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 864785694911365164) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348696) (lf 140753864646772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3539273) (lf 15839248492) (lf 3539273) (lf 3539273))) (node (node (lf 1026915284114751620) (lf 1008885489824694288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 7600959378354602573878) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 12348489740) (lf 15638257865) (lf 15638257865)) (node (lf 3473791) (lf 1153035864822644772) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11208351879) (lf 1008900885470511148) (lf 1153022671488221232) (lf 11208351879)) (node (lf 103915728511147) (lf 7600815249972386922526) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388905489) (lf 113258154065998) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880247) (lf 1153052356020912142) (lf 16577880247) (lf 16577880247))) (node (node (lf 711647915559436422) (lf 1008916280780783688) (lf 1153051260133146692) (lf 711647915559436422)) (node (lf 3422855189) (lf 7600833269868454576168) (lf 3422855189) (lf 3422855189)) (node (lf 15101272265) (lf 140748629106726) (lf 15101272265) (lf 15101272265)) (node (lf 3440927) (lf 134151425392676) (lf 3440927) (lf 3440927))) (node (node (lf 972861642219094152) (lf 819734300642885648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565935550622) (lf 94565516869676) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876131) (lf 129751499767816) (lf 1876131) (lf 1876131)) (node (lf 3539285) (lf 6494001601647080685604) (lf 3539285) (lf 3539285))) (node (node (lf 22542605918217) (lf 756688305919426584) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 105558753935418) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040943787) (lf 1098968476816801804) (lf 16040943787) (lf 16040943787)) (node (lf 89619862372368) (lf 846774597621006374) (lf 89619862372368) (lf 89619862372368)))) (node (node (node (lf 92919001325703) (lf 123156241842222) (lf 846777896961245234) (lf 92919001325703)) (node (lf 61026184060971) (lf 86867056115742) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085556881) (lf 140752454746120) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153056760913395896) (lf 8707601874500905631764) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 114908697059465) (lf 10939662420) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957911) (lf 864783494948585512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810643) (lf 116011228872754) (lf 1810643) (lf 1810643)) (node (lf 3309867) (lf 17181261866) (lf 3309867) (lf 3309867))) (node (node (lf 14832607381) (lf 900799095143612432) (lf 14832607381) (lf 14832607381)) (node (lf 141300197728441) (lf 105558753935406) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 1153014972222357512) (lf 7852630117) (lf 7852630117)) (node (lf 3195235) (lf 846773497975144484) (lf 3195235) (lf 3195235))) (node (node (lf 57728185999369) (lf 83570400280600) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 7516880954) (lf 59928551710789) (lf 59928551710789)) (node (lf 1067481769849749676) (lf 1098975073886666764) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 918841536568459288) (lf 8781695105466144456742) (lf 918841536568459288) (lf 918841536568459288)))))) (node (node (node (node (node (lf 90117) (lf 1008913529116033048) (lf 6567833617236861780010) (lf 90117)) (node (lf 97318121824393) (lf 7600878297068635340824) (lf 97318121824393) (lf 97318121824393)) (node (lf 59929625468997) (lf 7527172407557188288576) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856700463) (lf 140749434142732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 92919001325701) (lf 864791194952532022) (lf 1153022671622438962) (lf 92919001325701)) (node (lf 61026049810447) (lf 7379517371482252951582) (lf 61026049810447) (lf 61026049810447)) (node (lf 1008921229322190992) (lf 116010422517772) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007675) (lf 1153012774004375572) (lf 1007675) (lf 1007675))) (node (node (lf 114361021636750) (lf 123158389456992) (lf 114361021636750) (lf 114361021636750)) (node (lf 105015642841255) (lf 92367433138216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826971) (lf 1062972119552196658) (lf 1826971) (lf 1826971)) (node (lf 3244337) (lf 107763951239216) (lf 3244337) (lf 3244337))) (node (node (lf 120958896783508) (lf 79172353867792) (lf 120958896783508) (lf 120958896783508)) (node (lf 1153027620096901296) (lf 1008916274136809518) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906709733) (lf 1153019370268934152) (lf 15906709733) (lf 15906709733)) (node (lf 3228009) (lf 9002803831672416895012) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1597587) (lf 1008913529518686238) (lf 1153022671085568042) (lf 1597587)) (node (lf 8560118005452542083208) (lf 864774696976515096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 43435743043599) (lf 105561572671552) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856716849) (lf 140753326931980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13624270987) (lf 123151745237027) (lf 1098981675520393272) (lf 13624270987)) (node (lf 62125695639569) (lf 7600923336363444011038) (lf 62125695639569) (lf 62125695639569)) (node (lf 729111) (lf 1062965520469164052) (lf 729111) (lf 729111)) (node (lf 3227907) (lf 9002812830075578630164) (lf 3227907) (lf 3227907))) (node (node (lf 83572884127876) (lf 684626315713904656) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362543145) (lf 864785690750566444) (lf 4362543145) (lf 4362543145)) (node (lf 1810637) (lf 1098994320709419076) (lf 1810637) (lf 1810637)) (node (lf 3522881) (lf 114361557975096) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 918813494458548240) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 100061195747382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 738671705165299724) (lf 15638257831) (lf 15638257831)) (node (lf 3375485) (lf 104466222448676) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13221666949) (lf 94568939208748) (lf 846774598292095024) (lf 13221666949)) (node (lf 26941055131685) (lf 927825094578389016) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 109959619412040) (lf 53331750412365) (lf 53331750412365)) (node (lf 958565) (lf 8781451897892126474254) (lf 958565) (lf 958565))) (node (node (lf 43432789794827) (lf 105564055699520) (lf 17181425852) (lf 43432789794827)) (node (lf 3959873587) (lf 927828392173748254) (lf 3959873587) (lf 3959873587)) (node (lf 1826967) (lf 116011228758052) (lf 1826967) (lf 1826967)) (node (lf 3293455) (lf 1153051256911921172) (lf 3293455) (lf 3293455))) (node (node (lf 31337759285257) (lf 8264898028930557345808) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414162721943142426) (lf 900814490990870572) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564942040) (lf 140746615259144) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359055) (lf 17181474884) (lf 3359055) (lf 3359055))) (node (node (lf 88859811084653856798556166) (lf 711652307900809240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 918834387998048310) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638012073) (lf 15838576652) (lf 15638012073) (lf 15638012073)) (node (lf 878285499884830736) (lf 1153052357497307172) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 22541666230281) (lf 107213927465004) (lf 1071961176730878000) (lf 22541666230281)) (node (lf 130304007577765) (lf 7379472335485979164702) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750363153) (lf 123153758814292) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249001657) (lf 97866467393556) (lf 17249001657) (lf 17249001657))) (node (node (lf 927828394254614662) (lf 112163272949836) (lf 1153052360450097232) (lf 927828394254614662)) (node (lf 7852204053) (lf 864783491727212584) (lf 7852204053) (lf 7852204053)) (node (lf 1777817) (lf 950357389721616432) (lf 1777817) (lf 1777817)) (node (lf 3227941) (lf 129753513033766) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 79172353769488) (lf 1269787) (lf 1269787)) (node (lf 21475369016) (lf 864791188308672558) (lf 21475369016) (lf 21475369016)) (node (lf 1990891) (lf 7231862342004387381256) (lf 1990891) (lf 1990891)) (node (lf 3391835) (lf 8781397866791225835556) (lf 3391835) (lf 3391835))) (node (node (lf 57728185999399) (lf 774702704428941336) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 109958679560250) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584194637) (lf 801734195516096524) (lf 7584194637) (lf 7584194637)) (node (lf 774708756306296856) (lf 7674674288259443916838) (lf 774708756306296856) (lf 774708756306296856))))) (node (node (node (node (lf 1138821) (lf 89620399243288) (lf 9002803834970951778346) (lf 1138821)) (node (lf 97318121808009) (lf 819738703521300504) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947084) (lf 900825487046672448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110620845065368920025317422) (lf 1062950674377408524) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 110512261177481) (lf 927848737836482614) (lf 1044939579100823602) (lf 110512261177481)) (node (lf 35737416622121) (lf 819742001116659742) (lf 35737416622121) (lf 35737416622121)) (node (lf 942163) (lf 14966833164) (lf 942163) (lf 942163)) (node (lf 208915397509228) (lf 9002776801278559600660) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10134659219) (lf 13087260784) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 94561892679724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 122608164470840) (lf 2056395) (lf 2056395)) (node (lf 3359031) (lf 130853695766576) (lf 3359031) (lf 3359031))) (node (node (lf 1288081172555055126) (lf 7600923328666862616592) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1614019) (lf 113255335444526) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1071961174046523400) (lf 16443613413) (lf 16443613413)) (node (lf 3309933) (lf 855781796741529636) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1409359877) (lf 107212987826206) (lf 1062953977073467434) (lf 1409359877)) (node (lf 32438747504683) (lf 7527172385566955733016) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929432590) (lf 918844280784126024) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 96766553096206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42332338626571) (lf 7516667939) (lf 1153029269094957112) (lf 42332338626571)) (node (lf 91882494582086001678942224) (lf 7527172388865490616350) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 974919) (lf 14161362986) (lf 974919) (lf 974919)) (node (lf 3514795) (lf 8707691946493453205524) (lf 3514795) (lf 3514795))) (node (node (lf 3691241495) (lf 6715326490739862650896) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719513) (lf 94566456180780) (lf 106115288719513) (lf 106115288719513)) (node (lf 778271) (lf 1099005866588143720) (lf 778271) (lf 778271)) (node (lf 3227973) (lf 17181376568) (lf 3227973) (lf 3227973))) (node (node (lf 88255274378863047984037892) (lf 927820693713305616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1062930883167813644) (lf 1908841) (lf 1908841)) (node (lf 3473789) (lf 140750106165284) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2617319431) (lf 864785690951942188) (lf 1153019372953288752) (lf 2617319431)) (node (lf 59926403964965) (lf 1008889886931681304) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434569) (lf 1008918473160163404) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800691) (lf 1071961174449176590) (lf 8523800691) (lf 8523800691))) (node (node (lf 87420906365067) (lf 105564055928896) (lf 140753059168360) (lf 87420906365067)) (node (lf 100067571941522) (lf 86869874999326) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798002143725928598) (lf 1044957720103157796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3358995) (lf 96768029491236) (lf 3358995) (lf 3358995))) (node (node (lf 10330573028832560988168) (lf 7379472327789397770256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559213) (lf 918828889500385324) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 1153002877594271752) (lf 876645) (lf 876645)) (node (lf 3490127) (lf 129757942218856) (lf 3490127) (lf 3490127))) (node (node (lf 1035927981128999074) (lf 711652309645639704) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 110514274869385) (lf 100064014532662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960491) (lf 792723697592205324) (lf 7449960491) (lf 7449960491)) (node (lf 878301992559493136) (lf 1153014974235623462) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 79790579942186610048679940) (lf 13086703662) (lf 1153035865627951152) (lf 79790579942186610048679940)) (node (lf 8707709976289488486564) (lf 774706005782396958) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573325) (lf 950349690455752712) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443580633) (lf 134150351650836) (lf 16443580633) (lf 16443580633))) (node (node (lf 44531361898509) (lf 112163273293900) (lf 1153052362060709992) (lf 44531361898509)) (node (lf 31339772796967) (lf 7084369471799921393704) (lf 31339772796967) (lf 31339772796967)) (node (lf 778267) (lf 950367285326413872) (lf 778267) (lf 778267)) (node (lf 3211559) (lf 101166478721066) (lf 3211559) (lf 3211559))) (node (node (lf 3959644171) (lf 7379517363785671557136) (lf 3959644171) (lf 3959644171)) (node (lf 106115691421881) (lf 100064014286894) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990819) (lf 6494001586253917896712) (lf 1990819) (lf 1990819)) (node (lf 3408225) (lf 6789167521225479897124) (lf 3408225) (lf 3408225))) (node (node (lf 57727649128485) (lf 83566776401944) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 112157702848570) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 1062942977795899404) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 819744752580083736) (lf 104466222465062) (lf 819744752580083736) (lf 819744752580083736))))) (node (node (node (node (lf 1138823) (lf 89620801241118) (lf 8781451913285289263146) (lf 1138823)) (node (lf 128104447385737) (lf 927825091356999704) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898132676) (lf 918839884616663104) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040935630) (lf 129754989428748) (lf 16040935630) (lf 16040935630))) (node (node (lf 7379454313395251101828) (lf 100066497904694) (lf 1153035865762168882) (lf 7379454313395251101828)) (node (lf 62126769446959) (lf 918821190502924318) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728659) (lf 14966439950) (lf 1728659) (lf 1728659)) (node (lf 1720444884832141406) (lf 7231916391796985692180) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 12013756563) (lf 6715299469142098378768) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 927836086473179180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1062972119954849848) (lf 6510321749) (lf 6510321749)) (node (lf 3506491) (lf 12617924658) (lf 3506491) (lf 3506491))) (node (node (lf 999903581552459926) (lf 864770301748576272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 7516880942) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8781695088973470040072) (lf 16443547813) (lf 16443547813)) (node (lf 3408241) (lf 9002812838871671652388) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483134469) (lf 107213658374184) (lf 1153029268155433002) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 900803496814116888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 113813078204559) (lf 927851480038883400) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312604388730732592) (lf 1153011674090078222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81000834017446539126980612) (lf 10939777082) (lf 1153049060304551992) (lf 81000834017446539126980612)) (node (lf 106114751733905) (lf 900806795349000222) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777875) (lf 14161576004) (lf 1777875) (lf 1777875)) (node (lf 3227913) (lf 1098981673104474132) (lf 3227913) (lf 3227913))) (node (node (lf 12282175639) (lf 7600770206279531741200) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 864785692092792876) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 140753327775852) (lf 1843297) (lf 1843297)) (node (lf 3408201) (lf 16376103028) (lf 3408201) (lf 3408201))) (node (node (lf 1026915284316102818) (lf 79172354080784) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503843527) (lf 8265006136212335362102) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 11140382732) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3383707) (lf 140750240383012) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 918841537910636588) (lf 8707691961886615994416) (lf 11208302727)) (node (lf 59926672416781) (lf 6715371534432717832222) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434513) (lf 1008918475173527628) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023667) (lf 1153035863346249742) (lf 2023667) (lf 2023667))) (node (node (lf 113810124972175) (lf 918844288233209928) (lf 140753864474740) (lf 113810124972175)) (node (lf 3825623077) (lf 774711497971826728) (lf 3825623077) (lf 3825623077)) (node (lf 6510288969) (lf 140752454975524) (lf 6510288969) (lf 6510288969)) (node (lf 3522841) (lf 12752027684) (lf 3522841) (lf 3522841))) (node (node (lf 101715094446217) (lf 8264916043329066860560) (lf 101715094446217) (lf 101715094446217)) (node (lf 12886466742) (lf 927836088755142700) (lf 12886466742) (lf 12886466742)) (node (lf 1925349) (lf 12617580552) (lf 1925349) (lf 1925349)) (node (lf 3424597) (lf 134156257230956) (lf 3424597) (lf 3424597))) (node (node (lf 1384489) (lf 6715371531134182948888) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 900825483422728250) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 104464610787340) (lf 15906726059) (lf 15906726059)) (node (lf 900827137522073616) (lf 8781442903887011250214) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 79791760605869320014209028) (lf 112163272884270) (lf 1153051258790969392) (lf 79791760605869320014209028)) (node (lf 1062952877965025444) (lf 900806791724908574) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 123709085573265) (lf 1044957718224109576) (lf 123709085573265) (lf 123709085573265)) (node (lf 15638143161) (lf 6789140490831622602772) (lf 15638143161) (lf 15638143161))) (node (node (lf 10035389090457605750796) (lf 113262784921678) (lf 1153055660998295662) (lf 10035389090457605750796)) (node (lf 11437512781245968597014) (lf 7600923341861002149928) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1007643) (lf 140751649767472) (lf 1007643) (lf 1007643)) (node (lf 3162411) (lf 129753781469226) (lf 3162411) (lf 3162411))) (node (node (lf 10671579283) (lf 8264961079325340647440) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744825) (lf 7516667950) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 8781397851398063046664) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 1153014974101405732) (lf 3514795) (lf 3514795))) (node (node (lf 31339370061833) (lf 927825091356901400) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772246155) (lf 113257214492730) (lf 15772246155) (lf 15772246155)) (node (lf 130307833233580) (lf 828759092217905164) (lf 130307833233580) (lf 130307833233580)) (node (lf 864780748853870616) (lf 140750240399398) (lf 864780748853870616) (lf 864780748853870616))))) (node (node (node (node (lf 1204363) (lf 107212987383838) (lf 7231952432688632627242) (lf 1204363)) (node (lf 128105521160329) (lf 83571339903000) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097464516) (lf 927847083871420480) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946257) (lf 140750642249740) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1006739467) (lf 109964249595962) (lf 1153052358436831282) (lf 1006739467)) (node (lf 62126769446957) (lf 86868935262238) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726248130400632852) (lf 14161182740) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248821441) (lf 6789203541226405904404) (lf 17248821441) (lf 17248821441))) (node (node (lf 5704425491) (lf 7526956208386795044880) (lf 5704425491) (lf 5704425491)) (node (lf 3825655833) (lf 94566456082476) (lf 3825655833) (lf 3825655833)) (node (lf 761941) (lf 129756533604460) (lf 761941) (lf 761941)) (node (lf 3408193) (lf 134152364916786) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 8265042144118633463824) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 8456634414) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 1153052355618258952) (lf 7449927719) (lf 7449927719)) (node (lf 3252619) (lf 7674674287159932289060) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 1008913530189774888) (lf 1153051258388316202) (lf 10000343173)) (node (lf 1053936882281627786) (lf 918817894384107544) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 109958679658568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 855777397218557966) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 918839888039215168) (lf 1153052358839484472) (lf 1171471)) (node (lf 105564995944592) (lf 918821192918990878) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728711) (lf 16376389748) (lf 1728711) (lf 1728711)) (node (lf 3195149) (lf 1153029266679037972) (lf 3195149) (lf 3195149))) (node (node (lf 12282224791) (lf 711647914417700880) (lf 12282224791) (lf 12282224791)) (node (lf 12416524441) (lf 7527172396562072010796) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457348688) (lf 140753864745076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375437) (lf 15973466222) (lf 3375437) (lf 3375437))) (node (node (lf 1368103) (lf 79173293834256) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 900819989488533558) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 1540108) (lf 15638257833) (lf 15638257833)) (node (lf 3506559) (lf 8781695104366632828964) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355835527) (lf 1008913530458210348) (lf 1062952877964492848) (lf 13355835527)) (node (lf 103915460059301) (lf 756691604454309918) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192781) (lf 1008919573745631310) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 1153055654555844622) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600770206283894702214) (lf 109964249923656) (lf 1153052359644790852) (lf 7600770206283894702214)) (node (lf 7852154917) (lf 774711500521963560) (lf 7852154917) (lf 7852154917)) (node (lf 1843417) (lf 140751649685542) (lf 1843417) (lf 1843417)) (node (lf 3473695) (lf 17181212708) (lf 3473695) (lf 3473695))) (node (node (lf 972878684850667668) (lf 79168729890832) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819284126) (lf 94566456393772) (lf 12819284126) (lf 12819284126)) (node (lf 1925351) (lf 17180983304) (lf 1925351) (lf 1925351)) (node (lf 3424599) (lf 846768000416923684) (lf 3424599) (lf 3424599))) (node (node (lf 57727112241189) (lf 756688308737998872) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 1008911876090232890) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846250155) (lf 140748494503948) (lf 16846250155) (lf 16846250155)) (node (lf 107212048416784) (lf 855781796875747366) (lf 107212048416784) (lf 107212048416784)))) (node (node (node (lf 110511187370119) (lf 123158389325870) (lf 855785096215986226) (lf 110511187370119)) (node (lf 26941189316623) (lf 1008893184392413214) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085524113) (lf 116008409006092) (lf 123709085524113) (lf 123709085524113)) (node (lf 1108019664322756792) (lf 9002749779680795328532) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 114910844559503) (lf 13087146068) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015777091751) (lf 864783495888109608) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 122608298639410) (lf 1810635) (lf 1810635)) (node (lf 3326251) (lf 97868346441776) (lf 3326251) (lf 3326251))) (node (node (lf 12617728148) (lf 918813493921529872) (lf 12617728148) (lf 12617728148)) (node (lf 141300197728433) (lf 1008911876090232878) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637)) (node (lf 3309923) (lf 855780697229885476) (lf 3309923) (lf 3309923))) (node (node (lf 97318121824421) (lf 83571339804696) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710733) (lf 8456405050) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307430383788) (lf 140749299908620) (lf 130307430383788) (lf 130307430383788)) (node (lf 927831143637172248) (lf 1153049059096592422) (lf 927831143637172248) (lf 927831143637172248)))))) (node (node (node (node (node (lf 90119) (lf 89620399128600) (lf 6789194546121779052586) (lf 90119)) (node (lf 128105521160359) (lf 819738700702728216) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 7600959383852160712768) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324303) (lf 103366441500684) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 110511187370117) (lf 878307492667850806) (lf 104466222563378) (lf 110511187370117)) (node (lf 11142328842871013425166) (lf 7527091324072197799966) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1008921229322158224) (lf 116010825220108) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523833403) (lf 6567806583544469602324) (lf 8523833403) (lf 8523833403))) (node (node (lf 114361021636744) (lf 123156242088032) (lf 114361021636744) (lf 114361021636744)) (node (lf 105015642742935) (lf 1008898683024703528) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 140751649783858) (lf 1728715) (lf 1728715)) (node (lf 3326257) (lf 114361021104176) (lf 3326257) (lf 3326257))) (node (node (lf 14765490324) (lf 79173293391888) (lf 14765490324) (lf 14765490324)) (node (lf 1597507) (lf 109958679560238) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 8707691939896383438856) (lf 16443580645) (lf 16443580645)) (node (lf 3309929) (lf 1153018272636338212) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7158066364012550996100) (lf 86868935073822) (lf 104466222497834) (lf 7158066364012550996100)) (node (lf 8560118009301034123400) (lf 8265006119719660945432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100949364644900102929465414) (lf 1008911877164236864) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 140753461166092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476885643) (lf 123156241842234) (lf 140750106329144) (lf 11476885643)) (node (lf 62126769446929) (lf 864777995511398430) (lf 62126769446929) (lf 62126769446929)) (node (lf 680007) (lf 140751649538068) (lf 680007) (lf 680007)) (node (lf 3252619) (lf 1153019371074240532) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 684626316653428752) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 900814488306401324) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 140751649931332) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 129754720993336) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 8265060158517142978576) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 1008906378532044854) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 792714901499052044) (lf 16040911047) (lf 16040911047)) (node (lf 3391869) (lf 936852087592583204) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221798021) (lf 107213926907948) (lf 8707664940288851722288) (lf 13221798021)) (node (lf 26941055131661) (lf 1008889885857841176) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434573) (lf 927853679062138956) (lf 62127843434573) (lf 62127843434573)) (node (lf 958549) (lf 1153019370671587342) (lf 958549) (lf 958549))) (node (node (lf 43432789794823) (lf 107215269298240) (lf 1062963873886077008) (lf 43432789794823)) (node (lf 3691405331) (lf 927828393113272350) (lf 3691405331) (lf 3691405331)) (node (lf 2023623) (lf 950373881590972452) (lf 2023623) (lf 2023623)) (node (lf 3375377) (lf 1153052356423565332) (lf 3375377) (lf 3375377))) (node (node (lf 10330428896601853558792) (lf 756683909751963664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1414197357163462698) (lf 900814491930394668) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1153045214564942032) (lf 78074452492296) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408207) (lf 129756331606096) (lf 3408207) (lf 3408207))) (node (node (lf 88859811120682653817520134) (lf 7084261376612771282968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 927841584434233398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1049465172316979368) (lf 16375513100) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 878288798419763216) (lf 1153055656032239652) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 40133852274697) (lf 100066497314862) (lf 140750240481328) (lf 40133852274697)) (node (lf 130304812916909) (lf 774706002963824670) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843385361) (lf 8456634452) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577798329) (lf 101165002326036) (lf 16577798329) (lf 16577798329))) (node (node (lf 1187857) (lf 1008918479804039244) (lf 1153055658985029712) (lf 1187857)) (node (lf 7852040213) (lf 927833887449923624) (lf 7852040213) (lf 7852040213)) (node (lf 761931) (lf 950360688256548912) (lf 761931) (lf 761931)) (node (lf 3309861) (lf 17181229094) (lf 3309861) (lf 3309861))) (node (node (lf 2080595987) (lf 79173293293584) (lf 2080595987) (lf 2080595987)) (node (lf 21475369008) (lf 918834384642424878) (lf 21475369008) (lf 21475369008)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315)) (node (lf 3490139) (lf 1153012775078117412) (lf 3490139) (lf 3490139))) (node (node (lf 57727112241161) (lf 8264916047727113371672) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 109959619084346) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584194605) (lf 828755793682972684) (lf 7584194605) (lf 7584194605)) (node (lf 878296495538143256) (lf 8707691956389057855526) (lf 878296495538143256) (lf 878296495538143256))))) (node (node (node (node (lf 1204357) (lf 83571339976728) (lf 1153018273038991402) (lf 1204357)) (node (lf 128104984289445) (lf 864774695634288664) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323595) (lf 7600977398250670227520) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877774) (lf 1098979471933243404) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 110512261243017) (lf 107214598209590) (lf 1098982774629367858) (lf 110512261243017)) (node (lf 26941189333009) (lf 819742002056183838) (lf 26941189333009) (lf 26941189333009)) (node (lf 679955) (lf 134154579509260) (lf 679955) (lf 679955)) (node (lf 208915397509212) (lf 1153014973027663892) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 10403094675) (lf 5829855753602429288464) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 864785690750468140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 122608298688568) (lf 1663131) (lf 1663131)) (node (lf 3424567) (lf 134152230699056) (lf 3424567) (lf 3424567))) (node (node (lf 1288081172555055118) (lf 864770298930003984) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1630403) (lf 1008919572671741998) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 140750240153608) (lf 15906676933) (lf 15906676933)) (node (lf 3342701) (lf 7231925407792333471780) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2483101701) (lf 89620801896478) (lf 1071961176328224810) (lf 2483101701)) (node (lf 25841543503883) (lf 7600959361861928157208) (lf 25841543503883) (lf 25841543503883)) (node (lf 100949364644899552838074382) (lf 8265060189303468556360) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992464) (lf 12751847438) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 42334217707533) (lf 10939662394) (lf 9002947957855609290808) (lf 42334217707533)) (node (lf 106114751766697) (lf 7600959365160463040542) (lf 106114751766697) (lf 106114751766697)) (node (lf 581655) (lf 14161428530) (lf 581655) (lf 581655)) (node (lf 3547567) (lf 9002839851673342902292) (lf 3547567) (lf 3547567))) (node (node (lf 10268893331) (lf 711647909854298128) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 7379562415175108132908) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 140753059340392) (lf 1843423) (lf 1843423)) (node (lf 3342661) (lf 1556668) (lf 3342661) (lf 3342661))) (node (node (lf 95119098552453) (lf 8265069165716397735952) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 7527136373262611120182) (lf 13893181639) (lf 13893181639)) (node (lf 62129453998121) (lf 1098959680723648524) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506557) (lf 1044939578161299492) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2617368583) (lf 878307491996762156) (lf 846777896827027504) (lf 2617368583)) (node (lf 59926403964941) (lf 1008889887871205400) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523123217) (lf 112157702914124) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986896951) (lf 140750240202766) (lf 7986896951) (lf 7986896951))) (node (node (lf 113809185431691) (lf 107215269527616) (lf 1071986466437841004) (lf 113809185431691)) (node (lf 133053122240674) (lf 1008893185466564638) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510288981) (lf 1062965521542905892) (lf 6510288981) (lf 6510288981)) (node (lf 3375385) (lf 97867541135396) (lf 3375385) (lf 3375385))) (node (node (lf 10330573028832560971784) (lf 7527046280379342618640) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12886450348) (lf 918828890439909420) (lf 12886450348) (lf 12886450348)) (node (lf 876647) (lf 93467615510536) (lf 876647) (lf 876647)) (node (lf 3539279) (lf 130857453863016) (lf 3539279) (lf 3539279))) (node (node (lf 1035920284480454790) (lf 8264852997332330070040) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 1008906379606097974) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 801730896981164044) (lf 16040960235) (lf 16040960235)) (node (lf 107212047859728) (lf 6789194543922755797030) (lf 107212047859728) (lf 107212047859728)))) (node (node (node (lf 79791760605864921497911300) (lf 105564055535662) (lf 9003056039848619868208) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 819741997224280094) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858316945) (lf 1004392885984198664) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443580601) (lf 17181081620) (lf 16443580601) (lf 16443580601))) (node (node (lf 26939175854089) (lf 113262784577614) (lf 1153055660595642472) (lf 26939175854089)) (node (lf 11437233557518980268054) (lf 864783491727310888) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 680011) (lf 1004410480854859824) (lf 680011) (lf 680011)) (node (lf 3227943) (lf 12617859114) (lf 3227943) (lf 3227943))) (node (node (lf 1302683) (lf 7527091316375616405520) (lf 1302683) (lf 1302683)) (node (lf 106115691421873) (lf 105557411708974) (lf 106115691421873) (lf 106115691421873)) (node (lf 8929278100447367282850) (lf 6567788562548890320904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440993) (lf 846770199440212004) (lf 3440993) (lf 3440993))) (node (node (lf 31338833158153) (lf 864774695634190360) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 112158642372666) (lf 13893214411) (lf 13893214411)) (node (lf 130307900154029) (lf 1098971775351734284) (lf 130307900154029) (lf 130307900154029)) (node (lf 878301993096364056) (lf 1098981674312433702) (lf 878301993096364056) (lf 878301993096364056))))) (node (node (node (node (lf 1204359) (lf 107212987285534) (lf 9002812842170206535722) (lf 1204359)) (node (lf 101716705222793) (lf 83568521330712) (lf 101716705222793) (lf 101716705222793)) (node (lf 990906280989769924) (lf 918839885556187200) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040902862) (lf 129755123646476) (lf 16040902862) (lf 16040902862))) (node (node (lf 7379454317793297612932) (lf 107214598553654) (lf 1153049059901898802) (lf 7379454317793297612932)) (node (lf 62125695688721) (lf 927828389891883038) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 122608298344462) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884832075870) (lf 8707655917696434176020) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 7748434236364146507923) (lf 684626312090026000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 94563637510188) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 1071972722139840568) (lf 6510321741) (lf 6510321741)) (node (lf 3522875) (lf 12752142386) (lf 3522875) (lf 3522875))) (node (node (lf 999903581552459918) (lf 7527172381168909221904) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681079912863791333380) (lf 8456405038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1153049057083326472) (lf 15369543845) (lf 15369543845)) (node (lf 3457393) (lf 1153019372147982372) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 878301994170105896) (lf 1153035865225297962) (lf 4630618117)) (node (lf 129204227498123) (lf 7600977376260437671960) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297862) (lf 8265069196502723313736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 855775198195269646) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797121270329483274) (lf 13087260730) (lf 8781713129760258621496) (lf 9887797121270329483274)) (node (lf 864788446778294416) (lf 7600977379558972555294) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777863) (lf 15839420524) (lf 1777863) (lf 1777863)) (node (lf 3293449) (lf 140750106034196) (lf 3293449) (lf 3293449))) (node (node (lf 10671546515) (lf 711647911599128592) (lf 10671546515) (lf 10671546515)) (node (lf 106115288604825) (lf 8265006130714777223212) (lf 106115288604825) (lf 106115288604825)) (node (lf 12986944728738600517712) (lf 140753461993582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424585) (lf 2097340) (lf 3424585) (lf 3424585))) (node (node (lf 8412490009117514285188) (lf 79173293604880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 864791191529979958) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960348811304) (lf 11408850956) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3408255) (lf 1153029267752779812) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355786375) (lf 94568939421740) (lf 8781478938181588418608) (lf 13355786375)) (node (lf 59926403915789) (lf 756691602709479454) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 112158642667596) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023655) (lf 1153049057485979662) (lf 2023655) (lf 2023655))) (node (node (lf 113810124955787) (lf 927851485340483656) (lf 1153035866970128452) (lf 113810124955787)) (node (lf 3825623061) (lf 7379472340983537303592) (lf 3825623061) (lf 3825623061)) (node (lf 6510288921) (lf 116011228774438) (lf 6510288921) (lf 6510288921)) (node (lf 3359007) (lf 114360215797796) (lf 3359007) (lf 3359007))) (node (node (lf 119307280490633) (lf 774698308261478416) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935550622) (lf 927836089694666796) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990885) (lf 12751798280) (lf 1990885) (lf 1990885)) (node (lf 3473749) (lf 17181802604) (lf 3473749) (lf 3473749))) (node (node (lf 26940786663461) (lf 7084306412609045069848) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 918839882200645690) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 882795691481792524) (lf 16846282987) (lf 16846282987)) (node (lf 1008913528579162128) (lf 9002803832771928522790) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 84122371432583) (lf 10939433006) (lf 1153052358302613552) (lf 84122371432583)) (node (lf 26941189349415) (lf 918821190502826014) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556937) (lf 1098994316682887176) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153056760913527000) (lf 846766899831537684) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10035389090457605750792) (lf 123156241842260) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015777091763) (lf 864783493069537320) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608356753915930) (lf 140752455073840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195179) (lf 130853293113386) (lf 3195179) (lf 3195179))) (node (node (lf 10671579275) (lf 819734305474789392) (lf 10671579275) (lf 10671579275)) (node (lf 141300197744817) (lf 8456192046) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 1153012773199069192) (lf 7047258181) (lf 7047258181)) (node (lf 3539297) (lf 6567833613938326896676) (lf 3539297) (lf 3539297))) (node (node (lf 57728186064937) (lf 83568521232408) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 113258154016826) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1067481769849749676) (lf 103365904564236) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 878307490654584856) (lf 1153029267886997542) (lf 878307490654584856) (lf 878307490654584856))))) (node (node (node (node (lf 1335435) (lf 864780749256523806) (lf 8560118005998136262698) (lf 1335435)) (node (lf 6789194545579406164104) (lf 7379562404179991855128) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1062970472298815684) (lf 927847084810944576) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856946225) (lf 140751447654412) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2885787659) (lf 112163272884282) (lf 1153055656971763762) (lf 2885787659)) (node (lf 62125695672337) (lf 86869874786334) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762974726246480931749908) (lf 950356288330924052) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248813248) (lf 846774596413046804) (lf 17248813248) (lf 17248813248))) (node (node (lf 5704458261) (lf 7600743184681767469072) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558569) (lf 7084369473998944649260) (lf 35737953558569) (lf 35737953558569)) (node (lf 761933) (lf 130856045232238) (lf 761933) (lf 761933)) (node (lf 3440961) (lf 17181327410) (lf 3440961) (lf 3440961))) (node (node (lf 352291) (lf 900799097828081680) (lf 352291) (lf 352291)) (node (lf 1026932878649893058) (lf 864791188308705334) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040927463) (lf 1153055654153191432) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 8707691955289546227748) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 107213659029544) (lf 1153052357899960362) (lf 11074084997)) (node (lf 1053936882281627786) (lf 918817895323631640) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 109959619182664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 8781415869095107444750) (lf 16846315699) (lf 16846315699))) (node (node (lf 25840603766799) (lf 918841539252813888) (lf 1153055657374416952) (lf 25840603766799)) (node (lf 105564995911824) (lf 918821193858514974) (lf 105564995911824) (lf 105564995911824)) (node (lf 2023635) (lf 2097375) (lf 2023635) (lf 2023635)) (node (lf 3244301) (lf 1153035863748902932) (lf 3244301) (lf 3244301))) (node (node (lf 12282159239) (lf 756683905322778640) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 7600959372857044434988) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457315920) (lf 9126903816) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391821) (lf 2097342) (lf 3391821) (lf 3391821))) (node (node (lf 30239724216359) (lf 6198817661073102192664) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 7600977392753112088630) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 1556492) (lf 128108608430249) (lf 128108608430249)) (node (lf 3539327) (lf 1153049058962374692) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11208417415) (lf 94568939651116) (lf 140750106263600) (lf 11208417415)) (node (lf 130303739125925) (lf 8264898036627138740254) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 1008919574685155406) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896681) (lf 90169885884436) (lf 16577896681) (lf 16577896681))) (node (node (lf 927820697673220230) (lf 109962102554696) (lf 1153055658179723332) (lf 927820697673220230)) (node (lf 7852154901) (lf 8264916056523206393896) (lf 7852154901) (lf 7852154901)) (node (lf 15101272217) (lf 140748629205030) (lf 15101272217) (lf 15101272217)) (node (lf 3490079) (lf 93469628776486) (lf 3490079) (lf 3490079))) (node (node (lf 7969822186296669536392) (lf 864770297587679248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 1008900882987483180) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887)) (node (lf 3473751) (lf 855775199671664676) (lf 3473751) (lf 3473751))) (node (node (lf 31339370061863) (lf 774702701878804504) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769540) (lf 105560632983610) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 828753594659684364) (lf 15772246187) (lf 15772246187)) (node (lf 734173610880778264) (lf 8560090982201348735014) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 84122371432581) (lf 13087146030) (lf 7674674294856513683506) (lf 84122371432581)) (node (lf 61026184060943) (lf 86868935163934) (lf 61026184060943) (lf 61026184060943)) (node (lf 1008921229322191048) (lf 1728524) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153056760108089528) (lf 1153011674492731412) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 114910844559497) (lf 10939777108) (lf 114910844559497) (lf 114910844559497)) (node (lf 105015777091735) (lf 900812292907139112) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 950367285460631602) (lf 2056413) (lf 2056413)) (node (lf 3457327) (lf 101166881374256) (lf 3457327) (lf 3457327))) (node (node (lf 14765211796) (lf 927820693310488592) (lf 14765211796) (lf 14765211796)) (node (lf 141300197695665) (lf 105560632983598) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 9002803816279254106120) (lf 7315693605) (lf 7315693605)) (node (lf 3342691) (lf 7674638258362913259556) (lf 3342691) (lf 3342691))) (node (node (lf 101716168335525) (lf 819738698957897752) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 123152819290170) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 828760191729549324) (lf 1957999) (lf 1957999)) (node (lf 927848735823216664) (lf 1153051258119880742) (lf 927848735823216664) (lf 927848735823216664)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212585173016) (lf 846773498377797674) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 8264961083723387158552) (lf 128104447402121) (lf 128104447402121)) (node (lf 59929625468941) (lf 8265042170506912530496) (lf 59929625468941) (lf 59929625468941)) (node (lf 69826438324271) (lf 882806686598234124) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 92919001391241) (lf 918834390481076278) (lf 1098981675117740082) (lf 92919001391241)) (node (lf 1450033) (lf 7600878300367170224158) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 122607894986764) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16846307562) (lf 6789167512429386874900) (lf 16846307562) (lf 16846307562))) (node (node (lf 3422724115) (lf 123158389571680) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 1008898683964227624) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 140752455090226) (lf 2056403) (lf 2056403)) (node (lf 3391797) (lf 127555160834096) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 112155823800366) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1153022668803866632) (lf 15638241477) (lf 15638241477)) (node (lf 3342697) (lf 6789203550022498926628) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1089541) (lf 89620801781790) (lf 1062952877561839658) (lf 1089541)) (node (lf 8560118009301034107016) (lf 864774698855563288) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100948774286038799349235726) (lf 105561572900928) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 140753863868428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624500363) (lf 123151745310778) (lf 140750240546872) (lf 13624500363)) (node (lf 91880723694654925561987088) (lf 864777997390446622) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 679959) (lf 140752454844436) (lf 679959) (lf 679959)) (node (lf 3293443) (lf 846777894947979284) (lf 3293443) (lf 3293443))) (node (node (lf 2080579607) (lf 6198817656675055681552) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 94563637608492) (lf 3825541145) (lf 3825541145)) (node (lf 778319) (lf 140752455237700) (lf 778319) (lf 778319)) (node (lf 3178821) (lf 130854232637496) (lf 3178821) (lf 3178821))) (node (node (lf 1466531) (lf 918813496337596432) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 100063074795574) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 801722100888010764) (lf 16040911015) (lf 16040911015)) (node (lf 3416479) (lf 1062952877159186468) (lf 3416479) (lf 3416479)))) (node (node (node (lf 882795696851320965) (lf 864785690750451747) (lf 8781451916583824146480) (lf 882795696851320965)) (node (lf 59926672416811) (lf 83570400591896) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523155985) (lf 8265069198701746569292) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443654372) (lf 8781478919489890746382) (lf 16443654372) (lf 16443654372))) (node (node (lf 43433863667727) (lf 1008911880586788928) (lf 1071984267414585448) (lf 43433863667727)) (node (lf 7717969971) (lf 1008893184392724510) (lf 7717969971) (lf 7717969971)) (node (lf 1630359) (lf 1004417077119418404) (lf 1630359) (lf 1630359)) (node (lf 3457297) (lf 1153055654958497812) (lf 3457297) (lf 3457297))) (node (node (lf 10330573011789929414664) (lf 774698303832293392) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1414197357163462682) (lf 7600977387255553949740) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1153045214564909264) (lf 1152999579059339272) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440975) (lf 130855843250256) (lf 3440975) (lf 3440975))) (node (node (lf 127005875298439) (lf 7526983234382605828120) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 1008906378532257846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 2097164) (lf 7449976939) (lf 7449976939)) (node (lf 107212047761424) (lf 6567806593440074252326) (lf 107212047761424) (lf 107212047761424)))) (node (node (node (lf 40134926016521) (lf 107214597963822) (lf 7674728336952530599984) (lf 40134926016521)) (node (lf 130304812884133) (lf 8264916051025648255006) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192721) (lf 123153758945376) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248985321) (lf 12617678868) (lf 17248985321) (lf 17248985321))) (node (node (lf 9346855575561) (lf 112163273179212) (lf 8781713156148537688168) (lf 9346855575561)) (node (lf 1387172460663029780) (lf 1008898681950552104) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1007709) (lf 1004403883784994864) (lf 1007709) (lf 1007709)) (node (lf 3326245) (lf 96768432144426) (lf 3326245) (lf 3326245))) (node (node (lf 2080595979) (lf 819734300911386640) (lf 2080595979) (lf 2080595979)) (node (lf 175926222979120) (lf 100061195714606) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925283) (lf 8781388844198808289288) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163))) (node (node (lf 31339370061861) (lf 774702707247513624) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443753096) (lf 112155823800378) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 103365501861900) (lf 62129722466349) (lf 62129722466349)) (node (lf 89620398587928) (lf 9002839861568947552294) (lf 89620398587928) (lf 89620398587928))))) (node (node (node (node (lf 1335429) (lf 107212585287704) (lf 6789203553321033809962) (lf 1335429)) (node (lf 101716168319113) (lf 900803493190123544) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 918839882737614912) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040935654) (lf 140749836845068) (lf 16040935654) (lf 16040935654))) (node (node (lf 6198790635083801870468) (lf 1008906383028650038) (lf 140750240497714) (lf 6198790635083801870468)) (node (lf 62125695688745) (lf 864777994169171998) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728707) (lf 17181597708) (lf 1728707) (lf 1728707)) (node (lf 208915397443676) (lf 6567833605142233874452) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12013707411) (lf 6346364587667236257808) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 900814488306303020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 1004417078461595704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359035) (lf 17181311024) (lf 3359035) (lf 3359035))) (node (node (lf 1288081172555022350) (lf 8265006115321614434320) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1663171) (lf 113257214492718) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1153029265873731592) (lf 15906676901) (lf 15906676901)) (node (lf 3342703) (lf 7674647265562168016932) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630585349) (lf 107212987940894) (lf 140750240432170) (lf 4630585349)) (node (lf 58827026571307) (lf 900803493995544600) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912858267791) (lf 918844282663174216) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510795824) (lf 130851414065166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9887652990688889487364) (lf 7516741690) (lf 1153035866164822072) (lf 9887652990688889487364)) (node (lf 97318390276241) (lf 8265042151815214858270) (lf 97318390276241) (lf 97318390276241)) (node (lf 974871) (lf 14161477688) (lf 974871) (lf 974871)) (node (lf 3178761) (lf 1153022669609173012) (lf 3178761) (lf 3178761))) (node (node (lf 10671562903) (lf 7084261372214724771856) (lf 10671562903) (lf 10671562903)) (node (lf 101717107875993) (lf 7527136367765052981292) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827023) (lf 1099008065611399276) (lf 1827023) (lf 1827023)) (node (lf 3293511) (lf 13960183888) (lf 3293511) (lf 3293511))) (node (node (lf 125905692598437) (lf 927820695592353808) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 7600923349557583544374) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040680) (lf 140747420631052) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3539325) (lf 1062953976670814244) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9597689991) (lf 900814494413422636) (lf 7674674293757002055728) (lf 9597689991)) (node (lf 26941055082509) (lf 83571340345368) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 112158642438220) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 1153029266276384782) (lf 8523800679) (lf 8523800679))) (node (node (lf 87420906365063) (lf 105564056043584) (lf 140753327603820) (lf 87420906365063)) (node (lf 1089971177395601554) (lf 1008893186406088734) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973385289) (lf 1062972118612672548) (lf 5973385289) (lf 5973385289)) (node (lf 3408153) (lf 101166076067876) (lf 3408153) (lf 3408153))) (node (node (lf 84122774184073) (lf 7600833256674315042832) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691372703) (lf 927836086876094508) (lf 106115691372703) (lf 106115691372703)) (node (lf 106994141370981130044981282) (lf 96766150443016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375445) (lf 17181769832) (lf 3375445) (lf 3375445))) (node (node (lf 8486322021408760414342) (lf 711652311524687896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455614601) (lf 1008906380545622070) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 828752495148040204) (lf 16846266603) (lf 16846266603)) (node (lf 864780748316999696) (lf 7674638259462424887334) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 79791760605869319544422404) (lf 107215269134382) (lf 1153049059767681072) (lf 79791760605869319544422404)) (node (lf 1062952877965025450) (lf 86865311285278) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 123709085573321) (lf 1004399483054063624) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443449529) (lf 6493992585651732906004) (lf 16443449529) (lf 16443449529))) (node (node (lf 26939175837705) (lf 1008919579315667022) (lf 1153052362329145452) (lf 26939175837705)) (node (lf 11437512781245968695334) (lf 92364614352936) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1007691) (lf 1044957720908464176) (lf 1007691) (lf 1007691)) (node (lf 3309863) (lf 107763548586026) (lf 3309863) (lf 3309863))) (node (node (lf 1269907) (lf 7600878292670588829712) (lf 1269907) (lf 1269907)) (node (lf 141300197744829) (lf 5637619758) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 855775197792616456) (lf 1876069) (lf 1876069)) (node (lf 3473761) (lf 855777398694952996) (lf 3473761) (lf 3473761))) (node (node (lf 57728185999397) (lf 900803493190025240) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 113255335444538) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 140748897206284) (lf 130307497500845) (lf 130307497500845)) (node (lf 89620398686232) (lf 1044939578295517222) (lf 89620398686232) (lf 89620398686232))))) (node (node (node (node (lf 1335431) (lf 819744752982736926) (lf 1153019372550635562) (lf 1335431)) (node (lf 128105521225897) (lf 1008889885857628184) (lf 128105521225897) (lf 128105521225897)) (node (lf 1062963875027697860) (lf 927847081992372288) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 131407344877774) (lf 130854635290636) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 7379454317793767399558) (lf 105564055535674) (lf 9003074055346641010738) (lf 7379454317793767399558)) (node (lf 35737416605737) (lf 86867056214046) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 1004417075643023374) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1720444884563640414) (lf 9002803822876323872788) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1220629) (lf 7084234350616960499728) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1008900880973807660) (lf 4362543159) (lf 4362543159)) (node (lf 794717) (lf 1071979319209607224) (lf 794717) (lf 794717)) (node (lf 3350935) (lf 114361155321906) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552427150) (lf 7600959357463881646096) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115941660810297348) (lf 123152819290158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 8781713103371979554824) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 846777896021721124) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 864783498371137576) (lf 1153049059365027882) (lf 4630683653)) (node (lf 94569476931722) (lf 918817892505059352) (lf 94569476931722) (lf 94569476931722)) (node (lf 8191291231262545068174) (lf 927851481917931592) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 8781397854696597929998) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797121270128132100) (lf 900825489529700416) (lf 9003074058645175894072) (lf 9887797121270128132100)) (node (lf 105564995944616) (lf 918821191039942686) (lf 105564995944616) (lf 105564995944616)) (node (lf 2023641) (lf 15839518828) (lf 2023641) (lf 2023641)) (node (lf 3326217) (lf 1044939577087557652) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 8264852992934283558928) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 864785693971841068) (lf 12953526441) (lf 12953526441)) (node (lf 12986944728738600517712) (lf 140753462091886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490121) (lf 15570813032) (lf 3490121) (lf 3490121))) (node (node (lf 1026913085091496068) (lf 1008885488885170192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 864791192469504054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960214593576) (lf 11811553292) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3441023) (lf 9002947946860493013028) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10134610055) (lf 107213927120940) (lf 9002839867066505691184) (lf 10134610055)) (node (lf 97318390292645) (lf 7084306415907579953182) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 113257214541902) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023607) (lf 1153051256509267982) (lf 2023607) (lf 2023607))) (node (node (lf 113810124955783) (lf 109964249694280) (lf 1153049061109858372) (lf 113810124955783)) (node (lf 7852204083) (lf 7527046293573482151976) (lf 7852204083) (lf 7852204083)) (node (lf 5973286937) (lf 1098994318696153126) (lf 5973286937) (lf 5973286937)) (node (lf 3408159) (lf 129753378816036) (lf 3408159) (lf 3408159))) (node (node (lf 828746454143238280) (lf 774698309201002512) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12886466718) (lf 1008900880974118956) (lf 12886466718) (lf 12886466718)) (node (lf 1876163) (lf 114358336749576) (lf 1876163) (lf 1876163)) (node (lf 3490133) (lf 17181868148) (lf 3490133) (lf 3490133))) (node (node (lf 31338833174565) (lf 7600815246673852039192) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 927847081589604410) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1062939679260966924) (lf 16040943819) (lf 16040943819)) (node (lf 107212048302096) (lf 1153018272770555942) (lf 107212048302096) (lf 107212048302096)))) (node (node (node (lf 92918464454791) (lf 13086916654) (lf 1153055656837546032) (lf 92918464454791)) (node (lf 26941189349391) (lf 927828389891784734) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724066449) (lf 140751649439752) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153056760913526968) (lf 855774099086278676) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 97316511015049) (lf 123158389325908) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107957927) (lf 8265006128515753967656) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 104465550696498) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 134151828045866) (lf 3244331) (lf 3244331))) (node (node (lf 12684845205) (lf 864770297587777552) (lf 12684845205) (lf 12684845205)) (node (lf 106115557171377) (lf 927847081589604398) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 6789167505832317108232) (lf 7047258149) (lf 7047258149)) (node (lf 3162467) (lf 6789194542823244169252) (lf 3162467) (lf 3162467))) (node (node (lf 57727649128457) (lf 1008889885857529880) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 123151745450042) (lf 1679437) (lf 1679437)) (node (lf 130307833036972) (lf 1062946276330831884) (lf 130307833036972) (lf 130307833036972)) (node (lf 900827138058944536) (lf 1153035864956862502) (lf 900827138058944536) (lf 900827138058944536))))) (node (node (node (node (lf 1597579) (lf 878307491057238046) (lf 8707691958588081111082) (lf 1597579)) (node (lf 8560118009301034123428) (lf 7527136356769936703512) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 1008911876090396736) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 140753058463756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885804043) (lf 113254932627491) (lf 104466222612536) (lf 2885804043)) (node (lf 35737416572945) (lf 7379562407478526738462) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 116011228626964) (lf 729159) (lf 729159)) (node (lf 3162371) (lf 855781795667787796) (lf 3162371) (lf 3162371))) (node (node (lf 10268876947) (lf 684626313834856464) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 819749695819005996) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305037) (lf 134154580115572) (lf 15101305037) (lf 15101305037)) (node (lf 3473729) (lf 12617973816) (lf 3473729) (lf 3473729))) (node (node (lf 417827) (lf 900799098767605776) (lf 417827) (lf 417827)) (node (lf 918844288368394372) (lf 918834384642457654) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577798375) (lf 9529573388) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 9002839860469435924516) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 94568939110444) (lf 1153055656434892842) (lf 13221568645)) (node (lf 128654337392778) (lf 927825091759816728) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712209) (lf 1008916275210747976) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 1153014972625010702) (lf 2007157) (lf 2007157))) (node (node (lf 43432789811215) (lf 927847087293972544) (lf 130854635929710) (lf 43432789811215)) (node (lf 864788446778294416) (lf 927828390294700062) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728663) (lf 950356289404665892) (lf 1728663) (lf 1728663)) (node (lf 3293453) (lf 1153049057888632852) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 7084306408210998558736) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 900814489111822380) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345441489) (lf 828737101985054728) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457357) (lf 114362363281476) (lf 3457357) (lf 3457357))) (node (node (lf 88858040197222780681601030) (lf 711652307095502872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 918834385179476022) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241449) (lf 13153894412) (lf 15638241449) (lf 15638241449)) (node (lf 13086605347) (lf 9003074047650059616292) (lf 13086605347) (lf 13086605347)))) (node (node (node (lf 13356032135) (lf 107213927350316) (lf 1044939578966605872) (lf 13356032135)) (node (lf 130304812884139) (lf 756691607272882206) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843418129) (lf 113258154295374) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896633) (lf 93468420816916) (lf 16577896633) (lf 16577896633))) (node (node (lf 927828394321764490) (lf 109964250038344) (lf 1153049061915164752) (lf 927828394321764490)) (node (lf 3825508373) (lf 774711502401011752) (lf 3825508373) (lf 3825508373)) (node (lf 1777865) (lf 1004417077522071594) (lf 1777865) (lf 1777865)) (node (lf 3522847) (lf 96768163708966) (lf 3522847) (lf 3522847))) (node (node (lf 972878684850667656) (lf 79170474721296) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926222979120) (lf 94566456623148) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892547) (lf 6493992579054663139336) (lf 1892547) (lf 1892547)) (node (lf 3490135) (lf 7674593222366639472676) (lf 3490135) (lf 3490135))) (node (node (lf 26940786663433) (lf 774702702684110872) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 105561572507706) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 140748628738060) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 878288798956634136) (lf 8781451911086266007590) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 92918464454789) (lf 13087260718) (lf 8707691962986127622194) (lf 92918464454789)) (node (lf 25841409253391) (lf 86869874688030) (lf 25841409253391) (lf 25841409253391)) (node (lf 8265082710607389065360) (lf 116009482878988) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153055660596461752) (lf 846767999343181844) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 96766755192968) (lf 13087260756) (lf 96766755192968) (lf 96766755192968)) (node (lf 101717107859607) (lf 918826691416653864) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 1004417078058942514) (lf 1810587) (lf 1810587)) (node (lf 3178801) (lf 12617908272) (lf 3178801) (lf 3178801))) (node (node (lf 120958896783508) (lf 79170474819600) (lf 120958896783508) (lf 120958896783508)) (node (lf 869299194305118384) (lf 105561572507694) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 1153018270757289992) (lf 7852564549) (lf 7852564549)) (node (lf 3178857) (lf 8560081973902582349860) (lf 3178857) (lf 3178857))) (node (node (lf 92919941079177) (lf 7084369463003828371480) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 123153758814266) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 1062947375842476044) (lf 69826572574799) (lf 69826572574799)) (node (lf 107212584943640) (lf 1153052357631524902) (lf 107212584943640) (lf 107212584943640)))))))
set_option maxRecDepth 524288 in
private def p25673 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a48ee520f85c6051a8ebc16d23ad14d626984610a6946a62898645235146de29684db236d483634091c2a3ff01940a34f3f87263cfa8f4c68123fe43ea3b8c4d308c614da36ac7190e421ecc3b986d50ee247a40c551c1a382049c3ba818b0dbf1c9436f520b9e3e3ccc1708ed0a413147c23c8540a40f1ec434942f185e21c363ce870ca40b1db4901c79d0da1480632a86530ad9467e1b1868502d21c643d9919ea3eb1a148fa91ff82c2470a8cad19503151e963d387a50d1d476638c87210f661dcc36a8771031613a429c51bda37a470a8c8d1910f61472e8ec86d48c2310c430846dd8dba472c1b251fd81a610da8fdc645234d47e687f8adaa3ef148c23683ed082947d609591b0a3e7145c29287190ed21e8c1b2853b0c521a3a8f8c5830be547be1f4841aa3db1dcc3b851eb821e0b2a884d1090291026609391b0812f025c0048098a3d3128c29c51e7858642228f2c29306cd478e341868ca3c30b0c84251df89c6056a8eec6010d29476e18d82f0a3ab14a48ea51d98f661da28cfc529233d475e298834f0276064a8eac5390ed21ecc8cfc6d50f62467a8cdc4e32335446609c9118a3a705d40658190a343134424491a0a3a343fc8e7c363239b1dc48e5c7730e4146be29684db235d472634090ff2386471e3b491c58f661ec28e1c5290ca21a4a8e0c4d50a7146fe34991bd8f621ecc38c8362a37714ac28b918f234a1e9425087a70ed614e28dcc1690d0614ac09582c3068e1c443d386d7031545ee1ae834c95b319448d24ad78242047c0124ad58a3614b429084db0a822b848c787ad0ee61d5c3d287a70f6a14a424491a522f6128456c849708de11ac56a839315ad46de2908542a36b444434651b38f4e1e928d3c4d10912144c8d351b18a5605a40c551a7823a469a8d7c5210d36150a3a8c7570ee61eb434647338ea21e9c39951ad8d1a444487f51ab89c60ce48ce47538f3a1d4a8d4c489099a469e24d911321fd46962948681231e1a4c8d1c7a50f4e1ed28d0c49b02921b3e3a887a70d9d467e0c584af0d254676097815aa22344443d2519b8266056a8ccc31706c5465e3b986dca32b0d8c8c9c6d523231ecc38c518f8d021a320d5c039035545ee56f8ae10bfe1a0434a46e980da1ba43cf86aea2cf176430745a9834616a48b343018346463c18084cb0b5245ea8c7c1a3039619fe32a867ea24f158c2b39126a31b0294287518b89be132a8c4c5d30471461e2b185f2a30b0dec1a65131834e44c28c1c5cb0506027c118405780ae132a8c0c59d0c1d45fe04f827f046145f626f85c30cf545ee02f81cca2f30e1c2028398a2ef1bcc3705175834e18e41675173a2a61b828b8c1a70aaa0b3a8b7c371057945b604e80b6a2d70e1c24a8396a2d316142e2516780be073a33fc5a9099519de33b84b70cfd1e0e3cd8782a2cb17342f9516387720fdc8a046bb8f421aea8b0c5630c1d1a7e34f80068d431a84003515f8b1e17ca87ac1a121e91b4e0a586ad8d5a1b4a285c50b083106de0d08589036d45762c7915b834206da1d2c38b0749456602f84caa2af16742e251258b92067404e84052249455602c81cca277164c0d9c1a1036544968928230a25b00d404e8405227617aa3c6c1a122591aa6354878ca2a71e7c3744789834201142ca81b68ddb1e242f546a58d4a1bb23bec6fb0a9e1aa43be51518be217462e785d10a1d453e0bc850ea29b1ba43cf86fe838f15b401281c70ada009432d813d062106e60d085930c7206e400682cea2971bac37ac7a10de945262e9823aa28f068400581b8a28b06840dc51438de61ae22fdc1a10bf545061c580450b2a0e8289fc38b008a16541d1513d834216240d946f38f3e1bca20ec4b90621105e20e84fb082d44ee05b91398f161afe3b386bea26f1af4395c79b0e5544d604e824d016d06c60d081b0a2670684022859503691b8e3cd86e2847b1774053823ca263043c897c63905a144b62c9863905a200340dc512b8d7202da892c5eb0de61e7c3c445fb85960b340068555037117de2fb85530bf5448e0ce804d04fe070a070c7b30da9037e06f801301c1265e4cb91252246115c22089ae932f44ac891899d088a265a895d12b185e111c61b512b88be114c6145129834e449e0b782d0a24b119422c844d1891448e4d089a708962652890c04b0b32070a88fc0a10ba608fa88ec9dd023a2c5288dc52d09b211ec2a05119819e33b2885c2a5052227e2144c29505122cda6b2c1e103aa3592676c16d032133ae297910a991733b467584ca9913322464584ca8bab175430643e782ea00921d8c3af076207421f0c3e7096a0f822ebc1a10b2a06e22eac5d70baa143a88bc16f02e2009288ac4e102bd444e3b585b78f4e1d422dac5b70a9216d2888c7a70ed51d2e2f18bcc895313cc27884af095a12a434985ff0f761094355c6ab0e95443e25784a90d25443629783ad07da11a421b510b875a10ea30ac5d9047d184e30a855b0c25442636a87b30d99441e19984e302bd182e34981618dba1dcc3dd415782c212e40ab45978b2e172c3055105862e0b0c1785103898a12dc880c08d07c50b9e16182e6a1ff149426685130a7143f60b68192a1f704ac0c550f98a4a119c26a853ca1ef159c2a990f5808206e26eac10f059d358e0cc81aa9a83358c019802d1a81358e6ea80291ac5) (q (ReplayFast.packedGroup 6 0x144c08e8537240a44923afc9e10da23c8c1988b1d0252135428b85370eda480c93881488d4f1a9c3af51ad8d9e051a8c4c12724d9175e02285d6a30b0fac212517f898a19ea8bcc7430849449636889e1062a0cc492943a7874e0ea459880d322430fb421b4d738c021a5a6b2c3910726211c596484b881a143a423c5c307c11ece34091dc800f001c35e43bb8cae19ea061c9e101862cb409380c509320e441dd91f7166235cc3cb40c5823a2782061c06113c2049c07286d103a6212c42383b909be170c93283e507c22cc41d383910f2e126406180c50056046403686a10d611e9e09e805580aa132a3d0c5f70bc63d123cfc58b0b1a19d426283dc826f04dc012479d888a178c20484250e771d0c39d479b8a4e47ba3cbc52724cd1e3e28b91ac8f0f14948ec46d58a4a1b52179c65105e51dee12691248ef30c5c17347718a4a1dc20d5c58103551dde0d291888ee7066c8bf47678af645e23b2c26523091d8e0ef8d6485130a44144472583ca44820c6c52b031906fe0cd81be8a7b149429e41c38336070a0e0c19b038108c60ce8230846706741194395870e0e521cbc387072d0e661c38398884f149c213449b8912126a24bc489092d1276244849c8a77149429d46938a521a4a0c4c52b0311063e295818e8d2b14a434a46998a521a62216c527085910ae293842a884b149c21244298a4e10a238ac7250e2913d63b984f48d471dcc35147378ee61cda003c79b000d1ace3cd86b28ebb1e843ae46a18f421a82394c7a10e511cfe3cb873e8d8f1e5c36346cb8f3a1b2a397c7a70e5d1cf63d3873c8e0f1e9c383475b8f661d6a084c7b302111c3e3d9870e8e2f1c5c3c747618e2e1e1a396c7170e590eae3b383aa8d871d9c36146b58ece1ad22a7c79f0a9d1a7e3cf869e8a9f1ddc2a7475f8ef6153a3aec7790a9d13d63b284f48eb71d8427a472f8ec613d2258c75d09611b2e3ad84b08d471d7c25843ab8e5e0eaa084c6cb0211001e35180068c171a140b4860aa4ff16640e2c19b038914d62928534831714ac0c5527d89aa14de2928536a4f708e42b1823724f3006c16852778c72044417c82cea4eb05b492cc12f03251a5e2948696a41314b4904523789c648da91ec4e12479466e199919aa3d7069c8f55183833a460a8aac1a322a94466298911899db14c4676511f834a447a897c1a7225d0ec60d183b08c2b069430a439d87160e721d1c38b074504562498114836b06840da41cf8346073a0e8c1a303a108de0d282368a8b14b42a245438a5a150a2a0c52d0a8107360d181cc8397068c0e541c9834607221fac38f07e90e7e1c5839e87430e2c1d044378a5e10da2a3c52d0a8d0ede1c683b6847f069411f4239834a08e211dc1a5047510e62978438886b14bc21a443b8a5e10ea21ec52f08790b460d382d0859f069c16742cb834e0b2a166c1a7059937560d38dd4a20f04cc88341978a62065a0c8c5310321064e2988192832b14c40ca525589b2495211ec1a5047949360128ad7025a0562368c6d115a62cdc4f0925912920a8c03182bf249a025c6a7524d95a62cdc4f0925912920a8c15f84db24aa493292cc4db0a422ce4294852d0a8210fc904911b08e62cbc5968b3109ae01a42d69258a4e7045c0be46d18da22782938c11d166543f629890fc8da32cd45998ad3064e1b42929d253029149be2fb85e31e4949b608e8148875f0ebc265526b8a4605f2934c16d02f9499e0c484f1084d49961d6847107c91ec600a81228da3135429290ff023a1da43b687b30f3a1ec4368814924c712bc59c8b230d0a1a4a930c52f075a132a92fc5ad078d497617182e51f2d496e38886d6a4b30ea41f585ff078e1cc421251d38a62474a92bc3d109954956296851f08ea1502929c12916391d063b98740a4a31d5c3d6524f8196033c012524d965e17dc2f18f088a73149429c524b8a56049c0c55249889248c2923d203029549168c88360a4871c641b247358f3a1cd2920c6d10f3a1c741b1523f894246fa91ec12f01120562903c7b30a52481a821c2c3208548ee898867aa4731a148e151d5a3aa128c250860aa46f195c199867ca46b180c58651ef8c5a10942f091eea3fb14c41d6847123f93b7e14681bd1dbd1cc63a187308933122424c5233a45a0da2918c3a9078d0c7618e82a106cd1a9e00387670d4d470629591c0a293049c0a450fb8a5643ea6b9c0c716191d5e3b987568d931c943644d679b26359c0ed8d728e871ecc3a1414d834a45220a2c14d09460512917d1c50f2148b60a4922ba4061c72914c72306d10e6e1cd84168f2b1e5c3ca4ff18972132433c4fdb9fb63fc416d8f5ca44f1c641b342f3837a0bca37ec7970df946562959194a44b049c8c9c363232646c2911d1b30e35182e294860aa37f14a48df4adb87da143a185c5250a2e1a0456d430986121324185460b8c16062a910c5e31e71487e8c88364a43b022488a521ba22e05f290cc07d00ea009290bc6830ea14856298816d0322446406580f915ae0562388c7a70e21484e2448393092d1c2e3d9870aa42314840b68531025e137487e854306de06028fcd1cd06cd47a627991c28e471c943914ae18f721d263cb874895bf01940a54add8a5647a256dc693238e14e256ac0ef1e1d2b4e5698add15b6191456a4ad395c22b7c34091f90ed21ecc3d88ad323bb) (ReplayFast.packedGroup 6 0x119c29d52f18f0e0d8a977c08d065e04cc88a52ed8d5217aa975d2070ed12ce6094864516714ba62d181d0a5cf46cc36b4091801602423d0c4cf0f414b968d9868ca5c70a543008630a54f0284012529f88c22d12944c29501e948d62188484a2bf174c8af511ba52610aa59cc31b23412cde34286929667051c0a582d5068d2cc608e8b2f86360522596c38f0a1d2c8e3ba86c901e92c762898536961b19148f14a61817a063a4a4c1690d0a47522dec5bd0b8215b2426c5c30cf9212605f81888e9f1cb4373473b82ea03540c8449d876e132a061c0c30e7629840978b330e9e2cbc28c8b1d09ba14840b68ced0a8202ec21f817d022e1914424849d07262cb42378b3716622ce42f1928890932ccc0618b1d09ba1d3c39d8a610a4221244268541242a19144a4843f165e14643aa87530e7e1e543d48b0d16462cb41c9929f166d2c8e0618b1d09ba14842a0843f08de2cdc1448b310bc6180c317473b8e9e2cbc5999235022e14640618b1d09ba14842a08645087e1cec598846f165a2cdc26785e309361e843a984ef0f521a2239dc0c3163a13742908541087e191428c8b23093a126c1c9849f165a1cec88d840512922cdc59c80bf25131a0495787a30d112c8e59185e3166d2c8e3a987a9164548d658e8521254d1cee1f5843f163a446c4a48b37017e178c213873b08152786341875a8e9f2c7492a8b2d1666133c28d92e3022e48d4530864509361d3c3a180c3025e2c7492a8b2d09ba147c2a0846b16620ea459b843f13c233b291ad2e316662c7406184dd0a3e15042358b312412252405f851b24aa2cb41d48b37099e10fc91a92890e9d1b2e095920d0ca21b2c3db52e3963a147c9534715868e1c543d752e187de106a96fd1ed0a714b760988092a5b704cc0af52d9875a10d294fc5e3253e102296bd1ed0a754afe03c8131257d4b560448156a5a713240ad52d18a1a1062966c59107452cd61d49184963b2cd49668b1c8a4b144c266845507261492068c0d100494b3e1d1858d08314b3659990ff0ed616dc5998513099a48d2965c05903a11e5e1d487968ddb153c37652c986764b1e0438156a58b04bc8e9911915ad4b0e030831502ad4b062df856ca57f138c19d815ca57b16541d252bb825e33b258ecb351666030c8cd8b1d23922ce295cc4c902bd4ade3a4876ea56b04bc0af4b2396461a22926c13124994ace2ff842b085212b42788188a5630eb424152afa38a1d0c956c681252b17fc34c84ab085548560979214a46b045c94a49e1817648d421546ad8e921ee434b46a3a4a21a22062c5290252194435187bb0d31030e0628b37087e030c4a4846708ca2cd43568b2c818b278406284d116654aae21292a995c21a62062c0c516651d1e09380bf028e480c3a352a7869a0612591c68316454a9606b8ceca54714840c046ad8a4213642a040c5818a278459c8681023a4a643a78759238a1ab48878146a35b04748d69298a5431cd41e2529f89de1a22062c0c5166a14844f080c31292019459692550bee13642a0846f16622cdc92a8b2f0bc62ce494ec5ff0c263d4294dc04302f9031628d80c4a533146c08e9294a52f195c33e40c58a7a1dac2db80c5252b191424d4797817e1e5a949c7490db54a4608e91a08d9f1b3c0a2528f89de1a62946c4f30d2547a607091c523d243ea945c03b01214a2691a874308551d1e36c87470f2d4a1e25683c4a50b17843175283875a10da728c0c11ca14a06094831b029549c61d484268ebb16bc3ae87808da3162c2f940c38da2030c9388b2f166e115c596813d8a42446a09bc13d026d49c6368926f89b64822932d197031d498e88984968da31b440618b3524c62cda90dc5232435498e230844f165a2cc46abc08b1aad45e68e385389aaf137c2e192648f430e4c24c84090ebf1cfc3aa46ab885618b657086948a4b12642db876b0a6d11ee35587988187030c3af847316622cdc23c8b2f08f61b444f08849109a17dc2f18d571cd218b40928129024e2c74530833123a614940a087a100ee01fc07c80250e7b04340c8462d966e178c28e8b2d0752135c1f5862d1672051c2ff91790d9918b61d483eb167217fc21287450e861cf43c88409078218b28bfc5212435449609a80249e7f1a04349475f966a355c3af479b8bc618ba3afc9e1018635943b6920309aa1e6c03080f90ebe051a3cdc79b1665359626a853c8f37278426a80c30da2144c89285370ed21dac3b6876f0e8647142db92030f2a126c24c863f072235945968393165e11b42918b31166e0ea479f814707822c34301879a9e7f12bc59c85ff0d2d359626f85c322fe0f8a6abc0c516651e865978b370bee178c6ac475f824a049c6768a608a4b2cbc9378b368187030c26d9209165e1e8459b40c381862cca080c5910741030e59a80c30ebe144c4f084d50a4a14dc3b4876d238a480c931814681872cd428989e109aa14dc36880610ebe1dac2db84991aca2cbc3b4874301c204040618a608ebf1d7c36889e11092213408b81431aae01dc03f808b222e2cb49358f3ea4db0ea421552678c0610aa3afd2530ebd3cfe597839f1e7d494e26d91ef8a4215028ecc4f1084d1d7e3af8b34908f04d408a43a78b4e0742080c7690ed61d0c2db8499072235944238b2f165a148c8fb8415074e040459883e90176109a892c9e109aa))) (q (q (ReplayFast.packedGroup 6 0x3fe6158834b047e09ba429c8530bc617a442f485391ce17944294f638a464f5a344c5e30f6a46cc3444d71871e15941c6855f08e63fe26b3cd711ace07940f88f62a7bf11dc7bf53dd8d0e143a9edc0110aca007c2ab8019047e038c13480ff010e456a9ecc6450d454f5e1c5838f08353fe630784349f7711dc20a4f619ce23ab41698e7a9b27183c21e4d7b841606d243fc6030bfe21fa6b8cd931ff207647dd4d5d8a264baa3b1cd5d1af61d8c7b081e91ae14f561c5838d09c20f8a9e9c1691fa31a4c7a8c4af031509ae7a8826a9eff0e2c1c6808909c20f7a6f9cdf31c16091c6f24d7b9aba35ec7bf81d91fa14f46271848f071a195c09984caa79f0ce48ef4e5d9cc60b6c72e53cda28a0ab48ad53cb917a0e4c462479b91d6237c1c988fe8d47146c351849a868b117c3cd4343868a13cc1a152c18b764b02348c29d27951a2e34584e70d214f2e2f2862e85df148417753c989ce13cc8e053c78a5e14c49e1c0090016038a637c2370472002c9e145df8bbe15b2392c19b0e4931b66368c6ea78b069411d856500494f0e2a981b49a2747e487f4cef87b60252673cce704a6344a665c5a3039531ce2c48213007a06d2155c245055531b66368c7303d2332a636c1eb18d931be6608c6f03e233ba649c0bf19251dee2bd877aa78317241184c6d83ee31b29dfc05903914ef6297853112c629f405f8b8ea7772ddc05f895c8b2f171c2f544218842165a9dcc03b01254ede02981cca76b014c0e453b380a629662d181cc94a32964528406b81ce01240354a598a5e14c406080bd14b14ec628b8948a75f4eac37253ad839a00642b653ab8d7e02ba8eac68123a94ea61ab830ca733012c9cc53a78aa608fa9d2c20300a6169c0e653a3809607129d0c52f0a624e7e02780e2a73b14bc309539b8b9608c29ccc59b03854e5e2f6856c8c2b028430a4b1d8a7614f4272849f084d2b962668b1c94a314bc2988a51017e2b929cac5b127271d8437842a7813e09dc13dc27b054d4e462d39154a71f028402c80e285df13742a141f989c619f20f7c2df1f5107b60fc81ef03da36220fccfad03f23582176c2ef095e0bb29c6c4df09c60252058c035072a44dc05842ab813a0aaa308c5cd0b4e18428a6c0331ac51bd61e991408557172c13c82ab04f71bd4118404d809a166413d82ab229a070a9c5c5490a9a17aa9c4c09d04ea08c29c3c4dd24114e163048694986f30dc617844918914e0e16f82d51ee94e069c082df05aa3e429c0cf9d05b241fa614c45b18514dfe222844b185930a62278461185130de2218455186d4df67368edb05be3caa9bdc3d70b0e00fc1d153798b06162c33a537789a6112429b537589a614f29b9c68523b94dc609d834f032d4dbe22785ff26da1a6425084ab0a6e4adc212536d8f721eec3a491ed084a127c29b4fdd89a611849754f599bea3de412a905a9ea309cc11c4f4d807e161c1eb83a09b033d4478586271e9935ae11f82689abf1e543b74d5d9abe07ac0f081f71ab9357e6af81f103b635aa6afcf591abd35b66c081f103b635b26c0cfdd03b236029b5c03b01294da626284b708e20f729b1d36926c6379c1258dd0a6c709349b153699c263e9c12490269ef7076c0f08f7aa6cf118422a88e6a6cb240c46c844b11dd4d8e12a8f6c9f7f09146fe4dd99bb23efc1298f82a6c30b6c763535f9f0a376c1298fc0a1030b4c76d45d98bb208e27acc1e51eb13e4e79082d31da53da610581b09d373a6c7b4904504863e427b4c24704963dd274dd011200609447b44e719d363a8c7c982e31ce13a8e17082df1d453a6e8408e9b05ca3e1a9aec58f03654b2e2d392caa6b74d6c22e846714754d6e491845b12354d6628a8536a6af145422d8536a6ab035c06a8024a6a703b471853518f0a16c29a7c1a3034208829a6c60120c54cc62778424a49f0fc4012427d84ee09f477a43e782da06020c2d331249e01fe9988197032a04e41f3407780fe01dc012417b82f613fc0c2534b853a3c229a4c47702094d1e26a8538a68b1554166534381a6040a9a0c7610dcd4cfe291817ea67b113c975533b83a2088299cc4b9098e0f8a99bc65106154cd692d8346a6671d3c1ca484782e6211a998c13521f94cbe0b6817ea65b0b9c24d532b849e095474a53298b6201b435a8784a64f10c4241532587d610a28d0c11d2341449609c91248a8b147c2a2532398b2180c5ca454588f21512990c5e3263f1a0c3474b39823a2ce298ec16f07ea143a88dd11b031113d627a87aca343146c8d0474787521d1a3a8c75109354c6e3d893092633038c23980d8a62f1b8c35e531589a2447e28d8645242e4a62384c269223e09ca173c70905cd4c3e9879317262a401a98bc243049e379a98ac2491be94c3e7bc930f1ed94c4e1218251204d4c46125905aa61f09146e847b180121ec2986c0412617164c8a253098016006c0915109824e4424925530780860e923a3c0650e8d1686273853887b31a5c8e38536879b0f641e684ca8b3f16842cf84caa60b144c24d5301899a4c02981c46908294bd697a8f32a6031944975d2eb0a6d4bfe0948148a5fb043c09152fb9e5a0dcc79a52f98726126297bc6391ba92ce628d8b38a5eb3c4c16d8ed09b3f148c0c047098eae1c22380d23905e3194417887b68deb1bd43804d459b3e35140778e2aa5e7) (ReplayFast.packedGroup 6 0x1d0c07080bf031e063425691d8a9ab049c0c754d389aa51ca8e6d1cd0a790c4e25c8312a9a30fbc0544b2d891e2cb2a67c4670a79533688b850ea997106c20b83ed090953267b98fc1049a376aa63c133065e4ea2a62c517231d530e888868ea9831a0ca5fc5e50d1d0a6614c829f15a52b6e2978adaa56702fc95954bd92922452a5dc7290f014a1614a834488d30fb423492d9083217f4942537782d24dda96cc3ed08d24b62a5cc06501e952de2748536a6ef02f40c652a188924a849bb54af88c252ba95bd2b726ed52d62278c04a96718245be54178a2a505a95cc4b7257152c604582af269152be2248c1a882b04f420a44799db60754772441588f2367c2868414a95b010c96654ab84aa3c22a54c4610a79529e96f8720a94b01040d854a39ab63b6c0ec8ee4a94303fc082847101c5527e07f8105017610fc213549d9abe18c2a4dc0e1236152660209350a92f0ea422083c4a92b01640e754938f62038aa44c44b0752031ca44512188da44825f0cbe108c211245f94be197c2113c5f1549188923112a47c51b0ea152362868180a917159c2f954898c06446aa43c789083540162f08df3049a094c80252678752499aa2dc51b28b5015e02d8056a80b4b943da51c18a2e4702967c517280910569678414a90b44e42f55483852203d2a40c557004951fe1f6846d0831518ea31876aa8fb1c8c1b2522b854a0d9236ed22b06d1062e36e818a966b110459a510ba21624441498922a8f71ec494554798a36478a9fec68327fa1a32a3bc29306c910ee15280bf087551d62358540a5434a843b654738a2e14e23acc3690e461d62a38c51d0d1e13bc204546f9e1e356c0f48edaa8db4af41f15465854a2e5a582c29f16090eb605d9464874b0eb423883a4852f0a5c4a1546b8a3a478aa34c355211e3ae416c8fb2a6430a949905467854a0da2a32c28701fd518e8d9868aa8c31b1407a545f85763c22a2ec6c701e94feea0c8272894b14ac1f580bf088e4fec0c484a50e5f1cbc36b545b823a1d42a2cc2431f55515e340868317bd515614989f6a8a70fac0394ae7a8a62e5c1508ae6a8a70a2c1498b04a8a31d0c216544f81160f92a26cf9720f20b6475347158e2a478aa19c55128654f762b48565071e4f721f8c38f07e22b5aa25c1710a1204cc9f890c90f4e2b5a6c9c55f071a15941c78d92a8930c44184865905a14af602292bc873b0e7c1ce9141007e161c11354478082456a7e6c28f1f9951162a985550d0d510e08782d0a88307240e5805d0cfd50fe0e6805d061950f6053823ea87706840d28268a8730d2c2fb5437a7023aaa9d3d3a722b527be4f7846f13e550d61a585f71ea550ce2ad85f0a8630104091542f896e12e4186542d8c6e1a1aa15c0bf084d50a652483931465509e7928e6902863562a12c55d0399502e10f940b044d508e0938848a8431a0c3408c00a83f0a545b4541d92420a544fb541ba0b242ec31090b2a83315542b185f093c314ac4f0541787d6110c304936d0d2d5056070818881a3163c8a240cd819a03429a8c59322b50e261c49350a8270d6c1bf5411869605eaa07d11123c5503605e8b74881717a4056840aa47b4b1491e53078c124db2958c0d319d90f861f192b107c116362c69306a4c711541c992630a6d10e621c843d075a121aa05c05303a1502622a899ca80f08ac1a45405a292500e9029346a80313cc0c653ff824e182a992c36124461a2a23dc603264a11ec31753258c064c92990c51d26424ff69118364a7f70fac05f81892526109a14dc2a105362b4a9fcc5e30d154fde0d2917ea63b05c40c050c9871a123c265508b8036124c98e4eb7a1163adc16e90c8a49b12e492653f5a15642e42028e0e822b04b408a52d3896e4b4a9f9c17107e202a26d1cdab1b4609446d253f1834e068c18753ef897a12449f6c2d1061d0e961f283df0b0e0e929f5c16f034e0b3c2b49116935b117c22d844513594fa63da8711068d01ce24485190e5d01c6038800100e54f9e34b8ae1264927860b489e0903304cc043832f02bd205e40b881900494f96917862ea7c301f403a917ea50711c4941446f89b211bc2a044b588e6150425a84b9086e14340c852f98a324be29d6c1a3275901360f0804ca34319148d053898a3a4c828d6c4d123591e7e2c1879e8f1f19143c7537f848a4e2261bcc29186d4c46227937e9d4719446b941ef85c607ba246c2d31d450eae121931082131234084438987120eaa7b4c03d1ed14a6605082368357134494c4199833206aa3b3c0350ecd4cc62ff93310d29493e1a387130e22465c3da93d288771b740c643b5887610e41da924e8f3b0fac28e879ca7b704bc0af91d324314b56342936e9a63135426888f6870715a42af85570c8e138c1c192d5258e056c2e284c90cf5340e1618e70870700441c785650ad2123c011801f0aae0b441c182410476451434388450bf24f6c9f0850f10a6340c66782db1a614f860bc9362a7b705dc9b153d7810e1712422c5650aae17cc7b147518c8a1d421c1c11707064f5c42b88450d0619149f053d78aca155c9eb85f105620d2c1c5852323ee0f9c9ed43838aca007c11f80110aae4f941a582b1070609a419a915aa7cb0bbc08b8857108a216c9f1c513099a485e322921709354f8628d868d0f5a1d5c24d84cd0d36216a9ebc565003e)) (q (ReplayFast.packedGroup 6 0x4fa44b881330b521ed43d989b28b53195c341871123660d1c8c782c105b60b5c31f830d061e3e5c8528d091a1619ec10085890b514fa616193e9247125464bf8941131a484409791d724ea26c44b889b505861a1491c87b50a2e1c448d9954f06861a3c114822b0bc2254419c91df23d642241ba826ea80f1a0ca03554f928226341a5897f12a21a0ca03822b02d20d0c49a82c32ac126ae3da87b70f7a1c443868723068626ac17651f38c120fac9b69384928325044da91f313654b7e25092dea3f3145c26a85390eea1c8ca85499989aa0c948fc9472885b12ac2164941936a25fcaa786570d06266449a816906ba493c94982c10e320d8ca858323123e531c4a0526d9ea21c624d5c27506c126664cc897e9347017c0e64999936a553c09d84db1366556c3da87b923661d249c489a30a4233b42a09255017610fc235895f133226ac300926caa9f25c44da920d0f7a1c8c8cc8970a94f145c26a94a72a9d55ae8d789b08e2b1a0c1618714aad313748f7555d9aae1da28f9c97f13621a04aae91f28b431c642d086d5238a4a36250928caacf0d4c93a5565827643f2ab1c13100f64452ab0d1d712e146f618f91bcaabf464491c555da38a556e9b9895ea39b0c9426a91cd06c5556698487b101b94a8626983a92541555e2c186768b53168c2e284df0cc216a418291590399177e24784910a0a141c2ef55559cce3ccc1718f1eaaa7161c1d143bd87fa0ef41ca508789720bfc2d44fa985b20b7476c430185fe0c02119c09d0b9208ca2d4c5a9039e017426542bf84ca0afa74ece9d1cea3ea416e8f889d3b421c74e82db1d65421e17282d9210d186e30d8596aaa31bc437d800583860014118554f863e0d8a97fc31f25fd2b7e26b8adeaa9b0d2c1f352178a36485aaa5c769238a4dca23dc5e3052611eaaa4c12f02be4f6c07c817303211b3e08e86cf035512d623984b4a5bb056c96e8156aa8f05a40c5522794c20a44913554585ea0b2aaa1d54305be0b6484155439d5e0b4c752554183b207a47eb553f9cda0b6478e553daa7a0f842434eb59f563ad416c9088aa7b137c26d848692c7258c14f82a316f9258e4b182a112b954ee310862721dd54de0059536aa730b2c8f5811102b154de05094f0aa6b13cc34755338f12456c2c483e2aa631eb48f68ae4a9030684a40915a9b1b41947f981e103be07548658d8d2a4e3eca311c62320de187c83546238c46188486f552f8c720b328aec169025606227acc5750e4a0e5439486ea9ba31c24020915d22b609bc2a984ad814208fa1e3cf591ba1050626b84ad02820f1aa66d0871f520b4c85153cd82ae057c09084bf098604c4a66456d834215b49e64b2d8a6205b459641a9858606a47c454dfa9be3412a96c12102f5355e3a191c51aad54ae340869502c2492aa94c4e30cf1549e01e81b6aa4b026c059552380a607fc04a4e739ce60b747cf419582da06527acd5231eb2093c709552384aa09446fa4dd19f4e37447ac55218cfe1272a8fc5db0471547631b94450c8d546e28a845d0a7550a6a148a3ca9733b1c85e82df1f894aa62488646a51f118ca5c4d57885610a4255928e896b034c25a84fb09fe10dc26381908ddf0cac90e418d831e063425684af09e213cc954842c8d430bec6ab40ab870e1bac37787290d421ad41ca80ab00d95466006800b04b608ec2b182d0aa2f1014895529d805215c42028f4587820e526abc1fd03912c4e16582cd002a15740e84b11867207e2587d21f24190a6e588835d163217dc2f1929d1e8a115c2228b0f1626355c15b829b1e114a7658c8b110bc62c6c4a38473253a2c4a4a3c35d1622251c58c95158bee0aec2f182a51e11544e15291f925e554464a382bb08d60a9458986130bfe3c2aa87c51b2a1b19143a884a12349542e1928362aa13057c1bf805304060732a1fd2ef15a51966184855d0cb250faa83c8832a0b04cc32b833327e1443e8e280e1221d52de5ef85ff17b950f60c7818d094652da8ecc5170a75127e8ec8769093d489619292248f3f137c3cf5305899a4c1297cc4cf25f117762ee943ca25700d489546cb8a521b2a3cbc44d0f2d107620e867caa0712ac34c540f8a2e503ca39550180c253e62e183e2a85718e432354018a2e530a949c169238a03843428fd0a2cf17fc7a845a78b4e459a530c0e12802298224fc0bf08a253e429e84e909ca127c0c692932855500605e9400a9ff46a4632547da8fa1dd28f4d1e929d553f69bd803f0746164433d510f831a063c279910ea9f7118c9ba54f988a214ec8ec8768a9ef476438c52e5a32a0d8c27992e50e353d4607091c50d2a1a5c2798f508f0f164c32345a18e321c843c391c523da168488754f58d0253ce18b91bca9e309bc8ae826894c34714070910f14c137461298dd0a9df195433e54ed8a2e13343a854eb8ed214eaa74c0230022048a2b6c0110ad9539e9608226a9cb162487a5205a40a051aa71c58b0c8d5386340868ea9274c24a49520fa41e052aa6fc49309220b3a1cdc4770735537634b84ab266149969329384a37718fc8dd52658f76031c93254d98d021a52a5ac6cd240603843b694d886431b340a542f386420bca571cae3018e2bcaa57d4b5295e3022a5ac4612969535e03194d6a9b747b48cb94d9a68e13a492552cf89aa4b3a96bd2d70f75535e190814aa3b3) (ReplayFast.packedGroup 6 0x1ac4084c6af049a36c2079c1d301e6397c357824d048e1ac469e81091b6d03ce0e9857b0d5e09342e48247033a1ac4116827f050203cc69e82c90b621e04394839507ee042473042c98c4a042408cce2b1e1655bc7824109841636c2079c57b070e012c76e877f0f021e148a9854f0d3e1ca435a93a309160ef47a2839700de01b409482c90c9a179c1fc84d1023203cc36286c70e86042421484eb071212c276ec57b0b653b262f095a49cbf16641e0802f0af63d6439285e7272936d612081b0806f00dc8b54d4d8482175a357c6b11d92090435785d71ddd1abe2f086b11d923b8ca138e5f041235341c886af1dee566c8c28db49cbf509c3588ec90482397ca3a8ef09cbf1ac47648241294a3b8c6a686b11d9209048998eef1cbe36d494e872722a606c4006913b03663bdc2aa959b05ba3ba416782e905ee3b740e2c04b0b3207940e2559bab52397aa13c5e12b393b8e2f08ee32b393da61208f19807a06c2771c6b11d9209047b44da180a2054404746b1849609546da46af848244ec986930b03a6009c022803d0d62566cad6947503f608246d08ef31cd23d04ad38f4b284e3b8c0ce809d070e1664025806f0d5e454c34f93a3020e0ba40dc8f189b43093472f8eef1de23bac76e83c1253a050c025872d0d6e01ba358c1d304823684acc8dc31b7e34f4a3a81fb041215ec6e08db31b720f042cc804b028601bc35886b70e521d841ca85e70b615696ad28dbaa2e745cc9cc53938b324e4aad6cd59049a35326bdc03d1af50afea21912902f9085e1bb8217057d56ae77682491da1461612090f50ade163c1209475005201040d881d303f646141268f4b1e82569c7718599009616cc3c087850e521ad41ca80ad00d946167798ef11dde3b7494e83c10b324612ad4c2e31dd5569e7a583c11e815696798824d1dd9568ead18db5048636c2ad1c24f048a3b22730d59d1dce36dc12082491d96163c87a8e610bf256847868563228a4d7400682dd05c63bec77e8331059d56862b18646ab3f1e0c37b559dab32566eacd8253049a3b9aacdcef3048a3c22acccdb71b86091c6da5585810e562239fcc4f0e7e28f4268911f17d91cfe0b688eb11d2138c962873f233a314cac28c4e8e7f04f46188521189e146c2678bed0d061cfc0be55978d061e3aacac4d128b52f260b48bc8a55b1b7c3de86db0e9202fc95653d38f6a1b5c34293d2909b137c32b833110991d3e3a78198a5174a2c0be5593a24a132aac8c65709c648dc8b48678a4874a4c921558989c65622ac7c2b3010e03faac6c3a9089a10aaac5d1a30d291aae30486aa88170fac205555daaba2b92216c4ef0859562619d815eab0f0a441b25585862a4742ac1cced0032007c06e5581a9fa106aabfc48f27b94f6e32b830ea49f0ac41bf454789b61a6c2a35109895e3cfa833c33909c64f6a5e8c03d02ad0d7e145835e979b0e4c8334bc9864a04748844bb58a36133c3a84ba789b61502504ca09174d2a2e24484f5161928263418a092afe2f32504cbd12aee2ed45e48a8b249e2824192852102da1a0ca3cc363237e1c7425784a1240649cc0a4524faaee559a5e4d577176a1a0c0b48bd12526493c38c87a306c60b5ca3c8bc8aaff1e3c5e4557da3c61e8c3d680e123da46c425194729ef33de43b5557b89be49828f9c515088647caabcc11729d955de5e491af179a1334a39876b2366146c5868ba6aa9b148caa651df825a477aabad24d02bd55ce291816d258a05f2ab8c6090d0a1a62ab7c4310c2555b626583d102bd55ae0d381a306113d162ba8f44800b166c2e582810009448e8a986f3224615343b95561842e17129c9c1c3272616baaadc02f1a8149b6300926d23c9553e2c185f0aa23195c19984e3246e19e42c2942aa22b023488a52a582624a92a81c4cf24b9536e1699096a8e33ce430c8f3a8eab172404e80b7228608c239fc1170ea1125e28e84cf0726125c3aa87530e7e1ea4a3853138c3a1a2a92ec117291d1c560b48714a3172a6c1618a8aa14705a483cc6450e29418e05180dca0c336dc0738d4ea0bf417c831861920c13e9e89b80b681630f040584f9782da207c40e91169ecf04c402a4b1b880a02c258bcb171d952c661268f66962f3b9c1248db68a8718043048b5285372c5c14d851f1632136c2a14b1996320a6c28f84db0d3615049048b1b2a22030a7bcc5b703550a6e14d8947a35e030a14dc29b128d3db62e2865723150eae7b693130756401a7b6cf791f4e091c7b6473d825e057c9ed80f70e793a9e8518ea69f133e5c16b82e11f113e5e7cb82db20f1428e92e90a2a8eb083489e511b8752113405f911aa6b3138c19d884ca30b52ec2d95111805a4e8c8b98d629a1709847b4430186025102684c57d04aa45324dac5ff08a61a041a2879113671d0c8e295032309263626a830a92ff04cc18649718a3e51d24afc5510b462506323867a923f25048d7898c8e0344449ac45a992fe25044c68701065a26cc48f89b512be4dcc3da85a90e22553a4a8c68502d2493a48fc701123e25fa49ac1692381247e4d9895f128226344da956b123e25044c693730f76475ca6d89348e031c044b8893512a2257a4b8c97112fe05a44bf89b513631a149f4470192e2247c094831b12fe0b0c38089b48b5325fc4a889350d0605a44a0898d09c646bc4da89b10a2e)))) (q (q (ReplayFast.packedGroup 6 0x52c1e2857506521d72476d23911162822460c4851ca1222e34285ff0d291a4e32486570d262252432c2c320f5123624688f28ffb195c432448d91da1a0424695950ff91236477888b11e61234a7a88c091df2c44477852d27a12c4647988ed16171a043c749dfaa120c424eece711ec20b5416c8f9e90cb14b426d90c8891b219444588ed0ad2155c3238645091a53a465d93d0891b2194445848d23361ff24adc2132a4d12362ab85690c8e23b43228011023a123473d941122891236432888b065a23b432285570ad2191c08e8ead00460b44246487581ba33b2432c865235e23ba432c8f3239223b242fc6570a6204ec864485d822e466a428c3390705213e26992489087373c6f2824b1c1520fe60e860316fd1c5e130913a8ae71c5c37d40378ae60f0401b483187520e4c3ce47e38b2650aa3a8c20f26a10dae2e4937e83931d4428b834f039228245b98b9b241a1ed48d98b0d172507263a8836b069e07245b0895908ce2d9c2a3c5172a622c320e4c7510a2e0dac0e4895b16ea2dbc2338681260107261b587510392151c0978ced0a2e1a0c27193cf0672045c090811f256a53b40278b9510ee21d401293e901aa13c496a8b8a8a8f145c4fd89eb12221a14328846725d613344fa41c98ea2151c0e48b748a8f1d4426a86831dc6151a3a8d1af0ea2146c5c84751a35e2e645cb834f16d2194479f87b523662dc4a60829b2a9a4e245c4473d82522cba2a7c51b0a9d1cc60748d3c8ac355640be42c9859205f2213c3a907260faca4b8731084d153e8d18b0c8853191498243bda8e6128479f436b877a46bc5cc8b71069e2da4771836b077a46bc4fb43bd86d60ef428b842913d627ec90687b523662c344fa442988522dd434184d50a8f516c5ca4429877a48343da85b703563b8c5b743bd86d60d3c4f484d516d62d84342945b16cd0dae097836b06724f3c1c192c486d721a41a78865034e04bc777833909c620c41b5842902be03e4676436b825e48742a383bd06d621e443d8b83171a1104ab98b8886d7151c097836a8a8f04bc95843bd887e151a1b5d21d06d62e042308b8e86d74874224844f17090bce9a2915a83bb1334975407f80fe077458586830536145c4ee84d5162a44743a841c989aa4cda03fc54f15a60ba40de81c900fe3b820e4cad303ba0bcc18c81c885e7277c595812905e61c343db920c8393158456981bd05d207241b58fe906ea3f345af436b85d20dac1de41c9a23207222b0cad3037a48e43db870d05860bb22a7cad303ba21843f18129108648e43db870d05e620fa0eec12f0a620ce427181dd0aa215742af85610caa419c24986470b3e19ea0eec12f05d20ce4271815f276a48749e78ad30a9e31cc0ee85c48a9f04bc174833909c6057c9da807d243a4f3c56981b110a207762ab85592a921cf42a381dd109e153c5ae4851825e0ce490e93cf09c60ba48f58b110d36213c5ae886110c62cac2a795490851213e097921d0ca21a04427885b10be3d64428484f825e487432892c50d02216442e884f1eb3145c7ee4b1186722c447a2c6770ca6191a778c21d25d2089a777c12f2b093ba61498dc09dc748e43db870d0ca2397a76ec7b90e922cd2764c12900ca135c18f86dd029539fe192922687c301841f04e618f6e1c3472fc1290586476a195c32b25b536fe2298792968b47143a185ff08a653725a1c08d2b112cf67c98f14967711142f1868129c217fc592c9b30f4513d627a9388929704bc1a981928f2717fc95680bf03191366148829a823304645a191af018604643c9894b054a136459d851f0a66136c2a0846b1b7e2cf2531c6811b811e4e08c84d924de2cea26cc119235e030c29985e309b22d1453184b5167a111414d8603052618bc3c991b327122c925a2c4d90232178c28e8b4524a611cc59e91670f46538226cc1190bc60fdc2fb91af0186252c152945e823304648d784d89b7f0a6c30982bb1b7e3c2a26cc13d24aa17dc72f894d018614cc26c82930535397e92a813d0a4211bc72f95150185397e5a380c3054a2d343408e2b8bfe370690f869489b3178ca2f4119a35e13642998521027a11bc2a0843f16a62554061829b05762d7c2a180c1052204626dfc41f0a86180c5af4db3864a46225e4c4d723fd1b3e0d181a1043d1ac68ac95208d5f0c3c10393b28937146c24d41e7a2620c3a0eec1dd209e3f8c0ea8f9a83bb079c7be81dd1ebd079e0eb81e71f9d1a7e08b817a8cb7157432d864d85a20c322a7d29f16bd13ae0178f4485cf191408e81ab06360b9a258c3250d9d126e267849a891716dc982442985860c6483e43f988ee10621dec2c31fb20b348f585fb0c7239fc7ad82e51fd90e7e01d81228593010c1cf420b89aa04a4a6b407f83964efc0e4855f001201fa084c4d1179103ce12085e101e64d8c1a686b101e617849b186af048e082c76540f381e61abc1268d4d1b7d03ce358810901e61abc1268dc10d5e09342f0824128ea5662079cec90d5e093412386b101e60f046d88db71a1634f2079c6af049a091c6db80f31d920b24357438983ca397a164c24d048236f41b682b684170dec76d40f38d5e093435880f3005e36c4164824d041634f2164c24d048e36da079c6b10d5e091c12680f31b6e36c42cc838881e71abc12682471b6e03cc357824d05920e260fd8db28593) (q (ReplayFast.packedGroup 6 0x6a41bb88450bf23a6a3f2c0110046048ca0847e18c8e19364ee8e7105ae0b6c739449f84fa0c2c468441387160e3c2918fba84fb036c039830b091a1a1413e88c90fea1354209881f093e2214328881f1192123400880191f2e193445e8515267a2332326c531091e148c9ee456d86a643f224fc8c90d0a04ec42f84df11720ea42248ced01761aac437441381b60c2c13e87f500e624d4464427d84fa127c209881523ae219a209cee30825127e209827d00e624d443d441384fa036c3f4427d81b601cc24685650abe182430b856d093e200c13e84130176193442f84df0ffe1fdc224955c8c9b18242b480230abe006416787ed03a2193411587e505621f841618fde8fc306f413a87e1208e0cdc17590548c9b159400f823f1021104e2b2801f047e15a4011855f00324dc416787ed03a2104c32688118586404a326c22b04fe09dc3f282b11fa5104e7258e3d082638dc1b882751c8109f62af85650c2e007c246801901c609f224fc55f0aca185c00f848d00e6006424f80e30c12127c13ec565003e08fc77a8e2f0456031c13e881105623c2a24fc609093e0d3c79d449f8d0a127c44884d528b62232306c517161a22322b6c60d0ada1f12306c0730faa036c49a87c28adb475c06d87c3091a1f2c24fc6511cc255c2209ce431c8e0bac71b40db8c9a0ce4011856901b60ba416784e3002215942ab8413069645143238687093e1efc681449f804615a417482cf098219e41b782c319f5104e32680db0826127c19c80230ad20ba4167856d12b614422b6c5650abe193406d849f0672008c2b482e9059e138c2ab92b50a2215b4a0945119f12533224fc5690aae191a209c64d067215a42718557082613244a044138aca19342af851101b618341c583390ad20ba42718073091a00441c7838d0aae00649e7815f2b060d6c34386470cf613043df837f093e10fc1ee8093132e0ab429185f30825127e24f887f217d1efe1c7848f0f2705dc8a7449f8fae240c24f882a8c9b036c28880730616123446487d108a223443428651118a13346ae4605a5ae48e206dc51109c60c2c246801f003218143e8888527a2217c40f80db1925181628884e300e612342b2801f0abe0064302864d0f264f4442f80db047e185c3ef84850f7e4d942248451089e26723efc08d0b864f523dfcd29192e337c43f828327791e4e19c848d00221594011801f0abe006444887cb08a2282424f8817025e0724306911501ba21fc460464d891a01cc28886050c9a22443e58451067200442b28023003e157c00c8a09093e205c09788950c1a44542ff84851e8d193619c8569004604cc32b864c8c0b14442718073091a181448187d51122114c42f89070f26208a302c3390a22138c24680110046007c00c86050f7e282441a87cb08a60a8c24f8817025e4ad40cb889500c202ec2ff8d5728c11efe19c85650ad2157c2ab81330cae4eb41884605891a00442b28023003e157c00c860514121f2c229849f102e072430680dd10fe1b6e0608e2e8c0b0ce42b480230abe00640998657039a4fb2288c0730616123442888c90a2222f49ef88b90892151c462451191922314221854680e70c2c24685650abe155c296807327a246bc28887d1270e22f446685f10bc61b54468860d06aa17fc86645118a221a0c29693d1110a02fc8ae88cd08a61812039c30b00e646bc288c6d5103d01ce185848d0a2246bc03946938bfe20c2039c52702d20fac3fa80730dae0262039c68300e62312252c127094914460b4830b091a144405f91af0fea233409384530d062124302c32911a1144628884db235e48243e84511a35e22f2194c6df0f7a1b6c3a4929486170ca434986050616123428884db02d21efc3fc8807087648243e147bf8a3a201c59d880e8a230ca43498605091a14440b4852d27a2223450488950a3610ec59d87cb270e2222288c3290d2618140b4848d0f7e144456e890a8a2305a421d87df0a22247a3efd387136223aa3dfc68302d2149c1f587bf00e61b5c87d47bf8a3a23fc59d88fa86530ca448183290616200c349860502d21efc448812b062e46523dfc35d091a15942b480230abe4f441998657120e18342ff82d11a2e531c191883a8ebb191456c469386520c2c34988030dab14c4247852102da4f72349c53127a20d74ab34605891a0ca4411830b0fbe20ac29693d106ba15942af882f0c1a0d542ff8f3a8a23146c83c432986521a0c28b860502d20f1636a851106c6128ca3987690ed61c3c1e246058d061e3c41045118a2e1a0c0b4919523621b5c38883c5a3660d1c1c2c2d723c50ca6185848d0aca15a434186870652203c59685230ff247cc3f443298a2e1a0c29884e3025e432419487690ed647148d9869324722c3447f4329a1fe14c49e8888d29ea23fa185c30b262a4894410430b8ad21594343848d165a144429085230616241c47f88eb294e225442f84df11be1e6c8e8852502864a82185c48d0ad215943438b2d0a42148c341830b11ee23948de889110be137c46c83a90726110443d8683091a0e2c2b2801f0abe18243558617047e298c13b9030861715a42b28687165a148469885230d0651cc1858769095e193c32591c50d2a4e14445860511da1dd439183630eda480c39a838510be137c3df887110e60ca40a1852510ed0ca61d48449109e) (ReplayFast.packedGroup 6 0x325e25c8c971fe132ee16f8f8a8ddf04cc3774cb784060af264bc5850cf9324e90c815898e301040db4c6b8e1e1c625a3c5e3168d30be3428363237e4b7c3904c2d96b22d3c2ff8b5a97c3097c3bb4b8f971e07ac0f48c70971f31ac0fb8cc8970b45dc9e0454d8a9a4dfa5c1d14301652e069d586f896d709e49cd4b6789221e1a597c72d0d8202e258bc4bf0966057a589c211036d2c462bb81db0b3216c2586c0fd04d9160e2c185c495c3124c56ec153073d2b6628484f90305277607d82bc935f124424982d0933b416c6fa824d200d25368028df3048a407a43ed00520a521ee43d824f04a609147b8487b90f6375c1218dea90f7091c1288dc890ef093c1298ccc90e70b84a6d48718b164542437c4d10d451aee3bf878122a61aec93f8001016d21ae2c592a890cf15442a9860e9083118c2338c2e9067133c90944338866117c22d899a886726542338c2c87fb0ff470d90d5080243621ffc52f097610cc28743fd87fa43841ff8e2287fb0ff42028e1c83df3a9c0f78e7505c23aca00dc0150036036240ad4cb090d1f1e2e582810f8d1fa632b83588f8f4e648a5823086070c0c58946d58daa0a44a3246d592c20a4c4db4691ab462c5a105c20b09e722c4185c019003e22d436a80d88417082c43e887b00e60e3c1c6830b102a034c8fe843710e210fc236937509e621ca185c20b00e60e2c18591f710e50c2e43e887b04160c2c438846126ea13ce3b591b3271221aa185c51700e60e2c1c7847125063dfc05d87e9024e4d1c3b480e123ee062443984f30bc65002105c87d061621bc3ef887d10f61f1c1058871110a1dbc3ca87750d92119c34880bb0392553493a88410fd20a74947469190fa01cc1c7838d087a17f434888768fbf007c00c80d91169082e43e8073003e006410580d9221a0c2e4198872841721f43e3820b053a2104437887b06161f7a419c5e312991f7ea8d954d10e50c2e43e87c704160a8c419887b07160e343b6920309be170c3ef885f07c61fa44338061061521deaa6884084171f1c437887d003e006443b820b01b121de43d87c710fa01cc88688732a361dbc3ca88768417137c43d846707160e340e491d7032a49d443380bb0fd243e43b6877524061b2410580f52a0220ca4cbc1c924e921de039838f071a10f488685fd068a21ca437c86b10f61f1c43e8467132e21bc572887690df137c4a0886f0f8e21f41c5838d003e00643ba87230d92267405d80d901ea217c030886707c60c742e18832933b1dac8d9887d00e644349c48872932f21ec4a0887d10e222143ba872306ca21ba4a6c7c710f6119c28b894d0ed646cc43d8517263e21aa4a6c53b10f525064a088cd10de0a543e84941928221f414887d692830a4c15287c6923f0f041cb48f392aa178c4a648458992421a28fc039108901ae014806a88171474205444d89ae113220ac51f0829036e28a80da911b124c44648518b02214241ec247107923be12e915e91db09942fb48eb85ea0b3246fc0612ab5230601e9522916b364c03948b19ae201ca3a8c03d0ea1071eab581c6913b140ca25489b88a64aca446c4bf27dd1e8628c87a09113146c586488589a652a243fc4d52291214601c8398909f1a64570958c8d8f19542d181f88d8b1b1436380e10ede50f2422c5812666066241ec277013e4f0241dc0eb262e3422075c033080203ac0594113822644ba41ac25104a636c2418c2d905ba3f12417cf9d04a6373a410c5310a1e12fc0c9481b8aa65682407d3611cf9110e22189ae8fff4d6c4908a4b08be28e23fecda91b5a0b5c6d3440b888e102a3f8cd810fe218743108f4a8fe33c2430c8f068e8f138404281588c2f040c67780fe892b0ce427192b4889b11343a34413a1e6104c86d448d8c121a5a209c4951d8901ce3ff80731036203c03988b50fe2104c30b848d0d021ff4092926510f91fc6209848d00e6185c29693d10bfe2084a9587f09043104c290852d091e058c9ee461780e6185c435475d8a361d7230bc0190abe074400f87ff01c60d742468565018e0d4411f8e351c760a0430b8e4a903f114c956480f882646bc03988988827104c03988a88fff104c03986d51151104e20980731169104e209880f091a01cc22187ff0c1221aa408cd5729d5203e039889c8fff1a0428a83eb26da26cc34c8769094214da3f6c4df07c51f368e591d88827123403984130f9a22c422891d90ed22d1445a441380e6104c44d8be126ea1da48e2874300e61234209889b075222c499888b48fcb16b491844f58d06149c1f584f48c1b3f047118249207518168d194e0893f09146e3432d82d25222185c4d5250106a68eb957681b713349314073891a0c2c03980db03520cb424f80db00e6200c18588c90c0a475c77188908c0b036c03988030d0a1234411812724ca21ea24fc4510a2e252424f927d0c0a1dac8d9860d0a8e2082306c5470c1a475c462449f8a8e1ffa196c80f120e114428b927d0ed616dc0d588fe84fb05a4a1141a984fa1f6c24f827d01b601cc407890703520cb43f2834b2a9a367c417816323811f962b2801f0aae17c47fc432d8ad21594343855710c621142fc88eb0bd2218c2b2801f047600442b480230aae0b448a293811cd232dc3df9362835300442b285690046007c2ab832d066e0b3c44a883d22b60b0c3f2823b10c6))) (q (q (ReplayFast.packedGroup 6 0x3b5e8da94729dab0a4453e4ec58a120642759c4a329353ac607e84169afb35f40f28fd482832f2423281409d5f11245184ead89be19d2754c0d322411f9622587e48c630a4c22d863094e714945394ea788b618ba74fca09063e490497f40d78e76035c0124e9b8182563265cccb909950d161a280c49d2b12bc56f4e8b8e3a1ce625792468da71f9403486d30e71022627080890749115622d845518753a1e098815e999b46e45e54c6ba3464dca5c5cccd18d6315c3008b8a999b4c8c6324c6b8c1217fc5c94c4f807a09a2241cc570ca2505a21cc43909053136300928498973114796484f8bfe213a622cf3506ea3bfa615c5170d0633325f3c2c317ce0d82607d51306c613a42738be68c174a4c3b494cf094612843054be798d60d1a5dfc3330cae54a25c3c03f08352ade62692f291ff23fc47e8024946f02249eb48e381de3bf2470d1c723b11df606392668c8716242c9867a892b10f403941678c861df20b2d54b21f103160b38165156e303c51b8c4f23ae2efc32880c51896145c5c385a9241a4aec4cb812f17ce1a1447188e1092a46ac0278ad727d21cec2788c4508a24c1a5c3c12f189e2f9c34280c51896238c4708c2b247a4ac45c392ea981f313c5f38165156e475c743416597ce313c06293b1189503160b28ab7189e0314607921123ae28dc5df8ee317cd031662781650189059e0b38c0e9d0f3b8c5df416582ca46bc6074c4d854a51f20b3c167189d30ae47188e109a61354615923d146d2e1ea488c2a8b8f0c941b4416782ca03160628ab682cb31346278b870526490c5f340c5970e3a1c06285a88057049c340950b0c82190c19287190e361c748df919501c23d448d992030942193c0b2816729aa538490791490b8e012401586a689db1c8ca3b40c589da0312743c2910d023704276c6011899031647188e129b21eec8f680c5189613b4a398a3709a648f461540c591c623840628a3709ba4854ab440c5896a311409e8c2b075253643dc87490d02135c062843f24a513b6a6c87bb23da534a062c425085613b405d80c519da04ec5df42ff85fe1ac23d2c68123861e943da4e85818e1aaa428d2ab09da03123f2c4d700d21f921ffc05b0976143c1ff90628e9f1d3c4284d85849a36124e9ce85064a0c5c4e94e8595d60c6c4ea4e7d862e39ee7548f9905b241ea6c0ce9120ae0b7482048439b02407c42182491f39373600780170662541404a48739cf6373412888729cf70b4c16b8dd89b4f369c8418f9505c242726e6cdcd1eea094c7c84335866a4b1a736cf5705ca39b26d3cda71f420b6c85e4e13809616649944de79fe609d48174833a052516482e4435871a0e3c21a80728a33146441945278a4e514a4cec99d1bce39ec1228e129cf7409c6f3c253048e379a23cc4791e1d370e8208f8704a241fa6dbc0f31e492c66a248311021e4b4a41acb19106a3b5c1278dc296333b2ca558db690f721ec58c4c73807a31cc98586769ce709147478e9705ae3a42721c253200537b66f68e8720420b748074ded9bda3a2c16a90149bdb0b8c16b8e849bc30b5c6d5d00b1bda094c81c4da59b4a09141268e949b4b36941238daa9b9743d42aa94429b5308e411b8553228d25367219519228921f64a6887c9a13090c1278dee99bf39cc7c245cd8b9a460258ccda919be095458c4cdf9b96092c6f04b85813a2e146844ccfaa86337c73e4cc1999e094c6604e77811a170c1134e758d0a05a499a809885bf39d416f8e9105b2410216fc2df05a63a3a73acf77270639ba739d00d049237ea738d07304aa37ea733cddb1f0a09147b94e6184a63392417c82f1eed39461298f9c9c8f52e472382e105c639f2723ceaf05ca3e82721c5530aaa49e411d4cbb9c8632ec74f4e4385a60b5473b4e418aa608e271ec3eb0f4138ee143935f04a2093c7114df187020dfa3e6c4670f992c8e2338b2321f118ce23386329bd318046f4438187020db46f88df7855a37da717c2ef024537de71d8df7241644c47174df79bee38ee78f8f1305a60b5c16a8f331da252647334e378ab215ac3234e358aba4582717cf1f1da20b7c7334e1d8a1a13fca434e159daa3c8c1698f169bef37d4aaa912f001a4d426fac041288615548ad438187020dec7964df3a13e3e8c6f982e105be43048988eb09be7427c7d182d321090e066f8834b070137c61be83771e6937ae3008ea31bd348bc1a2407d80fa055a376c0c10d5515e62bc86ec9baf0b34a97863b2a51374e28b94be9b9304bc0ac4db18ed2546a6d6c1c924b136a643d8f81201209246fb43bd86ca1c6439091c523da0ef2432c31710c9369e16982d71f8920ee12a883a8b8317048814d939b26369c7b7824d1ba5369e12a824b1bd1364e70a8faf049240aa6c0c843049a09547b54d719ae2360482482d31f05360617082d71ee935ee6f882d71bf135c682b8f7705b641021afc32306bd357631c88ea8b2f18642cb4d578af600d41ca4d3d886212022c7c58f04c635ec2078263227e44cc10683e49a6315dc0f88d628b97172c14082308f8f02740ec82490f8d34a695486749a2f03cc6e18ef304923b5a17ec2fd099524f657484671279340e100939099f7163c13390f48a233ecc169908e83df07bca21851099df54144474cdf9f420b547ca470188b61c049c44ccda98614da664c2c3211d) (ReplayFast.packedGroup 6 0x1236290816d0d021234885832528f1123629083650e321c6c38e91c52366480c79f84af09421234444817d022e291c1929232891b28644c18b73064a2b7c2468be308de2fca0c5c18b21063b54912910aa107286454d88ab115e2dee5bd84e91ec1062e340818b2486273caca8ac88317286454d88ab115e062a83dc453255d41e61ab8f38a0cf09041a6506380ca3562830c1272a8d41764e18a191b7e284a82dc0bb29a940ae340950ca04f46cc4444ff9ab2a16a26c2c5a9262a26126bbc51d018934fe69f8d851aed150629090fd097215027b6ca610e32561a0c5c12706ca062c38d84e9236600ac8c74c3788023fe2033c06715f900b604e802c8b2f10042cb4c29888626da41dc02f1075110661b8c3f18a2110462d411182220b2a22bcc2908ad368601e915a886f0e341c784368123004c0484a59801a0b2a2b9c58b2aad0806ad58dba80bf00ec815405d8402162466585a314b2017c02e42838ae60a0a153c0ed054d015602880548ccb00f49a840938cca19cc6d092570125142e025902689fb13f428544ff89fe4b4202ec05d1ed94096291947e812f137c04b4feb8b12455a219c46508653e9600489a69c93054c0fc427f9c923fac13f90249c23138c19e45af8b3215dc2d793412299258e8628fa504aa384204dc09b01ce02c24a2c4051f4d0a462cc85ae851b004c005809485170a441458963051a2642148c94505222be282bc24104712ece5d98b39183d41562989592a09f449467650478ad2191a09bc065187d02e61989296816b04dc1874003816a000c05c50318cae0cf2817cc211672289a815c7b1011d409e014806c8127024c04b84e31ecd001637980049623282418d8a268b03160401c839529762c421d0c3b907413ebe1248faea0433ebc98b8198a02b3ebc98b914c9f5f00cc8b6478b813a3ebc05b45978ae2165c7fc878b00061afc05a404d81d20132809c5c904ea4bb4aa8500f82a64daa805c1fd272100b601693af1a6140262bd8b1a932b2654420c45d1081269e2a881cc8887110c4d3500784ea16642d887612aa140162d1820122a93e9e01a8fa707292cbe01a8253080a2cbc6ab5003848203424cac99508b6502227dc4fb29193fe605c91390c3502c62b8840501613ba612085f6932b269c230899485170d741454ed59daa3ba214bc299052e254a7f6c599170936ce2688db29fc714745bdc02b231e488ca85431f863e04a48d04ae795ce2bdc612828f16f51aae25586aa986b176c2564457a62230d422b8c4698bb115c4d24b8d98ba18045c64c5d98ba180c5cc40c181824eec05e80c7131503064978aa3018229c27efcabd15960e4c5594fdd82d213d27ecd38925ce02627ead59501893f4e9bc91509f9f1474a704fcd8bc62a827ddcaab126201944e3472f82d21cba7d7d14316d53e7e313857127253c362aa91869def176c3434dc59dee3c341228dc49f3b03cc73445278d0a149c3da888a9793019426b873524062f22768c24f1da13b167988ec51da13e6612082ba9f2f1a04aca4f7f83be3d925c6c5ff171939461278e509e3342947bf909e83633c640d8804102ad1b1e363959083a3257c0e84f938c8643d22f4c5e50bd2304a7c8d1b917fd3e2e97d8f1e9f13512432d81cc8d5f4a4c5e9432b867204cc32b832b2a221abc91b4f878f46471444dc7b312b9212632285188d5b207c2ff8849113612bc3564b779f0e18042ff8b769f0f52cc60d4f83a96e2f5a135c5f104d52f269438bc890a3135c32885ff075221427c0c609088e03049f3437386e63dfe1ba904c9efb19146104f778bc6287a774c929052624e26b9c07301a622d25cdc2451b752ba61d1841a85230a4457449db92ca26ec1488b9a85170a2c4b1447b852649146b9406780ca019c4ed4445888a11ea59dc51d16752e160ec911082ab054c0aa43b5886a0ed22cbc5710b2d247e1258b84907715d448f461f813620ea075c25501d50a0e30f8282908b12fc4224d31805a34c26abc4051aad325e2648c968d43016435040ab805202aa6c6c4e12ad9257e2ae895e913b3ba4a7343298d0a0ca2210c1d31b1905560aa889c81d7026c0754283850610826a2c52d24aa25c435847319a8a418407687309dab0a9476a4d4781d2351a246c0c10c120a44ac3848d1b821c6425584ef28a13a6e3048e9a9eeb211c6494f5fa56e0fac7af4c93825e474c6494f71854a490a24ac38d071e12527b7cadb0ba93dae32d93b692cb0a944b24f61824e0c948ca4f5f888249c27add4f514113d6616094c69ea30a941488b929c570a947154b05854a2c127a5d1cf2a353d1e1928f33a37e0d8c25784a124593b763048edd270910de21b80729d4f178c7534d6b8bda35aa791c4730a81109e2678441084d3b1612a8dba8c0f04bc298873b01ae3b14012448da43e1232216c609091a10b49c243bd85220ef22bcc6070af125fe32b897e9e2f268c1874f139d464644a3b4ef180763bc22d2c5a50ba93c2e25092069e0f04c403a815e9d8b3b147b349a3899619fc4d149658526259277ad58713f13bceaaf831c9ddf2f942928bec8d8719e48b4867c81931b0c0644ee98346068410e430d8cae04cc199951106193b8630086811dd11c7ea2e871e94a717bc9cb477d88961df236ec31f0dba4bfa24ec70f068504b6191831714a5005600a812d0939)) (q (ReplayFast.packedGroup 6 0x1c2c38787430e0e46cc1768343084a1de4347859b0b9617243208166828b0c9415294670e321c743859203028a01945f28bbb1cbe128436e43ff89b625c40b683fe80cf0cb414f814b0a42019c23784f5124a28f45218a490bc61a2c50582a50fc91a2e0b6813b032202ec51544f5864a3614a33871b0b6e46cc0d58bfb27120312033d17b065a05b414f814b0a42019c27a851d0bc61d144768267283205f4a2181170d16282c5198a4914360c5c267864526591a2e1928d8528ce0a9438d8ecb1df646cc16d868a80cf0cb40b6852105922e9c24084db053e052c296813b0cae06444b2842f0996019c51e94290e8a23b46454067864a36146348caf00c60cc40334a2b888a27ea509c13b27e2035c0c847458bc61d144f8c6450f3a49449fc479d8c8a06ac28c8a328e8b29242d49063187913d651e80c5063e2f0a196c29f02960d7419684dd2ad2441c3a2813d270e11cca9c835509ea2af45628ab31fbe1e7227ac4f50912146c32289f127f21eb43ab851918723f745f249f197861c545f644f597f603145e58c5902d214741618cf709e91d365aa80c708891d161969569087e0d7488384dd053e052c3a689712a720d543698a9d151a2b2c43282c30c8a19a484646d38da6146c3228745054a4ff41b294f717e91d36883874d12762af45468acb054a178c3f2c3170f2f1914992474d894e14742f186d30c8a1a2c3d7872324561d164ba871513091b4e6668bfa894f2fb48dc8bc2865b1e5c09e829f0296148426d8ba7241211cc36989d1147a28cc521851d143605a427a84a7065a27ea369c35d0a422e9c239843f09b6482409e829f02960d344be86d3153a2acc562938907520fac3d187ad0e861cdca4f87e5055e297a369c5e30a3a0c94912812717ca2fd426b83a907d61b4c57882af293e03fc3a2874d017646cc36f953503111e761d4879d0c0629fa4f7c1ab0b511e5e26d829f029627bc4b8879713a224945218a1b02d210ea3cbc4db12e2495419283630e321c7407087430e6a480c3cb893b244a26123cbc3250f2e2acc562806509ae1f946a8928114be0cc45464797a44a049c5fa879717c927be14f814b12f2249451e9321143525e619283630e3616dc0d5897892fb2af49128bec92f32b2c9128bfa853f052c4bc84dd2ad2441c485890918ca19144be8ad1025e4ad493a92bb242a5624334867113762c248b7829f20da4efc6be497da20e28248dc8c0092f704ec1a94979829624ae52794212b2a319248eca4f15a2489460048518a4212a62358ba68317178c7e7414b89b61a04290818b029605b45d3891d09524824239817d022e2dcc5c580c510a21a5248ec35d113f49d48838352895314840a58ba7087e062c26d84a908de25c448e889f2642246634080c52b2a222463589f0913f1a042d495950c8a246444f891a923b1a0448e8c3b1faa284248ecff9122921462f18bf30f6912a62908ba7087e05b425483ff82760ffc0c8484993de28d42adcc6b27110ffe290856080b7016c1ff83b70ab6157434344a99092214490686511dc60c5c4d887b70f7a1c34391910506c212a4152891c90a305b4340852102fa045c5b985a91c563d1c50148498d02212490683170f7a1c8c1b082a5122a25f44288b3b12f249544bd48499dc22d820a5c18b06ba136c0a59569220e54e41aa892b270e04f423989f3109247d4515484994264e2459d87ad178a2ee43ab884894272ef4062854f111527ce4f9875d17de2cec06249f3973e2cec5d0492b86ba052c883835509b654e4ab4843f031614841d689f3125628ac5448a131112191423789710f5a2a0c54287570a3128ae779875d10ca0cec52d4a13950e2a245a287a3111124ae2d4875d125527ce540875d152d0eb6290842b08de25c41d691f51ee227262d4896b12da25be322889f8bc6125a1d6c3ad054a3c04a7a88ed24422e7a215c42b23ea227c7b8896e913f222c6df87b5204e16a2215c3ad1b7e53d45d043ad8b521d744b3414b8316136c0a5813d23de4824239843f0056227c4508325075a4e2459d87a3238a4dcc53b43ad956a2aac2ff888b07521ee43de87490e4610ac1d683609143272459d89c6913f1a04912889f27122cec3d191c526e627ca44fca3514560ea474289f080570da40158a9516762a4a1b4ca13167628420a5c4db0a420da42378971113e22843408933064a0d8c8df871b0e3a12bc25091b32406052c9c48fba9267243499089c6914348949e9924323660a949c4891a913f227c49689c315222a4c15280650bc6353c4768d58913f1a0434683251ec23ccc34cc16324e51a3648a8c3b14210da61b4902b0d0241741928363237e1c6438d871d095e47148d9920311164e244998ab515be495455643698d02315c192802b125a2a541528b3b0bfe0da454987190e3a49548e2920315223a5434c402b8d02542c7b087190e3613a48b391b30d1a228444f802aa0bb243471589c8a05748947f1d10b2485315e82e8914987748ac2f1871b17e746cc7e7418b86ba062c8838a092ace22be3ae8bf923ea2b220c5c4db0a42062c09e91ef241211cc457816d02fa045c3408be396e603145c98c3b1dba315a457c13d0d0222ac457922515622aec5618edd14f922be3408a311476290476e89f89157286454d88ab115e3f8c5f5418b891a062a5b9c51b2055) (ReplayFast.packedGroup 6 0x13c618a84e5a5b60d5440482651e723f34226c5e3182a102e5ea91f5175904e603391af018602fc29085e90bee04e44c88c13184e1a047e787a30f5a47143a091c30816282460d910708de289c8318c08827302fc8d78067027210964c989891f0e062a09cd1af00ce02fc2fb80c30bd204e21ffc7a5175509f60628707176107462ff8b25031502fe8d78521005a0c54033925509b625c4039870b017e264460d81d109520ffc58841d19812309c5ee8aa703a2289c22682d51ce902fe26d89710a422e9c21f9255062a02fc25483ff0ef2515c13e87e506362eac1d489690dda2d8a13eca0d143a28844ff83a90bfe19444d884f1255502fe05f892f12ee264c4c3898b28ae05a444583a90bfe1ed43dc871123661d241a3842505ae13948c740bf80e6074414f80bf04fa2a8c5eb8c05252639d4093869980ca135c36682d5028d09f6a2b827d153e0ea43768a7084fb207c13e8bd30d5a1a642264221a8ae088434a87bb232e2034551809917ad20360b58aa504fa2f620e8c31502ae4ae40af92db024204c4404826104ca0744aa9841b07de55d44679507103a07b68fa889683a30d5418a81ed0e8a074411147798ef228a23f2c31b175d1de618d8bb6817f245c5148a0d0d0a02fa36ec3a91d0a27e2320d293143e1e8c0c546218f46471425ad37313d912a626e92b482730aec9a540e78d0a3b72016c13900ce46bc0168c27113e039c513444598423df428d8f97231e289c3d1910706434714147d20d141104e603391af005a309c553868109b604e409e91ef181210fc2398c1b0752059e7428b7c827300b403391af154e26446138bdd0dba47d450483330662289c57c812727fe018c94984a10641039e7cb8c20805b00b409c91af0a422e9c0b3867100ce039c07d8ced257604ec19e82af0699039e25a8329096a03fc30980cb02da14840be926f223222c41a6889f051e0cc422280e7008250cc99d428f8a4214b419e86412aca0bec6b38041288e0a3c09140e78a420cc407381ad088b0cc49a78353224a43f2110c5ff088904e60b3802d0ce246bc033834d113e04e41338265053a0884406956484430d4c3f8413980ce46bc0b3802d113e088409c8331057904e61a990fd02720654290816d02fa4c2406e8f390952178c7bb849782d60312110c167005a19c42908ba7044204ec3f28cec844346bc0b3802d0ce214845d383530fca0652073c16d04da0d4c2ee8195186a2082034cfa91e360b9476640578c8a125a016d1af0a422e9c21f80e702ce19c426d80670a5a1c2c0168333066201a4130829d08e6184c110805686532ddc41f422186ae0a7c5bb897a80af295c571805680d346bc0b3802d06620ccc3858521174e10fc07386710cc6136c033852d053a04f423980ff0176015c03482670ec60bec17f8b8f19d101a6199833101fe136c9048671053e01a47e68f77024e0d5c110428f8aa6511484542218176148498d817d02c6062411085fd0c3a417a110c6df0f7a5362034c43f08e602ec02b813d2ade3c2411086210bfe01a46c842219b2e07dc873405794ae2bb457d89d515e6049c194402d8e1609048d78521174e039c0b3867109b6019c4b284732412015c47694330bc2097c13380ff005a1d14a4a8762805b0d5419d8221053e4b2c4278d8b1c2e431c7d8802d2059015e8d7806701ce1c2c4b28521174e11cc1aa81670ce2198c02b87450ef20a3a4bdcd1d0602359a147c745051e03fa293d20d175e2eb45ce852717610a3e1aa956f20be0a3c5b18b7f14e247d45b6405789b622c4290852d06760abc9a780ff12f606b4a49817d22fe142402b497b855e09b49c7822092cb24bc4c9897723ea25a2034ca2100d23012471c13d08e60eda427c5ff181a1c1c5d7480d85f60cc440640e78e16059c8d7867100ce039c133826510120ccc19887f105f620363b1864090130d543f8cf011b7a03bc6aa40e7a35e059c3388521174e039c19880e5057a1cc43f2d56f0fe1039e1aa8f371b7a3554a3880e72ade38b23bcc2611e6e35540f88ed28e8b295c5758aed23ea2bea39fcf9715491c2e8d7834c8e0f14743d2416782ce1b7479091af00ce136c95a8521174e14b41a9813b0cae33b4ab78707053a04f488c84b524de50cc14f83b716ee345426547078e0e12d414f8b771e4d1c1e4c9895d07fe18044c485e32169166e4bd8cec82cf059c3b2859a82cf46bc79086dd06a604ec32b91af0dba14845d38ced2ade019c0b384db0a5a3c942cd825913ba09840e98caf1b723bac7678f270996247c301842f0c0230720b3c16701851b7679091af06ad19064ea816b15e912be4e28dbf144102fe4e28a1d1442190405f84af109d190650689c502d2271450e8a210bfe446a2e5cee31761166e6a888e31b71059e07282bb02cd11165108f97182d0cb62d49595122d0ca60b4832903110a7e611816b14510a7648b85a902d7515caca4167853a3bf20a5c0c51fb22b2c59d8abe828b46cc9e94067865a019c25a813d053e052c1ae926f0e7e059c2b68353025e05140ca416782da441c09d8191028b02ec4f88c59088a2e52033c32d06ba227c290832d174e10fc26d816d053e052c8bd824100ce25c423a817d022e0ffc0b381451b09059e404880d124a282c5198a4314360a9418b83a90d060b0c5f3836109d213c40b587190e36))))) (q (q (q (ReplayFast.packedGroup 6 0x146495802b80a204f4015802d2ad211cc21f8087116202a40308077012a2cec0c587a30f5a471439b87571e7e128425580b51866497c58040b5aad211cc09e8b730c8a045c28c88d527c102569c380c516e61d7408b93e12336221a03bc681027a4e1cab48473094a466c08b8be2805706bc05480510a4200b40308ba708e601dc04a80b5073e00ac8fa8a011676280a05aca0923ea22aa04ac095114200ac7718a8516762a1a04aca09139e3b8c54d4077816a1a6c34080a9035e01442908ba708e600b426d834d116204f4030852d012a05f40b1817102de052c1cf836905920d241a382290582080c1ab865701fa0c24ab588c100ee111413642038d3602a40d780510a422e9c2398681005a14b409e88b109b602540be8163016a052c030839f06d20b241a482290cae14243d380fd069a3734334867106620bfc88b803d04da50cc10188e305f90b26388870f0f6a1e8c4458889147d080ea0c91291d6e3f6c48c8f7b1676275a0a5c6810a5222ac9128a3b148e290428e83eb151502d605481af00a214845d38473016a22847cb814b005502d616489ce812b195c01d87b125fa4c2409180950042124c08583310d6202d20d7d26f00a102a60288521005a1a6c5d380a901f2166a0cad56901f24aea042cc9d19c60b7467840518a421a6c016852d032a1374ab483ff010a25c4237842506aa0d34028811702a6053c0bb957f094a0b7c0e98079035e1d946858259040608641d6867b2a3a10ac9f98e3715ad10ae2968d3d2632028c217850f1912346c6618cd519563474140891e875b13744b886491e7e1ed48d9818b16e6031216fc69b057a06be01681950a420214ab483ff0a5a1a6c26e8425094a0d5421f8f01075a3b52028c19507fe021401680511a161d94296869b0a4213742128971094a10ac1aa817d02de0b2cab4843f19760eb473e94370bc62a12028c19507fe14b4016869b0a421374042846f084a25c4252842b02b6014426392d306aa0d340be816f059605c42869569087e0b7c04181af095250cc06c940b0b9a10f20d7c1a112b606bc8bf90470cf512a6165826d27ee155c2b487e085bf4b7401e82df1cfa0a944e44445a83250cca7185830cf510ae0ca869b06760af4016852d0a42065426e83ff0d3602142128355067655a421f8f011daa0eb414544258cae04cca82919b066611141f88177275226bc21240858d360ffc0ca9569087e1374016852d08561204046807b07b60f3c042811702a6053c0a8835523d612945b989f3075a219454441518cae19ec26592a9134e2232042c1952ad200b42158481079e0f6c03d808500e61a6c1ff84dd0a5a466c1aa815125a619ec71b917e82a3054433186690996347c4d78c9f05ba33e2215c69b07fe0d5c309842b022e3cec5b98b8a889b19843678ad707de1132252c8af1411123626e865712fe51244d78d4488570654290869b02fa143492a84dd005a10ac3b282bd042a106c96994fc885706541ff869b00e612348cd852102fa05bc165850d24aa137401684a502b64b4c02894fd0836099c215808322fe15aca71864c88570d5c21544a586ae0cec215cf011daa10ac145448d8d360d32226c4bd0caa194c2878a53288a2ba2222c053111a3d9a212c50f0c7a510a197c133065e056a1ffc1952ad210fc290802d00c249a495d80bb022e2dcc2d48f510e3e0d920cac4db07fe06542128fe30d02273c499897120b9109662b8a1912e21a321ffc681005a1484048846f24aa0ee40ca848d06d20ffc59d85ff12360a946e043ff8a4221220cac681005a01840ca439f8d020656192819485933e5c5644221826a0e7a048c16d01220064945409182da4a2c0488009002e013c8274195a47e0d8c74591be8153065407c854080cf00ec97e4047a78a21ea016d1af00ce08841648047027a019c8d78521174e10fc239802d062a02a409c83e9892e07442f1811d07d10746611868103a10fa61968f97181502a625480a884fb09f4611432d8a3a4be43d0875309de1ea4347429d87fe302a054c521174e11cc21f88b109b604f4883815702be045c0bb812128ae07440548aa115462a7c7e68e3c8153515c0e8851b09120494226868f0f46038438791c5053a05a44f081890692149c1f480bb0452233c054924c859349bc023429d97be2f547c189b317ad074661180c503a2305a09cca29143e287451186931441011e0168315027212a48d78067008e089e51380bf82d63082023d1af027200b418a84a900ce0a7403391af017e04e4016870b0a422e9c29f831509520cb402385e3092d011ea2b8425027633b432b831509520cb42908ba7087e05b4296957f0ac211bc21784cb053e0b24249888d1426257c8aa81ad008e045c65a8265044e16ac24b818b0f461eac8e287951e7e4b8c250948f16f1109618a84a9065a1de4a2b842503161e8c8e2920d0d2a18045b1442586362eb2196ca0d1452287c3109388827346bc0338139044311146134139827202fc8d78521005a019c5d3853f044211bc2128067005a0c548d78521174e14fc272829f00ce00b48d783150a422e9c29f84e5065a12947e685e3024e2f5460192930d3239d2252d1af20f209941ab87f0865b283432089c4844308844b29457220e0cb2110c4f1095e0884a2b8c1515522f7c60e851d02d21292257c4af1451) (q (ReplayFast.packedGroup 6 0x2aea222c9c3137e27449b989ce8883039406f8ac50c26180c36d443b94364ddc4fd434986924292219cf2b05ae3c72217c55f0aca183c21a43d98c020f6200ac015192510ae3388762884b48ec78b44158a6a11842d6949c85d7420478e41739e563c741758ee4802b04bc2988173108e064416680d30aba18ec00a440b9ba203fa1d7c655075d0e461c8846317911026204844f1d5d1026520846114590ffe3348eb487d30b240e543cf8c0a3a8a1d6c1db0b5d0e7e122878a86e70cec73b436988ae11021a6c0e508650d261b78372865b0ccc4bf43298986211217fc02b08290bf61438872802b124c00a42df83ca384a164c65512bd0a8e0158efe8543163c95e429f84c6387214ed17924710a5e4a882c1298e0a5a13ec37b0d21088612082030eee38ec738935e8407337c6848e6683a337bc12a8f72835f1c642d080e1238a13a42738fd0832b47445fc41518a2e3b5a0a5c169280d05162918f6e827304bc423874701ad02560b480bd012a501a096cef906f63b9a06ec0f31ea9030610a867c816b273c54d9315159102a608e8e92812b496c8ae404f9bf6013c839407b852a2de202dc145231d015e6a38d4280a3363c6a184051b31013e2029068805700ac8db402d9cb603a483b402b805a1a6c290802b00a2013c02d813d00f655a40ca843f08e6025405480dd03a2122402b8c15183a3f745ef405783a2515c05480572336045c05a85e303160cb435787a2816b2ed460140a995422aa454f8aa30d262a9204ac151025901ee09e8521144e2e9c239813880b7016cab4843f09ba013c01585210d3600b4296807b0902025421281af00af030406e80a902de178c13e8057053902a654f8aa512de2a9a04ac48102da4a94abf809480f7016cab484dd009e00ac290869b005a14b4046807b08de0f6c1e780b5015225943a2814b035f308c5db8aa917be0374851414b8182515c0a5816f0bc6062c427958a82df2f748fa8a0882972a8c55382a31369030660a840b1541016e01580510d3628a40278a1f144e062c3d191c5096a2832027d26f009e061c015869b005a016cab484750182045c08f816f035e302c0a58c22835f1a040d78bb517b247d45d841af975647d45e9416f829e054c1ab848c81831a6c015804f00b655a423a846b02a2061c8cd83550182184c06f83291c9505466138c091842306c34084cf176a12241d481170d96466c504405b809e0144015869b1452288c28d8645231e1e8c9498a0c809f00b434d802b00a2013cab4846b08ea1484096805b125e2aa45478aa3154a22243d180c120f5052ea2b8bb480b71a6c93a83532ad211d429092bb2ade04bc0b6869b08d6136c015852d0cae0ca402d8cb8825b309c6048c21154e1a045da811724d1013e02789c480a3014434d8521174e11cc21f812d027a00ac1f480be825b49bc028c12d00a200ac34d80dd092e02fc2f1813f28ae0a7c34787a30f5a4a4c3ab81ab17b104b6028813f0056148434d802d00ee02445d3846f087e02fc0b581d081bb146c6bb4051805a04fc027802b0d36018403b812700a2308c3408bd9013205a494993ff0dae1b3425087111665014634d802b00ee049c028802c80ef1cfc554405180c246b2027c52124aa0242015c521005a14b4015804f027a136c4588ba7241210fc07e847300a2021c03b80dd022e054c0bb812d0bc6052c1968b0305420c8c2d68ce520a641442e8954e82972bf415083231df904b60628c3115fe191415083230eb2126a06ec13d27c223a446e896f11f901de09e88b100c2310c4848c6518aa317c9f0851b0726133c08b84990e66525a028c02b009e014426d92090a422e9c21f8473027a293c51e8a430bc60fac51e851d28522924204875f0f390146027802b005a014403b84db2412018406e897d1fb212c45fd40dd89622b2a03bc02d009e05b409f8521174e03e40be822119d9014609f804f027a00ac290802d18862e9c26b80f9123a14840b68ced02fa04ec08b8e9e809f00ac4ed80dd0d3601dc02780512ad213740158521005a14b4096842506aa052c2f18f010eca3ce20a5c4a7157904b621f8481011a01ec1ed83cf01521b4c55e8acb025a178c3cb40a9826602a206ec69b00ee013c028802b005a0d5c0a5807901b9052e1ab84dd12e201ccab4843f0296020c19d8151029e047c24682cb0da63c5454e82c315190546290919b02fa45fc9f581a11679052e1ab80dd857a3c0203bc04f00a200ac5688c01284246e4504919b022e3194444948f1d661e8a027c077005a014495d804f02da55a4290869b0a5a55fc06e8095a4ea0254a82835281bb14b4ab484dd011a0f6c1e780b5a576013c097927506a602a61998150812b04bc24092690e762b5a03bc02d00a24aec027927509ba148434d925512e201dc04a82a524d2054c054835301ba195c1f79580815300b492a92bb009e148493493b902a600ec34d834d09ba25c4039812f02da14b41338265089a016c26589af10d635c204ac16d24aa00ac2908c4318ca05f4a10950280ef05b492a802b0a4226144cf85a902fa1a0ca81405180561484028891d174e25e44928a1b13a20a940b4836508761c6c52191b308d64e2451e405180a21484016809108de49540158077143628f452193890d161ebc5058723233101de028802d0a42024492a802b09e9) (ReplayFast.packedGroup 6 0x63c49b8acd139a12040ddcab9159e29ec1428a98831f02640dd818f01ae475c1a689cf13a2271c4df860109521e443cc91c523da1a5c2509356869b035c8eb87df0132063c0dd844d06961294271919b0656045c2418375069a121c1c0839d052a3c121ceca9b0a8e2b221c0ca7514e629e21a6d19b2a0a04cc271865725de558c56b931d09ee13e46c684248377063c06b848123ae273c23391d90ed24714222418f81ae475c4868481095d06261a68c3f08b2314209bcc61262a2ff204cc34b01ae0e740c481270132475c0c786d70db21b7c38891b324061ef41c086810d2a0f3c3d9813717fa06ec62843cf96e22e5c4a88c4b1f160b5c98941378d021a542fe8f3f0942049c93287b317fa316c0b48b3325b204da1c0cb990702319a1c2c5e307d10e0614a8c4a850b0e049b9418981ae026421d839d050a06220ddc9511f1614741c2418989121a0432b84a503761a0432b919b022e06245c48b971722178c32288890d463c2c3d1418982d21a0405e8189079e31820c4c681031112263408be916e214745fb8bfd0c8a1a243d9428581ae026421d86810cae0e742528481142e06ee4fb8a4b031302f40b493730c020a543da87b90f761c4437e9197068e0a140c482c10376049418744818cae0d2c263443b81320e7406b8a4d17fe2e648cd868302d202f46318117079f2224a4787a3094650521cec099137226dc4b0839d23461eca04cc4810a2e0f3c9a387690ed616dc04c894914c206ac5b740998a2e4d1c3b480e101310f3e240851701ae0d2c21d894923aa058c6cf83cf13d6466c08b84e4879f145c4a483cf09122faa272d1a916dd10ee21d919b220e045c03084e529fe02f423386c509e913965ba93e31729131e6cf817b02aa441a21dc43b0f9a293a241c65709c604cc8cd811f0cb6277a240c5170902129c9a3448181ae120c24084af124a246c49189110ab62452257d19b0b52045c26684af0d0253b2257c9bb13521c044c24483aa0a1f02240c34b02f6045c6cf85030a12148c98e80d723ae1f7c32b8561124a1a04a7685a887b312bc54e409981325034a6a43739292273a06bd1af01ad062e34f92f881af035c1b9954d1412062c5e7897317822da43a5851908be18043178791238a4dcc5d2418b81ae0d2c1b98a092a9a145c1ec8467090249f43b787950316120c25481c909c912a614a86011d4d120e5cf816516c9120650484672a9a120424185e3095227a44fe82950c024f949b944a9932e0a5430093e50f65120e5cf8547018912065d4854717950f664b6845b12ce151c2d4437381ae0dcc1ec43e98c8a047443743d996d22f3c3408a0923ba1ed48d98ba511122f1a1b9c0d703160dcc504851709aa14e43b491c50d020f641e78a6d12922d821ecd1dd12b10dce340851714121f7c1b983cf14da182c5b043cf88ce1a0447091dc86e70d2c252891312b21f2426391dd0f7647b429a896b2ac6445c6cf85a912da116c572418b81ae25d41a58a0908ce47643b585b702f6045c2148bca81af0d2c29f954d0316035c1b9920d0f721e541e784e503923b8c5fe8c4d17d10f3e254898086e70d2c252818b01ae26e46338b9906360a5478c418b8a7e553406b83730316292c4908a3913ee50746f5418b8ca2553406b84c7132e4aec8d5811f241a1ed48d9839d079e3e041ec8889031631821ecc8a9114a4d545f843cf818a22245f4439d8b5222244c043738a7e553406b837314990e0614a8de886e7035c6338c530bc626e422f8b99052a138c2528c630c8a0f3c583838106e63104243839d17990f3e5cc81d3063206f41f484f0868b119c1ec40d781ae0d2c252831b1e3d035e2a0853f2a9a0f3c06b87ff03bb1a0428b81dd2472151c3da80c523664e2452341dd8ca2077450a40d7aa9a131c4cb92bb025e46ac08b811f241a1ed43dc87bb0b6e1e548f68345085223e447d80c501ae120a1a2c4670c020a545728344879f145c240891b124624442f183ce890346ac2d48117090115062a0834b0b3616b4aa685a08b5b2b4454e84670a8e2b2a2d0c5af02da49644cb91ab0b5a045c8f583750b42479c5fd45ad8b5a46ac2d7ca1b0ffe151c52445ad822e47ac2d08bfb18ca0a5482145a18a2e133432293050b6e1d4c3b587a90a6e22242338c008b3724ec492898523561a0c2c7d5790b51160e3b585b70851158625284c709c62b5c7b395748a83061c29fc34b0a7d0dce2e18b4306e6023495e93388a7f0d6c272c4a51be1015e9a980568593222448a418f813213940c7421f843e0b24a05452b8a561cbc04c452d859a54bc31d86788a5316eca7745279e8a19f21eec38d07160f7203cc0791d0d1466a0f8a088a2b0b5c13c834289eb119c94444f19fca3f9c277d41929c513965b88981017a2a6226ec95b25710bb618c82ec89af145428980c4898f0d2ca9644b5940e4c545e344afa62a2b2a255cee318cd0b9e1738c6289533b8c4dc44a78ed616dc4f744a586964bea24dd0f926ae24c2226c45d08990bce52c82f288f3074c7878ee508f2077c3328d5a8933126c24c95411efd072e0e58ccb2882154432a8d28893712646b481d51ae912666bf95411f09125e62794f084d34cfca78804104d112366af8ea68917500c43f448994c236c2240d20d0c8a122c3da447589aa049c902934688af13540a8444d88ce))) (q (q (ReplayFast.packedGroup 6 0x243c26c829b017a0a120dec43f018602440ac81190512255414d82930c021ecc3dc87490f2a1df40de428982b2061c1ae84d905760d5c78041bd929e18bc23588f2831b06f44aa815901220c940c641bd8122056473f829a82b30a6c04880c3023201fc267851b0d021484015815914d21914a0287b282b34974997409186ba030c04882bb16be0a6c14982a28123030c04889e716be0a6cab484db10c2218c937921508e62d343a68a6a8123030c290802b165602449378b4d16be3f641f38a6a81232cac4ab809120c20a945af409192ae04fc0618521005629ac08c83b900ca02446a940c3837a030c4a9885910b60a24ab9923d258a4aec0978b49168202ec069807f16a2109c03084e302b10a261448a66851b0d448f0426b88561262061cb5d165209ac590828d018609ce34294f284d72d741478a67051a030c594826b0cae466c883811f0242138c342885910b6181c14d8b51270a1ee43de87490e463a6c1af943f168109ae14680c304d609cc533428f96ba0a340618b2904d6061c0728657052e490a146c28d037b06f45ae428d96520a2453391d700fe2c845ae854f24710a265948289022e01fc3418889291e1e8c25091c51e7e2d72144cb2923362c848fa8b5c850b0d94887871884e727948eb80c316520c941b1871b2366222403f426b93ca489459441bd80fe3e5c4f2418da4da0a6a0b0c4e909ce0d1a06ad38502c2063203fc07f0b5206f453280d516b62c9c7b88b5880ff01fc5ab8521174e04645ad868124de11cc0628b4f185a18b459a41bd80fe2d5c09cc52100560f9a06ac07f128e2d5a03fcb2700fe278c06a91f9018503565ad807f13c609ac53291d71dc62c7a03fc26b14ca4aec09780bb00fe030c0de85a904e62cfc06a8b4f08a204e41b18365062a445414c41398e321c843a191ed1639035627081bd0b5209ac532812f24ea4aec42b8855254a035458a8ad702b6056409c808d05ea2b4c15a93bf1dbe2c7a139c07f018606f42d4826b14ca4aec05d885710aa53ec23187750e461b241398b4f254a035458a8ad70512520c961836684e706f42d494fb0ed247143a1826b14ca4aec05d8b5b085a2c520dec26b14ca4aec05d885710aa48f4ab980d3167e031426b8f5f169d01fe1358a65025e475c4cb8b1f16b648e416187b70f761c348f6807f167e09cc56981bd05d909ce19b911480ff215442b826b14ca475c58f807f29f616a203fd2c5066a01fa135cb5b27622c9a0f3c3cb07aa132a0f1cf510b5107760f182908393127c77c41ab85b63b3a050c1331ed602820a3c2e11ead043676d8f5504aa371a050c13316320c2204cc65702661b1c0f38bbe81030d2c04c82b1094a0284927834f03925534a08816d030214846b9826b258a045c040828503ba043413987b50f7616dc8f6828d035635940a3428d887e4d0c1b442738f660a3a086c10d09aa09cc0628bfb0e023192139d3151ddd0776139828d148a0314502845503b90a363408295204e1ed414687b305590a5650b8a110a4a283a040d2c522324c24205936b1ba202048274273853e2932135c5590342159c135414797ee3b8c5e3410d949a2ffc1738bce8143028414a810d235e051c1398137069a2fdc5c8855b01890d363409315070a2fa2139ca17148a153c1464147949a2ffc98a8c6281430a54050410d852a028404c82b12822045c28b827309aa051c1ec8681021a0d3454b870115910d361c29315153509ce14f8681021a09cc156d4ed148d09ce2f182ad142a156c4fa410da9da0312050c099056250446cf810d0a464c740508273035a048a14ac09909c6129478382b1287650441c18ad7263a13e4a9691171b3e0dfc8d7835b0cae04cc3778819052a3744081414789aa52d49a38127028e1da403080e120b603fa156c681099a4f6214fca49147a293c266842922264d5a139cd6b04e50a5604c82b1094a11f42978f17288637d49fd428d94964dcc4fb40a181420a3407f81050e1254dc23693c3274e53c2146c28d092e08fc2e985531b4209ca050d34908ee125c08180a10c2a4b649cf428589be022c2e18225043e0ec4a3641bb80e611c421a418f871647dc03941898116528206bc0d7132a266c62e89b682ff15ec4a24165822e058c0bf40d79082062204cd1af0132035c8eb8165126e063c8eb81bb1599063e1a580d702ca475c04c8acd126e063c2528a7b052a0a141568a5d064e0d246cf829f1be50a1604c80d723ae059449b8acd14f60a541a58c45069612941bf4165831e035c04c91d702ca0a14568868123ae29f426a85170a721da48e2870f06962a6ca078695189614547c54285850a035c26a91d7089a0d341c08a750bc630ac53743818d02135428b85390ed247148ee434d89aa475c2268abd0bc630ac54e428589aa035c8eb8939094e126a0b2c18f0132135428b85390ed646cc3b491c507ee035c8eb824102ca29f4568882510521a0454d8b37281e1a54327864b0af253820b2c28501ae0d2c2528df723ae0e04291834b094a05941a6438189aa145c29c876b0b6e06ac53c416589aa145c29c876b0b6e06ac0b28a96869b119c26a85170a721dbc3ca876d14fe2a7414a8441281e30ac1f68469209a0b8c2f0841b07222aca142c0d723ae24e449d80d723ae24a426a85170a721da48e293731259063e04c80d723ae) (ReplayFast.packedGroup 6 0x22408b8e9d07fe5132086c0e101ea02a409c802b01b606840d3810d05de54141aa90851f4637cc16d86692181043614392430fdd02a607a80db119e0434449831702b20084054800f1c5e00ac0d081a725ea19a478f41599126036c01581a7051a22ca086c0db119e03d4010800f003a005c09c882d2a0a202c1928127234223fa07ac90501c20a1c06d88c701ea1a041b08719238a470c0ac40f5862e043444740e181b6038407a81a5034205cc03f826d0bc2231c18a869d1202063c1498878831f06840d38f8520960b6c9924173834a068434841639062203a0acccef1002565447a40f581ea038601580e0821b0c94a82880081eb036c2b581a10ab2069c34e86471b4d03860d281a128764c3c03f40db8ace156404085f301b603841bd808100fe06940d0887a81c30384040807f034a068410140e18022036c040807f0ad6159c0d08021001e00742ac81a706da0ddc0e380e10be628242f2909921720b4c7e040e181b60ddc0d181a702e5036e07080db034a0684040807f07561564a4540e1810201fc2b381a50342156407085f3075503861ba808100fe06940d081a71f564224814883305a6090c1b8834881b706846f9837d2185033e7b3815e81531484015932e81131c749018719238a0384925928d229101ce00880cf030a009417a884680cb00440d292a6808f0894a72821c805b48e43da8711010201fc16189b10686058c1158dac8047020403f806506f6043200fc46b2ad100660168e268023007c00c8011008e063c06288fb11ae134c044401f803213cc47b4019808e063c279838b0aca155c008801911b2240c47283930be2178c7a040198022008c2fe804700320a1c0c78513003e234c47393670a6a10543b788390f2a0abc429862e803f13340088089051e236a008c019008e063c0398011071e007a044c0230bfa0064143848d26ad008e00c8047086a03ec24a401f89be4a0c07b83a4803303d4023818f09e601cc297838b002215a4011801f003202a446488bd02b21fd49e882cf0112231445c93cb0a4a036c08b82e505ba4b24a408f8c82b313cc07a80a9119213540548047031e03d445e84f3119223343808898815305640548807064a13cc48184d5008e063c473851d239e14e2054c1590416011c0c78293015206d44cc87f8836b14740da853509da1dd20dac45b0a3a14ec14987750ede1c8c3ca81b50b8e1fda0dac04700e6137c23881bb07ba17f42d586308153082c14984f302b2011c0c7807311ca200c19294e911ee02a408e88d91d323a4426f84710ce20f72054c803071653a447b839301510566023818f00e600441c580890a5e4f4410580f50aca157c217860f1ae610fc1ac815909ae06d4485879b05263c0a0dac1b505264d320dac82b23d228220acc4f31206241c789889081eb011c0c785650aae02042fa807f0022007c07a82b3047606d41488d9281eb011c0c785650aae02042fa801f053d0196040883500fd011e3ef806504e2011c3fa88070f8604e4401846723b21dd4391829a80cb0c2c023815900ca240c14c894101e90a6622e846311ce0a8c46d40f580ca240c02388cd23b21dd4192922880cb056407a84d100ca3de4a6740658532056402388c9054a019444885650aae3b2446c82a30be1019602388c900ca217c411922511510a6614c80f504e253a408e8e68853317847b185e311c903d647b8159008e03d415188c5054a0a6207ac04702b203d445e8517064a544a07ac15909aa533c3b787950eea1b242338065008e0e2c2f188c5054a18cc31785ab0bfa125405d80f507c20a620acc0650faa16a426a80470fa243fc3b692031b6605643e2885f0f950a8e039838b071e148c981406589be01943e987d70faa129c442429ba8ee082a032c4df008e019446488c5053622e2032c4df00ca236c47d89030537144c7bc877080cb137c152829900ca47ec46c406589be0a9414c806509610a66039838f071a235c47b806508ca43e4591876f01761e5421e84370bfa121c31785e11ec50a46040829b06da0a42023c081053246bc2b28569008e1a1c21782b90fbe170c5968523090d011e2ab80810022451414c82710ad253a4323817b008e0ddc33b42998102159400f8299053f08ec14dc08100fe00442ab914510f50a6604080730a5e159400f8557003217e429188b501b205b4abf42718aae09c40408011228a0ce427180730a5e15942b48647008e149c7f891f105324f3a023c08100fe00442b28023003e155c00c85f305220dec023429985221a1c3df42978a36191497242718fbe138c039852f27a2123c1c6812f02da132c10582710c920a5414b829911221d7447b4299877a231428d84cd068a233214bc0110046007c00c88d1112a23fc483831723a10a5601592a28523159400f823b012109be4ce826f00fd0a3e32280da84e316a43ed875d0f9502f67768b9b1dfd0246138936300ff01fc05e8091099a1914a078b2a851321748d4416185860d8c38c87210e1e47b40b08538850b145cabe418da39e51ca0acc129166102f605e807e823306bc1b140c3aa7e3b6a05ecb0b0123030c4a3809102b2030c26d80bd24de47bc08c843f08e6063414d41bd996214aa0c6c6810a861a543dc87490f2a06345a58b3516a50636149877d168e18ba05ec0c3012205640c681bd2ad2)) (q (ReplayFast.packedGroup 6 0x4dc525869d035205bc4db8137149630945fe8acd06aa490c4a886571eb22c120b7c13714961a740b78355013304ccac283332336487404c416f826e292c34e816d02de252a016cacd005a3094146802d24ea319c0d4c35302df2ff4342812f184a2e5c0b786d50666195c8839237177e466c4ad9131047632dc187416f825e240495881ef03a2316c6288edd187d00b663381a91f2e292c0168bfc82ab08e41378287184e05bc290802b02a90a1e290802b050e28240aac657220e466c0aa8180850f0c5c09594f5052e319211cc239279e04c419c815702f6003c0a480bb0a4605f42868b8700c908e634d82870672004c04084e3051e052405d852304720504a5290f50bae190c2e094ca8473003c090951f047208f40d88553083610641e983a2851f003c08f81210672004c040807f09c60dfc27d82b900f201946cf85f72b4a4a642ec81c708720ed40548962850f0ce4040807f04de061c1b7837506b6138c32b910702aa367c2fb8f93078d09be147816d24ea4aec143808106de0dd494c8d9f0bee09ba143c287051f0a34553828f235e2b32147cad115921a0432294ed298a045c3d1919b06410a36146835d050e2b42146c28d051e466c34081172a1e2b22147c28d14fa282418b86511536462c4d58b36851b0d74143c1390d3901860408060800b454c002401180223dd200ac01100290a16008905484ff0044827427d8022294a125c0112401033600880cc83df0044ab941d1802248f20d8c0112799062e00892c0830b00440c240d1802216f2048c011258901d60088ad680cb004488b40258022009202cc60d2992092c0e840478b6e062a009c3390022020413e811f0242003c0098047222e367c2fb8059056606c404882390aa6158c32381ee80b30204032807e808f138c7834013843a09fc03a801304fa020403f80ff046e016402394a510f60204068807f0eee1a4213fc1490022087413e800f15ae0fbc13e81790242020403f80bb07f2106c89f83a31c8221ea13ec01102ae01d403e800f243605240bd4065878e09bc0d880652b1d037606e8dd884e33754723425580561a72128c9d306320c8c19389fe849f52bc6038c1908963092121c67f061d08862c5942a83d7088468c40f1a83642cc7d090231c1e42ec85781eb01e20aaa11dcf8520b20b4c82542239a32334c1698d068443334c1708d3a83933ee417090e4828f3cac0a38eda81772f84040807f017609f40e4420b89c619ea05dc0811e1a052429182bf17c2087403f8cfb0f0e37146f680bb0415072604081c9043a088403f41c9843a23bc040807f03923c3a10ec37b06da3cf2096c37b050e020403f8dc71db6092409640bb85c60b7405d420b9ce61ff20f6c87d03aa091c1268d7a834f0b747944149829202046d4808100fe03cc0d341d59c86378a0ddc20b10f9069ea1c8f5501020524a1c807f06f60de40dd8593261a4c2c3c6800b2b4208ec43e81ed05aa069a0d2c1a503aa41fc16e90b683770de4a1c8f25037650e4a1a82e31cd107560d282e305aa425a0ddc37b029250e4040807f1b9606ec0ea820b83da0b5c8388e21048a40e20f6d0451bfe091480841d58292071e0408da883770de4a1c8f24836b3b0c16a9098834f369474441a59d823a8416b8eaa83474cac6d1418f99ce321a06ec0dd04aa41c412780dc82e713dc281817c82b31e4c6608c80829350e401141418102345c03f410d998a331c28740e1997e21dc63f40dd9c4209446fc40db9ae20bf46e18e511c1a0b6c6e740d99f1e3edc16b8f9a81a333ec5e880d081773efc82040a9817602a406c844708a2314206ccc29017726b405d844f08a6269205dc9ad1342119c62340a998b6110c22e8c488113408c85c824d1c1d018606e807e80434a6c20b401d8cae0d4a007c0db001e008440e8089003a1fcc030811d1185018626a94730ed21db48e2920300c21cf444140618346069c32b813b119e0c3c18a910902910086008800f01b600743f980890a2e15ac2b381a10346008408b9347259e11d43b5876d062a0c9c03091b30e6a480c41b889d044616ac2e193c9119622dc6e9814100fe0abc3e740218042049c8d088c2804313540d081a7062a193431f93c902a1007606d800f2a0e007440e81ed119d005e77c8edb0492371a007c00f115a038443488b3052649143d9400f801e036c04485170a6606940d081a3034e1a7400b8317058602a480b8f951fc248e43da87bd135646cc39194e106c2380c0ea891e802f003c06d8089002e1a0c28b8021100a202c3f58ab702761f0406c8ced25620c543f380bb0ff611ec22786aa8043003c00ec12f01b654142b640178a2e0c9461780a8801f022429980db0042003c00e81a7002e1a7408691f90fba541440b83551991043606d80890a661a74142863f0342069c07acedb1e3a0b6c7ab40e1864a1fbca828317110103660d181a70fd604ec9ed40a9921202a440595052acd02a626a8161112604ec8e684670fb2113c95888f08113036c04480f5015204e444b85210056003c436835701b20bfc09e88bb116e039c26d8f23117d036643681a5003a068c00b80d904fd022607080f5015204e41438021001e007400b8089021a1f74a828b0f102d04364138325050e0d8438c91c50f66204a044c0a901ea00ac0708287021a0c940d081a706ce) (ReplayFast.packedGroup 6 0xe47d78ce1202e0b643c98e8c807310346488e0305b21e4c6d74019a1ba40fc7e28e270332027401c851f0dc21b941dc86f30d7e2dac05990f301ca48d400c42699a8241a481990db073e386a002c499000a366c6bf8d791a8600cc1cf400591be09a41028e1b1c4a377c0cc80050dc109a6819903d1f9645cc0cc4205813a3ebc35e86b90dc61bcc6b1854b046107a6207815507ee168c102827d0b8a0ca424883b907b60f3467a8c7919a6349c0f4851e839309540e48fb9215e44c416990928263088c13440cf8cba003c03a81310cd6033a191c411109507260e490ae864351bc187431999fe0b4c68743118a26122a03bc07713890c3e0b4830f00362bd42a38aec861f296c2a38a54861b296c52a9315137907be6d3833d0cae3ab20b1c1631f2a07bc84e430b86aa434c7d982db211d0bc6723857328550a268698fb305ca3ae213fc25504e739b476d426fa0fa3e6c16d90ac84d3333c6d3942d0f25081e7dc8ebd05b2424a0f7c2e51d4906be25a8ba481cf00ac0734187830e263c22f802c830f117422d899082d300ac52e801b15ed04ae49093151301049e0938c1908a6263a093c467089e262a08cc02b049e006c08c802d1562112456141198056049c08c844b155d049e230844f155904660158ac100363062084c02b1572006c60840a1935e32a464d82d91959026680e90b1049a382202dc2e31f39006e00d809902d21a0c28b83c48037006c04c802b00b604245268b73233e0b544a8405b8036026401592251489006e095801b00562f1c28d81190132016c5e7401b8036061c1ae83568037441c19981330cae138c0c3802b065a0c444d780a100a6049c4d18f891a1a006c1918c9514a2250a093c1330666195c1889107065a138c10383bb2262466a08cc02b0c8a2f1a04cc09917f602640f7812b17520a24093409983de049c09f812b035e0d9408c8b0b174616a41528098823307bc08c8323024e09a40f7812b16162e8a134c4e32336206408b91a915dd07be095802b174a049c5ff919b022e2dcc5fb412783de049c50d8b0b142907be0158bff1146229c5bd8a16824f1354093832525e104aea7a802b1f220c5c095919323a22fea050c4e30666466c8838819023e028200ec4c9003a43f20bac5710b3207942d840e79766289202ec61310ce38d4754947f076609a413e40038342148c0b6817d022e07bc13980e50006039c04a942129da47e46104003a232148c0b6817d008206840c082f104ae05d40658025092633ec812861304ba09bc072853107ee09fc83a90ef207a3894a9d800321d61ae402e86f306d63ffa13fc52302da05f40c082f104ba33ec812826f0a8a0c2c186417582ea09fa185c52302da05f408b8b8d06162e2a186c10512b6188a185c4cd087e160c29e42f18a4605b40c0906704e7148c040826f04e605b40be833705220bf433b427381020a341398299083509ce040850d057605f2137c26f0342148c0b6817d07ce01041b7818484df49bc34e42399b5641c41268df882eb05d4a68422b9c0636bc16e8e2682973a6482582dd20ed049687f864528c502565278095144e3d6c04c8095144e04944e78b0b0295049650c8095144e08ac504856d24720b0c18b812505e108ae1378923047208ac51d8685027627e495891f3148109be04a8a27045628ec11c951b0eea1c8c77a422b845608e609c802c845705b41158a0901321a14abc926a845702541398a26812b020450c8095141248e43da871105860d0c11589f8812b286404a851723ae0dca0a5c23901cd026604c802d012a052c51380e70272273c11ccf6d13f10266523823904de2b248eb8c2117260ef404c85a88473138c185823906550c2e299869d23762efa184d1eb22622efa120c241129909a6120916480ff09a403f4081810201fa17fc2411e1909f613e807e85fb0904a7242ef8482372a176c2411b510b9e1208c72857f2c3403f414d8482053215dc24129490ae6120913c856f0904a3a42b5848244ea158c2412a3d0abe120930a855b090436842aba96201fa151c2410eed0a7e1208c6e853709042ec429984824d7214bc24125310a46120930c851f090493d428d848244ca11ec241047906e612081b8850f09042fd426d8bda01fa133c24121ed0996133807e84c7098c03f41ad835a01fa130c2412289097e132807e84bb098403f425b84be01fa12cc25d00fd095e12d807e846f095c03f423584b201fa0dec23500fd06ce12081b28353090415a416f84820ada0b3c24105710596136807e82ab17bc03f413d848208da09bc2af00fd039e04a802d09b604dc0aa813d23de10fc23980e7184e302460d813907521a040b38aa681cf04dc26d91ef08e610fc09e8165149e28c452086810dba039a0b2c13709b647bc239926f0056059462a8c5f0a3a0fac09c8ad1284206f46004165826e0594073c4db23de11cc09e926f02722ac45618abb1536039c53e41658a4200ac19286811ec205947994155829600b209bc983026e248c0a5c15505dd04de4c89225027224e204ad1af005b00b4504816f18c22ff48eb8acd010201fc44487a30e1e052c5cb402d972e04dc016816f010201fc0d489b7012a2ff20d4c16f0026292c2558bfc826f04dc525416f82de319a016c02d18c105be5fe869d026e292c0b79275159a47d41868a0882df)))) (q (q (ReplayFast.packedGroup 6 0x3b424981230676511a076c05701da1e2203fc057051a020495e8505097613e425982a100fd05fe6a6825c81db015c2ca8491097a191c8be40d1a57a14246cf40c9897612cc23b944e80ff0fe415e404984ee20f4076804901921be202bc0d10416015c01e807f055e400c128825b046e060c63d82e3191901fe10583b90922124c12c8b67000a095c65582d100fe08340bf81a084b3082c56c4057896612ec1f180570b860ae211bc25b19460b8c69741838bc2094c12d8c9d05c633c202bc4f90a12082c0c184b309760f8c2c483b90922124c002825705a2191c655805701ca01fc0d0857b041a027458d420d98f6323416e8c828343328c69782dd1a0101fe6918ca105ba33f202bc1a1096612ec1f183df0b1213e4284820b0306001412b8cab010200ac068807f077216e42ef93270d3a323c6798d251a66015c04e9008841706842838505092612ec27c84b30082048c10583e3162606c2105c4930082048c25e895b011a054c332820a81a3142427c80d11a160602068c0d1008212ec25983e3041a54ca068c4bb096603441f182b7046e098c65583b918fa32d4659817f813a05fa068c50909f2342c0c1407f80fe141425d84f90966106c8018299007a53e203fc1a10a12141427c841b000a09641368263267e0104284933f0922124c25d84b300fe048c068910084c3083433e419f833606740cf8fc6840b3ba4040420199a2334c28740cf840a033a0bdc261010104f633984cb05f20442047c08f06f604f41518080827b023c1bd8201010101d603a84e300f102a6850824d1c09023e1bd808f02f6400c040408f8102023c1bd95a4811f020404782b3053d023e09e837b010202a411e829b052e10e40478f2e815302a414a413d86f602046cf80a982e204f2047c43f015233ac06b405580aa023a0bdc04102f50ac611e82b1231a04f2173cdb5036600348b842db8ae6092a151c2a31d8907860f08f9e855b092480a40218a460082145c25105cd0a168338004850318f477b42418482095a0e8c87b02c902461568004802b0744048919d025e43f400882f5002905169ce81448437091c80940d583c2401a049c21b0125031e063860901a909fe0ed8d6e84fb3bfc7688dba829b053412c427994120c6c04a42699c060b546d74265896e0c4a12fcdc71eaa094c787425b990a3984688400b80160bfc3c3400b855e002c09e959c84a3083c7b4424f82ee04ec0c885dd186a1e4a11dd59f03b908861108ecc840b08841028ed904430b841698f1a840b0b5c76641ef8a22429a0f4ccbb1cf5079ea4c866502b907268ba92f723bd06be1758f2a8357423c75c82d5214d038e7d980e32195066633b8e110ce9061601581ae82572bb49f18af481bf00e406f873082271b848a6410382a60412071cff3075a386205bc02b025501a607780ae80870d5c19640398072249a002c265016e0014021800504ca0204110827e8087030c334804280bb49dc31c811311d6064a021c0691cba39aa002c081000a010c1a98f3c8087020412a4005810209540024039803624fa00cc9af0331001600280b704ca097c04083330662017c00c946f00563c3c573828b127a119c149893e8033001405b83330662017c0408cbd0cae099412f8321027643f467682fb05ea12647a4956f0032103c2c6401984ca00ac00c94192a7a121ca7181aa800b05e40bb80b704ca097c015808106660cc432b800515ba048c08280ff278e010c21f8255064204ec06990fd0c260bec17a84990032506423e94e30332072200cc0b704b6099412f83f7003209a47c28dfb20424032002c08104aa020412f8265016e00e40878493001a0ccc98487b1066205e40bb8103000a14bc236887101e9001612f80ff0cae02dc12d8265001e00ac0718531030a0bec24c81c908fa0fdc00c840f1f0a40347eb805d20ea0a0400241c989be11dc7e941038f6203e4807861708ee13bc0f740398216124c006833326121ec432b833102f205dc18a85e1020a040c807938d27420ee41d7957b03ce132c4d185d507a209543cf915107ee00e40e490e2807300ac5c58623005a474401c41c9a0ea3f0c7ff90eb21b618ac2c041ab879a06666828cd105b634e2066c47d019a03fa098c66d01e903c60158a23141a151c51240b78102095405b40cf9e5206ac78840b784b6099412f80810ae602dc0bb81790332088c6d3886b29c618dc2e891510aba18d40988e3515b60c8c1f781c901e2137c29380cf0b8607a432c8f1702760d5a0f4c35304a2429a078c3ef1b4e088c007811901e2149c36180cf0f620edc265828502763bc2078c02b049e369c11d866b09c603c41928095081251520ccc265016e05568988146816f0bc4667403998422f7404a868307d1006612d801900723be416d82e50c7e003c13681550496103c12d826504be02dc13c8275033207a433a820504ee39342718e591c520bec3d883a6840b18448688303213506666f38e831fc20bd48f540b787ee02dc70d86450e9d02de01982048073006420783f704b609947b98ddb1f6a027401a857f016e1af439586450731006620783f704b6099412f802b00320884a7180391ee6376c7da809d22561bcc5b58e351f8500e6015825f04ca096c1fb840f003218dc435840d0072349c84882d90f263aea01cc40d07ee096c0cc86e50d7e) (q (ReplayFast.packedGroup 6 0x5e400584e30056021c046805b1c9219e4a7e80b70b7e4aa4a15881b0c8e024431b81d125c2205405380d70a1e0c64086405b8ca6195c1678653098212f40468087001602b419d800f00b601bc28780a707e60b6c0e8405b8f0e016a037c653001e028c9bd865d0316173c03740a38cae502a03cc33b02ee05e400584e300f2086406084bd098202f405194450a1d028e0908079011a002c19d82190cee4b340bc800f00ea138c0bb80c1017a15cc9709237029e342c051819102921fa40684079801e0cec03a811f0016138c88395892572325c7f89359019245d409083a3256a01e40bc800f0056206c32380910c6e4b840d8814907e2046423e8e1481a3002c19d84e30a5a2cf205ec00b0a4d023e19d927509c6002c02d8593006e0a44040825d0a4e084c3f8807a806f002c271852d006d016e19d800b2a5219dc10992b8806f002c0d54023811e020400580bd00160204047802304fa0814291818102e20532011cf311dfe094c6dd400b80b609541bc808f01020344011800b19f60bbc1339057006d008e12a83790176008a02dc25506f202ec12a8379011e020441a800b02520904079805a82e7006c192818d00564c5432291a715310336007802b019a041202dc05b1b6d04a609481731cd60b5478d417385ae0b8c73141698ae208ec1b5412582d2049452d801b15e902ae4d780aa817f05cc0c180bf060106669a88787001250920add279047d047608e815b0332006c0cdca232b2e28320ccc0771a26272a08ec02b031a0474268818f00ee344c90b8a98831f047400d831102650636015818d0266006c563418d89aa063c0c68076831f006c49a8bd8830713dc27c830082b700ac0ad417f82d205fc00d830c817f14240be40b5812a02fc00d80b482ff2bb44ea893514ad05ee3d8930910e9018e0bd806301e2117450f406382d613546118af528e6263403187390ed905d60998a2482c31a0c5ec4159835a0742097c4d502c100de01b81ba824f2f6461185cb144500de0f68037024e0b5c129823882533c440d38e648237012c37481c480b7016c7a940dd89c604bc0f340dba26206ba06cc35503d101f6090807c81a3034412a406f80562054a65806f01ae088416980d880df00aca65806e81a303440408379011e04a406e866701b50376094808f06f20204068800b05fa046a068c66704aa02041bc808f025205fc120823d135e03740ac94430c7a1e4c06882e1031d05660ba882f05c60564737417f84aa04a4047959d010105ee7a591d10189056e512801b139904ce0158bdb262a307a088c15b026604420bac2e5034504e6893823e80d300a4034411b834a046c12981391b01046e08d87fc82530de405d406f8056121c06b826e805f15c43138599009600bc1e081750efe1e043c291530e521ad49d18395072e01bc0948403252105666d182531cf104e609c82e305aa412209cce9705ae3a3a093c87d037635ec1238de103a9046e08d8e0105aa383208dc2e305ba37f2076c02b0d3a058a070d0371b2a43ac7fd87c71f7903460708158818f52b4a658089890e031a03dc07b00360222063c0d71e9102b6271833b0a5102ae140850e80ff02b40554047827200ac1ab8f2c803f16a400f898f099a144c03f8976803f16a40638991008e26242f189930d02007c1f48084818f031c4c5404790a203444c5401f8a42007c2378047130d034606880c78272031c49740d1932626442ff841f0d02263c09385170a7620449b7876908461d0c8e29330818f264c34080c712b9011e4c4899300f616a402387b5113501fe4c9898f053a25a44bb898f13261a1403f8ff9010902b60568fef03b23622056c1f104fd02ae7d68f5d03ca3582054cfbd1eca07946b4409b8cea40c433b4099a02e3a3416e903e80f701ec4c9408980f624ea036c00f04960ccc0cc40379086026443e803700da34fc6858e05049a4062036c037015221f4421806d011209347e481fb036615448aa809b1c7102266ee81fb03663e946da406d806e02a401783870ae2210c0cd859900960e2405581c505d201b46f285c9045a0a1c0568dfc80db00dc054804b03ca0f04017887d1aae1cb435b806d011203940478f98815321f442180a9049a406c0bf9018815321f44218e071bca05fc05440ab8de21d843758729078213ac2f38174806f21f4421901f1c16067404e90a11a1605fc69f90a9078200a41c38575006e42dc38b829103a607ec7558fe50096034437580ab0e52046c41d40d1809616640ce81c50e4a0ba411781b920fe02b616282c70d4d00de850817f215215d431f80ad057606cc6da8eab034a1544004803705ce1c9c1749153038a07347f240ad8782074c0fd8fe50b3216cc1e087810f0a1ca435a84eb015a142a064c20904c1030610c80c0816f256c3a8867c810b24940428917012a442c488860114c5021604291af1241021628b8925010a16a449291d7122648343da91b305910216a5e890c80ff163c8cd407b8b521a043c7802b00f625cc3ae85a880f701ec8cd80b70b5101ee08b8b730b51015e2499430808b03b4022820900fd011602b92bd097612cc0768789041e011458983e5081e353406481fd0b2a1244323818302f6124c068825705a232ac0d0808500f6191463a8cd71a5609d402581e080f716a40f1807b1841060e02b80450b2a) (ReplayFast.packedGroup 6 0x7ac039403b814a04e200cc00b006e095c00c85dd00ce01cc280803a80e717740554067801647aca2182f50c7a34842874065806e095c02bc00b04e644bc061404582da14c40bc80728077002c69d820105ca329a01bd067006e206c82b4037851e00dc1bb81c7019d00de5f082ed10690076005825e801f0024040800b001e00ec638801d23d60cf40d7401d801e00ec6388009001600dc336801d00ce03d200ec00f006e00ec3368c7107720014005801d1eaa371c76d80f51e860bdc20294a30a3d00de32b800f007631c426f800b006d007632b800f007631c426f800b003a00de06d8678803b003c01d83c90cae31c4005866d0032007409e810f2a8a348200ec00b001e00ec6388130801f170c005800f09be19d44268081003a00da007c03b02f205dc007808b00c9003e40d800b0076213400487b1261205e40bb84df000a0204007807d047e01140e881590f0e015c09186370216498403c8189055614c4845407982f600de1a88036808b04dc022403b89be0024040800f0016017c40d9499007601f433e831500f205fc7a78d5b03ee047203ec4c5049616443f6405f8012002c04d403b800a002c004805f0076048c033817909be206c03e85270cfa088ca8e839b211616449b4407d80120014040800b062a01e405a8f551e9e189c08e407b8016333ca158e4680f30024001833c80cb05f4004947b0012002c65e817d00ba001426f8065018219f4570820f03a201ce2ee850f0bb64c2411f40658016020402e884d23d60194107865f003a0c2a032c653001619dc3c381ae80bb002402f404581020af40be8005001600ac0228331109a031c33b404581020d4c01b404180163caa01bc00b1e79005600281d08007000c33683150276195c005805d20ce001400a8717016e1e2487e82fb006d0086a9d90730c32189c83a401582760ba4298800b21fa0bec00a802109964aa46968cdb1a0a33442b7859905b22e146528ae118ed008625d8020802b04ec87e82fb19da0014174800f001605e440d84ad03a20af407b80e501a6032c07d8073002a184c1038027008201941e1804502363d92010c13b19da0014174816d0a62002c03182bd01ee08d407280d3019603ec2d2881b2a3a010428783f50042105c96683b900ca01146ed8fc31f82165c7dc406581c2387a031c00502da14c40be824f03a101160f88d310dc21b9c8a98761038a16d47fe86191ffd01066a18d9b1aea35a46ca8d990c320eb2001c13b0cae05b4004800b0cea010483381930056001418a813b0a62002c17a80ed04ae09743c4822b0132052c02285230836000c20b8505079a532a022c02b15ce02740db80270f1200140058063015e1ae43798b6b00ca01141e6926107fa184c20980c480cb16242e28feb1a6a167a02dc2f502c5010609d90fd05ea002c32b867500ca01045894047a05e282201cd1af008d009601c800b004a010e12e814680730db40058009067a0bd4012825d01e900961b6816e8027002c7aa401183b63b92004c0090016544402d952f0013016c0128011002619b419993510012164c0d980050cca1c5c3c483150f0e15740e780378c7e002c7aa8f4f1e8611e47878d5b005e3b9200ac00b015235b400a82d903b63afa008c013004a004419c82bd006e010c00281650022016c009866d06660ce4012815300f201ec3b1881b095a4aec398803880f70094271800b039501e6298852f18da037a021c0130672419a01bc00b018500566b682d91d0207c46a4401189c6003c00a801100b6004c1998339004a002c1a980bf006e1994a344037801651a40058717020a10fc03c401580b6004c01284e3001e52640a980150672419c002833306a2016c336802509c6002c01b81cb00fe0c3c86580e30c4a433a01bc00b1a41004e01b84e300b6009403e9351001e0054009800b00860d540f74043806e003c27180150026010a01bc05b004a138c04180370102052405d82b502be2c5c261852302ce0ac40e840378106002c95c910703f201ec02d802501ba31c41aa80368107016c012866500f7002c0d7405b80b60204012800b067219dc15c95290ca62efc1388081001619dc15c8da680eb388c3138e1e80df436431390d680db00d404e8233080a2e0a032c00b01e9016e0058bbf004a138c02d806f059a375c4d782cb0aaa15742b1800d00da54e451b80650a62024a037c06f00b6002c0b1406f80160c2402d8bbf2ace002c185405ba0ce002c5df802504ba01d40378153288e1544ab3835500b601ec08180ff087e525403cc421061d01d6005952909ba19da037c00b177e009417984e300ea19d44ad8dc900dd01d60058bbf004a0bcc00e806f86aa002c869908f05ba3ae2032c00b177e0d5418583090511016e0a987f0804b138c005833b00b6009433b8ff102ba084c723402580b60cec0ab800b004a0a2c02d833b09c60cbc0e48cce804b016c043833b09c646740058081004a256c91b8355011d009603280250676016c0058639199d0196040833b09c6016c8ce800b043248dca9780d8804b001402d92bf001e020c032800b0676138c0378115004a05940de818b246e087a037c05b0676138c088405b8676003c0058179023e048403a807900b6562495c8c971fe24d641d1800b0056206c04892e1019a022202dc079001e0cec03a811f02ee))) (q (q (ReplayFast.packedGroup 6 0x7c00b800502ca008410a805d0006005c002800102ca008410a8019003e002c004865f0cde32f40508057001a0152010c001001600840d7400f801e52b2010c0190c720004a21800b26f900660018017000a00040b280810042007c012821500310096000800b028d005e00580010006005a010c01f0002000c00580210406016410c8217017606a2010c003000a00040b2821901020af400fc021000a002c00f8f548043008400080030016080c10e821902dd00860108001001600941248eda804b008400f80010006002c0028165057e3f0487480f721c215dc72b802521de4e947fe81db2246044a012c2832305008600f80010006002c81d80170009007e0008003001617840e8805901ee03f400f80211ee638fc81a857d0c3e100407586c10d52186c81e93a51f96076c0eb90372046161c1eb859d2ac1008600080030bc2074400580fd004210047a440218b92027400f8001000617840e8800b00b203f407b80e500421ae436086f30d5200ac019857d0bd600947298c99186e189472c8e551e9a167427e84ff028900962e4803f026e002c8c18773004a43447ff8d351a6e4ed418193b700a60bec1838305271a090a012c0fd00164e947f98ff7004a18942c8805b1ff500ae71991830ee63f0c9d28f648043000400185e10016016407280b300663b6a00fc001000617840e880fd01ee002c02c80e51d620ff400f803500425494059809d1c7d008600185e1001601640a080e51df21af43958d570ece1b04354857b0056172403685eb0a36222498a87ad23da14d408492bb1471007e00580010006178402c81d120663ed472785c90066549435c86f323061dcc86d93a51fe90066004809700bd000600f800b1a16256c01e8019000a00043c4915b0ade3c3c7aa8f4f1e861724313912c803f000c0058ef88003000c0058ef91a16002c0008f0e8033400c00e40019a16083c00c81d312b6002c1228005008a007c0108001005a189c0028012805b09d41228005013a002c01590e90b920dac314827b0de6437c07280e91caa10c4242951707a601ba000c275048a001404e800b062e0a9401690e906d61bdc37c86a50d7e06fc00080ae805b189c7aa401f808a09d41228005013a342c107801903a6256c005802b003e43a402685991cae018c1188b6b0a9643bc01683f7006e0ff407c843108fe0ee42d8877f0ec2454c382804680c71bdc37986a50dfe011e0e08317055100b602382a9005a1c0a023c3170d76077201bc0050102002c01583f722821bd4045808d21c202541928186803f011413a82451a16083c00c81ff03a6256c005801f06d61bdc37d86f30d4a1aa437f82a9062e07042a48037271501160ff800b1dc900de2e4824d07ee10048a086f50772437c7fb80d520d5007e4ad800b03fe007c83490d702d23fd2016c78303b9007e12685c90af644b200cc003001641648118245000a059485c803d12b642cc313801922b61e242a890ab0ef609d49db8fe8803342e42b886270b92074c0ff8fe90b32035410d83b907ee45049fa40038032000c93a90fd097e04d402280648007006400f8003006e0204016801b0c8a011c09f8172808f00244e5402d80360024023802d0129011e26a940f02a21a0454e402d8a2e006c01b8005046a002c4e189d123c646943d69065219e12848f686290a6d007e001801b003200dc11a800b005600b453d829320c9000e01b80810012089c00f8063008e006400282350016019c03980210c2a169c001842113a9000e0058079062a195c004807b000619d403b863f031e058422b407b897209940cb82c100ee063c5ec8951184501e632b841c80e700640058331017219dca17881b0c72056a033c0370102002400f806304ae002c03383310b7e01ec0aa81ae80cf00dc0408009008e095c11a800b00ce045c00787b102564daca374067806e095c00580671c8e161403d4067806e095c005866d04e5016e1eb9156808f00dc040802b001205d200fc037010200ac00f804700122892023c01f006e0204099401f806e020400f816b003e04fc17480370102049a00fc0370102007c0048a22803f00242898037046a020404a8a0d01e2191438a843f08ce113c03b801f2686288200cc0370102002400c805b01ce066c01b80810012006402d806301ce011c00584d500ce2f6449a82c30e0201dca6f80c502da01149354067801200dc040801900b62ce4031c0e717622e744ff84cd223d016e01b80810012006402382350036016c0c291f9138227f450285170a8e2adc21f844f010a4d0c501405b806e02040048019008e08a4015831700b6018c5fb82c306861c445c8871b23c9018e114800900b60c7c0158a17148a2224161849d0f45016e18b91d123f20c5c01b8081001200640238229142a0b0c28b8343181e1c4c388870f010a47b438d87a30a6a0c749c48a2f13b20aac0624047805600b4504809504f2011c0978194803300dc12b800b0032016c40d806300f6333c2aa815a80c700dc12b801900160bd40614019801200dc12b8235010205e400787b100320bec198936b04d6019c00184b300c5019e0048037046a020400580b5061e04943148f0e803300dc12b800b035e05e4898801880b7002c02d8e468043008487590e90c3a41ba01dc0350ece44dc05740198076002c01b82570032) (ReplayFast.packedGroup 5 0x35d46ca85c904ea00c42b886270eaa03541fb83a0806b097400580351e1d00b60058003201a1af435c86a50de600b483282330586357482540358422000c00580351ff600f481b403581de006c001800b0ae2189c01a8fcb19b2337404e85c90066006435c86c10de61aa49e085eb1bce0fec203868328d635743d18fe1067e1d6a01ac029035a0b7c1dc92cc804b0084833801704ba001400a831500560004001800b1a8637bc7118dfb1bbe17240ef8025042201d470f85710b3200bc06a821b22c6386a012d067002e09740058dfb0002350c0108ddf03be0014711802b002a006c18a87890cda386c0178e1e804300ac00a9067002e006c0fe8198803f02749e087550df2013c35f80328037097400280010006002c81f8d9d1c4e41dc878809d00661ae4379883d06d62dac72d9001201643ca00bd067000a0054015800100163d5c7aa8d5b1db6030c2be952f28560ba417b85851dca3fb47a74015a0ce002c9be8005008200ac001800b04ba005400f8269006a00fc010801700360b5480b809d00661ae4379836b16d63f84681909a8037008412e80050006002c7469005006d005e0f98005006a000c005801b05aa3a3400b8e288037000c00590171c8a005e2e4801700360a9a00fc02b0082005400f85892855007e12e80050002000c0058ec7207e367483b8e2721e2050c04e803303e61af435c86b30de601ac1b58b6b1cb6400468190f2802b097400280030016007c763903f20ee43b487882d50c4e427400a90010606434a00fc7e3001609a400f80218002002c0128d4a803f007c12e803f03ea001401a857101de008201fc00b1d320b548254035801606d2010c01f04ba000c005803505aa3a340108e98806b007c12e80030016405c82580218b92008401a401f8016007c75f4021813a00a405786bd0d660fdc202803f04ba0014000800b006e08943c48020807f002c0cc81ad007e050c01080710772040201fd2bd1d7500ae833800300163be4000800b0056356a01bce991d8600f4741402b805618fc0058037008600140058f551b8e3c3c772803d8b9200cc8a1937e806f00ac005803706063cf201bc00b086500ae00080030016419c002802b04ba356c77c8f551b8e3c3c01986b90de620f41b58e311dca1a8479e40358066189ca424033813a01a2016c04b037e071413a906e805718fc005827301ea47ac17a8f3c804b00040058d8705aa360a010c00b21560b54848401f801642cc16a9094803302740148b810465005e04f8048802b15c42e481f504ea1664aa8876103b90036001800b00c10006000800b1b8d0026001800b04060052000c0030002)) (q (ReplayFast.packedGroup 4 0x15ec20280011f4e027477c40018016001400182850026016489880010052001c08b83c1077e00447b99017206e0b4c33690228023101489a86bd0d721cac3798767242e08ca000c00b000a000c142801300b2001c01580011af231e463b8d9d1ad244c4007857d1b06014416982ad1b0e074c336866f1b2a0c0400840138002002c6ad800b20ce097456a906704ba001c00281170056000c0058f571df23c3c898800f013a006478e8f43165e00ec1df8341291d001e1428012800b0004001800b20ce001400b825d004200940038d99207641cc7fe803304ea077c02586bd0d721a94379854d0385001e0128021005600548338017003609740028003001600b43c493510f0e00c40138639000e03bc00f8fcb1fea19b404e80b11ff5007e8338005002e097401080250056005401687890062006c9a880270f0e18e4003831503be19b400f40078006067c005900d1d32013c8348fd72096027489a83870096041c003402d8036097400283150006002c0e98211006a00c4014802f201a013c7eb802d226900be001800b01de007c7e58ffb1fea0274058401f800a000c005801f206600bc81b401f805209d400f4031800a0004001800b1af2352c6bf8d7500a209d40188754806b08440d6801b0b2609740008003001600d46bc8d4b1afe) (ReplayFast.packedGroup 2 0x1c80030d3a0002001c02300033cd40018001000a0004040800906ee001a004c009001a0002004c0bb0001001e00e83370531001609680088003002c6e38285000a00ac001800b00260164000800f1ead0006005802b1eae002c7a1800b00060a140098059000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25673 : (runProg 6 (evenMask 217) (s25673,get4 s25673 0) p25673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h31 h62 h64 h70 h78 h80 h87 h90 h93 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25673 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R Z7566 u64 64),(R u1 Z3 1)⟩,⟨Z1019,Z4994,Z1019,Z1019⟩,⟨Z1959,(R (R (R Z5749 u93 93) u120 120) u127 127),Z1959,Z1959⟩,⟨Z2796,(R Z6990 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z180,(R Z4470 u93 93),Z7695,Z180⟩,⟨Z1161,(R Z5247 u93 93),Z1161,Z1161⟩,⟨(R Z2098 u120 120),(R Z6044 u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7210,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4694 u120 120),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1395,(R Z5397 u106 106),Z1395,Z1395⟩,⟨(R u109 Z2320 109),Z6518,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3546,(R (R (R Z7335 u16 16) u31 31) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4854 u93 93),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R Z1674 u80 80),(R Z5552 u87 87),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u49 Z2532 49),Z6834,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3794,Z7430,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4232 u106 106),Z7595,(R u65 Z31 65)⟩,⟨Z1038,Z5014,Z1038,Z1038⟩,⟨Z2006,(R (R Z5775 u106 106) u120 120),Z2006,Z2006⟩,⟨Z2847,(R Z7032 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z232 65),(R Z4527 u93 93),(R Z7737 u30 30),(R u65 Z232 65)⟩,⟨Z1219,Z5269,Z1219,Z1219⟩,⟨(R u43 Z2213 43),Z6206,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3319,Z7244,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z496 78),Z4746,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1421,Z5449,Z1421,Z1421⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z6628 u31 31) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3618,(R (R (R Z7354 u16 16) u31 31) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4876,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,(R Z5656 u93 93),Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3868,(R Z7452 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4316 u87 87),Z7633,(R u65 Z69 65)⟩,⟨Z1095,(R Z5038 u120 120),Z1095,Z1095⟩,⟨Z2050,(R Z5810 u127 127),Z2050,Z2050⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7115,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z310,Z4564,(R (R Z7774 u30 30) u31 31),Z310⟩,⟨Z1254,Z5293,Z1254,Z1254⟩,⟨(R u107 Z2236 107),Z6304,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3380,Z7288,Z3380,Z3380⟩⟩,⟨⟨Z573,(R Z4793 u106 106),Z573,Z573⟩,⟨Z1484,Z5476,Z1484,Z1484⟩,⟨(R Z2483 u80 80),(R Z6724 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3677,(R (R Z7379 u16 16) u80 80),Z3677,Z3677⟩⟩,⟨⟨Z958,Z4925,Z958,Z958⟩,⟨Z1853,Z5682,Z1853,Z1853⟩,⟨Z2670,(R (R (R Z6927 u16 16) u70 70) u80 80),Z2670,Z2670⟩,⟨Z3974,(R Z7485 u64 64),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z141,(R Z4366 u127 127),(R Z7663 u31 31),Z141⟩,⟨Z1132,Z5212,Z1132,Z1132⟩,⟨Z2066,(R (R Z5853 u106 106) u120 120),Z2066,Z2066⟩,⟨(R u124 Z3083 124),(R (R Z7176 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4626 u106 106),(R Z7839 u64 64),(R Z351 u87 87)⟩,⟨(R u26 Z1322 26),(R Z5326 u127 127),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2277 107),(R Z6448 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3488,(R (R (R Z7312 u16 16) u31 31) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z617 u80 80),(R Z4821 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R Z5521 u87 87) u93 93),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6785 u31 31),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3733,Z7406,Z3733,Z3733⟩⟩,⟨⟨Z996,Z4956,Z996,Z996⟩,⟨Z1886,(R Z5718 u93 93),Z1886,Z1886⟩,⟨Z2734,(R Z6959 u70 70),Z2734,Z2734⟩,⟨Z4060,(R Z7521 u64 64),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4117 u127 127),Z7574,(R u65 Z19 65)⟩,⟨Z1026,(R Z4998 u120 120),Z1026,Z1026⟩,⟨Z1964,(R Z5757 u120 120),Z1964,Z1964⟩,⟨Z2807,(R Z6996 u70 70),Z2807,Z2807⟩⟩,⟨⟨Z185,Z4484,(R (R Z7704 u30 30) u64 64),Z185⟩,⟨Z1204,(R Z5252 u106 106),Z1204,Z1204⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6070 u31 31) u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7223,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z429,(R (R Z4718 u120 120) u127 127),Z429,Z429⟩,⟨Z1407,(R (R Z5414 u120 120) u127 127),Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z6534 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3569,(R (R Z7339 u16 16) u80 80),Z3569,Z3569⟩⟩,⟨⟨(R Z746 u16 16),Z4860,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5561 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6858 u31 31),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3810,(R Z7435 u30 30),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4239 u120 120),(R (R Z7604 u30 30) u64 64),(R u1 Z36 1)⟩,⟨Z1042,(R Z5020 u127 127),Z1042,Z1042⟩,⟨Z2020,Z5789,Z2020,Z2020⟩,⟨Z2856,(R Z7052 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R Z244 u70 70),(R Z4536 u93 93),Z7750,(R Z244 u70 70)⟩,⟨Z1223,(R Z5276 u127 127),Z1223,Z1223⟩,⟨(R u43 Z2221 43),(R (R Z6234 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3328,(R Z7249 u31 31),Z3328,Z3328⟩⟩,⟨⟨(R u43 Z522 43),(R Z4770 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1430,(R Z5459 u93 93),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6664,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3633,(R (R Z7360 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u26 Z894 26),(R Z4882 u127 127),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u43 Z1789 43),(R (R Z5662 u93 93) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R Z6907 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3876,(R Z7459 u30 30),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4330,Z7641,(R u1 Z89 1)⟩,⟨Z1101,(R (R Z5046 u106 106) u127 127),Z1101,Z1101⟩,⟨Z2054,(R Z5819 u120 120),Z2054,Z2054⟩,⟨Z2999,(R (R Z7137 u30 30) u31 31),Z2999,Z2999⟩⟩,⟨⟨Z321,Z4572,(R Z7810 u31 31),Z321⟩,⟨Z1270,(R (R Z5299 u106 106) u120 120),Z1270,Z1270⟩,⟨(R u107 Z2240 107),Z6330,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3399,(R (R Z7294 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨(R Z588 u16 16),Z4803,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1490 u30 30) u31 31),Z5483,(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u49 Z2490 49),Z6750,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3684,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3684,Z3684⟩⟩,⟨⟨(R Z983 u87 87),Z4930,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,(R (R Z5694 u106 106) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2688 49),(R Z6933 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z4002,Z7491,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4378 u87 87) u93 93),(R Z7672 u64 64),Z161⟩,⟨(R Z1142 u70 70),(R Z5218 u120 120),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2076,(R (R Z5966 u16 16) u80 80),Z2076,Z2076⟩,⟨(R u124 Z3091 124),(R (R Z7184 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z356,(R Z4646 u127 127),(R Z7845 u64 64),Z356⟩,⟨Z1360,(R (R Z5336 u87 87) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2301 45),(R Z6462 u31 31),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3498,(R (R Z7321 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u45 Z634 45),Z4839,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5527 u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),(R Z6792 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3758,Z7412,Z3758,Z3758⟩⟩,⟨⟨Z1001,(R Z4967 u87 87),Z1001,Z1001⟩,⟨Z1890,(R Z5727 u93 93),Z1890,Z1890⟩,⟨(R u62 Z2754 62),(R (R Z6963 u31 31) u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨(R Z4068 u87 87),(R Z7530 u64 64),(R Z4068 u87 87),(R Z4068 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4196,Z7584,(R u65 Z23 65)⟩,⟨Z1030,(R Z5004 u93 93),Z1030,Z1030⟩,⟨Z1983,Z5763,Z1983,Z1983⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7003 u30 30) u70 70),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z189,Z4496,(R Z7717 u64 64),Z189⟩,⟨Z1209,(R Z5259 u93 93),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6100 u64 64) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7228,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4737 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,(R Z5423 u87 87),Z1411,Z1411⟩,⟨Z2329,Z6554,Z2329,Z2329⟩,⟨Z3591,(R (R Z7343 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R Z772 u80 80),(R Z4864 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1731,(R (R Z5572 u87 87) u106 106),Z1731,Z1731⟩,⟨(R u113 Z2556 113),Z6874,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3826,Z7440,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4258 u87 87),Z7615,(R u1 Z40 1)⟩,⟨Z1065,(R Z5025 u120 120),Z1065,Z1065⟩,⟨Z2032,(R Z5795 u127 127),Z2032,Z2032⟩,⟨(R Z2865 u64 64),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4540 u93 93) u120 120),Z7759,(R Z269 u14 14)⟩,⟨Z1241,(R Z5281 u120 120),Z1241,Z1241⟩,⟨(R u43 Z2225 43),(R (R (R Z6257 u16 16) u30 30) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3352,(R (R Z7257 u30 30) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u107 Z547 107),Z4776,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 Z1448 124),Z5466,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6696,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3652,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3652,Z3652⟩⟩,⟨⟨(R Z930 u90 90),(R Z4889 u106 106),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1819 107),(R Z5666 u106 106),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R (R (R Z6917 u16 16) u70 70) u80 80),Z2651,Z2651⟩,⟨Z3880,(R Z7465 u31 31),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4336,Z7647,(R u65 Z116 65)⟩,⟨Z1108,(R Z5194 u87 87),Z1108,Z1108⟩,⟨Z2058,(R Z5828 u120 120),Z2058,Z2058⟩,⟨(R u43 Z3018 43),Z7160,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z333,(R Z4588 u127 127),(R (R Z7816 u31 31) u64 64),Z333⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5309 u120 120) u127 127),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2246 43),(R Z6346 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3434,(R (R (R Z7298 u16 16) u30 30) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z599,(R Z4807 u106 106),Z599,Z599⟩,⟨(R (R Z1619 u87 87) u93 93),Z5489,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2506 113),(R (R Z6769 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3708,(R (R Z7392 u16 16) u80 80),Z3708,Z3708⟩⟩,⟨⟨(R Z988 u87 87),(R Z4936 u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,(R (R Z5704 u120 120) u127 127),Z1873,Z1873⟩,⟨(R u113 Z2713 113),(R (R Z6937 u30 30) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4012,Z7507,Z4012,Z4012⟩⟩⟩,⟨⟨⟨Z166,(R Z4388 u87 87),Z7683,Z166⟩,⟨(R Z1146 u70 70),(R Z5225 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2082,Z6010,Z2082,Z2082⟩,⟨(R u124 Z3096 124),Z7191,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z369,(R Z4670 u127 127),(R Z7851 u64 64),Z369⟩,⟨(R Z1383 u31 31),(R (R Z5372 u93 93) u127 127),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2310 45),Z6486,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3506,(R (R Z7327 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4843 u106 106),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1656,(R (R Z5537 u87 87) u93 93),Z1656,Z1656⟩,⟨(R u49 Z2523 49),Z6801,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3762,Z7419,Z3762,Z3762⟩⟩,⟨⟨Z1005,(R Z4971 u87 87),Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R Z5733 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6971 u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,⟨(R Z4080 u93 93),(R Z7544 u31 31),(R Z4080 u93 93),(R Z4080 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4208,(R Z7588 u30 30),(R u65 Z27 65)⟩,⟨Z1034,(R (R Z5008 u93 93) u120 120),Z1034,Z1034⟩,⟨(R Z1993 u70 70),Z5769,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2841,(R (R (R Z7015 u31 31) u64 64) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z193,(R Z4516 u93 93),(R Z7729 u64 64),Z193⟩,⟨Z1215,(R Z5263 u93 93),Z1215,Z1215⟩,⟨Z2177,(R Z6166 u64 64),Z2177,Z2177⟩,⟨(R Z3237 u31 31),(R Z7237 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z463,Z4742,Z463,Z463⟩,⟨(R u26 Z1415 26),(R (R Z5427 u87 87) u120 120),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2334 45),(R Z6568 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3614,(R (R Z7349 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4870 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R (R Z5580 u87 87) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z6880 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3831,(R Z7445 u31 31),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4284,Z7628,(R u1 Z45 1)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5031,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2046,(R Z5801 u127 127),Z2046,Z2046⟩,⟨(R u113 Z2928 113),Z7097,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4556,(R Z7765 u64 64),(R Z273 u14 14)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5287,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u107 Z2230 107),(R (R Z6282 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3372,(R (R Z7271 u31 31) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z556 107),(R Z4780 u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1458 124),(R Z5472 u127 127),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6710 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3660,(R (R (R Z7373 u16 16) u31 31) u80 80),Z3660,Z3660⟩⟩,⟨⟨(R Z934 u90 90),(R Z4897 u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1837,Z5673,Z1837,Z1837⟩,⟨(R u124 Z2662 124),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3884,(R Z7478 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4350,(R Z7651 u64 64),(R u65 Z126 65)⟩,⟨Z1123,Z5201,Z1123,Z1123⟩,⟨Z2062,(R (R Z5842 u106 106) u127 127),Z2062,Z2062⟩,⟨(R u107 Z3041 107),(R Z7171 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z347 u87 87),Z4604,(R Z7829 u64 64),(R Z347 u87 87)⟩,⟨(R u26 Z1315 26),Z5320,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2273 107),(R Z6397 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3463,(R (R Z7305 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z613 u80 80),(R Z4814 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5495 u106 106) u120 120),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2510 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3715,Z7399,Z3715,Z3715⟩⟩,⟨⟨Z992,(R Z4946 u106 106),Z992,Z992⟩,⟨Z1880,(R (R Z5711 u93 93) u106 106),Z1880,Z1880⟩,⟨(R u113 Z2720 113),(R Z6944 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R Z4046 u127 127),(R Z7513 u30 30),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨Z175,(R Z4402 u87 87),(R Z7688 u30 30),Z175⟩,⟨Z1152,(R (R Z5229 u87 87) u106 106),Z1152,Z1152⟩,⟨Z2090,(R Z6028 u64 64),Z2090,Z2090⟩,⟨(R u124 Z3101 124),Z7198,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z386,(R (R Z4678 u106 106) u120 120),Z386,Z386⟩,⟨Z1389,(R Z5378 u120 120),Z1389,Z1389⟩,⟨(R u109 Z2314 109),(R Z6502 u31 31),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3524,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z716 78),(R Z4850 u93 93),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1664,(R (R Z5545 u87 87) u106 106),Z1664,Z1664⟩,⟨(R u49 Z2527 49),(R Z6817 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3767,(R Z7425 u30 30),Z3767,Z3767⟩⟩,⟨⟨Z1009,(R (R Z4975 u87 87) u120 120),Z1009,Z1009⟩,⟨Z1949,(R (R (R Z5739 u93 93) u106 106) u120 120),Z1949,Z1949⟩,⟨(R Z2785 u126 126),(R Z6980 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z4092,Z7558,Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4104,Z7567,(R u1 Z4 1)⟩,⟨Z1021,Z4995,Z1021,Z1021⟩,⟨Z1960,Z5753,Z1960,Z1960⟩,⟨Z2797,(R (R Z6991 u64 64) u70 70),Z2797,Z2797⟩⟩,⟨⟨Z181,Z4474,(R Z7696 u64 64),Z181⟩,⟨Z1164,Z5249,Z1164,Z1164⟩,⟨(R Z2099 u120 120),(R Z6058 u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7214 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4696 u120 120),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1397,(R (R Z5407 u106 106) u127 127),Z1397,Z1397⟩,⟨(R u109 Z2321 109),Z6520,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3547,(R (R Z7336 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4855 u93 93) u120 120),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1677 u80 80),(R Z5554 u87 87),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2549 113),(R Z6838 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3795,Z7432,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R Z7596 u64 64),(R u65 Z32 65)⟩,⟨Z1039,(R Z5015 u106 106),Z1039,Z1039⟩,⟨Z2009,(R (R Z5778 u106 106) u127 127),Z2009,Z2009⟩,⟨Z2850,(R (R Z7033 u64 64) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z233 65),(R Z4533 u93 93),(R Z7739 u30 30),(R u65 Z233 65)⟩,⟨Z1220,Z5270,Z1220,Z1220⟩,⟨(R u43 Z2214 43),Z6218,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3321,Z7246,Z3321,Z3321⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4747 u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1424 26),(R Z5454 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6646,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3619,(R (R Z7356 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4877 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1781 u106 106),(R (R Z5657 u93 93) u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2605 113),(R Z6902 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3873,(R (R Z7453 u30 30) u31 31),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4326 u93 93),(R Z7634 u30 30),(R u65 Z70 65)⟩,⟨Z1096,(R Z5041 u127 127),Z1096,Z1096⟩,⟨Z2051,(R (R Z5813 u120 120) u127 127),Z2051,Z2051⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7125,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z315,(R Z4566 u106 106),(R (R (R Z7775 u30 30) u31 31) u64 64),Z315⟩,⟨(R u26 Z1255 26),(R Z5294 u120 120),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2237 107),(R Z6318 u31 31),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3388,(R Z7289 u64 64),Z3388,Z3388⟩⟩,⟨⟨Z579,Z4794,Z579,Z579⟩,⟨(R (R Z1487 u30 30) u31 31),(R Z5477 u120 120),(R (R Z1487 u30 30) u31 31),(R (R Z1487 u30 30) u31 31)⟩,⟨(R Z2484 u80 80),(R (R Z6730 u64 64) u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3680,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3680,Z3680⟩⟩,⟨⟨Z959,(R Z4926 u93 93),Z959,Z959⟩,⟨Z1856,(R Z5686 u127 127),Z1856,Z1856⟩,⟨(R u124 Z2674 124),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3976,(R Z7487 u64 64),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z158,(R Z4368 u127 127),(R Z7664 u31 31),Z158⟩,⟨Z1134,Z5213,Z1134,Z1134⟩,⟨Z2067,(R (R Z5856 u106 106) u127 127),Z2067,Z2067⟩,⟨(R u124 Z3085 124),(R (R Z7177 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4628 u106 106),(R Z7841 u64 64),(R Z352 u87 87)⟩,⟨(R u26 Z1323 26),(R Z5330 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6450,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3491,(R (R Z7316 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z618,(R (R Z4822 u87 87) u120 120),Z618,Z618⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R Z5522 u87 87),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2515 113),Z6786,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3735,Z7408,Z3735,Z3735⟩⟩,⟨⟨Z998,(R Z4960 u106 106),Z998,Z998⟩,⟨Z1887,(R (R Z5721 u93 93) u120 120),Z1887,Z1887⟩,⟨(R u62 Z2748 62),(R Z6960 u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩,⟨Z4062,Z7525,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4118 u127 127),Z7576,(R u65 Z20 65)⟩,⟨Z1027,(R Z5001 u127 127),Z1027,Z1027⟩,⟨Z1967,(R Z5760 u127 127),Z1967,Z1967⟩,⟨Z2810,(R Z6997 u70 70),Z2810,Z2810⟩⟩,⟨⟨Z186,Z4488,(R Z7707 u31 31),Z186⟩,⟨Z1206,(R Z5254 u120 120),Z1206,Z1206⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6072 u31 31) u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),Z7225,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4720 u120 120) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,(R (R Z5420 u87 87) u93 93),Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R Z6536 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3572,(R (R Z7340 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4861,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5566 u87 87) u106 106),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6860 u31 31),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3816,(R Z7436 u31 31),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4240 u120 120),(R Z7608 u31 31),(R u1 Z37 1)⟩,⟨Z1044,Z5021,Z1044,Z1044⟩,⟨Z2021,(R Z5790 u106 106),Z2021,Z2021⟩,⟨Z2859,(R (R Z7056 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z251,(R (R Z4537 u93 93) u120 120),(R Z7753 u64 64),Z251⟩,⟨Z1224,Z5277,Z1224,Z1224⟩,⟨(R u43 Z2222 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3337,Z7253,Z3337,Z3337⟩⟩,⟨⟨(R u43 Z531 43),Z4772,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1445,(R (R Z5463 u93 93) u127 127),Z1445,Z1445⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6682,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3635,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z906,(R Z4883 u106 106),Z906,Z906⟩,⟨Z1807,Z5663,Z1807,Z1807⟩,⟨Z2628,(R Z6913 u70 70),Z2628,Z2628⟩,⟨Z3877,(R (R Z7460 u30 30) u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4331,(R Z7642 u64 64),(R u1 Z91 1)⟩,⟨Z1102,(R Z5047 u120 120),Z1102,Z1102⟩,⟨Z2055,(R Z5823 u106 106),Z2055,Z2055⟩,⟨(R u43 Z3011 43),(R Z7149 u31 31),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z328,(R Z4574 u120 120),(R (R Z7811 u31 31) u64 64),Z328⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5302 u106 106) u127 127),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2241 107),Z6332,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3401,(R (R Z7295 u16 16) u80 80),Z3401,Z3401⟩⟩,⟨⟨(R Z590 u16 16),Z4804,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u78 Z1559 78),(R Z5484 u120 120),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2491 49),(R Z6763 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3686,(R (R Z7388 u16 16) u80 80),Z3686,Z3686⟩⟩,⟨⟨(R Z984 u87 87),(R Z4931 u106 106),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1867,(R (R Z5697 u106 106) u127 127),Z1867,Z1867⟩,⟨(R u49 Z2694 49),(R Z6934 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z4004,(R Z7500 u64 64),Z4004,Z4004⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4380 u87 87) u93 93),(R Z7677 u64 64),Z162⟩,⟨Z1143,(R Z5221 u127 127),Z1143,Z1143⟩,⟨Z2077,Z5970,Z2077,Z2077⟩,⟨(R u124 Z3092 124),(R (R Z7186 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z357,(R Z4648 u127 127),(R Z7847 u64 64),Z357⟩,⟨Z1362,Z5353,Z1362,Z1362⟩,⟨(R u45 Z2305 45),Z6466,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3500,(R (R Z7322 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u45 Z638 45),Z4840,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1652,(R (R Z5531 u87 87) u127 127),Z1652,Z1652⟩,⟨(R u113 Z2519 113),Z6794,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3759,Z7413,Z3759,Z3759⟩⟩,⟨⟨Z1002,(R (R Z4968 u87 87) u93 93),Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R (R Z5728 u93 93) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2757,(R Z6967 u70 70),Z2757,Z2757⟩,⟨Z4074,(R (R Z7531 u30 30) u31 31),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4198 u87 87),Z7585,(R u65 Z24 65)⟩,⟨Z1031,(R Z5005 u93 93),Z1031,Z1031⟩,⟨Z1990,(R Z5764 u120 120),Z1990,Z1990⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z7005 u30 30) u70 70),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z190,(R Z4510 u127 127),(R Z7722 u64 64),Z190⟩,⟨Z1210,(R Z5260 u93 93),Z1210,Z1210⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6108 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7231,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),Z4739,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R Z5424 u87 87),Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6556,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3595,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z773 u80 80),(R Z4867 u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1742,(R (R (R Z5573 u87 87) u106 106) u120 120),Z1742,Z1742⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3827,Z7442,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4260 u87 87),(R Z7617 u64 64),(R u1 Z41 1)⟩,⟨Z1067,(R Z5028 u127 127),Z1067,Z1067⟩,⟨Z2035,(R Z5796 u106 106),Z2035,Z2035⟩,⟨(R Z2866 u64 64),(R Z7081 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z270,(R (R Z4550 u93 93) u127 127),(R Z7762 u64 64),Z270⟩,⟨Z1244,(R Z5284 u127 127),Z1244,Z1244⟩,⟨(R u107 Z2226 107),(R (R Z6266 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,(R Z7263 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u107 Z548 107),Z4777,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1449 124),(R Z5467 u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2435,(R Z6698 u64 64),Z2435,Z2435⟩,⟨Z3653,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3653,Z3653⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4890 u106 106) u120 120),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1827 107),Z5667,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2652 u60 60),(R (R (R Z6918 u16 16) u70 70) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3881,(R (R Z7467 u31 31) u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4340,Z7648,(R u65 Z117 65)⟩,⟨Z1111,Z5196,Z1111,Z1111⟩,⟨Z2059,(R Z5831 u127 127),Z2059,Z2059⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7162 u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z335,Z4592,(R (R Z7817 u31 31) u64 64),Z335⟩,⟨(R u26 Z1309 26),(R Z5313 u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2247 43),(R Z6348 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3439,(R (R (R Z7299 u16 16) u31 31) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z605,Z4808,Z605,Z605⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R Z5490 u120 120),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2507 113),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3710,(R (R Z7393 u16 16) u80 80),Z3710,Z3710⟩⟩,⟨⟨Z989,Z4940,Z989,Z989⟩,⟨Z1876,(R Z5708 u93 93),Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R (R Z6938 u31 31) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z4016,Z7509,Z4016,Z4016⟩⟩⟩,⟨⟨⟨Z167,(R Z4392 u87 87),(R Z7684 u64 64),Z167⟩,⟨(R Z1147 u70 70),(R Z5226 u87 87),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2084,Z6012,Z2084,Z2084⟩,⟨(R u124 Z3098 124),Z7192,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4672 u127 127),(R Z7852 u64 64),(R Z377 u16 16)⟩,⟨(R Z1385 u31 31),Z5375,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2311 45),(R Z6490 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3517,(R (R Z7328 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u109 Z657 109),Z4844,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1658,(R (R (R Z5538 u87 87) u93 93) u120 120),Z1658,Z1658⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3763,(R Z7422 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z1006,(R Z4972 u87 87),Z1006,Z1006⟩,⟨(R u109 Z1936 109),(R (R Z5734 u93 93) u120 120),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6972 u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,⟨Z4082,(R (R Z7545 u31 31) u64 64),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4212 u93 93),Z7590,(R u65 Z28 65)⟩,⟨Z1035,(R (R Z5011 u93 93) u127 127),Z1035,Z1035⟩,⟨(R Z1994 u70 70),(R Z5770 u120 120),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2843,(R (R Z7021 u64 64) u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z195 1),(R Z4520 u93 93),(R Z7731 u64 64),(R u1 Z195 1)⟩,⟨Z1216,(R (R Z5264 u93 93) u120 120),Z1216,Z1216⟩,⟨Z2178,(R (R Z6170 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u124 Z3309 124),Z7238,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u26 Z469 26),Z4743,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1416 26),(R (R Z5430 u87 87) u127 127),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6614 u31 31),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3615,(R (R Z7351 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4871,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,(R (R (R Z5583 u87 87) u120 120) u127 127),Z1769,Z1769⟩,⟨(R u49 Z2588 49),(R Z6882 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3854,Z7447,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4296,(R Z7629 u64 64),(R u65 Z63 65)⟩,⟨(R Z1091 u87 87),(R Z5032 u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2047,(R (R Z5803 u106 106) u120 120),Z2047,Z2047⟩,⟨(R u113 Z2934 113),(R Z7099 u31 31),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,Z4558,(R Z7767 u64 64),Z300⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5288 u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2232 107),(R (R Z6288 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3373,(R Z7277 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z557 107),(R Z4783 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1459 124),Z5473,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6712 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3671,(R (R (R Z7374 u16 16) u31 31) u80 80),Z3671,Z3671⟩⟩,⟨⟨Z936,(R (R Z4900 u120 120) u127 127),Z936,Z936⟩,⟨Z1841,(R Z5679 u127 127),Z1841,Z1841⟩,⟨(R u124 Z2663 124),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3885,Z7480,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,(R Z7656 u30 30),(R u65 Z127 65)⟩,⟨Z1126,(R Z5202 u106 106),Z1126,Z1126⟩,⟨Z2063,(R Z5843 u120 120),Z2063,Z2063⟩,⟨(R u107 Z3045 107),(R Z7172 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z348,(R Z4608 u120 120),(R Z7831 u64 64),Z348⟩,⟨(R u26 Z1316 26),(R Z5321 u106 106),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6398 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3464,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4815 u87 87) u93 93),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R Z5498 u106 106) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2511 113),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3719,(R Z7402 u30 30),Z3719,Z3719⟩⟩,⟨⟨Z993,(R Z4951 u127 127),Z993,Z993⟩,⟨Z1882,(R Z5712 u93 93),Z1882,Z1882⟩,⟨(R u113 Z2725 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨(R Z4048 u127 127),(R Z7514 u31 31),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨Z176,(R Z4404 u87 87),(R Z7689 u31 31),Z176⟩,⟨Z1154,(R Z5230 u87 87),Z1154,Z1154⟩,⟨Z2093,(R Z6034 u70 70),Z2093,Z2093⟩,⟨(R u124 Z3102 124),Z7200,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z389,(R (R Z4680 u106 106) u120 120),Z389,Z389⟩,⟨Z1391,(R Z5381 u127 127),Z1391,Z1391⟩,⟨(R u109 Z2315 109),(R Z6504 u31 31),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3525,(R (R Z7332 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4851 u93 93),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1666,(R Z5546 u87 87),Z1666,Z1666⟩,⟨(R u49 Z2528 49),Z6824,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3773,(R Z7426 u31 31),Z3773,Z3773⟩⟩,⟨⟨Z1016,(R (R Z4978 u87 87) u127 127),Z1016,Z1016⟩,⟨Z1953,(R (R (R Z5742 u93 93) u106 106) u127 127),Z1953,Z1953⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z6981 u64 64) u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,⟨Z4094,(R Z7560 u64 64),Z4094,Z4094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4106 u120 120),Z7568,(R u1 Z8 1)⟩,⟨Z1024,(R Z4996 u106 106),Z1024,Z1024⟩,⟨Z1962,Z5754,Z1962,Z1962⟩,⟨Z2801,(R (R Z6992 u30 30) u70 70),Z2801,Z2801⟩⟩,⟨⟨Z182,Z4476,(R (R Z7697 u30 30) u31 31),Z182⟩,⟨(R Z1173 u31 31),Z5250,(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R Z2100 u120 120),(R Z6062 u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u45 Z3121 45),Z7216,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4706 u127 127),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1403,(R Z5408 u120 120),Z1403,Z1403⟩,⟨(R u109 Z2322 109),(R Z6530 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3551,(R (R Z7337 u16 16) u80 80),Z3551,Z3551⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4858 u93 93) u127 127),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1678,(R (R Z5555 u87 87) u120 120),Z1678,Z1678⟩,⟨(R u113 Z2550 113),Z6844,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3799,(R Z7433 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4237 u120 120),(R (R Z7597 u30 30) u31 31),(R u65 Z34 65)⟩,⟨Z1040,Z5016,Z1040,Z1040⟩,⟨Z2017,(R Z5779 u120 120),Z2017,Z2017⟩,⟨Z2852,(R (R Z7035 u64 64) u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z237 65),(R Z4534 u93 93),(R (R Z7740 u30 30) u64 64),(R u65 Z237 65)⟩,⟨Z1221,(R Z5271 u106 106),Z1221,Z1221⟩,⟨(R u43 Z2216 43),(R Z6230 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3322,(R Z7247 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z512,(R Z4750 u127 127),Z512,Z512⟩,⟨(R u26 Z1425 26),(R Z5455 u93 93),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6650 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3620,(R (R Z7358 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4878,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1782 u106 106),(R Z5658 u93 93),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2613 113),(R Z6905 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3874,(R Z7455 u30 30),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4328 u93 93),Z7639,(R u65 Z71 65)⟩,⟨Z1098,(R Z5042 u106 106),Z1098,Z1098⟩,⟨Z2052,(R Z5817 u106 106),Z2052,Z2052⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7127 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z318,(R Z4568 u106 106),(R Z7783 u30 30),Z318⟩,⟨(R u26 Z1257 26),(R Z5297 u127 127),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u107 Z2238 107),Z6326,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3392,(R Z7291 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z586 u16 16),(R Z4795 u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1488 u30 30) u31 31),(R Z5480 u127 127),(R (R Z1488 u30 30) u31 31),(R (R Z1488 u30 30) u31 31)⟩,⟨(R Z2485 u80 80),(R (R Z6732 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3682,(R (R Z7384 u16 16) u80 80),Z3682,Z3682⟩⟩,⟨⟨Z960,Z4927,Z960,Z960⟩,⟨Z1859,(R Z5687 u106 106),Z1859,Z1859⟩,⟨(R Z2677 u120 120),(R (R (R Z6930 u16 16) u70 70) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3984,(R Z7488 u64 64),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z159,(R Z4374 u87 87),(R (R Z7666 u31 31) u64 64),Z159⟩,⟨Z1136,(R Z5216 u106 106),Z1136,Z1136⟩,⟨Z2068,(R (R (R Z5859 u106 106) u120 120) u127 127),Z2068,Z2068⟩,⟨(R u124 Z3087 124),(R (R Z7178 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z353,Z4632,(R Z7842 u64 64),Z353⟩,⟨(R u26 Z1327 26),(R Z5333 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2299 45),Z6454,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3495,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4825 u87 87) u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R Z5524 u87 87),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u113 Z2516 113),Z6788,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3739,(R Z7410 u64 64),Z3739,Z3739⟩⟩,⟨⟨Z999,Z4961,Z999,Z999⟩,⟨Z1888,(R (R Z5724 u93 93) u127 127),Z1888,Z1888⟩,⟨(R u62 Z2749 62),(R Z6961 u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩,⟨Z4064,Z7527,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4119 u127 127),(R Z7577 u64 64),(R u65 Z21 65)⟩,⟨Z1028,(R Z5002 u93 93),Z1028,Z1028⟩,⟨Z1972,Z5761,Z1972,Z1972⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6999 u70 70),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z187,(R Z4492 u106 106),(R Z7710 u31 31),Z187⟩,⟨Z1207,(R Z5257 u127 127),Z1207,Z1207⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6094 u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),(R Z7226 u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4734,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,(R Z5421 u87 87),Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z6540 u31 31),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3575,(R (R Z7341 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4862 u106 106),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5567 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6862 u31 31) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3817,Z7437,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4250 u127 127),(R Z7609 u31 31),(R u1 Z38 1)⟩,⟨Z1045,Z5022,Z1045,Z1045⟩,⟨Z2022,Z5791,Z2022,Z2022⟩,⟨(R Z2861 u64 64),(R (R (R Z7060 u16 16) u31 31) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z263,(R (R Z4538 u93 93) u120 120),Z7757,Z263⟩,⟨Z1238,Z5278,Z1238,Z1238⟩,⟨(R u43 Z2223 43),(R (R Z6250 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3339,Z7255,Z3339,Z3339⟩⟩,⟨⟨(R u107 Z542 107),(R Z4773 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1446 124),Z5464,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6686 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3641,(R (R (R (R Z7362 u16 16) u30 30) u31 31) u80 80),Z3641,Z3641⟩⟩,⟨⟨Z921,Z4884,Z921,Z921⟩,⟨(R u107 Z1815 107),Z5664,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2647,(R Z6915 u70 70),Z2647,Z2647⟩,⟨Z3878,(R Z7463 u31 31),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4332,(R Z7643 u30 30),(R u1 Z100 1)⟩,⟨Z1105,(R Z5050 u127 127),Z1105,Z1105⟩,⟨Z2056,(R (R Z5824 u106 106) u120 120),Z2056,Z2056⟩,⟨(R u43 Z3015 43),(R (R Z7151 u31 31) u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z330,(R Z4576 u120 120),(R Z7812 u31 31),Z330⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5303 u120 120),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2243 43),Z6334,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3432,(R (R Z7296 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R Z591 u16 16),Z4805,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z5487 u127 127),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u49 Z2495 49),(R (R Z6766 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3688,(R (R Z7389 u16 16) u80 80),Z3688,Z3688⟩⟩,⟨⟨(R Z985 u87 87),Z4932,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,(R Z5698 u120 120),Z1869,Z1869⟩,⟨(R u113 Z2708 113),(R Z6935 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4008 u93 93),Z7502,(R Z4008 u93 93),(R Z4008 u93 93)⟩⟩⟩,⟨⟨⟨Z164,(R Z4382 u87 87),Z7680,Z164⟩,⟨(R Z1144 u70 70),(R Z5223 u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2079,Z5972,Z2079,Z2079⟩,⟨(R u124 Z3093 124),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z359,(R Z4652 u106 106),(R Z7848 u64 64),Z359⟩,⟨(R Z1381 u31 31),(R Z5363 u93 93),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2306 45),Z6468,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3501,(R (R (R Z7323 u16 16) u30 30) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4841,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1653,(R (R Z5532 u87 87) u93 93),Z1653,Z1653⟩,⟨(R u113 Z2521 113),Z6795,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3760,(R Z7414 u30 30),Z3760,Z3760⟩⟩,⟨⟨Z1003,(R Z4969 u87 87),Z1003,Z1003⟩,⟨(R u109 Z1918 109),(R (R Z5731 u93 93) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2770,(R Z6969 u70 70),Z2770,Z2770⟩,⟨Z4076,(R Z7537 u30 30),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4200 u87 87),Z7586,(R u65 Z25 65)⟩,⟨Z1032,(R (R Z5006 u93 93) u106 106),Z1032,Z1032⟩,⟨(R Z1991 u70 70),(R Z5767 u127 127),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z7012 u31 31) u70 70),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z191,(R Z4512 u127 127),(R Z7726 u64 64),Z191⟩,⟨Z1211,(R Z5261 u93 93),Z1211,Z1211⟩,⟨Z2175,(R Z6140 u31 31),Z2175,Z2175⟩,⟨(R (R Z3235 u31 31) u64 64),Z7234,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z455,(R Z4740 u93 93),Z455,Z455⟩,⟨Z1413,(R (R Z5425 u87 87) u106 106),Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z6558,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3596,(R (R (R Z7345 u16 16) u31 31) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R Z774 u80 80),Z4868,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1754,(R (R (R Z5576 u87 87) u106 106) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R Z6877 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3829,(R Z7443 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4268,(R Z7622 u64 64),(R u1 Z42 1)⟩,⟨Z1078,Z5029,Z1078,Z1078⟩,⟨Z2043,Z5797,Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R Z7087 u31 31),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4552 u93 93) u127 127),Z7763,(R Z271 u14 14)⟩,⟨(R Z1248 u87 87),Z5285,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2228 107),(R (R Z6278 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3357,(R (R Z7264 u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u107 Z551 107),(R Z4778 u106 106),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1456,Z5468,Z1456,Z1456⟩,⟨(R Z2456 u64 64),(R Z6706 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3654,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3654,Z3654⟩⟩,⟨⟨Z932,(R (R Z4893 u106 106) u127 127),Z932,Z932⟩,⟨(R u107 Z1828 107),(R Z5668 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u60 60),(R (R (R Z6919 u16 16) u70 70) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3882,(R Z7473 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4346 u106 106),Z7649,(R u65 Z118 65)⟩,⟨Z1114,(R Z5197 u93 93),Z1114,Z1114⟩,⟨Z2060,(R (R Z5834 u120 120) u127 127),Z2060,Z2060⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7166 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z341,Z4594,(R Z7822 u64 64),Z341⟩,⟨(R u26 Z1310 26),Z5318,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2249 43),(R Z6370 u31 31),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3460,(R (R Z7301 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z606,(R Z4809 u120 120),Z606,Z606⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z5493 u127 127),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u113 Z2508 113),(R (R (R Z6771 u16 16) u31 31) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3712,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3712,Z3712⟩⟩,⟨⟨Z990,Z4942,Z990,Z990⟩,⟨Z1878,(R Z5709 u93 93),Z1878,Z1878⟩,⟨(R u113 Z2718 113),(R Z6939 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4032,Z7510,Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4398 u87 87) u106 106),(R Z7686 u64 64),Z172⟩,⟨Z1149,(R Z5227 u87 87),Z1149,Z1149⟩,⟨Z2086,Z6022,Z2086,Z2086⟩,⟨(R u124 Z3099 124),(R Z7193 u30 30),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4674 u106 106),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1387,(R Z5376 u106 106),Z1387,Z1387⟩,⟨(R u45 Z2312 45),(R Z6492 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3519,(R (R Z7329 u16 16) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u109 Z659 109),(R Z4848 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1660,(R (R (R Z5541 u87 87) u93 93) u127 127),Z1660,Z1660⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3764,Z7423,Z3764,Z3764⟩⟩,⟨⟨Z1007,(R (R Z4973 u87 87) u106 106),Z1007,Z1007⟩,⟨Z1939,(R (R Z5737 u93 93) u127 127),Z1939,Z1939⟩,⟨(R Z2783 u120 120),(R (R Z6973 u30 30) u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z4084,(R Z7551 u64 64),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4214,Z7592,(R u65 Z29 65)⟩,⟨Z1036,Z5012,Z1036,Z1036⟩,⟨(R Z1995 u70 70),(R Z5773 u127 127),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2844,(R (R Z7026 u64 64) u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u1 Z200 1),(R Z4524 u93 93),(R Z7732 u64 64),(R u1 Z200 1)⟩,⟨Z1217,(R (R Z5267 u93 93) u127 127),Z1217,Z1217⟩,⟨Z2180,Z6186,Z2180,Z2180⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),(R Z7239 u30 30),(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4744,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1418,Z5444,Z1418,Z1418⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6618 u31 31),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3616,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4872 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1778 u106 106),(R Z5653 u93 93),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2602 113),(R Z6883 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3861,Z7449,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4312 u127 127),(R Z7631 u64 64),(R u65 Z64 65)⟩,⟨(R Z1093 u93 93),(R Z5035 u127 127),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2048,(R (R Z5806 u106 106) u127 127),Z2048,Z2048⟩,⟨(R u113 Z2937 113),Z7104,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z308,Z4560,(R Z7768 u64 64),Z308⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5291 u127 127),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2233 107),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3375,(R Z7282 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u107 Z558 107),(R Z4785 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1460 u90 90),Z5474,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6715 u16 16) u70 70) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3672,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),Z3672,Z3672⟩⟩,⟨⟨Z941,Z4921,Z941,Z941⟩,⟨Z1850,Z5680,Z1850,Z1850⟩,⟨Z2664,(R (R (R (R Z6924 u16 16) u31 31) u70 70) u80 80),Z2664,Z2664⟩,⟨Z3886,(R Z7482 u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4354 u120 120),(R (R Z7659 u30 30) u64 64),(R u65 Z128 65)⟩,⟨Z1128,Z5203,Z1128,Z1128⟩,⟨Z2064,(R Z5846 u127 127),Z2064,Z2064⟩,⟨(R u124 Z3080 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4618 u127 127),(R Z7832 u64 64),(R Z349 u87 87)⟩,⟨(R u26 Z1317 26),Z5322,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2275 107),(R Z6399 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3465,(R (R Z7307 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z615,(R Z4816 u87 87),Z615,Z615⟩,⟨Z1625,(R Z5502 u127 127),Z1625,Z1625⟩,⟨(R u113 Z2512 113),Z6779,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3721,(R Z7403 u31 31),Z3721,Z3721⟩⟩,⟨⟨Z994,(R Z4952 u87 87),Z994,Z994⟩,⟨Z1884,(R (R Z5713 u93 93) u120 120),Z1884,Z1884⟩,⟨(R u113 Z2726 113),(R Z6949 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z4054,Z7517,Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4408 u87 87) u120 120),Z7691,Z178⟩,⟨Z1158,(R (R Z5231 u87 87) u120 120),Z1158,Z1158⟩,⟨(R Z2096 u120 120),(R (R (R Z6038 u16 16) u70 70) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z3103 124),(R Z7201 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z398,(R (R Z4690 u106 106) u127 127),Z398,Z398⟩,⟨Z1392,(R Z5389 u127 127),Z1392,Z1392⟩,⟨(R u109 Z2316 109),Z6506,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3540,(R (R Z7333 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4852 u93 93),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1669,(R (R Z5547 u87 87) u120 120),Z1669,Z1669⟩,⟨(R u49 Z2529 49),Z6827,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3774,Z7428,Z3774,Z3774⟩⟩,⟨⟨Z1017,(R Z4991 u93 93),Z1017,Z1017⟩,⟨Z1955,(R (R Z5743 u93 93) u120 120),Z1955,Z1955⟩,⟨Z2787,(R Z6982 u70 70),Z2787,Z2787⟩,⟨Z4096,(R Z7563 u64 64),Z4096,Z4096⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u120 120),(R Z7569 u30 30),(R u1 Z18 1)⟩,⟨Z1025,Z4997,Z1025,Z1025⟩,⟨Z1963,Z5756,Z1963,Z1963⟩,⟨Z2802,(R Z6994 u70 70),Z2802,Z2802⟩⟩,⟨⟨Z184,Z4482,(R Z7703 u30 30),Z184⟩,⟨Z1201,Z5251,Z1201,Z1201⟩,⟨(R Z2101 u120 120),(R Z6064 u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R (R Z3153 u93 93) u126 126) u127 127),Z7217,(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R (R Z3153 u93 93) u126 126) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4708 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z5411 u127 127),Z1404,Z1404⟩,⟨(R u109 Z2323 109),(R Z6532 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3564,(R (R Z7338 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z724,Z4859,Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5560 u87 87) u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6847 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3800,Z7434,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z35,(R Z4238 u120 120),(R Z7601 u30 30),Z35⟩,⟨Z1041,(R Z5017 u120 120),Z1041,Z1041⟩,⟨Z2018,(R (R Z5785 u120 120) u127 127),Z2018,Z2018⟩,⟨Z2853,(R (R Z7036 u64 64) u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z239 65),(R Z4535 u93 93),(R (R Z7747 u31 31) u64 64),(R u65 Z239 65)⟩,⟨Z1222,(R Z5273 u120 120),Z1222,Z1222⟩,⟨(R u43 Z2218 43),(R Z6232 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3325,(R Z7248 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u43 Z519 43),Z4768,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1427 26),(R (R Z5458 u93 93) u106 106),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6652 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3632,(R (R Z7359 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4879 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R (R Z5659 u93 93) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z6906 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3875,(R Z7457 u30 30),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4329,Z7640,(R Z87 u70 70)⟩,⟨Z1099,(R (R Z5043 u106 106) u120 120),Z1099,Z1099⟩,⟨Z2053,Z5818,Z2053,Z2053⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),Z7134,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z320,Z4570,(R Z7809 u31 31),Z320⟩,⟨(R u26 Z1258 26),(R Z5298 u106 106),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2239 107),Z6328,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3395,(R Z7292 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R Z587 u16 16),(R Z4799 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1489 u30 30) u31 31),Z5481,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R Z2486 u80 80),(R Z6747 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3683,(R (R Z7385 u16 16) u80 80),Z3683,Z3683⟩⟩,⟨⟨Z982,Z4929,Z982,Z982⟩,⟨Z1862,(R Z5693 u106 106),Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R Z3996 u87 87),Z7490,(R Z3996 u87 87),(R Z3996 u87 87)⟩⟩⟩,⟨⟨⟨Z160,(R Z4376 u87 87),Z7667,Z160⟩,⟨Z1139,Z5217,Z1139,Z1139⟩,⟨Z2069,(R (R Z5865 u120 120) u127 127),Z2069,Z2069⟩,⟨(R u124 Z3089 124),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z354,(R Z4636 u120 120),Z7843,Z354⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5335 u87 87),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u45 Z2300 45),Z6456,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3496,(R (R Z7320 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u45 Z633 45),(R Z4838 u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5526 u87 87) u106 106),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2517 113),Z6790,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3756,Z7411,Z3756,Z3756⟩⟩,⟨⟨Z1000,(R Z4965 u127 127),Z1000,Z1000⟩,⟨Z1889,(R (R Z5726 u93 93) u106 106),Z1889,Z1889⟩,⟨Z2750,(R (R Z6962 u30 30) u70 70),Z2750,Z2750⟩,⟨(R Z4066 u87 87),Z7529,(R Z4066 u87 87),(R Z4066 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4120 u127 127),Z7578,(R u65 Z22 65)⟩,⟨Z1029,(R Z5003 u93 93),Z1029,Z1029⟩,⟨Z1981,(R Z5762 u106 106),Z1981,Z1981⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7000 u64 64) u70 70),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z188,Z4494,(R (R Z7711 u31 31) u64 64),Z188⟩,⟨Z1208,(R Z5258 u93 93),Z1208,Z1208⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6098 u64 64) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7227,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4736,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z5422 u87 87),Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z6548,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3589,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4863,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5568 u87 87) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6868 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3825,Z7438,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4252 u127 127),(R (R Z7611 u31 31) u64 64),(R u1 Z39 1)⟩,⟨Z1046,(R Z5023 u106 106),Z1046,Z1046⟩,⟨Z2029,(R Z5792 u120 120),Z2029,Z2029⟩,⟨(R Z2864 u64 64),(R (R Z7065 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4539 u93 93) u120 120),(R Z7758 u64 64),(R Z268 u14 14)⟩,⟨Z1239,Z5280,Z1239,Z1239⟩,⟨(R u43 Z2224 43),(R (R Z6254 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3351,(R Z7256 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z545 107),Z4774,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1447,Z5465,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6694,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3649,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3649,Z3649⟩⟩,⟨⟨Z922,(R Z4885 u120 120),Z922,Z922⟩,⟨(R u107 Z1818 107),Z5665,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u60 60),(R (R Z6916 u64 64) u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3879,(R Z7464 u31 31),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4334,Z7646,(R u65 Z115 65)⟩,⟨Z1107,(R (R Z5053 u120 120) u127 127),Z1107,Z1107⟩,⟨Z2057,(R (R Z5827 u106 106) u127 127),Z2057,Z2057⟩,⟨(R u43 Z3016 43),(R Z7157 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z331,(R Z4586 u127 127),(R (R Z7814 u31 31) u64 64),Z331⟩,⟨(R Z1304 u90 90),(R Z5306 u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2244 43),Z6336,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3433,(R (R Z7297 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z593,Z4806,Z593,Z593⟩,⟨Z1604,(R Z5488 u106 106),Z1604,Z1604⟩,⟨(R u49 Z2505 49),(R (R Z6767 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3707,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3707,Z3707⟩⟩,⟨⟨Z986,(R Z4933 u120 120),Z986,Z986⟩,⟨Z1870,(R Z5701 u127 127),Z1870,Z1870⟩,⟨(R u113 Z2712 113),(R Z6936 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z4010,Z7506,Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z165,(R Z4384 u87 87),(R Z7681 u64 64),Z165⟩,⟨(R Z1145 u70 70),(R (R Z5224 u87 87) u93 93),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2080,Z5984,Z2080,Z2080⟩,⟨(R u124 Z3094 124),Z7190,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z365,Z4656,(R Z7850 u64 64),Z365⟩,⟨(R Z1382 u31 31),(R (R Z5367 u93 93) u106 106),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2309 45),Z6476,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3505,(R (R Z7325 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4842,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1655,(R (R (R Z5536 u87 87) u93 93) u106 106),Z1655,Z1655⟩,⟨Z2522,(R Z6798 u31 31),Z2522,Z2522⟩,⟨Z3761,(R Z7415 u31 31),Z3761,Z3761⟩⟩,⟨⟨Z1004,(R Z4970 u87 87),Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R (R Z5732 u93 93) u106 106),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2779,(R (R Z6970 u64 64) u70 70),Z2779,Z2779⟩,⟨(R Z4078 u93 93),(R Z7541 u31 31),(R Z4078 u93 93),(R Z4078 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4206,(R Z7587 u64 64),(R u65 Z26 65)⟩,⟨Z1033,(R Z5007 u93 93),Z1033,Z1033⟩,⟨(R Z1992 u70 70),(R Z5768 u106 106),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7013 u31 31) u70 70),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z192,(R Z4514 u93 93),Z7728,Z192⟩,⟨Z1212,(R (R Z5262 u93 93) u106 106),Z1212,Z1212⟩,⟨Z2176,Z6148,Z2176,Z2176⟩,⟨(R (R Z3236 u31 31) u64 64),Z7236,(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨Z459,Z4741,Z459,Z459⟩,⟨(R u26 Z1414 26),(R Z5426 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6560,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3613,(R (R Z7347 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z775 u80 80),Z4869,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1755,(R (R Z5577 u87 87) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2576 49),Z6878,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3830,(R Z7444 u30 30),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4274,(R Z7626 u64 64),(R u1 Z44 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5030 u106 106),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2044,(R Z5798 u120 120),Z2044,Z2044⟩,⟨(R u113 Z2924 113),Z7092,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z272 u14 14),Z4554,Z7764,(R Z272 u14 14)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5286 u106 106),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 Z2229 107),(R (R Z6280 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3359,(R Z7267 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u107 Z554 107),Z4779,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 Z1457 124),(R Z5469 u120 120),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2457 u16 16),(R Z6708 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3658,(R (R (R Z7372 u16 16) u31 31) u80 80),Z3658,Z3658⟩⟩,⟨⟨(R Z933 u90 90),(R Z4894 u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1833,(R Z5671 u127 127),Z1833,Z1833⟩,⟨(R Z2654 u60 60),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3883,Z7477,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4348 u106 106),Z7650,(R u65 Z125 65)⟩,⟨Z1122,Z5198,Z1122,Z1122⟩,⟨Z2061,(R (R Z5839 u106 106) u120 120),Z2061,Z2061⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7169 u64 64),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z344,(R Z4600 u106 106),(R Z7826 u64 64),Z344⟩,⟨(R u26 Z1311 26),Z5319,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2251 43),Z6394,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3462,(R (R Z7303 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨(R Z612 u80 80),(R Z4812 u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),(R Z5494 u106 106),(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u113 Z2509 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3713,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3713,Z3713⟩⟩,⟨⟨Z991,Z4945,Z991,Z991⟩,⟨Z1879,(R Z5710 u93 93),Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R Z6942 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R Z4036 u120 120),(R Z7511 u64 64),(R Z4036 u120 120),(R Z4036 u120 120)⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4400 u87 87) u106 106),(R Z7687 u64 64),Z173⟩,⟨Z1151,(R Z5228 u87 87),Z1151,Z1151⟩,⟨Z2088,(R Z6026 u64 64),Z2088,Z2088⟩,⟨(R u124 Z3100 124),(R Z7194 u31 31),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z385,(R Z4676 u106 106),Z385,Z385⟩,⟨Z1388,Z5377,Z1388,Z1388⟩,⟨(R u109 Z2313 109),(R Z6501 u31 31),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3521,(R (R Z7330 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z703 78),(R Z4849 u93 93),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1662,(R Z5544 u87 87),Z1662,Z1662⟩,⟨(R u49 Z2526 49),Z6808,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3765,Z7424,Z3765,Z3765⟩⟩,⟨⟨Z1008,(R Z4974 u87 87),Z1008,Z1008⟩,⟨Z1943,(R (R Z5738 u93 93) u106 106),Z1943,Z1943⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6978 u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,⟨Z4088,(R Z7556 u64 64),Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4216,Z7593,(R u65 Z30 65)⟩,⟨Z1037,Z5013,Z1037,Z1037⟩,⟨Z1996,(R Z5774 u106 106),Z1996,Z1996⟩,⟨Z2846,(R (R Z7030 u64 64) u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z206 1),(R Z4525 u93 93),(R (R Z7733 u30 30) u31 31),(R u1 Z206 1)⟩,⟨Z1218,Z5268,Z1218,Z1218⟩,⟨(R u43 Z2212 43),(R Z6202 u31 31),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3317,(R Z7240 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z486 78),(R Z4745 u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1419,(R Z5448 u106 106),Z1419,Z1419⟩,⟨(R u109 Z2357 109),(R Z6622 u31 31),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3617,(R (R (R Z7353 u16 16) u30 30) u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4875 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1779 u106 106),(R Z5655 u93 93),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2603 113),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3866,Z7451,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4314 u87 87),(R Z7632 u64 64),(R u65 Z65 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5036 u106 106),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2049,(R Z5807 u120 120),Z2049,Z2049⟩,⟨Z2946,(R Z7106 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z309,Z4562,(R (R Z7773 u30 30) u31 31),Z309⟩,⟨(R Z1253 u120 120),(R Z5292 u106 106),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2234 107),Z6302,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3378,(R Z7286 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z565,Z4789,Z565,Z565⟩,⟨Z1483,(R Z5475 u106 106),Z1483,Z1483⟩,⟨Z2478,(R Z6721 u70 70),Z2478,Z2478⟩,⟨Z3675,(R (R Z7377 u16 16) u80 80),Z3675,Z3675⟩⟩,⟨⟨Z957,(R Z4923 u87 87),Z957,Z957⟩,⟨Z1852,(R Z5681 u106 106),Z1852,Z1852⟩,⟨(R u124 Z2669 124),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨(R Z3918 u87 87),Z7484,(R Z3918 u87 87),(R Z3918 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4356 u120 120),(R Z7662 u31 31),(R u65 Z130 65)⟩,⟨Z1130,(R Z5207 u127 127),Z1130,Z1130⟩,⟨Z2065,(R (R Z5849 u120 120) u127 127),Z2065,Z2065⟩,⟨(R u124 Z3082 124),(R (R Z7175 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4620 u127 127),(R Z7836 u64 64),(R Z350 u87 87)⟩,⟨(R u26 Z1321 26),(R Z5323 u120 120),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6428,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3467,(R (R Z7308 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4820 u87 87) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R Z5505 u120 120) u127 127),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,⟨(R u113 Z2513 113),Z6781,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3722,Z7405,Z3722,Z3722⟩⟩,⟨⟨Z995,(R Z4955 u93 93),Z995,Z995⟩,⟨Z1885,(R (R Z5716 u93 93) u127 127),Z1885,Z1885⟩,⟨Z2731,(R (R Z6958 u64 64) u70 70),Z2731,Z2731⟩,⟨Z4056,Z7519,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4420 u87 87) u127 127),Z7693,Z179⟩,⟨Z1160,(R (R Z5234 u87 87) u127 127),Z1160,Z1160⟩,⟨Z2097,(R Z6042 u70 70),Z2097,Z2097⟩,⟨(R u124 Z3104 124),(R Z7206 u30 30),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4692 u106 106) u127 127),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1394,(R Z5396 u127 127),Z1394,Z1394⟩,⟨(R u109 Z2317 109),Z6512,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3545,(R (R (R Z7334 u16 16) u30 30) u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4853 u93 93) u106 106),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1672 u80 80),(R (R Z5550 u87 87) u127 127),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6828 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3793,Z7429,Z3793,Z3793⟩⟩,⟨⟨Z1018,Z4992,Z1018,Z1018⟩,⟨Z1956,(R (R Z5746 u93 93) u127 127),Z1956,Z1956⟩,⟨Z2795,(R Z6988 u70 70),Z2795,Z2795⟩,⟨(R Z4100 u106 106),(R Z7565 u64 64),(R Z4100 u106 106),(R Z4100 u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25673 ok25673)

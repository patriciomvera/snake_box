import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28437 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 33538124898317) (lf 122606285078542) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223433) (lf 93468018163726) (lf 6510223433) (lf 6510223433)) (lf 1144046262788374734)) (node (node (lf 110512261111941) (lf 1144024269602144328) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416606373) (lf 950367284655325222) (lf 12416606373) (lf 12416606373)) (node (lf 778315) (lf 15570567272) (lf 778315) (lf 778315)) (lf 113643491687329514818043960)) (node (node (lf 87970662170764) (lf 131952938975276) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953559213) (lf 1728592) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 8560172049193664806954) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 10773348921001831055364) (lf 9371900844932887904296) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 720654015100207116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905372803301) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 11543085091) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884139) (lf 1062972117136277518) (lf 130304812884139) (lf 130304812884139)) (node (lf 102762974726248130400632900) (lf 6936741465019331723284) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507124990184)) (node (node (lf 13624270987) (lf 116557896908816) (lf 13624270987) (lf 13624270987)) (node (lf 16443023509) (lf 950363986925699122) (lf 16443023509) (lf 16443023509)) (node (lf 1728715) (lf 8560090981101837107236) (lf 1728715) (lf 1728715)) (lf 8389615731)) (node (node (lf 86871553228934) (lf 136352864600136) (lf 86871553228934) (lf 86871553228934)) (node (lf 516127) (lf 5239505895649074839560) (lf 516127) (lf 516127)) (node (lf 7047258149) (lf 1071957873766563896) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 1035920284480454790) (lf 8855446071655795523656) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906181) (lf 87970326118412) (lf 128107668906181) (lf 128107668906181)) (lf 1925227) (lf 3359063))) (node (node (node (lf 11074117765) (lf 15033172003) (lf 11074117765) (lf 11074117765)) (node (lf 909351) (lf 1062965520469164052) (lf 909351) (lf 909351)) (node (lf 2023641) (lf 828753601639153702) (lf 2023641) (lf 2023641)) (lf 139104933028083)) (node (node (lf 1171471) (lf 7600833256674315042832) (lf 1171471) (lf 1171471)) (node (lf 532537) (lf 950363987596787772) (lf 532537) (lf 532537)) (node (lf 16980353237) (lf 9003074047650059616292) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675347516)) (node (node (lf 1288081172555055118) (lf 138553498501216) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 106115557171361) (lf 6272631650169745866760) (lf 106115557171361) (lf 106115557171361)) (node (lf 9003074085041038983332) (lf 129754989428796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211569)) (node (node (lf 7046897705) (lf 1004396184519131144) (lf 7046897705) (lf 7046897705)) (node (lf 5436383245) (lf 7231889365801174908940) (lf 5436383245) (lf 5436383245)) (lf 8389500973) (lf 3309923))) (node (node (node (lf 13355835527) (lf 17046986878) (lf 13355835527) (lf 13355835527)) (node (lf 925713) (lf 950363985986175012) (lf 925713) (lf 925713)) (node (lf 6510288969) (lf 12349341752) (lf 6510288969) (lf 6510288969)) (lf 8523817079)) (node (node (lf 927828394321764486) (lf 139648580960286) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685041835) (lf 14966833214) (lf 12685041835) (lf 12685041835)) (node (lf 123709958095064) (lf 8560172046994641551398) (lf 123709958095064) (lf 123709958095064)) (lf 14093884496544365527102)) (node (node (lf 123156108132496) (lf 9298023791147809767454) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111478853765) (lf 7231970428395444469768) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 1062977062656868432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277117)) (node (node (lf 8560118005452542083208) (lf 950340894631034892) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100949364644899552838074382) (lf 1044912086343876620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826572574799) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 13087408144) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 1004396184921784334) (lf 3020201997) (lf 3020201997)) (node (lf 6510223377) (lf 8781505941087655018510) (lf 6510223377) (lf 6510223377)) (lf 62129856946281)) (node (node (lf 7379454313395251101828) (lf 1080987068958376032) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16443220147) (lf 1071972720931880998) (lf 16443220147) (lf 16443220147)) (node (lf 1007691) (lf 16375873652) (lf 1007691) (lf 1007691)) (lf 136905775554745)) (node (node (lf 10403094675) (lf 109964048269376) (lf 10403094675) (lf 10403094675)) (node (lf 16980091053) (lf 1099005866588143720) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 8707908131370195288106) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 125905692598437) (lf 7600959372857044434988) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453641) (lf 78074720927756) (lf 44535120453641) (lf 44535120453641)) (lf 136904835899561) (lf 3457357))) (node (node (node (lf 4630585349) (lf 12885426211) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 14161133582) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 1071938082557263892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7852679219)) (node (node (lf 1155085) (lf 138548129792016) (lf 1155085) (lf 1155085)) (node (lf 1098979476094877844) (lf 1098994319501459506) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1663131) (lf 101166076067876) (lf 1663131) (lf 1663131)) (lf 16980599027)) (node (node (lf 153937533927444) (lf 123159127523406) (lf 153937533927444) (lf 153937533927444)) (node (lf 12953575583) (lf 78074452492296) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 134152767569976) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 2751782949) (lf 950336496316022792) (lf 2751782949) (lf 2751782949)) (node (lf 972888033719779464) (lf 6125057699778824273932) (lf 972888033719779464) (lf 972888033719779464)) (lf 16846266603) (lf 3539287))) (node (node (node (lf 13221798021) (lf 16107044899) (lf 13221798021) (lf 13221798021)) (node (lf 2886000655) (lf 14161182740) (lf 2886000655) (lf 2886000655)) (node (lf 1728663) (lf 1098969579281874982) (lf 1728663) (lf 1728663)) (lf 16443662549)) (node (node (lf 2080497671) (lf 8855337954478412857360) (lf 2080497671) (lf 2080497671)) (node (lf 991289) (lf 1062965523153518652) (lf 991289) (lf 991289)) (node (lf 1040479) (lf 93469628776486) (lf 1040479) (lf 1040479)) (lf 139105067245805)) (node (node (lf 88521357615247) (lf 139654083887216) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115490054304) (lf 6567788562548890320904) (lf 106115490054304) (lf 106115490054304)) (node (lf 7047274535) (lf 8560172060188781084734) (lf 7047274535) (lf 7047274535)) (lf 3227955)) (node (node (lf 92919941079177) (lf 950363984107126792) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094292082700) (lf 6936804511016068513804) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 139104127639725) (lf 3178861))) (node (node (node (lf 1122313) (lf 1116999920575774750) (lf 1122313) (lf 1122313)) (node (lf 7583834157) (lf 1044957720103157796) (lf 7583834157) (lf 7583834157)) (node (lf 729161) (lf 1062952876890751036) (lf 729161) (lf 729161)) (lf 16712130803)) (node (node (lf 1140973577) (lf 113260972589096) (lf 1140973577) (lf 1140973577)) (node (lf 855787295240175770) (lf 1062972120760156228) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709958062240) (lf 127554489745446) (lf 123709958062240) (lf 123709958062240)) (lf 1148555360443678942)) (node (node (lf 303139) (lf 8855364983772758523934) (lf 303139) (lf 303139)) (node (lf 954873085387358340) (lf 855758701360300040) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129453998121) (lf 1071986461069115472) (lf 62129453998121) (lf 62129453998121)) (lf 3408193)) (node (node (lf 10994736873683535806474) (lf 1004393985764278284) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 999912930287337614) (lf 127552744914956) (lf 999912930287337614) (lf 999912930287337614)) (lf 8523735143) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 1080971122617221136) (lf 1138823) (lf 1138823)) (node (lf 7315234829) (lf 1004403881503293454) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192721) (lf 129751902421006) (lf 62128917192721) (lf 62128917192721)) (lf 7584211025)) (node (node (lf 1006739467) (lf 1144050657881211000) (lf 1006739467) (lf 1006739467)) (node (lf 12685090981) (lf 14966636582) (lf 12685090981) (lf 12685090981)) (node (lf 1827037) (lf 747687703466000420) (lf 1827037) (lf 1827037)) (lf 1121531563521933528)) (node (node (lf 5704425491) (lf 131954281152576) (lf 5704425491) (lf 5704425491)) (node (lf 16980091053) (lf 1071986468652433516) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 130853293113386) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 15369347237) (lf 8855337980866691924032) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 6936642381429482881036) (lf 57729259970569) (lf 57729259970569)) (lf 132506789159081) (lf 3440975))) (node (node (node (lf 2483200005) (lf 13423108168) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 950350790772703252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 882795697656070180) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 95117487743115) (lf 8855148803294062952464) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228325415) (lf 950367285863284792) (lf 4228325415) (lf 4228325415)) (node (lf 6510321749) (lf 9002857874867945439268) (lf 6510321749) (lf 6510321749)) (lf 17114816747)) (node (node (lf 2080595987) (lf 139651802185806) (lf 2080595987) (lf 2080595987)) (node (lf 139650863194270) (lf 828750301493657608) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638241477) (lf 8560172059089269456956) (lf 15638241477) (lf 15638241477)) (lf 3227941)) (node (node (lf 2751782921) (lf 1004380791356112904) (lf 2751782921) (lf 2751782921)) (node (lf 1044953874296242312) (lf 8560027917512914272268) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16040943819) (lf 3408225))) (node (node (node (lf 2617319431) (lf 16643981347) (lf 2617319431) (lf 2617319431)) (node (lf 532525) (lf 130856044986478) (lf 532525) (lf 532525)) (node (lf 1630359) (lf 846770199171924010) (lf 1630359) (lf 1630359)) (lf 16712114405)) (node (node (lf 113809185431687) (lf 105563719991326) (lf 113809185431687) (lf 113809185431687)) (node (lf 8120639529) (lf 14161510460) (lf 8120639529) (lf 8120639529)) (node (lf 2089183) (lf 8560118003799113007142) (lf 2089183) (lf 2089183)) (lf 1139548161054703804)) (node (node (lf 8191210140627843104918) (lf 7600815249972386922526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1614019) (lf 6936741458422261956616) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 1044942872669454404) (lf 16577798375) (lf 16577798375)) (lf 3359031)) (node (node (lf 128104447402121) (lf 1062965519663857672) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285802430476) (lf 7231970430594467725324) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 139104127590573) (lf 3408241))) (node (node (node (lf 40134926016521) (lf 1116987273641484332) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583834129) (lf 1098994318561935396) (lf 7583834129) (lf 7583834129)) (node (lf 16711885013) (lf 1062957274937262148) (lf 16711885013) (lf 16711885013)) (lf 17114783975)) (node (node (lf 5435957261) (lf 136350717116456) (lf 5435957261) (lf 5435957261)) (node (lf 1126003272882405530) (lf 127550328823888) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 876647) (lf 7231970447087142141994) (lf 876647) (lf 876647)) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 9298023796645367906344) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 107761266884616) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 8781713156148537688168) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3547567)) (node (node (lf 1417261) (lf 116007872626700) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 134149814779916) (lf 5436465225) (lf 5436465225)) (lf 140203907735783) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 10940039198) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 950367283044712462) (lf 59927477723149) (lf 59927477723149)) (node (lf 1990867) (lf 765699907515662356) (lf 1990867) (lf 1990867)) (lf 13577312605488510992464)) (node (node (lf 10403029131) (lf 94567664025616) (lf 10403029131) (lf 10403029131)) (node (lf 16443187365) (lf 14161362986) (lf 16443187365) (lf 16443187365)) (node (lf 1810587) (lf 765702101975515172) (lf 1810587) (lf 1810587)) (lf 1121531562716496056)) (node (node (lf 14295408773) (lf 113263120072776) (lf 14295408773) (lf 14295408773)) (node (lf 8523358271) (lf 1099009165123027054) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 103366441533496) (lf 1876069) (lf 1876069)) (lf 3424537)) (node (node (lf 319495) (lf 9372026958916594040896) (lf 319495) (lf 319495)) (node (lf 99135164195684672269221896) (lf 747685508469276684) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8855486620552901755048) (lf 3391829))) (node (node (node (lf 10000343173) (lf 13826023502) (lf 10000343173) (lf 10000343173)) (node (lf 352271) (lf 950362885400789012) (lf 352271) (lf 352271)) (node (lf 12618104422856315781190) (lf 1098968479770247204) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 68727597867093)) (node (node (lf 774698310208405636) (lf 7600815242275805528080) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759429398566) (lf 1071972722139840568) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 8389369941) (lf 107763145932836) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 1302683) (lf 138552693194836) (lf 1302683) (lf 1302683)) (node (lf 4362575929) (lf 1062937482117349384) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 1098981670956695612) (lf 15906676901) (lf 15906676901)) (lf 3457321)) (node (node (lf 2751766537) (lf 950349690455752712) (lf 2751766537) (lf 2751766537)) (node (lf 13893197963) (lf 6789149493632830849036) (lf 13893197963) (lf 13893197963)) (lf 1941613) (lf 3514795))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (node (lf 335889) (lf 950350791846445092) (lf 335889) (lf 335889)) (node (lf 6510288981) (lf 1098971778305130538) (lf 6510288981) (lf 6510288981)) (lf 16980549845)) (node (node (lf 711647915559436422) (lf 123155906297886) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 136902151184553) (lf 1071972722542493758) (lf 136902151184553) (lf 136902151184553)) (node (lf 12986944728738600517712) (lf 8560136018197622521894) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139544861982818492)) (node (node (lf 123705863954577) (lf 9371702681051725103134) (lf 123705863954577) (lf 123705863954577)) (node (lf 5704851525) (lf 93467615510536) (lf 5704851525) (lf 5704851525)) (node (lf 16040911047) (lf 127556503011396) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 128105521160329) (lf 1098994316682887176) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465414) (lf 103363488743436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135039063399415980) (lf 3506545))) (node (node (node (lf 110510650499207) (lf 1144021520621748288) (lf 110510650499207) (lf 110510650499207)) (node (lf 1466515) (lf 950357389050527782) (lf 1466515) (lf 1466515)) (node (lf 1117015867454554312) (lf 1310800) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 66528306077753)) (node (node (lf 88520417992841) (lf 109962706092076) (lf 88520417992841) (lf 88520417992841)) (node (lf 173727132655660) (lf 129757338239056) (lf 173727132655660) (lf 173727132655660)) (node (lf 106994141370981130044981282) (lf 9002857878166480322602) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260675)) (node (node (lf 1351717) (lf 9298086847040151207976) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 127552476479496) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404841) (lf 130857722298476) (lf 132506789404841) (lf 132506789404841)) (lf 3293511)) (node (node (lf 7315234859) (lf 14161117196) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412361) (lf 10738581518) (lf 53331750412361) (lf 53331750412361)) (lf 140203773452495) (lf 3359103))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 59927477723179) (lf 950349690858405902) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583965257) (lf 7010591488410552565774) (lf 7583965257) (lf 7583965257)) (lf 1144046262788341966)) (node (node (lf 110512261177481) (lf 1117009268907638868) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416606357) (lf 1044951123167608870) (lf 12416606357) (lf 12416606357)) (node (lf 680011) (lf 1071986464424575084) (lf 680011) (lf 680011)) (lf 13872496543862660726840)) (node (node (lf 87970662170760) (lf 136350985551916) (lf 87970662170760) (lf 87970662170760)) (node (lf 16980123837) (lf 1062977069569114216) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 107763548586026) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 9298167911833444024360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1646665) (lf 6124958620587021942796) (lf 1646665) (lf 1646665)) (lf 132506789388489) (lf 3457353))) (node (node (node (lf 872488965) (lf 11544059948) (lf 872488965) (lf 872488965)) (node (lf 130303739125901) (lf 1071972719321268238) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762089264516544363790356) (lf 93468420816916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175186156)) (node (node (lf 11476885643) (lf 123154966773776) (lf 11476885643) (lf 11476885643)) (node (lf 846777896962130068) (lf 950367285460631602) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 2056403) (lf 97867541135396) (lf 2056403) (lf 2056403)) (lf 8523833459)) (node (node (lf 3825377289) (lf 138551887888456) (lf 3825377289) (lf 3825377289)) (node (lf 1040447) (lf 720652915320127496) (lf 1040447) (lf 1040447)) (node (lf 7852630117) (lf 12348686392) (lf 7852630117) (lf 7852630117)) (lf 3408159)) (node (node (lf 1035920284480454790) (lf 8265096221399022469198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 1062937482385784844) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3408215))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (node (lf 516111) (lf 1062972117538930708) (lf 516111) (lf 516111)) (node (lf 1777815) (lf 846768000148668454) (lf 1777815) (lf 1777815)) (lf 16712114419)) (node (node (lf 2080514063) (lf 7379562399781945344016) (lf 2080514063) (lf 2080514063)) (node (lf 8120705081) (lf 950367286131720252) (lf 8120705081) (lf 8120705081)) (node (lf 138553499295956) (lf 129753378816036) (lf 138553499295956) (lf 138553499295956)) (lf 14020088513050675216444)) (node (node (lf 1288081174635470874) (lf 139653010145376) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 869299194305118368) (lf 6789140484234552836104) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 130854501072956) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 7046766601) (lf 950357387037261832) (lf 7046766601) (lf 7046766601)) (node (lf 7315529741) (lf 8707628891700623392780) (lf 7315529741) (lf 7315529741)) (lf 110016824881924623630630956) (lf 3211625))) (node (node (node (lf 11208417415) (lf 17046683715) (lf 11208417415) (lf 11208417415)) (node (lf 4362444841) (lf 950367284521107492) (lf 4362444841) (lf 4362444841)) (node (lf 8120967257) (lf 882808891795603516) (lf 8120967257) (lf 8120967257)) (lf 991351)) (node (node (lf 927828394254614662) (lf 94569274638376) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819259563) (lf 116011630723140) (lf 12819259563) (lf 12819259563)) (node (lf 1013431976714764448) (lf 107763280150566) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 14093884494345342271550)) (node (node (lf 123158188531870) (lf 8265042151815214858270) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907571875973) (lf 846751502105542664) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 1071984262045827152) (lf 1908841) (lf 1908841)) (lf 3309885)) (node (node (lf 1044936279962468488) (lf 116009215295500) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 1071933684510752780) (lf 131405532717199) (lf 131405532717199)) (lf 8523751535) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 878294295977984016) (lf 1204357) (lf 1204357)) (node (lf 7315234853) (lf 950357387439915022) (lf 7315234853) (lf 7315234853)) (node (lf 7583965201) (lf 104463134605326) (lf 7583965201) (lf 7583965201)) (lf 62129856946257)) (node (node (lf 900812293645844612) (lf 1144037463741677664) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12013838485) (lf 1071979318001647654) (lf 12013838485) (lf 12013838485)) (node (lf 614427) (lf 6272640672762163413028) (lf 614427) (lf 614427)) (lf 136905641238745)) (node (node (lf 12013707411) (lf 113262583201856) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 15570985064) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 127554758180906) (lf 1990891) (lf 1990891)) (lf 3260685)) (node (node (lf 11342749829) (lf 8265042159511796252716) (lf 11342749829) (lf 11342749829)) (node (lf 57729259986953) (lf 720657313635139596) (lf 57729259986953) (lf 57729259986953)) (lf 128108474212521) (lf 3490125))) (node (node (node (lf 1409392645) (lf 12886237248) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 14966439950) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117540287063797563540) (lf 130851816718356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577896691)) (node (node (lf 3020038157) (lf 139647641436176) (lf 3020038157) (lf 3020038157)) (node (lf 1098981675118133396) (lf 14161428530) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 2056347) (lf 846766895268331556) (lf 2056347) (lf 2056347)) (lf 16980599019)) (node (node (lf 1261056277933621256) (lf 131955220676686) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 17114341567) (lf 81372987424776) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 8560145037491505184828) (lf 6778560549) (lf 6778560549)) (lf 3522847)) (node (node (lf 22542605918217) (lf 1004379691844468744) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 6272631652368769122316) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726091) (lf 3473755))) (node (node (node (lf 7231862348606289805445) (lf 16107462768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449436199) (lf 122606687879206) (lf 7449436199) (lf 7449436199)) (node (lf 1827015) (lf 11141382182) (lf 1827015) (lf 1827015)) (lf 139104933028069)) (node (node (lf 5301854223) (lf 8855364976076177129488) (lf 5301854223) (lf 5301854223)) (node (lf 4362543145) (lf 1071972722408276028) (lf 4362543145) (lf 4362543145)) (node (lf 778271) (lf 8560090982201348735014) (lf 778271) (lf 778271)) (lf 139104664527069)) (node (node (lf 88521357582479) (lf 138555109113976) (lf 88521357582479) (lf 88521357582479)) (node (lf 565315) (lf 6789149491433807593480) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 107764890763326) (lf 7449927751) (lf 7449927751)) (lf 3277107)) (node (node (lf 128104447402149) (lf 950367282642059272) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124497688330010636) (lf 8707691942095406694412) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 139104396091621) (lf 3260781))) (node (node (node (lf 4899020805) (lf 1144021518340046878) (lf 4899020805) (lf 4899020805)) (node (lf 4362412049) (lf 1062965521542905892) (lf 4362412049) (lf 4362412049)) (node (lf 991321) (lf 1098981673909780540) (lf 991321) (lf 991321)) (lf 17114800375)) (node (node (lf 5435957263) (lf 116559507521576) (lf 5435957263) (lf 5435957263)) (node (lf 1126004373065187498) (lf 1071972722945146948) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 843877) (lf 9003083055948826001446) (lf 843877) (lf 843877)) (lf 1148555360443547838)) (node (node (lf 319523) (lf 9150666011339979096094) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 104462731952136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500509225) (lf 15838576720) (lf 66527500509225) (lf 66527500509225)) (lf 3440961)) (node (node (lf 11611234443) (lf 950360685840629772) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770998050958) (lf 9003074034455920082956) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8523735119) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 1116999919636250640) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 950362884998135822) (lf 33538124849165) (lf 33538124849165)) (node (lf 696403) (lf 130851414065166) (lf 696403) (lf 696403)) (lf 7584194665)) (node (node (lf 1812045835) (lf 1144052856904466556) (lf 1812045835) (lf 1812045835)) (node (lf 12685090965) (lf 1004410480452206634) (lf 12685090965) (lf 12685090965)) (node (lf 1810643) (lf 8560036937906308562980) (lf 1810643) (lf 1810643)) (lf 1121531563521933496)) (node (node (lf 5704425477) (lf 136352327729216) (lf 5704425477) (lf 5704425477)) (node (lf 1564735) (lf 1099008065611399276) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 127555295051826) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 8412490009117514285188) (lf 9298059838636526469184) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 8707529812508821061644) (lf 48933703852041) (lf 48933703852041)) (lf 136904835670185) (lf 3457359))) (node (node (node (lf 4630683653) (lf 13423370312) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 1004396185324437524) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 729159) (lf 90170691551268) (lf 729159) (lf 729159)) (lf 2007157)) (node (node (lf 95117487743109) (lf 9150296708473952649232) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228276263) (lf 116010825416760) (lf 4228276263) (lf 4228276263)) (node (lf 794717) (lf 103365099356196) (lf 794717) (lf 794717)) (lf 2089211)) (node (node (lf 2080595979) (lf 123159530176596) (lf 2080595979) (lf 2080595979)) (node (lf 1581121) (lf 846764700003172360) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 8707746011679214305340) (lf 15638241445) (lf 15638241445)) (lf 3260709)) (node (node (lf 7046766631) (lf 950340894362599432) (lf 7046766631) (lf 7046766631)) (node (lf 647243) (lf 8707601870102859120652) (lf 647243) (lf 647243)) (lf 16040943787) (lf 3440993))) (node (node (node (lf 4764803079) (lf 16644333688) (lf 4764803079) (lf 4764803079)) (node (lf 368657) (lf 130856850292846) (lf 368657) (lf 368657)) (node (lf 2023575) (lf 882798996190953514) (lf 2023575) (lf 2023575)) (lf 16712114389)) (node (node (lf 113810124972175) (lf 109961766567966) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953526441) (lf 14966816828) (lf 12953526441) (lf 12953526441)) (node (lf 1826975) (lf 8707691956389057855526) (lf 1826975) (lf 1826975)) (lf 1139548161054572732)) (node (node (lf 8191210140627843104910) (lf 7822176178857304195102) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630403) (lf 7231889363602151653384) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 1071964470836330564) (lf 15638257863) (lf 15638257863)) (lf 3408183)) (node (node (lf 101716168319113) (lf 1062972116733624328) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 8560136003903971360780) (lf 1695823) (lf 1695823)) (lf 1135039063399416036) (lf 3441009))) (node (node (node (lf 4899282953) (lf 954870336271843392) (lf 4899282953) (lf 4899282953)) (node (lf 11216124835160998084624) (lf 14161313828) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 15101272265) (lf 13154648132) (lf 15101272265) (lf 15101272265)) (lf 1144050661371822310)) (node (node (lf 5435957257) (lf 138549740404776) (lf 5435957257) (lf 5435957257)) (node (lf 1126004372394033306) (lf 127557509644368) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 942187) (lf 846770193803214890) (lf 942187) (lf 942187)) (lf 3162371)) (node (node (lf 1368227) (lf 7600959370658021179432) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 1071931485487497224) (lf 5302198343) (lf 5302198343)) (node (lf 108807751488355205353373736) (lf 129757942218856) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260741)) (node (node (lf 3020251173) (lf 1062965519932293132) (lf 3020251173) (lf 3020251173)) (node (lf 6510223439) (lf 765699907113009166) (lf 6510223439) (lf 6510223439)) (lf 132507192058063) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 13087522846) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 78070896263182) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 846764700808478740) (lf 1728659) (lf 1728659)) (lf 132507192107241)) (node (node (lf 11476770955) (lf 105562780467216) (lf 11476770955) (lf 11476770955)) (node (lf 16443187349) (lf 14966669354) (lf 16443187349) (lf 16443187349)) (node (lf 1827019) (lf 8560054952304818077732) (lf 1827019) (lf 1827019)) (lf 1121530463204868280)) (node (node (lf 116558232961156) (lf 116561655005256) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592287) (lf 15973638254) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 104465953177656) (lf 7315726437) (lf 7315726437)) (lf 3473689)) (node (node (lf 127004935774343) (lf 9298276011418640646208) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 765699906978791436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9150634525732254580904) (lf 3424597))) (node (node (node (lf 11074084997) (lf 14227767331) (lf 11074084997) (lf 11074084997)) (node (lf 909355) (lf 950363984912433172) (lf 909355) (lf 909355)) (node (lf 1777875) (lf 11007164452) (lf 1777875) (lf 1777875)) (lf 66528306045013)) (node (node (lf 94567664820362) (lf 8264898028930557345808) (lf 94567664820362) (lf 94567664820362)) (node (lf 1396180759832100902) (lf 1098994319904112696) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 1024093) (lf 1044925280483409956) (lf 1024093) (lf 1024093)) (lf 68727732084797)) (node (node (lf 1269907) (lf 139652204838996) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 1098966279136378888) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 12617121852) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 7046766629) (lf 1004392885984198664) (lf 7046766629) (lf 7046766629)) (node (lf 1053955576127045770) (lf 6936723446222775697420) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8389533805) (lf 3539297))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (node (lf 925737) (lf 1004393987374891044) (lf 925737) (lf 925737)) (node (lf 5973385289) (lf 11409817642) (lf 5973385289) (lf 5973385289)) (lf 16443547861)) (node (node (lf 7600770206283894702214) (lf 131951999451166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 136352328261800) (lf 1071979319612260414) (lf 136352328261800) (lf 136352328261800)) (node (lf 1585320401457348696) (lf 103365233573926) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089087)) (node (node (lf 123708011454623) (lf 7822284265248361283614) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778691653) (lf 8560090965708674318344) (lf 6778691653) (lf 6778691653)) (node (lf 16040911015) (lf 129755526299716) (lf 16040911015) (lf 16040911015)) (lf 3522871)) (node (node (lf 828755251310133384) (lf 14161084424) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100948774286038799349235726) (lf 104463000387596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135037413930598572) (lf 3277173))) (node (node (node (lf 110512261111943) (lf 927851487487967304) (lf 110512261111943) (lf 110512261111943)) (node (lf 1990835) (lf 950360687585460262) (lf 1990835) (lf 1990835)) (node (lf 761931) (lf 1062977066146562152) (lf 761931) (lf 761931)) (lf 13872496543863466164312)) (node (node (lf 88520417976457) (lf 113261241024556) (lf 88520417976457) (lf 88520417976457)) (node (lf 1423205656265465900) (lf 130856044576848) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1892581) (lf 103365502009386) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 10773096719422698307588) (lf 9371873823335123632168) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512007) (lf 129751499767816) (lf 13490512007) (lf 13490512007)) (node (lf 136904835915977) (lf 134156391448686) (lf 136904835915977) (lf 136904835915977)) (lf 3342663)) (node (node (lf 33538124898341) (lf 14966423564) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523123217) (lf 6272631653468280750094) (lf 44535523123217) (lf 44535523123217)) (lf 9372026984762366017742) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 950350790370050062) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 101164599672846) (lf 5436416017) (lf 5436416017)) (lf 1144045712696983758)) (node (node (lf 756683911430455428) (lf 1135023667417153620) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16443187379) (lf 1044957720237375526) (lf 16443187379) (lf 16443187379)) (node (lf 1007699) (lf 15839002732) (lf 1007699) (lf 1007699)) (lf 13872496542763149099064)) (node (node (lf 87970662154376) (lf 138550008840236) (lf 87970662154376) (lf 87970662154376)) (node (lf 1548461) (lf 1062977070374420584) (lf 1548461) (lf 1548461)) (node (lf 1925351) (lf 1044928579018293290) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 11611218085) (lf 9371954888128416448552) (lf 11611218085) (lf 11611218085)) (node (lf 57729259987013) (lf 639588118269378572) (lf 57729259987013) (lf 57729259987013)) (lf 132506789388457) (lf 3375437))) (node (node (node (lf 1409359877) (lf 11543273516) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 1071979316391034894) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 8707709960891962720276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16175186152)) (node (node (lf 13624500363) (lf 131951059927056) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520901284) (lf 1044951123972915250) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1728667) (lf 828752496758816804) (lf 1728667) (lf 1728667)) (lf 8523833451)) (node (node (lf 153935386148872) (lf 139651399532616) (lf 153935386148872) (lf 153935386148872)) (node (lf 8523341855) (lf 8707493781512778776584) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 127555697705016) (lf 7315693605) (lf 7315693605)) (lf 3440927)) (node (node (lf 126455045701766) (lf 8855446074954330406990) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668906121) (lf 1098966279404814348) (lf 128107668906121) (lf 128107668906121)) (lf 7315742763) (lf 3424599))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (node (lf 909375) (lf 1071972719723921428) (lf 909375) (lf 909375)) (node (lf 1728711) (lf 1044926383753330726) (lf 1728711) (lf 1728711)) (lf 139104664576213)) (node (node (lf 43432789811215) (lf 9298023783451228373008) (lf 43432789811215) (lf 43432789811215)) (node (lf 466985) (lf 116011093852220) (lf 466985) (lf 466985)) (node (lf 794719) (lf 6936741474914936373286) (lf 794719) (lf 794719)) (lf 14020088513050138345532)) (node (node (lf 1288081174635470862) (lf 136355548954736) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 106115624304824) (lf 8560027915313891016712) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449944167) (lf 134153036005436) (lf 7449944167) (lf 7449944167)) (lf 3260721)) (node (node (lf 89464347826474012186542088) (lf 950360685572194312) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7315431437) (lf 9002776796880513089548) (lf 7315431437) (lf 7315431437)) (lf 139104396091627) (lf 3309929))) (node (node (node (lf 13356032135) (lf 17047249022) (lf 13356032135) (lf 13356032135)) (node (lf 7583670313) (lf 116009483239460) (lf 7583670313) (lf 7583670313)) (node (lf 794713) (lf 103364831084604) (lf 794713) (lf 794713)) (lf 974963)) (node (node (lf 1187857) (lf 105564391079976) (lf 1187857) (lf 1187857)) (node (lf 12819194011) (lf 1044951125180874820) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976714764448) (lf 1044926379995037734) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 115457101795695841518534718)) (node (node (lf 1008911880453079184) (lf 8855337962174994251806) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 8560136001704948105224) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642313) (lf 1099005860212703312) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 1044936279962452104) (lf 122606285062156) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405532684431) (lf 9395896332) (lf 131405532684431) (lf 131405532684431)) (lf 7584211023) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 878307490117713936) (lf 1335429) (lf 1335429)) (node (lf 4094009357) (lf 1004400582968360974) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192777) (lf 1071934784022380558) (lf 62128917192777) (lf 62128917192777)) (lf 7584211053)) (node (node (lf 900812294115631238) (lf 1117024662070427760) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16443138213) (lf 1098994318696153126) (lf 16443138213) (lf 16443138213)) (node (lf 1007643) (lf 6789149506826970382372) (lf 1007643) (lf 1007643)) (lf 136905641238713)) (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 15571083368) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 129753781469226) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 15369314469) (lf 8265069181109560524844) (lf 15369314469) (lf 15369314469)) (node (lf 57729796874309) (lf 6051198665889813790732) (lf 57729796874309) (lf 57729796874309)) (lf 136905372803273) (lf 3359055))) (node (node (node (lf 2483134469) (lf 13087801408) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 116009215361044) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406036) (lf 765702107344224292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662515)) (node (node (lf 3020005381) (lf 6198817656675055681552) (lf 3020005381) (lf 3020005381)) (node (lf 1098981675520786580) (lf 950362887816708152) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9224371956932425629850) (lf 8560136017098110894116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2072827)) (node (node (lf 153937533927432) (lf 136353267253326) (lf 153937533927432) (lf 153937533927432)) (node (lf 140200686117023) (lf 747685508200841224) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906709733) (lf 104466221613116) (lf 15906709733) (lf 15906709733)) (lf 3178789)) (node (node (lf 57727112241189) (lf 639585919447449608) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262138234951729288) (lf 6936714439023520940044) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059) (lf 3318163))) (node (node (node (lf 1105927) (lf 16107044931) (lf 1105927) (lf 1105927)) (node (lf 7449403407) (lf 122606956314666) (lf 7449403407) (lf 7449403407)) (node (lf 2023647) (lf 801734202898137130) (lf 2023647) (lf 2023647)) (lf 139104933028053)) (node (node (lf 87420906365067) (lf 92369580261406) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524816023593) (lf 1098994320172548156) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 7231952430489609371686) (lf 1843423) (lf 1843423)) (lf 139104664527037)) (node (node (lf 105014166282383) (lf 139654620758136) (lf 105014166282383) (lf 105014166282383)) (node (lf 581699) (lf 8560036922513145774088) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 12751339582) (lf 7449927719) (lf 7449927719)) (lf 3309875)) (node (node (lf 101716168335497) (lf 116007604191240) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285802479628) (lf 9002839847275296391180) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 132507057823917) (lf 3285391))) (node (node (node (lf 2751602697) (lf 900827139132686376) (lf 2751602697) (lf 2751602697)) (node (lf 7583834153) (lf 1071972720797663268) (lf 7583834153) (lf 7583834153)) (node (lf 15101272277) (lf 12617777212) (lf 15101272277) (lf 15101272277)) (lf 16712130791)) (node (node (lf 1140957193) (lf 123156577386536) (lf 1140957193) (lf 1140957193)) (node (lf 1126004373065187482) (lf 1098994320709419076) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 876645) (lf 130853024677926) (lf 876645) (lf 876645)) (lf 1148555359906676926)) (node (node (lf 352291) (lf 7379562412976084877352) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 882780299124572168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487820840) (lf 15972810832) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506497)) (node (node (lf 15772000427) (lf 950362884863918092) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770998018190) (lf 129751768203276) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140203907735787) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1135014318145765392) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 950363984509779982) (lf 59927477723173) (lf 59927477723173)) (node (lf 1745107) (lf 738678309751390228) (lf 1745107) (lf 1745107)) (lf 7584194641)) (node (node (lf 2885787659) (lf 86871082516496) (lf 2885787659) (lf 2885787659)) (node (lf 16443220153) (lf 1071979318270083114) (lf 16443220153) (lf 16443220153)) (node (lf 1810635) (lf 91270471270436) (lf 1810635) (lf 1810635)) (lf 1121531563521802424)) (node (node (lf 1243039678052057092) (lf 138551351017536) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 532543) (lf 1099008066416705644) (lf 532543) (lf 532543)) (node (lf 1597603) (lf 9003074055346641010738) (lf 1597603) (lf 1597603)) (lf 3375385)) (node (node (lf 1368103) (lf 8855365002464456196160) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 81373255860236) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052579048063176) (lf 3539279))) (node (node (node (lf 4630814725) (lf 13825064995) (lf 4630814725) (lf 4630814725)) (node (lf 352295) (lf 950357387842568212) (lf 352295) (lf 352295)) (node (lf 974937) (lf 1044925284241702948) (lf 974937) (lf 974937)) (lf 66528306159701)) (node (node (lf 774698310208405636) (lf 9371657637358869921808) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396149973103820838) (lf 1044951124375568440) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 8389402717) (lf 8560145024297365651492) (lf 8389402717) (lf 8389402717)) (lf 2056435)) (node (node (lf 10671579283) (lf 131955623329876) (lf 10671579283) (lf 10671579283)) (node (lf 4362592317) (lf 87970057682952) (lf 4362592317) (lf 4362592317)) (node (lf 16443613413) (lf 107764756545596) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 57727112241161) (lf 116009215262728) (lf 57727112241161) (lf 57727112241161)) (node (lf 876619) (lf 9002749775282748817420) (lf 876619) (lf 876619)) (lf 16846250155) (lf 3473761))) (node (node (node (lf 4764852231) (lf 16643981379) (lf 4764852231) (lf 4764852231)) (node (lf 925741) (lf 1728672) (lf 925741) (lf 925741)) (node (lf 9076798002143725928598) (lf 93469226434602) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664461525)) (node (node (lf 113810124955787) (lf 113260301500446) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711688377) (lf 950367286265937982) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 101166210285606) (lf 1843297) (lf 1843297)) (lf 1139548160517701820)) (node (node (lf 8191210140077751713934) (lf 8264898036627138740254) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 765686708812726280) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 13153992772) (lf 15638257831) (lf 15638257831)) (lf 3424567)) (node (node (lf 128105521160357) (lf 1071972718918615048) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806735) (lf 8707709956493916209164) (lf 61028331806735) (lf 61028331806735)) (lf 9298240007368016167084) (lf 3457393))) (node (node (node (lf 79791760605864921497911300) (lf 1080971125838446656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 14966620196) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 129753110380624) (lf 16711950553) (lf 16711950553)) (lf 2039929)) (node (node (lf 79724190736521) (lf 139649252048936) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 127550328922192) (lf 1548349) (lf 1548349)) (node (lf 876611) (lf 8560136020396645777450) (lf 876611) (lf 876611)) (lf 3195139)) (node (node (lf 1400995) (lf 8855364989270316662824) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 9127460872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 130857453863016) (lf 136905372803303) (lf 136905372803303)) (lf 3293509)) (node (node (lf 4094009387) (lf 1071979316256817164) (lf 4094009387) (lf 4094009387)) (node (lf 7583965263) (lf 87970460336142) (lf 7583965263) (lf 7583965263)) (lf 140203907735759) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 11275624488) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 122605076611086) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1044923084413141012) (lf 1744981) (lf 1744981)) (lf 132507124990184)) (node (node (lf 13624254603) (lf 109960827043856) (lf 13624254603) (lf 13624254603)) (node (lf 12684927125) (lf 950360688390766642) (lf 12684927125) (lf 12684927125)) (node (lf 2056415) (lf 8707628904894762926116) (lf 2056415) (lf 2056415)) (lf 2056315)) (node (node (lf 10671546515) (lf 123158724870216) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 15973736558) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 107764488110136) (lf 7852597349) (lf 7852597349)) (lf 3490073)) (node (node (lf 92370185240710) (lf 8265069196502723313736) (lf 92370185240710) (lf 92370185240710)) (node (lf 99135754527527676485861384) (lf 846764700271607820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9150666052579047833768) (lf 3473749))) (node (node (node (lf 13221568645) (lf 14228414548) (lf 13221568645) (lf 13221568645)) (node (lf 516135) (lf 950367283447365652) (lf 516135) (lf 516135)) (node (lf 1827033) (lf 765703206855852070) (lf 1827033) (lf 1827033)) (lf 13724918087124272316500)) (node (node (lf 94567463469188) (lf 9150341744470226436112) (lf 94567463469188) (lf 94567463469188)) (node (lf 1515577) (lf 14161477688) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 11006509092) (lf 15101305045) (lf 15101305045)) (lf 68727329366077)) (node (node (lf 1269899) (lf 131956428636256) (lf 1269899) (lf 1269899)) (node (lf 106115691421857) (lf 10738532360) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547813) (lf 127555966140476) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 57727112224777) (lf 950350789967396872) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033730061) (lf 8781397853597086302220) (lf 5033730061) (lf 5033730061)) (lf 68727060930605) (lf 3162467))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (node (lf 532497) (lf 950360687451242532) (lf 532497) (lf 532497)) (node (lf 8120901717) (lf 1044936279357980728) (lf 8120901717) (lf 8120901717)) (lf 9298276040563618513108)) (node (node (lf 927820697673220230) (lf 136350046027806) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819341491) (lf 1098994320306765886) (lf 12819341491) (lf 12819341491)) (node (lf 1585320401457315920) (lf 9002866883166711824422) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544902529118)) (node (node (lf 123708011454609) (lf 8855301933377975222302) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681115941660810297348) (lf 8560117987306438590472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 130855037943876) (lf 16577781927) (lf 16577781927)) (lf 3178813)) (node (node (lf 1044936279962468516) (lf 14966390792) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465358) (lf 8707745985290935238668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135039063399366828) (lf 3309941))) (node (node (node (lf 92918464454789) (lf 954873085252239432) (lf 92918464454789) (lf 92918464454789)) (node (lf 16308920467) (lf 950362886608748582) (lf 16308920467) (lf 16308920467)) (node (lf 1007709) (lf 1071984265401319528) (lf 1007709) (lf 1007709)) (lf 13872496543863466164280)) (node (node (lf 720655664502898824) (lf 116559775957036) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 173731159187500) (lf 130856849883216) (lf 173731159187500) (lf 173731159187500)) (node (lf 1925349) (lf 104465013653546) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 10773348923201055662114) (lf 9150539916047970631720) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15503843527) (lf 130851011411976) (lf 15503843527) (lf 15503843527)) (lf 136904835915945) (lf 3375433)) (node (node (lf 24741897609229) (lf 950340894765252622) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 90169483231246) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788374758) (lf 3408255))))) (node (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (node (lf 4094009381) (lf 1004393985898496014) (lf 4094009381) (lf 4094009381)) (node (lf 7584096337) (lf 103363622961166) (lf 7584096337) (lf 7584096337)) (lf 1974385)) (node (node (lf 900799099506311300) (lf 1144030866671910996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12685041829) (lf 1062965521677123622) (lf 12685041829) (lf 12685041829)) (node (lf 679963) (lf 15973220462) (lf 679963) (lf 679963)) (lf 136905775554793)) (node (node (lf 3422724115) (lf 139649520484396) (lf 3422724115) (lf 3422724115)) (node (lf 2072765) (lf 1071984268823871592) (lf 2072765) (lf 2072765)) (node (lf 1990887) (lf 11409162282) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 95119098552453) (lf 9298239969427482083368) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 8781289767206029213708) (lf 40136939708425) (lf 40136939708425)) (lf 136904835899593) (lf 3391821))) (node (node (node (lf 2483101701) (lf 13087637548) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 1098994317085540366) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704470204565) (lf 103364025614356) (lf 134704470204565) (lf 134704470204565)) (lf 16175169768)) (node (node (lf 7453250302387237781643) (lf 136349106503696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675520901268) (lf 1062965522482430002) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2056395) (lf 8560118002699601379364) (lf 2056395) (lf 2056395)) (lf 17114833147)) (node (node (lf 153937533632520) (lf 116562057658446) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341855) (lf 720654014831771656) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 129754720993336) (lf 7852564549) (lf 7852564549)) (lf 3473695)) (node (node (lf 1384489) (lf 9150593983432754987092) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258756) (lf 10738565132) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040960235) (lf 3490135))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (node (lf 909327) (lf 1098994317488193556) (lf 909327) (lf 909327)) (node (lf 2023635) (lf 1062940782262845478) (lf 2023635) (lf 2023635)) (lf 16980549875)) (node (node (lf 5301739535) (lf 7600959357463881646096) (lf 5301739535) (lf 5301739535)) (node (lf 8120639529) (lf 1044951124644003900) (lf 8120639529) (lf 8120639529)) (node (lf 778319) (lf 9002776811174164250662) (lf 778319) (lf 778319)) (lf 14020088509751603462204)) (node (node (lf 10551960982613777399822) (lf 138554572243056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304800) (lf 90169080578056) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047274567) (lf 882809985938522174) (lf 7047274567) (lf 7047274567)) (lf 3162419)) (node (node (lf 101716168335525) (lf 950362884595482632) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285802479684) (lf 93467883945996) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 132507057873069) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 900827138461597726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362444817) (lf 1044951123033391140) (lf 4362444817) (lf 4362444817)) (node (lf 8120901705) (lf 1044938478381236284) (lf 8120901705) (lf 8120901705)) (lf 1040503)) (node (node (lf 1140973581) (lf 109962437656616) (lf 1140973581) (lf 1140973581)) (node (lf 16845889707) (lf 1062965523690389572) (lf 16845889707) (lf 16845889707)) (node (lf 123709958095008) (lf 11140726822) (lf 123709958095008) (lf 123709958095008)) (lf 140204310388927)) (node (node (lf 123158188531856) (lf 8265069173412979130398) (lf 123158188531856) (lf 123158188531856)) (node (lf 1026937276696404162) (lf 103363220307976) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642281) (lf 15570108496) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 1400875) (lf 950349690724188172) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 8707908114877520871436) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8523735147) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 900827137522073616) (lf 1597573) (lf 1597573)) (node (lf 7315365933) (lf 950360685974847502) (lf 7315365933) (lf 7315365933)) (node (lf 53331750363153) (lf 9530114062) (lf 53331750363153) (lf 53331750363153)) (lf 7584211049)) (node (node (lf 900812294115631236) (lf 1144046259834699888) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16443138197) (lf 14161330214) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608356753915930) (lf 6936723459416915230756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905641107641)) (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (node (lf 139101174472877) (lf 1071986467847127148) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925283) (lf 9003083058147849257002) (lf 1925283) (lf 1925283)) (lf 3178773)) (node (node (lf 11611185285) (lf 8265096202707324796972) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 6272559594774731063308) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803241) (lf 3408207))) (node (node (node (lf 4630618117) (lf 13422362659) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 950349691261059092) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9002984002601856041108) (lf 846766900637040676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880243)) (node (node (lf 9887652990688889487364) (lf 6346391609265000529936) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825623079) (lf 950363987328352312) (lf 3825623079) (lf 3825623079)) (node (lf 1810525) (lf 8707709969688055742500) (lf 1810525) (lf 1810525)) (lf 17114816755)) (node (node (lf 1269787) (lf 138552290541646) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 765699906710355976) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 882808886426894396) (lf 16443580645) (lf 16443580645)) (lf 3195173)) (node (node (lf 3825541159) (lf 950337595827666952) (lf 3825541159) (lf 3825541159)) (node (lf 1044953874296258696) (lf 7231862344203410636812) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16846282987) (lf 3375457))) (node (node (node (lf 1006706695) (lf 16107724912) (lf 1006706695) (lf 1006706695)) (node (lf 368681) (lf 116011094507580) (lf 368681) (lf 368681)) (node (lf 2023623) (lf 828755800662409258) (lf 2023623) (lf 2023623)) (lf 16980582645)) (node (node (lf 113809185431691) (lf 94568603549726) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120705081) (lf 12617146428) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 828753596270444582) (lf 1827023) (lf 1827023)) (lf 1139548161054703836)) (node (node (lf 8191075032088930599054) (lf 139654889193596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 614467) (lf 91268592222216) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 127556100358206) (lf 16040927463) (lf 16040927463)) (lf 3326259)) (node (node (lf 128105521160359) (lf 1044951121154342920) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285399777292) (lf 101164465455116) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 139104396091565) (lf 3375473))) (node (node (node (lf 4899086345) (lf 1008913530189774888) (lf 4899086345) (lf 4899086345)) (node (lf 7583637521) (lf 1071979317867429924) (lf 7583637521) (lf 7583637521)) (node (lf 14564368585) (lf 12751994942) (lf 14564368585) (lf 14564368585)) (lf 17114783987)) (node (node (lf 44531361882121) (lf 131952670539816) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126004373065121946) (lf 14161576004) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 942181) (lf 101166478721066) (lf 942181) (lf 942181)) (lf 1148553160883421374)) (node (node (lf 417827) (lf 9150449844055423057960) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 8707745983091911983112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 16375513168) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522881)) (node (node (lf 1053936882281627786) (lf 950367282910494732) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 130851279847436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192090831) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 1004407180038225934) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 747685509006147604) (lf 1728707) (lf 1728707)) (lf 7584161873)) (node (node (lf 9597722763) (lf 92368640737296) (lf 9597722763) (lf 9597722763)) (node (lf 12416491669) (lf 1099000916034355242) (lf 12416491669) (lf 12416491669)) (node (lf 2056413) (lf 6936741473815424745508) (lf 2056413) (lf 2056413)) (lf 9187586568371679461560)) (node (node (lf 14295408787) (lf 139650862661696) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 15839420524) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 8707709980683172020280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408153)) (node (node (lf 335911) (lf 9298113881832055013440) (lf 335911) (lf 335911)) (node (lf 99135754527527676485877828) (lf 738678309214519308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052579048063144) (lf 3375445))) (node (node (node (lf 9463472261) (lf 13825761358) (lf 9463472261) (lf 9463472261)) (node (lf 516139) (lf 950360686377500692) (lf 516139) (lf 516139)) (node (lf 974919) (lf 1062939682751217700) (lf 974919) (lf 974919)) (lf 68727597867109)) (node (node (lf 79174300680324) (lf 7084306408210998558736) (lf 79174300680324) (lf 79174300680324)) (node (lf 1396180759832100914) (lf 1062965522885083192) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 761941) (lf 104464611000356) (lf 761941) (lf 761941)) (lf 2056427)) (node (node (lf 10671579275) (lf 136353669906516) (lf 10671579275) (lf 10671579275)) (node (lf 4362592313) (lf 1044923083607834632) (lf 4362592313) (lf 4362592313)) (node (lf 15906676933) (lf 1044938474622943292) (lf 15906676933) (lf 15906676933)) (lf 3326245)) (node (node (lf 3825541157) (lf 122606285029384) (lf 3825541157) (lf 3825541157)) (node (lf 15772278987) (lf 90169349013516) (lf 15772278987) (lf 15772278987)) (lf 15772246187) (lf 3490145))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (node (lf 532521) (lf 1826976) (lf 532521) (lf 532521)) (node (lf 1777753) (lf 1044928582776586282) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 113810124955783) (lf 116558836432926) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622825) (lf 116011228069950) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600517712) (lf 7231970444888118886438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9335178535360133824700)) (node (node (lf 106113677910161) (lf 9297915704756752678942) (lf 106113677910161) (lf 106113677910161)) (node (lf 1613893) (lf 8560054936911655288840) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 8707908145663846449220) (lf 16577847527) (lf 16577847527)) (lf 3473719)) (node (node (lf 128104447385737) (lf 1071979315988381704) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197523471) (lf 9002857861673805905932) (lf 61028197523471) (lf 61028197523471)) (lf 1080994218402152620) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 1135014321366990912) (lf 92918464454791) (lf 92918464454791)) (node (lf 1378164161560985618) (lf 1004396186532397094) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 16711885001) (lf 134151156957264) (lf 16711885001) (lf 16711885001)) (lf 66528440295481)) (node (node (lf 88520417992845) (lf 105564659515436) (lf 88520417992845) (lf 88520417992845)) (node (lf 68723839311917) (lf 129756532932688) (lf 68723839311917) (lf 68723839311917)) (node (lf 942147) (lf 8707709972986590625834) (lf 942147) (lf 942147)) (lf 3227907)) (node (node (lf 1466531) (lf 9150512894450206359592) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 8707908112678497615880) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404873) (lf 134155988795496) (lf 132506789404873) (lf 132506789404873)) (lf 3342661)) (node (node (lf 3020251149) (lf 1098994316951322636) (lf 3020251149) (lf 3020251149)) (node (lf 5436465169) (lf 1071944681774759950) (lf 5436465169) (lf 5436465169)) (lf 140203773485263) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 13087604776) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 1044957718626762766) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 10738630676) (lf 64327135043605) (lf 64327135043605)) (lf 132507124990184)) (node (node (lf 11476787339) (lf 113259361976336) (lf 11476787339) (lf 11476787339)) (node (lf 16443220133) (lf 950362887414054962) (lf 16443220133) (lf 16443220133)) (node (lf 1826971) (lf 93469494558756) (lf 1826971) (lf 1826971)) (lf 8523849851)) (node (node (lf 10671546503) (lf 131954818023496) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 16376291444) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258181) (lf 1062950674377605176) (lf 7047258181) (lf 7047258181)) (lf 3522841)) (node (node (lf 126455112851618) (lf 8855365006862502707272) (lf 126455112851618) (lf 126455112851618)) (node (lf 110514274869385) (lf 882793497290637324) (lf 110514274869385) (lf 110514274869385)) (lf 9150666052578913616040) (lf 3490133))) (node (node (node (lf 10000375941) (lf 14228676692) (lf 10000375941) (lf 10000375941)) (node (lf 319503) (lf 1044951121959649300) (lf 319503) (lf 319503)) (node (lf 1777863) (lf 801732003874881574) (lf 1777863) (lf 1777863)) (lf 13724936101522781798484)) (node (node (lf 94567664820356) (lf 9371702673355143708688) (lf 94567664820356) (lf 94567664820356)) (node (lf 4362543145) (lf 14966784056) (lf 4362543145) (lf 4362543145)) (node (lf 16980386013) (lf 127554355527716) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675347548)) (node (node (lf 1302559) (lf 136354475212896) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 6125057697579801018376) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369543845) (lf 9003074060844199149628) (lf 15369543845) (lf 15369543845)) (lf 3260715)) (node (node (lf 3825541129) (lf 1004393985495842824) (lf 3825541129) (lf 3825541129)) (node (lf 7315529797) (lf 6936741460621285212172) (lf 7315529797) (lf 7315529797)) (lf 7584194605) (lf 3195235))) (node (node (node (lf 11208351879) (lf 17046683683) (lf 11208351879) (lf 11208351879)) (node (lf 925761) (lf 950362886474530852) (lf 925761) (lf 925761)) (node (lf 729173) (lf 1071957877122252856) (lf 729173) (lf 729173)) (lf 2023543)) (node (node (lf 927828394321764490) (lf 138549069316126) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819341483) (lf 14161526846) (lf 12819341483) (lf 12819341483)) (node (lf 123709890961569) (lf 104464745218086) (lf 123709890961569) (lf 123709890961569)) (lf 14093884496544902398014)) (node (node (lf 105563922088080) (lf 9150449838557864919070) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 101164197019656) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 134153572876356) (lf 15503777959) (lf 15503777959)) (lf 3244349)) (node (node (lf 1044928033423917192) (lf 1004380791624548364) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 107761535320076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999) (lf 3252619))) (node (node (node (lf 110510650499205) (lf 1135017070347386952) (lf 110510650499205) (lf 110510650499205)) (node (lf 12685090995) (lf 950363986120392742) (lf 12685090995) (lf 12685090995)) (node (lf 761883) (lf 1099005863165591656) (lf 761883) (lf 761883)) (lf 13872496543863466033208)) (node (node (lf 79724123619464) (lf 123156845821996) (lf 79724123619464) (lf 79724123619464)) (node (lf 1581245) (lf 134154579509328) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 882798990822244394) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 9298113868637915480104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 134149546344456) (lf 13893165191) (lf 13893165191)) (lf 128108608430249) (lf 3408201)) (node (node (lf 59926403964965) (lf 116009215311886) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 6936741461720796839950) (lf 53331750412305) (lf 53331750412305)) (lf 1080995317913796814) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p28437 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c863fd87211ce3132c7384e4586ee39123cfc7b90f3d1e363fd878c9d571ab4183864f0da51d2e0ba874a9d530c8c74f47cf9c4a1f3a216c41508593a9e21a82ba8fab1f5c3ea4ea58cda15d4348442d8c9a10b2751c7510f5d3a863fd87e10e2a1a0c0e1812c9d3f065c15d4df7899637da748c6610d3e0c7470947f39d221fca74ec04301fd36462648d909d2711ac7494e9b9d1619fa709c4c91c253a6608c811700413a5e32285169cdb131425a869f1cd93a5639087f90286123436f4e938252379c33f4e918fea1f8a72ece5d0cf536466c881429cf7134473d4e8f892e12641764e8d899a139a745c5710fc537ce3308df29d13104c1ac84208ea31fec3a84e879c4a1f823d0c7fb0f4210e2742c66f0ce2145a741c75d05f93a062468e188ee3133423984e08edf1dc43b74e7f90021e4e3eb87929cfb18cc7234e7b8d4e1baa73cc06f025939de32c84c10da539d618a833a9ce712fc7234e4d89960c947264e718642050a737c303068d39b636f8e2709b539ae13a82c9056d39a616d8c609ccf134c1978d8a9ccb119c731c5650d05383e26483271c1d39861ac83c69cbf10642564e5d886e0e6a72dc69f1c31391e1818e469ca713243338e529cb3110c70a4e578b8a1aac3674e1589a63852726c69f1c9a050a72ac461081e1362226c44d08a638561948d8a885b13042164ddf882a377a09bc1371c291cae3b8872a9ca70c8c36f47558fce1d52728c7b30e331f9c38c4e4f8cda19a428b4e4d85d638626fbcdf70285392e3fa87f30d89392625f8e478d5a1b4a3dbc7670eda1fec3dc87210f6e050c23f84da9c230c647088e1c9c8b17d41f34e2b89a20cb40a884ab0dd51ac671587208d5f1ac435785169c87006405e4e4188321abc3184e3f898a100426c4e3d89a21acc19786f09c77034c1f44e39882a10b2214c415085138de3dc87b69b8b169c30d8dc49c6b0b0419d408f823e0dec22a408d811a001c0474e33897e1b4a6fdc5811bf516662a7852d0b3138c626580c3028938be32186510a2d38b62f685f10a2d38ae3fd87ae826f1ebc3fd87210285033609b80cd029d381e22f84131c0d1d6e3b8875a9c5311dc2c686989c1338243cc4e278f5e38963fd87f89c4716343134e218d3e36143d787fb0ff2386270fc69f1c3b132433383190dbd386e3d78d849c33132433383250dbd385e19381429c2b119426d4e138dbe38463fc87fb0ece0cea707c5e30dc137f62668dfc9c1b0ddc1d74e0b8fea1fca3bfc7990fea1dfa3cdc7e70f3537ce264869f1be61b7c3f98e098fea1ff2703c425025238163cc87f50e2d380e39087fb0f5e136a700c6b30cd637fe268832b0dd537f623a84e49b3b36743f94dfb8cd613442ba85170d6217b4374464b8c82192c28b47298f721ca2272c4bf09c937e63db87b90fd137de19d87210ff61d9a6fac4d10cd61baa6f9c69f0d85177626685dc82ff00d40bf4df1859e11ac0964def813636d26f6c55f0aba11526f5c5b30bf9068e0b9855f034537a601f80bc9bcf1fa438ec7b90e3902d604d80b49bcb14b42cb4dd38a5e165a6e2c52d0bad1f766e2872e8d9b15546e940bf8d9a14d42ed40bb8176002405f47318fba1cc26ddc55b0b6636ec0d24da7887e11046d34de38e660bec3b0c7cd0ec137862a785fc9bbf12f42164ddd813e07ba6c0cd810179372e00380d88eeb1eb43ba46098c12372a6edc37b004137661a5841f06b9375e0b4852902f9375604880e7015d1a6e23784548b33186c2cc41a380ca068a349c69308821a6a09dc13d027600826e9c05f03491bce37980049ba3017c0f785050349373e09d82ec8deb1bd40024dcd8a7217523eec7df0ebd1d1e3f687468e3f04b4381c7030e3d18fe31f81150dfe1f726e5c5a30a8a1f262e187bd89f21f243f687bc8da31b4424b86d886df0d441b74dc98a9e16623edc54f0b2d1dce3b987cd0fb5371e02f81a09b8b1fbc3a0438186a601841f285590701370e2e98dc18b5216ac2564dbf800e00240d0850503dd1d2e2d681ee8df71bec3a54dbd86a2012429f836a8e270d44024853f06d91bfe37f87128e771fb439d4dbb802207ba386c7ad0e1936e60b880490a7e064a6dbc7df0e6136d62d981ee8bbb12f423684e28bb3176427e85dc91971fec39040e18a62165206fc0df00220382463c8c7080a100c1f888ca918f36d446483f5118d36d620583f7133d36ce0f181db0a6616526d8c62d0a5e19726d7c5170be6175a6d6c55b1b57169c3024da98fca1f9c3b54da7899a1ba425383e68f071f5c3c1459f899a11cc271459d8b3e13ec2ce4da5899a10542368454968b06cc0d48b449b47133423a84e49b33133c6cc4da18b6617fa2dac5b503dd367e17886b78d6e1ad428b45b19b1e055409b802087630de41bd81a487570ec421f83aa8b5f16c42d784ac8ae71ec42b8c7f50f3113ae2b984eb0ae136763fa87b087930ecc1e44d9b88e613346cb849509c136661bb83ec9b2f0ddc26683e89b2b1acc37646038d5a1b5a300c6030a0a18026c9c4cb08d60b3c0a2812d0e421fec38a4d918dbe0bae39487b910050ba617584ab05d1363e08e813502a936362e485d10a2d362e09c81509b1311ac164867e9b0f0c5c0a14d85898a116425884da9b0712cc262840909af119426b4d81813202742564d7f82d205fa6bec03f016d) (q (ReplayFast.packedGroup 6 0x3e961518db105593e8e3c987b49f430fcc77a4f9f831600827cec48b028109be2c9826f11c53e6e2d385d69f33016c0ee4f9788e613a27cac06f1e8d3e4e2c786929f23010c1b54f8f8992199c3bd88030db93e363f281e49f171c643e640b9812e02e27c4c45302a13e1e2c782d70d250e6e1b980c50f9a1e041cd439d873a107c0934f85879a122435f4f838ec21be27c0c06907593dfe35686ce9bcf15946f34f7d865e3de27bdc7a30ffd3de635986ea9eef1bac37483130bbe05147bac3dd1ee71e4c3934f718d3e3d427b7c6ad09593db634f86dc9de33bc41d64e05897e1382092ce0502493dae3c68e2507b23da624486dc9ecf123436f436186c20ea27b2c8cb1c4a3a067408e169ec70edc2f783e69ec31a7c33086dc9ebf030c193814505d61b7a7aece191d0e36226f3cf471bce3aea7adc039010d3d6638188049eaf141c32e477f8efe10827aac09f1b691f3639287910f993d4e7a38de71b111e6622f84130996198c6c487e10fc61e842b883710f3210827a8c3251e7a38627a7c6610dbd3d362f586e29d8f18cc76345af8b5e0f8c1dd4ebb85923aea7a5c37707d13d2675286ab0da53d1e164812c9e8b198473647c386e60f6a3d2c56d0f4a1f0a7a1c03d06d1397631c85651cb93d0622883e89e7f025c05e4f3d90063cee39481449e7311d42704f37827205522b9c57308413cce0418f329e6b389c7674f3388ee164c7064f318f121e72797c19503bd3cb61ef8e7f0dc13cae23287b30e323ca61648128823b04740104f278cc23c9634f86de9e4704e40a74f218a760daa78fce8b08413c7625f8e8c9e3711d427443878cc6117c2098639097236243f087e30f4215c41c384208fbb35fc3ee82729e3312c431c84d90ae6109278bc11d02193c562ad81a49e2710c46de82ac9e231a9c3764f0f82861ca44018f0d8bc61b8a785c38b0f413c2604d80bc9dff3bfc33d4f07897a11b42704f058b761862387c3b307b51bce379870e9e0718e46c44f019bf2137277fc437072d3bf62b286849df7232c77cc7af09b93bde35386e89db73b6c3744ef587660f62779c5930d253bc622786989dd3011c1b54ea98bc60c8c3714e558b260eaa707c69f1c1d374629883669b7f06340c5836e9b771bdc3844daf8f8e18925a2c37301961f3237ac025022201d437a87048feb0ddc1d347ef858a135a3f6c03d0fcf14dc1b547e5807200f421547df80ba11523ebc3f50b761e161e383d90f1a1e123e6c4c71dd11f1e2d38dae8f6f13143db45b189a616c23e0c6671d511efe2628e5482ff14ac0bf408f89a6023a3dcc1751ba11eb60ba8dba8f5706c45a247a982ea36fa26ec4c509b909de0b7827683d305b40f4435d86960d720bec16902f9060e0b4818287b7131c1ed442588261092210c41308411b7e26486de828f132c0a34141899605020a2c4cb02891b8626486e08dbb132436e46e589921b921f0c4c707c10f7e26383de87b3131c1ec43dd898e0f720c0c169030105ee0b4817a8ef71ee43bd46f78fbe1bda3d2c7ef0f491bd63f786f48e5f1fbc39747898fae1e2239cc7d70e711e8e3f387a28f0f1f9c3f247658fea1e1a380c7650e011e9e3b287c68eef1d943bb43758f5a0dd2383c7ad0e0d1c463e687108de71fb437944f98f8213e23d2c7bf09f1123e3d5848e88731ea421c47a38f4a10e23bdc7a708711de63d1843886eb1de41ba47018ef60dd2002c70100091be637c80048def1bdc0024eef88ca136626284d88dc713243714d898cc636226c3c4cb1b0d3bb60ae8e8c89cb134427246cd82e61b326eec1751bb9371e0b98dc69bdf05d46f743b182e60ec22dac1750b6936562688d9486cf0d441b3436d86a20db2318c4190c61043620d810c832705c40c941a582e60692271c4cd09c506860b981a0833f05cc0cf419d82e60672218c415086110ae20a842a885f105421743bb86aa0eea1b4c35106d10dae1a8836a87d3133c1f444e9899a13a20f7c17503dd0fae26783ea87cf133c1f343ed899e0fb21f7c4cf07dd1bc626886f08dd3134437446ed89a21bb20a7c4d3029d362e2698d8a82a3134c0a8415389a6054a375c4d10dd51bbe26886ee9dd71a9c6fa4e418cde39026c7c4d31b1d055626981549dd3050424583da9dcf17642dd8c849dcb0ecc1e344d788ca13140968e5109ad1c7e2328d850e3e1eea771c4771dc316343484edf9d0e19fa76ec19716953b6e32a86451c593b662e28e848db3172c32b86d8819b134c0664ed780d21e661ab83a88f171ee43c544db88b6131426d87b10fea1e647444ed58d2a1a643218dfa9da7159c7564ed180e604b2767c4c509b53b362dd86be9d970c8c73641438996050a764c3f91d693b1e0878e388d571aac35485168f031f9c3c04ec38b963b0a762c4bf09cd3b0e2e285169d8312fc3b847fb8d061f843fcc7fb09921fe436f4ebf899a13923a4c7df0e913af66fc868289cf13340ac84e69c77134c1bb8e3a9d77198c3414eb981520f3275bc78d0ef9108e209842289c313342704eb586e60e6a3e9c7e50fce1f4a216c47108593ace0b882a49d5f19ac34a4ea186b20e5a701c4cb1c06361a74ac2a51d5e0a9a166c31f0cc20b34265846b1d423a5237ec0050f5a1bf209bc4cb026d36d60ba8db49d6314b428b4e178996385a757c04503253ab633182c70d05) (ReplayFast.packedGroup 6 0x40be023836ea05b11f4767502b8cce1b8c713ce2709b140a62a9855108a9269e23289a6a04f1d941e64c038a5e300a6f1cde302f91fe63fc84d89dbf1a7c76f86dea04b19fc6fccdf909b1408e00481eea043088c3a5501f88fe11f46c8501d83da145a3adc75b1009406e5c080ed164d1ede18b87b7067540667f28ecea02f163416a8e29202b1a4c2278651075e404e7f383a68ff31fe43d750118aea1a4a807c6b10f7d40361d980cb1eed402e03684090fdd402631c867ea00f11dc2c683a69fdb15540d24f0f8cc20c9c7874fe18012021a3dcc09f0f7137363278692980714b4368498f8b5a3732137c8f704de263c0ae815b1132233c48088fd08be300c75589031d8223e40378f470e2a3d764658e809807233c44c89051fda240c31c845f119e0b2460189070d3e3d72601c8cf11321acc19586ed0bea037c19080c31d02300c39287191fc13fb6482845f082611d4413882305aa3b54483869f064a199c2658e810e4a1ca43d1880306e21b942ef85eb11f60f9c77ec49509c1263e13788f71dfa263c4804fdf861a0d124c7c8ff11fa263c7f68fdf119e0ca41818d850f661c647f083449fdb23fc09f816101ca3fb4353882710460c0c1958e7b0dda19bc76c8e2d200b195c3684fe1857a0b4c7f0812ca00718cc3c38d88a003026c0f74fff9eca1eba7fec7510e293f9e01e836e9fb30d542564efd91ee241447f88fd131e3fd44818e011df939f66fc8d849ca70c9c71847bf896213623ccc5f507cd0e7646587af0f7d09be47b826f02ba226447e845f073a12fc75589031d8223e403785650592198c7a3871d0fd239f4340439d91ee09bc47e815b02ba241425c845f119e226447b839d120618e472e806900de23e42398798873b241446788991c02241c1a0c69f0cce3d7a137c8ff11ee394c137898f068223f447c8903096215947678df91d750d0647e88f90962361420687af0f663f9c3c0871900de3f5c1a0812711c6043c186864f0d260ab42b181d7073a2dfa78cc5890d25394e72988fe9cbb18e47a94e5384de394c23c86750882263c47b88fd120a23e47ec8d850f661c643c087b11c161ebc20684b11fce03940b08e5d1dfb241c765c6671d953976037832d0dd61a741a282f50d861b14309839c9ca709bc4c788fd120a23e46c2840d0f661e1c72986391e3239740918efc9ca7241447e826f11f223dc7ec8e5312053fde2a786ae9ca736143d78e25081a12c4413882311ee3f9c0728fd702c2238c7fb89070d3e394a7fdc45302a93fde3358eaf065a1a6437586510afa1aba7f3ce011fcd379e0378de69fd3153c29785169d030c84718434185b23f5c471426f931e23dc1a084411fee23fc7f48ffb120e23f42588ecf0f5e38944658fed1d0209bc4674ffb865639ea7f4c33f1cf63fa27fcc5b7014a07ba7fbc8ff068211dc47e890512063fd66c287b30f0e3c0a1a0c34111fd3fce6c48f5d0fc212344658e169fd71d643aa87291c431ffc740434191ee38847f5834111fa36143d78fe701ca0584137cd850f661e1c48383290d5a04e418182ed04ea3fcc7f7864f04dd3fce3d786670ea218cc137890305920c8c15b4ff18cc219fa380c57f0b16145a002c70100093fbe6c489029fdb23f47f38e1a9fd70d044c788ff1fd623f46c287b30f0e3624481864f1d5d3fae26286331d5e23f448184131b0a0b2433187af0f661c7c3d087870e320c3403483711d7604a42b18567021e0eb44718dbf05590d061a088ff1fd323f46c287af09623f9c2088fd705a6238a7f3ce2511963f7c74089068683263c1a088fe9fc714d47c0c5a70a2d0d0619f8e7b0cde19c432f844f0d4e1bb47758341057a3e043198fe311f93f966fc8d889fc70af46c287b30f0e19fc4814f818da2169c41188fd104e145c29685371f021c7a710ce2111f93f8603688e29c4338844824fdb8d660bb27cece251c1d3d660628f9d07b9388671088fe9de3164c34c4ecd9eb204b2710ce21097223dc4c78fdb1b0a10443d887b30ae21e1c38c8f0312063f842108ecd06ae241c778866b058a1a642c988e29de304b47eb80691de2238a7f0c63304df09bc3494fdd827e05827dac0c502813bce3d987190f5e1d44094812d021e01a415381e304ea065415c4e2191ee263c7ed88ff1b0a1ecc3c38ef31fba388447b4ecd8d3e382c25c8ecc9c433f7c1628e2111c6164c7da89069de723fc6c287b30f0e3bcc7eecf0312053bce6c287b30e3204b403487b10ae212e4779842106ae3f74778c5931de13f764718d850f661c640968d290ca206e40d881c31952335469281930aaa001c0d04ef38c663bcc7ee4fdf9132055c4674fdd91c604a4096841f1a3a36e40dc8ca8931f117c232898e9fb723f47ec88ff1b0a1ecc3c382d31da6238a7ecc2d512053f5e03687ee8eef1ddc39b4f3188423cc41e84e8b88423a2c33d4fd58ef61fa27e9ce5b0cce3dea755c4bf1d553f4629d83669f9f16441d747eb8e561faa7e6c7e91f9738dc7674fc98b960daa7e3c37707cd3f1624483cc9f8738dc7774ed98b963b627e0c6690c613efe02183689f7b0dcc77a4fbb81a200827dcc05f03493ab62b58eac9f6f0c1c36b4fb58cd61a6276ac66b1da93ece07b83e89f631a9c7d7c66b0dd13eb61ac84229f57199c7924fa98b12145a72ec7810f0e39727d3c53f06dd))) (q (q (ReplayFast.packedGroup 6 0x8941148185093e127426884cd09a6124421e895912aa0bc4177828b051a0c4c36b8e3912a5255e11c8a9a92a7254c4ab866708b239b2867c55b0c09433611f8a769177133c26688bb07e622e2529c6bd11e528060c289e5043a293411d8a53047208d45008a4b0ab6371a865c02d02f5431626784d3013e017c07150c3804e35fa860c06500be0fa285ec5450a42419485ac02d1afd42866de836b007a0792843c5eb0dc13dae1b983f907b53cc62f283fd07b93af601b80f52141267e1f98401133d39be2d385d29cc711c4260864d08510e8e2f9837d07cd0db61d18531007a0db26f1c45b1e61344e29685350d21332e23084dc8c13146c3044ca388c20dcc1fc85eb09ba3dac3d74ca180be42421ecc80110061e4c71b83d908661362641c03d0a620e8c1b54c7d8b5a14e410f85d690df320c3098c7c8567087402080bc8357213c2b2883281ab1a9c18180d50daa1b441a282851d1d03560d584c119960354007850d003a140418183331cde0acc05e826f217a07bc0c99032856706ac66580d5097e12bc1818e7b0cbe3bac2e78345057a0b4c42b82b31112096c43742b3909e3af440f41ab8d4e0c0c36982b3199603540d5884e8567332c06a850d06061a9c2e79087050a0d120d5c3031dd6332c06a8e7b0d4e1b4c15986710c0e430485d90b510ae0d1400b81a106a2197c15e8285068e06ac0ae90cb108e398c6518d13037621b20d5c00f002e021440f8b3f035632826e5c4c106dd33d6006801b017933861c18594999705d4181817705d1326e29b853b0da1325e48f856711cd2d26477856511cd2cfe0dd81b303862cfa06ac6a70606325c27e86ed1cf619bc338834516920b4c64d8347089e114c32b86d30da2125424c84bf1b1a3b642ff8de301aa430c6f78bb7976e32cc1048bd8976f081c1068bb681ab0584862815501aa07ba656cdcb016d326e338866f05321b442d38d8d19c12ec65d88cf503e632b25d8c1f5040e326a5adcb5b195a08245e94b5b841a081c5d84b4986061a9c73b41ab835606f40d68b488357332c0d58b5aa197113c22083a6a19331b45d382131875325e1818e7b0d4e1bb48648e84840b432c1028bbf03fe2eb2102c205192d432e5ea8caf03fa33da100d0cb0402084c64e50cb978607ec5d950c98b4e16cc83d86d4a18f14e436850c5817640ca861c3471f6640ca85fc0090032046a85bc0070026046a856c01d001e02f26f1c33304de0d1a159c27506061a9c1598d2b9d1e1b52159c6a70dda169c18182750566421a670c539215a064a66cc03b196b14e40c942b3860639ec338866f0d4e1bb477586b9066607c485f86d50da6169c2e885cf0cb242b41b790c12176379485b81751b1a33641598cb50366207a65accb51a5635240d4852b1bc5336673d866f0ce20c0c35390bf0daa42ec8628eeb0b9e379436990c10ba2196437685a7215a0dbc0f886b90666431c6708cd9192600d429582fba1860bea863c6a7060642fc36986d51cf619c433790bb218a43040f886b90666325486387330ec20bec66d50c78a4206ec0be50c582e6068400b8d8ca1871d7c6db8182a1830a641a250bf860609d474750bd860642ee1698344a01f116480750b9858e3af285bc27506060ba285acc030b2d325e10b8c96a1672edc1088cc2a16332141028c5a9bf337e434150af832e335275ec4630ace3af476750ad801a003c7424fb98ab63ee2855c4631d9d195626085cb0caa1b3a854c3dd08f61362853c5911c1938fe2598e3ea14b035c06a8020a147010c850c097016d427e04d80b6a13b0d342a383750f8b1f142b7509b88ca42662598ecea12f0114024842aa12b142428685fea12713f42ff5091834a19c42ad86f0a11f032c0a2508d8cc6118c192901fa03e422e7ff8ece9e030c84379c0250286051424381330262013c3d18115069a1bca76dc6d51db61b4a763c7870e323b1a731c463081a3c04731508982d605bc15c5027a04e1ec2843c2e905da04f40f750858e2204523f5c7eb1b11420e0bb817505d1420639387930e4a132c06283730f46120e24183daa0ff11ac0944de788d6379a763c46b1b123b1c094507d8272058283dc49709320bba743c69f0cfe3a1c36e4d8f9bda06922d8cd8f20f605542d884a906fe0fa283dc451023e0fa483cc3b9004141de1f683eb08a241d62548154a0e7051411f82baa0e311bc1d7506f83de16cc2d68622a0db00fc021842aa0d71aac36a4edb8d4e3b6476d44f980fa01dc01043b589060ecc1da87a109f2014c1ba5069896a419e2328ece9bff1acc6ff50658ade418e3d38736a0c3055c82b505f8b22189282ec32902720bb282dc13902a541661bf80d107d1415e19483469cfb39f46c44f2f8ac63cba81cc0832071415613088a09e2f199c7364135826a3c5a829c32902a5414633f87f30d8d413e2b78075209b1c1c3e2504b8b0a189a824c09b208f00dc05b504587660f727e7c5cf0da93e262398fce823b047c08e4e2b9f12138c22084431c55410e23983ae9f13126424b832d1f120cb43754e9b8c723a6a7cac46b1f293a6e74d8420a083142c2eb503f8e521d62798c4b706b23cc281ecdb70e1140ee2e086c4a07316441d550378b9e08ca819d03303e608241038bbea06740cc5d5820d192d40d60f9820b040e33da819c1f703ea2eb2818c5cf0459) (ReplayFast.packedGroup 6 0x199c754499f880e267a4d3c46b134d3d1e16a8fde9d7711ac75d4efb88d63d1a1bac34d06e93abe1868b1c8567026c1594e4588ea3aba0bfc4d11c8905a60b4817e94d311b45344e2b82b638aa6f1c6ad1baf0c1c73b4dad84f639026b1c3ed07d60dfc83c4d618ce219bc3578e2d0dd91a6e20a869a8b5f12b4050c0a10b5d1e161d987848faf0ecc25d87d6996b0ab4151862d0cb9328e33182c90d012cfe1d98f6a963b193c3684b158ffa382c35f4b1188da12f42144ae986aa14341a9850915d12c361a883530a12140423983a70752020c2cb4b0586160d2257ec809107e20cc0558de295f335843068d6295d317f41f344ab89561b52570c5e50bd6223a3d5cb3f0f56324c0dc8b4c95b7163c0f14ad3861e0d2255fc179040a08541004a9b85ca12b254bc6ad0da921ee1f9840110f51ac625983f30766409c3584a9586aa0d4c3cc4a938b9e0c443684a9186a20d4c8034a8ba01e050a542c18503c929de167907e94eb033c1dc83e894df39bc2e985a90dd129a625e842a8d8f15f47d446c18d8211f436348c18196030c4604a5b9ffe3bba52bc465018a0ffc77d8144949b1cac4028f4c826f11f4246813694971cac40286e0948711ac3318ebb05921f843a882b89467010c515c53706dd279610689e4944b001c00480e294430a2c1764a1f834a078250bc1ef05e128360bb817505e1282604d9020940f18c428b4a018a0a07ba4fdc041196927d629989e98082064a4dfc291137d277e314827693bb00b424e47418e82060a4ebc53303ae22e601d819283a3074445c49bb8e0e1cd24bdc5050bad25a620f893892a314a40c188bb820e18a43a0c72d0e8e09da24fc02b1ba91276213818282fb0c140be8951050213442698741093e1274176474192f60cc20bec17d0e8222ec4dd81a912d126ee0be8a911177069c0cf819d0aaa016c45d8a69038626ea45dc1a7037606e445d49c18ab6067a4dfc28105d926de13d863092ff15540cf497780be06724bac05b034125ce02d819c92a305f40d38abf037e07040d789dd161a22e454848bb93ba016c0d08555161922e602d855503411d064a8822d117222ec3a04951899e13444b98dad0e831d0452d81bb15091d060d981a914d1124624e84911f9d05f64ab817d12a20ccc0f884cf09a225fc4ba87610e8a1d024bac957066607c417c4951899e134c072895112e91d0613986070c022c7426784d10e8125a652d824114dd1d062f2874082fb255c182817d0152061411982d3045625a44bb8a2b048e2c724bbd0c5013e25dc0ed49b1a11a23324acc323064225624a8c4cf09a6031c061895092ff0c14569497b867e295a4abc95714ad25a64b988bb03b9255e26684d302c51d062f1897a884f40f4057424586620bb2112c55b034105f6182817d099e134c11280e501d225d2112c1f1048a05f44ab802702f61cbc3a08225084e01a426784d109a625a445d86011172181c0ef8273066625fc1988ae093031984651497f89a2134c18e831b12b125a61228b1c884f08b411584cf09a625a404b80e301be017c07b8a4b046a29320bec245044a133c269817d045a08ac4b48097084e038c4e0805f046a26fa4b4c4cf09a225a46d6897f141208d4503497f847243324b4ca9504722892213c4cf09a625fa121c0e501bd05f6122817d044627d44d584cf09a2134c6d689e9047e277c04f842682fb09144ab822503e208cc04d817d0e6e1cbc3d387411302275c5888977144a090c56d89b112d2185457e4969847e2a2c26784d304e6030c063895103a2187c4b449b189a2134c4c2c3330661260604d84cf09a622ec4c089bf047e26c406f80f7136d26062d984cf09a218142a186010c0e22ec45c8977152208fc11e8a21142e287c29282e30ade28341c184d109a60abc1988a1106660b4c13980e5011925de26784d3084f015c071424592ae2604122898482fb05a40bf817b02fa375c01885210a4a25da122c223084e07c426784d30482091c1228a011456037c07289fb04e5280626884d3066628041988a169403133c26980df01ee431452549fb8c22183457c4985930a26024e9c5210c1e1514832817c930b133c269823b0482091c53b8a0900be025c071498381ca02da213c16903e21d0c6db817f02f605f401380310a321484294852512ee088c11d8a9314662a5c213902e92ef25dc5824981844a08ac120824713d243144ef497f81ea037a4bcc05b004125de4e98a43162a2ba4213836c92eb037c5154973899e134430d860092af089453a49538c0e39ba45dc4cf09a216cc86748b9899e13442d9854f0c090896112821d13f508964fd8229140206144ab822512a626044bf84cf089610f4192908d028a1c9c46587930f5e22ec45c897701f603dc5108a1d0c2a10044ba898312e522ee4bc88bb09660ecc26c843307b5260e2c683ae9303133c268897b12f222fa4bfc4cf09a62544456897981ee0fcc50e4953830a1334476422592ae2a6c11289528f7f1a6434a85751c5d1ac622c87be844b08940c284cf093e127426884cd092210f44bc898512f60ffc17882ef05160a341898e390d6226024bcc2250452061424f849d099a12444bc82f1051a1b5c7b8898292f308941148185046e133c24f849d092210f4178828b051a1b5c71c8f7112f225fc1ff86b188b21efc358814492a7)) (q (ReplayFast.packedGroup 6 0x1e3489a4f03889e1104780c591226520a616488291e021774235812b1f2e24348a889089e0304ac487482982562454164846b204a1ecc38c87870f5e232c0958829099604a40968f030cc63c0289dc7ff0f0e19ea6dfc0830b2236fc81c513780ae0082804c45d2011435e31c85b6a00f119c8034ead88ce3ab2844c93906b2248a6fbd02d1e9d1dae18288e282570b0c18d87210cc644ec6f8806904ba22a412b825111e62414182812b0e4a040c06081448ecf095c47947218e4245941998675059e11ac4208663062e44ec12e81291be2228c034876705ea0bdc47f8df70ed605126fbc0c102051d9e1678df708fe1d9a807c7151be13b9e290818289df09dc27781828e431c848ab87ff0eaa19841679089226d3b5e06f8bf89c9714ac0c147218e42132c25d85dd059e24ec31c8e4b08e6198c76b4e4ba2c624ea5a4c3051dcd1c861998675059e2d2463082db0bba3e5c16784bb0d6613a47258c7908821ba42fa900f0c721c82807c91b07e2249a725c5b90bba3e5c63c8627077e16141b38c72969317748bb8f970b7611ac16784bb066619d418b8e4b201e0c148bc90d7030a16745a451798cc6451c732863912352d2633a82db169231728bbc46b059e12ec26589350c72198c803891f08e63b5a8bac05f01b1403e47e900f11f144c61ac91311f7941b683680b6a2e7095c4774da79b4e17d424a849707ce113c3744fbd87e23ef28b8c463204945be04b8104a2db11fc7675025896a3b3a7e2c4b508c6409277fc5c101563f1477f51658976118c8b24b3f81962cfa8b5cb3d037230ea8b4c3f5125d459e23184b322cb3b3c8afc7af11961d44161915ea2c711748a889248b6f100c2db51618b7624f28afc663062e41ca387c3f30e1d44c6898915aa2bb0d648ad45b7896e0d642b285b6a2b7117425b8420816b087405a51598a6e0d9a2dbc4670b6d41463319050a0770ddc81e4eff89760bdc81d46578cae191c28b4e8b88ba3a2a75cc22d045616e475c45b788421e742b887830fc63bfa1ddc5b70775455e18f8f26a2ab18e488451538aca3aea8a8c663200d377e2368dde9fab11cc1bb83a89bb70d4c6ed43cf8d7e12241e74f858eca382c7c24ed7882611ac76b867f06e23f528a7c46d20da3c828a6c0ab17d9384e3308e12a0270ddc239901321b13b5e235867f0fc61fa42b8871d08423b5c0964f67859e11ac330831f1ecd369e2fa8da709c1452e71686e8a29307cc65951478cc64516161867ea28714b42ca476b8e4a043c095876aa283043c53b476b85b643f23b4c2ad0a6a32d23b3c2cf08d6132c19d8df70ece1da43b5848d1196382c37986c38c721b0a725c4bb05ee170419d8df70ed21234725513f86620bba7ddc6710de11c86331846b1b123eec3f0848d0e4144f61938f26a2770c5c38a913991961d448395137859e11ac2658661063e1a7c36f90d50ffe200c3f087150e5219fc6f881290c721bca86ac8cb1c4a435289ac3f501964372899c083075d44c63c9879ca25f17d41f5512d834a0df42ad83eea22713ec88946738a12144433990c4a257025c894c05701b1449e71286e29f4f01247d3512599360d9a891c4fd0a0a165a7b3c67f0fc2232c7128f67028544860c282aca23f025c06c407b9f3201ec0f2511d8c5e19ca031c19d033e018c6f64f2188da377c7908a68a2371f8488cce251d51410627f90409987081c66143d182e205d411543cb879611ec1e84f138cb23c4a88bc185046544562d685d2a22714142e94d738d7a35ca888c0570109442634f9108a21f08a42ec510d89fa142c32e510b83ba43840f25107a20e43fa884cb151e4d10f621e84aca20f13fc28585d287b30ecc1f985eb07b21b8a882c3f309b9440e84d82c91ca241fa749c2c91d253eee3f9867e819f033c7dd510183d60bba87fc5350cb938863928e20a1fb0b2433187870eaa362415b863304ea0a9a87dccfb040e327a87cc10704ed43de35386d48f8b15ac25b83591e3d0dd61ba87c4a1eb0cac6ca50f386260d1a7cccf9903c943c61bc8560a1df171c28b50ed950a06147cccf99010d421629886268df3421437c50eb83ea316a874c5f50d4e1ba476c86d4a1cf170405583cca1cb0cac1a250e386ee29d22b9c3590ae61362789ce3908de3c4a870c05b0349437e16981e2a01f18e480750dd8bca411286dc0070012036286cc4731c19384e18f8df7091a384a095c1850cc61e1c3aa812b1b120adc087863304ea0aaa86bc663059e1f843f187e911961d44705871d02860adc53b848d04ea043c35f863305553f1623e8fc4a1ab3d3c869c48d0285434623590cf859e1a0a3f9c7f30d7d4336581860f161d43161a9841708a9325e83283f312312d2664b856b169141e605880b3004136fe6df81e4a0cb0fc420089289e3f117478f4de59bca14b44bd4d5986b215ac6ac503d875e0ea4817c53106dd28465088a0f08a91dfe41e883f00411a163bf83968cfb19f421a8684a04f1b8c810ce7f2089403e25b845d0aca0d6478fcf1f0d09401e25d83591d353ffe2648e250f4212147a74fdf89c610fc22183e90952053a7d6c4b71f5904ae331846b0f0e1c643aa8ebb02560aec2b18069032a3ea60c281de93a706ec4e94f6b8cc642e2743c6611d0d3d4e2358f52814312540504ca388d6328a56dc2d915b52a161698a849d53) (ReplayFast.packedGroup 6 0x142c2ed524581562282921c1f10175434e20f80330c7f041c314863e97372e8c0fc8b9a8eef0c7c869435d88e63bf47e341698a560d743bb8168a483047422a518fa31e0f221efc37307f60f7a796c5eb1e59439e1d990e6a47f117476fc6390cc23b7a91ec60d0c262c1a7f2cfe5215548ee0b1812aa47319ac7bc46f182ba17720a9ce67065e1acc22986f102a548de0ab8348a46b00dc0439233802202da8e5cd8d239548c60618146a45f124c22a522d863a0f62915c787201148a62988690a44f11dc1d7522582721acc19782ee99ff19843714b5599fe0e445aa4fbb833e27047dd52238a5a174a6f9c4b90c7237ca092c073024948863198e48a43f193c7c3521d8c6613047234e49860e392290dc099016d48660bb817505e5127610b852509391b6618386d8a40311c426092009ae735cc6bb52179a8a19e469e40d586560352880c02102764402802c5cb2009452e2f78fc69f83145c2cb86b70c8609ec7e0505382b6414a75ac46707f61e0438c8eb50cee39e236cc6a7097e477c36a86d90c8e3b648a54ef58f1a389477a84370db948562328e6ca42707ac0105211a2323b3a907c4071ddd0c3623a82d5097e0c34757864f23ee480288cd1190f5d48361978eeaa4170bd49054f4588c63d120b2c0cb02ca2fe2905c2c31ce9482634f8e108de316bc378520780ca0682902c66b1ef9480e33591d8a4031b4c34986950aa21aaa708c2c11c2147fe6a08cb303fe33ea8fec4bf23f7173c8fcc6ad06121b52790c4bd0fca3c828fbc6510a5a1a4a8fac66b0ddd1d0627684f30e8147ce2aa8dc68ee707c42eb463d883e37643b9863c89df1cf46db874909dd47c604a8bab8b4a07a2317c21f13ad081600880090109080610282010432080c5d5462b8c5618bc15543a5874a02324ddc029137601d2851d0a31d7a0ea28f7c2c1025147b60ac8f969cf311a473c4125824a1202464c617072a23226fcc6631bf126ee4dd81689bf3118c6fc509182b2167a74bc32f02723de46ca84531eaa0552397c679163d1b3e308860f1acd195626086551d2e1b3a0c0c52b0e5e06025d9c00901b92eb65d98bac9ff716bc7fd46818c721a02650c40516e9288614e8a20823f4244650811f02a90f763c68e2507b947ae18f869f0dc20bac0a151e98c723d9a8a2c46b228946060879180a3cf17d47d851e58b5a16a417751e387ce0fac1bf80d8a3c300440d04caf805602ba653c1bb216930e665381b319192ece105820704122f525d6cbb3041e2eb25d9cbb3041a32ba60acc39182a107c61851df8d4e38ca8eec6670575472e1888b1c9ed30ccc09543dd87be0f7421b8f689f5b034c7d68159092a12641f48451029d3d663d78e250ea20b3c330831905760904371414187fe3d643d791cb0281476e8548144a3b31acc37451d7838e06727e1cfc31d514756260864d1c8d474e2d68ddca3a3161c2bd86ae9eb31e344658f58a1531c9c854879308660f7a0a0ceef08f6050286ec4b51ddd3f7e1fa90dc9f5b05647ef40a189520282240c45b1f590ed624083b49d8f0b24763501788ee405a840c3fb2101397622e8e5c9fa713247e951cf8af61a428e6c55b1bd545d604f9174a39711fc7774141818a05041ee51c9881e332a8e3c3730cce385c24387a0a38b163c34c50d39196389486986e0975b08445d651c38cda1a628e0c7af1ddd46fe34f86c4970b03b45c251bd8196461279dcf3b210d1ede23282c10f6d3cee40180cb1e7546ce38a871911961ecc8d9437d86fa0fa28ddc2c50f8146b603691aca3730c9c2f181370dc246de40191b59c6e1ca48d9d06708fe050a80fc465064a199c80f4d918cce36427e1cfc3100546c603987eea35f0dc41f751ad858a04b28d5c017003a0d4c06c83e8a3530b541a24df788c637da8d3c583234d02d602080b4a34f15dc28b4fd9882e3f628d2c41109b9468e2b286189b3b367436251a18b220e9a8cfc08d0b3a1eaa8cecd3b0d7a35aa8cdc4cf0746397a8cccf5d0f5d397e28b86b71cbd42a639388cb0f261ebc85451978b2236e28cac37d07d9464e1988d4c87b312cc1ec5133a2661eba7d1c3f3208a3e8c26c42c78cc60b1c74f51918bc2242a8c7c0a9020946361648ec71c4144861889120a3171a9c32a8d60a207043c8815189890a1e8a839ce39086211bc6de412b82561cc4487909b0f5e232c3a882c90cc60c848394d619ac21baa095cf1d0255461e61d81a91895457e7418c608e630b0c3984fcd887e0fa2741c33918d937de3f08df70fd139a63a38e828f971d843e547319cd2457c1c1812b0d7231846f18307224a31b4639873119020e3463c4731834e07640ea8b3d187600a4103852b03021cc417e4fcb86e6332c3d7878d1f411db67e5876c8d0719843fd868308fa3f323fdc6610ff539a616186751cd1461618b81449bef389471b8df6a2bf04ac78e915ea30719646ef51818c66377a8becfb903bd457e0959167059e457c33a917d04be24f28bfc463213145f61838de318c20b6c81c8083020a010c8bdcc9b06dd3c4e2608f12a2bf45ec48e915f1b0945ee48d8de3025545de33191771d5945e63c187b4a2ef1f841639176828f0c9c0a351778ea23a7a1ccc37307e20e628b2c6e91b5a38b274fc3211d3d454629b8535085120a601f811a825720a4095891482831e543958140a267)))) (q (q (q (ReplayFast.packedGroup 6 0xd0a7d1c2ff06a210bc2148e8f05060d0a749c39908de0ca409c846306a23ef41478fa308550a3e17f810f051e0bb43598e9310c93ef6237846306a210a47d1c4af203139f641f8e7d07313036606881a9ddf1ebc71286611e9937ce2609272981b30344328399107220b4330922c9857107c615487d9f8a21f2606c6b31fb212bc19781390732118c41c8f7d0dda114c2ef815501823e8a56dc3030da1223e18e8df290cf11cc1a8800f06a6005c7cb91a10752057404243998732206c42b888f08ea13344338adb181a49dc43c4c0d95b6215c700886495b7223c1cc88571072143400e8509002e1b6c7778fcb2266036c56d85fb0bd6032c6064adb90ae3bbc7de9133001e005c447808710723f2c28481a515b62dd4405886d90da01cc407480b90da202a5fbc0cb17ed44ce44788571dde414e0ae8f1a9f7b223c7778fbd02ba3e5a7dec88f10ae11d41a8800f06a6005c7de4fcb88ea0d440078353002e3c6c0ae8f6f1f7b0e9c94783a89edf0fdc1f8880e9ddf219c4164c09899a0d5420b84bf1edd219e41c80cb0666215c4478475099a49dc00b8509003a0e6407188390a1a18141988c0910c90e6643388471f7a3bbc42b88391f9649e41cc884e9f973ef4777827110110e6654883989f7b3bbc447882d003a005c06e90529ddf215c840888e967f097c427488f908e219e42b8867111e4814432488f87b220e2440c3dd2381219e42b88671102223c41c83f30966206c70088751dde1ebc46591bc911f20e41f9881b1102476c447488190720fcc259881b22663bba435c3f323b5219e42b8839152221ec7de88671102480c2f5886a910320e442b8a9110f63ef49018a911102118488287af0f1a2cfa433c8671f962a449018881a3b62202433ca911f96219a7deca9110f620e42ef8a911f9620ca3c1c4611f7a1e343c14a578636295a948c0e717c946a617f91a8a51f164c042528d878a2f928edc0cb0bd60c9c8ed4f4d86323d32945c0c517f1051e0658146a51317fc94450538272414a604c5eb06463022609c0cb1825221e443863911253f1631c887e9117224c44588870cc60b241f986391f893266679820719314a262f28bf6a50f0d4432c8b10a12b0b0473c4ebfa12a3afa942c3511e0e35541ac883ea50733ec0fc8d40a45748ac39250958882425477b528189aa058a8d0c35106a611cc8d0486d80de01b44364ef188ee0b64778527f8a12005c0d24abf87f2203a3c1c7af2209080655f82008e3712d4258927a8733003c00f801d002e1dfc40488330582117c73c806f06b21c6c3c18398a4fb0b04096527b86a2003c00f801d002e1dfc731885ca4f30d443298b10a4ef19ac8585275897e49ce3568fd8a1633df4858527186323c5a7ecc4d302723f6288bc66320110c2e1859116a4df11947654ec988c23b22936c1b3189512ae24c84aa9a571ab469550ef8b9a43ba019c51d072200ca935c4750d2149a61b983590fad463e14b8d7d04552c8e0738b229767001c5d94eb786e60d641d983991d6e0f6a792c2c91dbd3946164907f1ca242aa749c6671d25326e64d83511cc51df681284351e491de626383f106e6104c25b83590ef21e843b2877d231d326e2388c9aa18f0c4c78b4eb38532431c0c94e959d663a52933c2ff20c1446e88d8ed29fdb076c7f681e49b6706946d952538606418279ac58f0c4d3c8e62888ff120e12cc1ec88fb01a63c8c189905a9e47199c06984651e4611441f685df1e6a1b8a1ecc66706460f62628c905189e3b14628518190021e4c7de4c51920a313c09f91f511ee314472c4c4f920a499c62784bf02ba494a627d26311ee241425f84e108ea240c6279181120d499e78e8904a4a73a347839252a4430bac9185181919e48847b3467f88d604a48c0867ea4cb316c11c8bf8a4c7097c47b4f0b8cc63aec7858efaa4c3198c15b525f897a3b1a8ccd1991b054976333922c9c371ddc70d525b91961ebc6c14feb9fd647728e2c475238949667cb88f8a0a3117431c9050a4af199c3714e43807e390c08d4e599cb23afa8c7c39900d2463a840c1591e353ed684087a3090e3ed292ac4870f45494e0af833304dd405623a87710b1a38a425e9014a49f1e843cb915c9f1703141fd83731f1639e21cdc46900de0e6a8fac25d113147be29d8fe68d0b116c1ac83f106e61a128f1c66d0aea1a62667c66d0cd2478a652d1ef199e06a465251ef836e06bc64851e38c4e3f8c3124b43969606a45a14c4192e63102862c0971af942c600b801f02424312826c1bb19a13fde190908e8dd719ac8fa8ff70dd540fe26889c100c6128c7d74f4988ca46b264dce630c9a130464d8f489db746ec81f8e529bb314bc32e8c598a0e166a628c15b119d313e4828901104e208c36c4c4d89821a9c76d498b87e20fcc4c54c199ca247ba5f9c52d0c3617525cdc04f072201d482684ea8c7b478c06f429d808636020ffc5311f2102e60fc80b8806700cc6ec40b981722cbc0ff8c2d041e314414e8291249d02e60ff8c2d0b7207c401d89d718ae146c8588b9b041e314431e81c9187a08fc5f980f5017118f60f8829f18b2275c62b8db918a60a1c14e8291189a30646278629006619e431e838d18a9277e08389de83ff07fc62d5251883e31ca927cc190246313a926c28d05e1492e05588a6a4932e9c0fb8c5aa48f) (ReplayFast.packedGroup 6 0x272651d8123139110f621d843c97ab07d45ea4c97841208445354c9389f613f42fe4c9187862b9a646c45b1d11313e338866f21dd30e624a83e6985730ac5ef8d550786356a615cc2b1ad60f045f64c2b877e4a32611c09f01b1304e2028b6c9823369c198499793260d644cb4c0d98462d640918cee98130e0c3f34bf7897e39ba5f9c66b06612a6e1738a9a81df008c07780748217042c08d4bef89ba12d46ce4bbd82723f6a5c6c3671fa248a25c3c4b508c6389c7b048758c724572406cb8710ea09844064b8784be0974408449d805a1272464c0f3119106060158114806300c40c0468188ba1a02341c4630d05224e25c8892970711ac794486d834e21b23cdc4bb0f352df609f928096bb149c8694685896e1a125a6c4b3201505a601a8168969711b47904b458412329a26dc4b309b5263e10f898e95fb056c72c4ae98cd649aa570c5a717e52afe07a912a952b0edc8a543a583b20e9252bc1cf12fd221e1aa888694432ba406d40a1894202824fdc22913f50eee05283ba935b2a5406d498184ba094c47b46f39b8e14146ee43b589961bca1a7c34f0769257e359916480f7001c03d495b8cc23ffa449c45d1d35222626a8c96910f46ac06d487d897e3f3a36ec4bd229d0f7e36e8e7f07bd18fe35e863e90df010c51990710fcd21ae0d881af1685219e43381a9036632ea433cce50376324241cc83910ce07040df8b4c90cf20e45a581c319a120e60d781b103662d7240fc81f035206bc61c481f903e06dc826481f991a070464940bf8b5a02fa292c52521851e6e1fb90e68c1721bc306860f18f5135e26b8241047e2e1a26bcbbd048e2e0a1edcc8718f2182c642439992c2256c31c895e851f0f1469a4165864e3cea06ec1851f49036e0b2839906a2217426b884701b618cc31c8b11107d036e147881f10720e6406e84d7108e036c065815d10660fc41b983b306a21f341ed879b0f2a4574395883f028a29a458883131f79036e41c881f10660fc41b980dd073211ac09f84c7001e007400b80db1012021c062806f0f9a3ad44d687a2903f0a3c26b884702ca217406e813f073219d441c850d003a140400b8867109e174c58685bb01b620240628c108cff117420984c706e6493a26bc39908c620e40b2885d220a1ecc3c383f3097603741a8800f003e0d4c00e801710fa19fc41988872072207c16884d700d20ea41d5846f10d5221e23191050f5e1e3489a884e8cff0fcc33f487d89aa037409f8839003a005c06d880902c24a2a435c77f0ac618e433e467f90ba45c43d7878d11962d12147c82d073203740b2887d108e20e4331831705860a3c392908e851f21743c38719201219fc41f416581ba20e40b2828f105a0354423886b10c921fe5c8820717190a3e0b284bf051e17ee776882c851f037409f86b9051e47f46278ec10d5a12fc0b28839105a0c0c7238f6f0daa4a1c31985b915f9059641c85fb02c921e625f873182be3a322fdcec110660fc49424165803a037409f801701c60ccc1cc883924760ccc09f8164851f03741cc8839051e21e42fd80d510fe222443a873114ae204243fc5fb01aa037409f828f073214340958017003a036c41c85091012031494445fb851e143428485fb01ba04fc41c801d002e038c5708bf690f30a3c41c850d0a1221e475f828f8732037443f828f108e302409786750cc6361c16187250f0e213c1388e6510122c34419428f851e20b243fc28f10fb03741cc916710590a3e286850901aa17ec4278865107217841a88d5d01ba04fc00e80171826036c07b8bef078235b206ec0dd051e211a43dc0c7180d11e631c8e8681bb206c06e844308f213a243cc5fb15c2321a43bcd7b18563572439ca6905362c42339c4531ef911e60ac887b04ba202206ec81b003a005c23c832f1cce3cdc0ac80dc88f3206c09c8c0909a60e6433a867308ae11b423c887b1c2a362c43b887310f20c4c792487b82b620b223cc3990cea206c269867308da11cc23c8159001e005c043881b027230241cc88650a2219d4280865d10720d4428685090c0a17ac5be8d7b1ada35741c7887c88f30e6433a881b09a619cc236847308ae04e460488391b160c4c23c831310ca0b0c007801f003a005c76f877e88f3131c442866310fe224c20985eb06e61e8c3ff8cfe851f206c1478c0c889b198c3d0428f9d260e6426a84d30cea20e400e8017065211340ab828f08f2037479b887b1066114c31982ff130228841cc90b1110d2886284850d003a005c06e8f3708a63df43028839144204e435682ef1ada07bc5498ae094430ffc55f487b9cfa0a3e2268157065204e4749839906a2007400b80dd1e6e110c17f8a2110f610a42158633051d21ee0078017010e0d44747887b16ea32941428283085d329600b8509034a003c0438ca51fda202a510c88b092e3a3c510828d085d222e21482a108551136194801d002e416c06e8e930652416c0608f2b24a611347be839908c6135441c887b111613743d785eb07b93cae70a844306520d4417f8fa29d27499c74986330732118c41c83511f8a11bc2178429021e12bc1f98f2b09b13f1641c83f31d26003c00f801d002e1dfc1cc8463101213743d9871906a212c41648fd71e52207c20f82d31a392e5620f8b949d273a4c73e4fa39f463ef42158e8f050a0d0a7dec2ff0536)) (q (ReplayFast.packedGroup 6 0x29e416f8f55043e2a1c4ef86bd1cd10b7e10682de866f071c4e042df80562a3453c8a0513be3754386874c85630aa41488281094a128c17642a982da2a640bc82a9155a086c7aa87ad141e08fc53d42a982f20aa4557816d1532105417a820d066a0ac447b826f06850ac60ba85b30832105c0c885170ab608f453d42a982da2a640ba85b30e5a05e455a8419082e0aa410f818503222adc28b86130ab629ec0d9862711dd0aa616f85b302ea106420b8f55141e0b8c11f82a714f614f4278417982da2a642d982bd055205e415881f1041a08447aa833703de0b7c17180111592284c19e823f14f90cde0b68a99056207c47aa8529066d1cb620c84170a9e14cc28b449f8f5a29f219bc7ad151d0ac6154816d15320ac410d82e10f5a05b454c82df05fe23dc19b8a7f055e2a82158c2a902da2a642d981750832105c158855b0a2e06344e042b1855205b454c85b302ea106420b82b10a2e06340c88533093e238a158c2a902da2a640ba84170836153c24f82b114fa28c4541872f067200ac3b187610e1a1d146ea8a05013e3d5410f818f150e0084309805704e603b44de42b1855205b454c82b11eaa08f411f82af142a0b8c50542b182da2a640ba84170836063c0f580210562015c11e89c905c60abc51a812313850ac639f872d0ec61c3411e82b105c61cea39fc23f14251cf611f89fc8e770abc11f8a0a8a5308f411f8a14893f06bc0e08a82856328ec24f8a1485530af40b68a9902ea02a415481f10a520ab411984ed0ab60af4151816d15320b8c39d8f2b14b20ac4530473b8e661d84397823d0e5a2b02397ca7d0e5b0ce417c4529860a0aa227bca41078a28f2154c2bd02da2a642d981751eaa1cb417082a90f5a14a415e84f70412280c11f8a588e5b05b454c85b302ea0ab43d6852909ee08241068a5e8a53106420b8fe889ef077440f88e289eb0c1447b42dd9f4e2b92143c43b057a111c34b81c10e5e23c20f3c4151f4d060e77381830a522c220b6c16d03ce0a1c13f82dd14e62af40fb8f2b0e5a1cec58b81f723e113be016802b145d0b760b681e704fe0a24143817709de1054223843b1aba1a5c52482dd15e62acc57f867909ea13ac57144f5883e24da275c415088a10ec27a42dd82ee357420a844508760b741e084f515c90b7616e81bb0382297216ec4eb046e0b7455744eb89ee08dc39e867909d62d1416e8a6089d7185c20a87370f4e13ac2b683c10706152411c915914323ee4540473d85ba2b7227bc5210a3a29c20f3c1e7149113d65159159007a0eba0f3c4f503ce2b141e18ac883cf079c27a841509ee1cf47d3873f15e62bec571473f8782324239ec02b03ee025420a873d01e20f041e18caf14d62b9c581870906da36dc4e881b902f51cf620a8af315ee299424e83c501da2b8c1b689cc89ef07dc054849303ce13d4117816d094613dc39e873f050a1b5c482874115ee1af457f4741805607dc04a80f1078632bc53587091b6e3b9a39fcab707862aca39ec56309de07dc15e81c111c61bee0ee81e500b63c5227bc563082a23f4222844708760a041468fa70d2e0e9c279890311f219e41ac8aec89eb2c040b684ef012a00ac07881f7015e1c246db81771aba02a4223843b09ea13dc7738a7305020a3455e86991cb22c7a27bc1771aba2c2a27ac1770b4e079c20c84170456064428b855b046a2a3a0b6c16d155513ce55d841f156113be11d8b1a82db079c25284a304ea05b417a82f089db106420b8fe2867b16e42d3874e844f07244ba41e98366299a0b6c22702da07a419e8ebf052208d453e433d846a29620f4c22703ee02540bc802d03d2041c19e8a3682db089c0fb809502da13b451b8a5d0056041c0f444ed82da07dc04a833d0056041c0f4823914063ee411d8a6c83d31d0427781e8867b07dc04a8a39145e0a540168a470a52060c396833d1d2505b6113816d146e0a4451c416d844e07dc04a81e702da02a4015810709e61d3437d873f047607a427a86fd009a13b40ce81c7157113ce083802b03ee02540b689df04ee13dc27981e90e7a1bdc52881c7155a0a7c55d4a51809a06722d0c9c50522271a276c173094a128420b841b0ab63ee40d080a71f3d089e13a81f7012a05b415e8227067a1cb479584ed0056041c2d089df04ee13dc27982af03d21cf437b804d1e2a3ca22d0c16d0e9a1bec39f8bab03d2168427a82350dfa0134547874f8832105c0b9855b0342145c0c682a90a6a29aa276c4ed044d13c62ad851689db0abc5188fb9047227f219ec73b0e8e07a411c84f3046a09dc08389fd1f7228c2113c23b03ee02545228acb020e089c5368f2b0e5a1cec3a381e909e609da113c1f7012a106420b8171053e2c644ef874f0df61e9c39f8bab03d2294458785a109da13c411a82370a72089c28b8a8915b2155419e8b0711ee070433c825f0ad93cae01681b702f53ca653e8a8d053e2962792c1231dbd3c861e289d09dbf0f1455b4ebf846a29ea75ac4a509460bc24dac26f13692bee0b88e891aba0f0454c823b15f53a6e07389fe9d2708ec5224e89878a2c5a73fc2af150d39f6303910e9cb319e44814e2781f244426cec3830e25361e01e8a2a8adf14840d685490add35762a78d5c9af714c41d44d5d8832105c2968f8099a3169c2ff4ca7809e03a403a4ca5806e105c20d8097226d) (ReplayFast.packedGroup 6 0x23dc137834884372b1c5568679159905be0c1816d1532086c14f829102de0abc11385ad0a720ac2113c22716050abe0b7843b03060a7c22382910d2e05b454c821b02d600cc20a8445055e36e44be833d068714e415481930f52158219eca411626107c57342af82de0a440b68a9905c20cf45208aa7156e0abc54381c90246274219ec18d02da2a6410d85ad05630c1c2ed4227962619e455b416f882a3e9c108843b03060a7c22382910d2e05b454c82e1043605ac01983c5044e2bac5728aa315da2ac42d185450a3605bc314867910e21e92113c3c50c1a2baa0c1c18303ce07a67448aee830714cc0b5816d153216b4154821f030615e44718db9041a176c1838ac307822b120c1c16d15320aa42aa81e903060a3414c8a8f157a0abc55541e982da2a644c7830715a1060e0b68a9905521554317821f0b5a05ac0ba8419082e105410688e303aa1b1c3808713030628c46ee873c8307105447e890309e6048c16789b482d700cc0b68a99088a111c0f4833d036205ac0c182a9043e15844eb89da83070cf40d48a7282d70cf40d881a9082a05ac0c182b1137105ae19e81af006605ac1208ab882d70d0c113833d00660a0414c849303ce128c17a86d7162e05ac1208b1882d705ac35e852310b60f145758aa30a9a18342d186290f910d0e19e81b3036206bc0b68a990b420cdc10d829113ae2ad2113c33d035e08341088227192e2b241488ab6844f08340f8833d036206a40d781a7082a0d0c0c189b906da089c531434399b2168219ec1e9151d09161238a0282f305d420c841702f1089e1e08a6483d307a41138555048a0b760d38972848b09140dd81b9139d09164dc81c314cd089e0d3819e83d3091411382dd02da2a6412282a9034e07a44e3821b1b723c844e541e985ba05b454c8245055207a40d381bf066e086c1488db91e4a2ac219bcac903ce0f1456142dd82da2a6412281e9034e00cc16e817523c20cdc4ea8dc7048e26ba19bc417083600ec4bc42df96061af458442dd8552069c0df81c305ba0834015828d05322a7455a816f020e47cc0f38a0f05be2ac216ec20d00560b7455d8b09050247cc0f38aa9144e2bb40b7810705bf02440278dd5069636ea16ec49309460bd436b82dd23e6079c16f8edf15610b7e20a828105be2a9c55186bd12d10b7e015816f020e0b7c20f85270c7e2c5a16fc20d15ce286435e8091009e375442d8dba85bb105455a8b0305021af45528b5d05b90aa60ba8419082e16b429c8516848b07a40d3803302da2a6420a85430aaa09140df81c3156a2c1c140829905222a945848ac702de18a410682a9043e36e447e841f15c90aa65638b090946124c36b8b030c1a168c35e85230b86216c3de42458aaa07a40d3803302da2a642518493048a27544e781c10b42271417a820d05020a644e189d902de18a4154821f13a21b5c35e885b0c110aa620a8db911fa107c4e54245834e05b454c84fb0076064c20b841b02ea016c90941e9806605b454c8175082e106c52281e90552155451f81c3136600ec02d8021013e0912154c16d153207a40198a45034e089c4d981c3147e47cc122c24713f907a60ba8419082e105451781bb037228fc4d9855506da13dc0bcc5ad1d6100ce524816d153200cc0bc8f55060a2b420bcc0331f722a3c11e824502da2a640ba8f5501520c141198d5d03e23ee4547818302f21ae417e875f1b6e432c5394183835207a20bcc179048a13bc0b68a991eaa07c40548305046605d46ae8fb9151e29cc0d48493087605ec39b87a72226181c2f98b0b09c22c04832856e82f305b454c81751eaa09140548305046616cc20c84170a2e13b429b82ab05c62b5c1e08ad48067091401982f5041a0d0c0bc81a70306280c50281b90ab625d44d74183848a13bc0b68a99015202440738dd50e1236dc0c182330f5a296424e8a868307069c0ba8d5d030613b42ad8a5903762a0a0c1c183138229620bcc343041a0bd412284ef02da2a642d981750152106420b81791baa1c243858db70ec2432c52c855b0f5a145c119853505f20aac19a82e314c105e617a85b302ea106420b8a03140a05ec2ad87ad0e66145c11987610a6a0be4155833505c62852019c34305520914277817902da2a64054830503e216cc0ba8419082e2ab452f8a7d0466156c6ae851709da2b1c0c18537159a1cd456187750066067c0e689c685530914277817902da2a64154849f05be09fc14a87ad151a29e452c820912a10b7e3d68a7a85530914277817902da2a6455e8175082a0aa40d481b10366299c4dc8d5d05630db453583c514c50aa639f827f052a08fc5018a0b144e082445d817a848b05e40b68a990b6605d439682a905020a641488337048a2a7c5668a39158e29f40d9873f005605d42d9872d158e105c20a841b013e3d540c7802113be013402b874d0b421dd438380ed006601d46ce8ac2848b0ac4252849305520a4414c828102da2a640ba85b30e5a128c20c841705be0cf451f8a4703661cf47aa821f030a064452086d70c261af44c38e2d145a0cfc0a68244867b0a4414c8281067a0d0e11f8a28867b05d42d9872d0946124c7aa821f030a1b5c58f8181154a2a9c0d98a528303083420a810713be1d343a386ff0eba060417e841f0d7a3e9c57342df841a0aa419b816d15320a641408a8d1462))) (q (q (ReplayFast.packedGroup 6 0x55c1818465098a133c2b184ed0c822374490894d0966100433384d90f5e1ec446587651c2e121c24587a1070a0f1a320c4cf0ac6216a2d0cf551ff20fa2276c5c501aa172c0ba86251eaa13b464d8a9108ee393c771864b06f2489c2b9cd87074d13b631285df0b9616e448188dd129a215c19285731b5e24b43e783f309d915ce3548645126e191c36984951e961ac2267c2270f7217142e585b9060605d426785731206378c49b85a10d52191c36984950c82186c7e386b1925a1ac41f988ae8c8318946b28f5507e63d2c49645a190ae240c2dc91a71b5e24b435883f3117515ce0ba8c9b202d133e11387b90b8a03542dc87a902ae0c0c0ba85a1044e1ee42e285cb060605d42678889080220cc49087011c9e0b54327872d136e3b0a267c4b30b8a03542e5846502ea15cc26c87af0f6215c42678c9b0efa323441f86408efb1194262891b124a104c33387a106e229d40f7464188ca12cc26c87b10ae2172c8d88c8d11d6207c1698f930c8236ba267c4cf02ea248442b8c8d0e0224dc20a84c10279168623284c507a6036c2598889220a0ecc3be87af0f62232c3b283cd115e22ec2d088dd1242471c4a648bb841a34da457c20d1a7121c64908c9b1235216e16a8dcc8ae724b448c8c9b096615cc49347b98f520c0c3dc481f923624dc8d8858f11d51f3e46e908f12591ef681181928f73089c0ba83330c46189c3a785b31eaa300c6f780ff13ae2eb413788270f5b191428b47a9844e1dd43118f551bde04023bec46511f2137426d87b311fa1e1c64d8fee8eeb089c2e28a0903de027c080476b83262eda3b1c5790a2d1246356827b0c8e18ac318422782ea173c18786d10d5a41848fe80d523f207b424a84af0ec60c3c2e784910da218cc7f286230c4e1d3c30290590cae0d4c00f88570242089a3b1c8470e9e195a3b0c4b719191d3e311854f0c4d191626086a90c8a1b4a125c0db234e1d3c6838d6d0496339a3a7c98b131a10044c44745991607d46474741840e07cc662473f8e7a1f1c1f5473d86a60fa406d473b86062a5a397cdf71fe11cb632790108e171c2c5eb81f719f11c2e10681f517891c260fb81f517b11c0625383a30d5507e60fc870103ee2f52380c1f919ee08345e141f9841e08440fc8bbe8c3f006430f46ff806e02f2377c5330a72189a345c40306b20f2a343c46309b1196e26084308c7f169c30d8de08c3f002c05e4609a052166a2d1cded2052207a2d0c5750c95165e07980e917091586859820b04122fb22a6cc7b18e20e3463a454589f63d5a2a1c32b068d14a6700832b0b2e1f6c33886ee8a4f0cac637451b8a66165a27bc13905dd13ce169808c89e3198c86844ef818e3cb2276c0cb2151127e3598d60893b101c78244499eda1f3c30c44299c4a38dc3be44178e3243f40878b8286db042c152413d83de3fe409e84ac857f0afc157434b888e3fea1a1c4770cd63b8219ecf93199e1a6219bc2d90d8e1a4a19acb111dd2377a170c32f17790b7e16f8b7501d22fd216fc0eb01e62c9a158cb3501da2e82157c2c1059225ba154ce2908ee0a54348429f89f625ea143c6410c6109160ba82e3140d089e36886d50d0e1a2c917422188ee0ea210dcebd16cd072632d8e388307117c4d341818476316a0bccd7b0b3905be298852f085105b67a081548113002c044416b80be363a05fcfb919b500ce18a8d2c805702fc019816b005613bc0b781810946111c374817b0e6a1c34399876115a2375451482f906660cd452a8adf029a0cc205fc16b005613bc0b78181006605b454c81c9030602fc11083070bb102fe1108b1b149205ec3998711082a05e41708b0b1556274c083838322b202fc5778b1f083e04520bcc57902f107260b5816f0ed5060e58b83c3160106060158a7282df0824015816d1532325c0f8803314da474c122402b806605b454c816f005606140c0820d055e060c5654181805606140b7803302da2a640c08acb066e060e8e98247142506060158185094a02a40c1803302da2a642508415088a111c2248181055215840cd91d30392071c896829f067209bc0a78e9b01fa0ac44574181830600cc0c0923d219906060158185030600cc30f8900805706040b7818302d600cc0b68a990056238c10f821b160648f4113421b806605ac0c1816f030205b454c802b11c6087c1138613219900ae222844703e208341578db914722b2c563853905522b0c015860f0326158401d86f3138e284c0768b9a830305bc0c1803302da2a6422284470302086c0f88343055d086e0c0818302d600cc0b68a9911c6087c10d90cd044f187c477421b82da2a640b5818111c6087c249816f0946105410d82bd05321b5c47588f3078a198c449421b82d60604471819102da2a6410f816f0306089c33a84150832197410d88eb11e618e416f82871575089e24984a302de05b454c816b0302238c10f86d4830305bc11382af030a062c2498183006605b454c81750946105c20d833d013e1ee4010805703c60a0414c86d7120a0d2c19b836d14822a9c0c08b1286db1af41208a8c86972b2c58786bd16310cf601982c9053e071c19e8a89047e288a19ec241048e2812158c0fd118227fa157c20d04222b2214fcab9048e283a113c18502de060c019816d1532111422382a90ac2071c55e8415044e083456842278582) (ReplayFast.packedGroup 6 0x31e237fc2330456454488a46e5a12e3e32358c5f323291a560b88175092208b4411464188ca38fa31ac64b0da115764e081a307d9152e2fa832f20ed1366200902a88631ab41398e46846f08dc103820917ad08de658820d176907ee64c823703f6152a11bc55d1955026627f8c58800b0264002830f0b9e1b4425590310d5a493204cc303013104262e58e631c9e011c77187e6814f25dc4b980fc813302640538109008240140c982d3069203ec020862505a602f40f180111e29062e16989fa8213136400280a70862042411f8bfb01ee30b2084c099000a08dc0c58431021113660028099046e062c2188235021304243a24431800a02640538237031612442e58bb1040e07cc21883831f2233c41c68c98886302640538237031607cc10380051762181c31284d90861157e43783aa89b306ec29080e5047e2ffc07a8b51004e092a218c9c10e810a9e00380110179092e0288549209d062e471824b037606e40d48b79031633a2125ccbf038606cc5a3818b192908de04c82d3036d04264e08624814f001405390330132378c08441b783ba07940c5c05b036d0426199826f06920b4c47180e3987606ec64040a7814e14f414680e302e20264002833305a6062c32c8647069209bc0fc85c50d9204240f180f900ee066e17884a90e7a04ea084d27f0a2e066c09d82f0814f0014053828b008a378c08d8109044f1ab417840a781c61b440b8809905a6029c93f81b7033613620dbcf150c49029e1a480e302e202640f180f9054e029c08cc3550e79029e1a480f9000a09e427c8e47092a126405340e3a00a064c003819d013240140c98045007636e4199824b11c620e414c865b04de49b46404099800a300c0db817113ae08dc0ab81190132089c0ea80ff03f2064c30d82d50532001c004800f01c61c04369849507463f1c2cd4099836e05c4601800501320a8414586d11d2a186c2bc84ed0d561b4c139c49905e102660db81711806001413989f5008242b42bc80bd013210c436884d9854e09ec761443182e21aac92642738232092e00282498e1233ec1068bc6823306dc11b833304de209c1248171180639dc78981190d5615e40c942498982075414b8db9053210c211bc9d70692089c08241b7800a092c819823711c6136411b81b7000a0cfc4bf81d0846f06dc002824b039e0764082833f03a3074466f82371991074611a823d19f906de002824b20660ccc072834904de209c2608645036e238c2af80f903a218d41398c9f17fa092464a42738666181c13987431b6e190411c8f2b178d19067958b888c6b33bc602824919a906de320863503a206dc0d48cd48c8332a40df81af168e074464a424b800a0ccc1258349215a03ec2a3826f098219142af88e30c6a32a40df8b468c6b06e40db8b5e8abf300c2bc81db02e63b0c835455d83ea32622a5c1f319e5092e002824b0a8f43ec0fa914884970ccc16988e30496191413784d9a30e07448b5424b89b21ae462885c50c360b4c67a88e309da300c00285170aa615548c380f707da092a276c35306aa0f9c06d44d9800a1b44248862305a60ccc471865904de27048c34491a3fe40d40fa820f1939089e0ea89f4830721ac66a40058666089c00281830f520c0c0ae86d10e76130413784d9175a0a34695833f09223abc2a344d98306089c6f7862289231244106820f179512465e482111a2d0e16181834883071dd46f183030b8a089c0f78019013e002450485cb070a05d408d84ed030615e407f85170c5e12420c1c5c5044e1364181834503de002451584ed2072006408d82e30d5a055c0088121014a027c051831302ba03542e58385000a05d415386cb0c9e191c32b8943087a060c39f854b03c601a431285df0a8e199c264812d0e2a1c0c4658e250dca123424281430872259c1b989628a97157c2ae85471422236406589288a8f0b2449f44ed86062824113833304de17140f780090b961daa26cc2270b8a07bc00485cb06061ab40518775067e0bb414286d309820b4c0c9833304de2824002815d0022067447684d916b6027c1c2817501fe022c13d91a689b313640d98bbb0412323a26cc207041a06cc5d444cf84f2373a1c2c35306aa0f5c06d434f8b661812056c09b0dfd001611383030f52055c3dc83850c66171406a85cb0b7211940ba83330966133c137834f000a219405684d90f5e232c3568e47092a3fdc49883a307ae3b0c22789b6815b10041f9892509da24c2002c5b908ca0c94333908d015a24dc002840107e62484276892c815b423425985c50b9611940ba80ad107e393c7718871080246c440f88eb05b21a4a056c667064a17142e585b9098a05d42098005080202b427688331c9e1c04369849507463b0c143827507ae10fc1b886950ef60af43ac82b687af16841f340ad81b622247278ee2800b104c25984c509b22a2c3d787b1091612340988133119638943d08765079a05143728371069a0f1c05680c100aa177c2a583d706b20fb441a8004869f12cc31980d502ea206c47088d7069e23747278ee311a610048d888cd05b23e4a1a7c4130cce205c2598465098a18ec16490ab0c6a1c7c3d787b10f661e843b287870e323aec7858b830a8e234c1a7841f09da0f1c1f988d4899f48741c2c4cf070913b6871906e899f12cc7f24385844e1ee406a85b90f52)) (q (ReplayFast.packedGroup 6 0x429c22783790c4a21ec7be8604950f2d9c07680a9114a2ac412d8a87112e2abc3b884bf097a2a74169823303ca162c5fb4aaf81da22945578d3a950f350c87a8a86851f02a46a0828f04652b2e2f589069593225c03788e6851f36f41474ac7878634ea545cf07151634ea560c3bf1a691de622d877895170f0c1e08a8a88e3480c2f885ed0d6638bc6d690ef08e12af62e0877a957702dc04d87449573464448b4ab5818e242a559c4bf21ed2ac6130825f11352abe205840311392a862f18aa0933b0fd4201899c955b08ec67d421b81e203ac079821a955323c491f88f290f72aa443d4aab912e23a47c588e69553037c6038aa58186032c44f487b91aa225406f887a9547234c1ac88d6954325242f28930953f0d644924a5d846a08e411d8a5c953b3e9c69a83c51502350254bc9130c72126a546c5d90b7e3502545cd4122b234d2544c4bb237d086e603821b17b12a1e2f188aa8b7f16fc48085c1128d16fe2dd85bf18a12a0e8b08940950331f429c8cfb1cde08ec6a1499b97162e7c20f8ba492c3266c095896094ff0fd477a421798d2085c6174a7d806e3e6253dc1b1192929e627f9246949b0c9c526814694e317045f64a6f864a3642536c15d15a5230e11c8c06916f29b445b8073118529b6037806d12d929ae2f185eb132928f635b8a3c94cf3b1c3ff4a658bd60fdc063902694c709d4530c6630e81291e2b190d0862306141888a46939706244e54a5d9a8602fe05f8c0694b3198c867455d92ee1572301c19503b90c2618485cf0c05295606d80d30231294e3f382328333066415d4a51889e40f2523c36d2241291618491f921063632520c1590ce528fe19789a7093d28465088726947b40741774a3b88da497a51bc33b1b52451251ac3251fd528c62768d62857f0ccc15f42f38d660bca4dbc6b5136d28be02f91d6921b14845a2449b876a2432050c49b014128b62f885ed0bea036c28b4a279f6217b42f891e701b6192a511c46b1e150a4e149918e943319349004a1585a643b2148c2911d651dee25c9050889b11ac226439b87f60e6a242d01b01d22c8a1bac4bd08da08cc116809b20d9014e70e84850cc20c6437182cf099211ac12b8f4d0bd209048ee87590ea21c743bd87e11df6014c8689145071614741ba4a118f261f0a507c2cf1d21282e2f591811e99054e09c8152940b0a4c5024a0782de1652502c2951bbd22061ff85eb1101280e09c86b3065e48646f9918a938717d48ec8c4f0c451f0e1d987c28ec7301c3a2c23919f513e619786b3027248644d6830513860b840f581ed04f209ec27c92190e8a16143b14655865e1cfa084c64d021111c61828233045e06440f68244885b398c3268351021311c475284c11cae10b408486ad0ca91f0e1f887c293ff17d490149fd9c5e3e1a113c5f51f5d023e6f9808e822f17ac8c09086814b10548a88dc2811f1ab409c8307141a134c2608139082a1ab4256842d1cc6011c3268471060e0a1c7bf81170fce37048a88e4f0a2e023c2bd80210d2e0294141822686bf0d7c217414f8886053a4d9c9b309c5277e22d83f11d6d27662008ea08f7f393c3df49d58cda19a48774217842e2e723fac58d08ee1fd2143c6ad0cd209ec143472d85821cb24e9c4551bda481a4e8c3051209273e2c88626939b17d46cc49cb89f6161488549c98a6e0eaa4e3cc1b18c6107c63549c582ce19ca4dcc9b91c79019e033907893870c1491249bf865e36524decf7d13730cbc2298f3685e70cbc09c82f28bff141c2ff49b58d5e3eba4d9c499029d26be0638f308bff142c2ff44c3898616ba4d3c5cd2095263e35c91fd18a12636319846b228d120e263846b1f2a0fec1b987150f1a120c226498b8bd60fdc8108f608f430c9c3d0434b8d5a12fc1a5498984ea1d024c3c13f02be1c824bec31312f70c041a249798b1e0614885496f832e33724b4d09f0459259e8b781028efb3e743f843b5876a1df40ad89639c2a21ae22184e88efb0ed43be886b000a22848fe825311f921ae49a9055076a1df441fc4bf1dd91df646b893912c61df4450886b1276394c392872b0e32201489e8937107e0ed480a82d31db623aa435c0c3076a43d46d385df124e3a041d983f71ee91df61da815d20a63e5c4358937123624ec89e87ff0f0e0bfc1a482d30ef9258e49a905511ae0ed40ae893912c63e5c48d4963926a0ed40ae886b127616ec20185e31c1e20043ea91a31e3624da41fc3b508ea228441e883f123601bc2028e79057a0cf40468b7492a321c47f648c1874e22ee1bc8604915f2e240758be4911317342c1862690e3001c919486b86560bfc1a3483b82ba2c123a1c66b1a2629ba1dac743060624cc23283b50652494c4508d830f661c648d690bb11d51d0e49c84c3126611941da87090e850ed6499846511ae0ed484c48358602418240fc4a709520bb240bc495094e1b4a3dcd1ad1ffa46ea3d4ce2522791e869108f0c8efb3ab4475439d873a48c23bacbb70edb28242a3476b999e1a4a3a2c1e3137e077a1dac7b30e321ebc465883b08ca407c49d8e01126e198c164907f1df60c841da47439d9624ea3a0c315056d1cb618c846506761cb4708473f862a346a39ed119234910462088fc28e5b11f43b646738ce6399a384c6b306950cf62c7833c869704e4269832f1efa0d2c6ca47038806) (ReplayFast.packedGroup 6 0x22a149caab1199098e131825d04ae225a131c8e504b2226a10dca97122907fe29987da82ab134c920411d823a05520cdc5f501b617c42f68e85048a127a0bdc54f0a66166a077ca7d03c902fe22384a30dd102be01589ec80eb3c1c7d3404d959a2b0c20f8a3880630e0c1b54029914a09744884023804600c401480750a7200ec05f8d3d1a76086c30b80af009a066c69a839f01de064c0418899114a09241f986250b42227a077c1ff00e901360578bd91a76013401140bf80ea008c01889d7190608a40cd8d3480eb008c0188cb31a7602bc5ec8bb7005a0f0469a8c830fda34f41c18617121a06ec85e87350e6e350c38687a71baa15bc05f40279cee3e9a011c0310052008c0138bd91a7605ec07783ab06a23e9c2378e0d075e0de40ff807500a216b412441ff86de00c2077cb670046009c5ec803103fe03fc13180ef23a60922077cd3b0062098c6e28d430c22008c0138bd902f603bc48091971a69098e011802717b200c429c8171043e03bc67d8d3506a23e9c11d8d430c36153c73786451b1907fe69d817b01da00c429c8171005220241e083f3080e34d444f88a51f4e01241d08a950b22186c8d3889703263f1c32481bf043e12541dc8d19052638e20bdcdbd04c501d629c81710f5a176a028c3f311f5009e028802380ea2d9c69d80af176e2f640728cb30372009c0ff80230e6a05ea0ffc401005102be0188a0914b901d65b38cb3037200a403a8bd9176e03b444b80af070634ec01184070e6a229448685911a7902be014889d080234ea03accb316ce00c401480bb03e202bc69d821b07e6101c44f88a506ee01d42af40af96ce34ec10d83d5113900c60188bd9158e3502018c03110f600c475e8c07006e2aea018c03100a30acc0208cfb071202bc05b403196ce350465980270372082c29287350e0e07fc0188383194e01420ffcd41017608b404d80b7008634d41df8d3a815f025c46140758372186c2c88d4311c6088c55640319a8234ec1ea83bf194e34d460381ff18da34f431380f71191008e011870d0e0e00c40574001800201d20cdcbd901df0f0469d4031800203ba014c763005200c41c9819b0786020c476870513f632cc0dd81a91a7a336c2bb89748e0b34ec6a08627077e320c69a43c387261d8c0cd80310052210c4238b6707861c142c890390c4a28cc29b804310de169c1bc837b0a2e1adc09d86450bb6088c83c827d05e11c1647689fb037232ca1e1cb670726066c01489cf0c4623b40d889c119b5066e1c980310052210c4238763123a1c1407a80371a76419435883c30fce34d41c68d3d0a5a186c35b83ed1462017430f822321de09f40cd43c39a76350431383bf07851d1629b8f908e0b2d9c0188029123a34ec1eac395071e34f41e1c1ff1a690e4e69d8029127a00c43b186150c2e18446a08d3d1a8614b47cd822319f60e2611c8051980e03dc636403180521d8c5ec803100a2020c03c88ed051e24f469d83c11a6a320c69e86250366089466d428f84b623b2028c03117b200a43b1805101fe0a3c47f870504910a3e69d83c31a820a3c1b7c21f14b90a3e5b38cb3037223b42c8917d0c490146014893d17b234ec1e183c10c2e18446a08d351a7a350c29b8e6f0c7e035412f890e80632f640188d3b009b0f0c1e08d410fda34d2018c029123a2d9c01888ff176e36f469a838f1a7500c6014803117b21d8c14785cf12822d9c48e8843108e2b3c69d80ff20ca0e241c980d3138623647e98942806300a448e893d080634ea014c76300523e5c02880f7180e1d143b180291f2e014407d8b671e0e01347218c27004a03dc603838301360acc05e8cb3008606e40188d34809b00a43b18f9700a203dc1ea811901f61dc424b8499141a11cc69d8f07111202cc058836f207a34d41bc8ddb009a09e46cf40519a763c1c5ec8ad70ec60f5402880ff14ba1c1604f906e80a32f643b180290ee212548f683d51a763c1c44480ff00a2098e1e08d3480a311cc7d3836f046628946d38fc70c7e3832014c763005227245b3404d84460efc6a040298ec634ec7838a8b17b23efc69a8029071e246c1df8d41009a390c47c8c270246107c6368d191a8a057407b82991212301c6598263006300c43828ca6809b34ec1c780e503e2088c1148cfb196606e44dd804d00a208ec66d8f151a850f563b183d515021dc47cb84bd01f634ec56b8bd895030f543b189c995162f6443dc0fb18d90f563b1887b08e61dc47cb8e05097a34ec54689c901ee02cc6038d9b207a0de43a282231b4235046a1861507aa24aa4e4cd3b17b20f0c6a089c9150207b411549c98ba6488c4e4487b96ce2a2c5ec8f071a763efc69a838f123e185c30886151a7a350c6a0852d0a9e450c2d38eab0ba51d8e3b18ad511451d8e43d876301762f6456a889904922edc108803b1a8231f42d685390bb63b047e48de315391d8e43d8ad30ee212f469d8ad717b23af4560876295af2b1c1e08d411b0e34d2569c87b15162b4a56ac21b1a752b4e91a8bd890f72d9c43d80bb17b203b444c8249176e08446a085390b5a176c7608a8a90f721ec5ec8d3b1582297652e8cfa958307ac11180b71a82010c5604aaf84ba09844884a9d9a6a2a1e44e8359114121ee5b380ed150e2a2c2398771097a34ec1e183c11a8234d42e38fa7196606e444b8f890b22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2df439047858f0a252c3cec2ff0f0a1e7436180150d32237a3cec79d0f0a1ede12e88a88f3b1e143c4c2ff12291e16361878505fe005417a8913127e1edc46e46c382721acc19786c28f0b09443c282ff002a1a6435988d1065e04e4361c11f0d851e163c282ff002a059c44d91710f5e232c740867311a11e1617f877b802a243a361c32f03e2074674b81d08d3304fc91d40b9817232121afc46f06bd1a163e288e28a3f48140af439b873613a2134c25f128d099e7008902802b0c1c00a40ab86b212dc3c24015802a3c6c17f80ab002a099c13483fb02562d244a243fb922a3da44a5426985fe005478d826904cf099c17f802884cf099c6d38015015604fc144caa51dad005618380150512057418283fb1222095447b43fb84be0944480428985fe00a400ac2671b4e036c342815d1e0e0a2413484750cd60fec4e78b8d0b1e00540068831107a20dc40e808b06b20fc40398b6c84d33c1c07282671b4e181c05582f5060a1dec25d851f0d861a64485849b152e09a2144c26705121dc425783831e0e03941338da70c0e147e05582f5060a1dec36186991216126c54b8ff708be0b2419087230e4a381c2b887870e321d54089842119463bec1638ab10a3e092a34cc31b04a223f431c86988ef7245434dc25112091a16055813f05fe057a144c58d07f502ae18380ab1e360a22179c8d711be236c469926911a90a2605585dd04ce0a247cb867311ae237c46e88db21ae234a144c0ab0bba099c6d38f970512235c46f88dd11aa234c55184b70c720ecc1f888750d0a44c43ce85630bbe1e241e385b90c390a26339826684d3198c33f40ab860e02ac0ac881910360574133828908ea0fec4e7830511a209a446d42898156056446e80ab02ba056446882cf1e0e235c18288df05ea2af446740ab860e02aa13fc0c707ee0b2477d87150ea21e345588241208902ae13386b3060a02ec05583fb240a3ebc57088df119e09c444a40ab860a02ec13382ff146e1a6c44d88f711a2244c0558e970e120b2417984bd04fe0a2454b8bcc8d370c1405d8a3705ea1a6c467889511ba170405582c30ef62f3c50288d68d370c1405d82671d2e1c2417984bd04fe0a2434d87cd114d1a6e1618bcf1a5218e434d4a37860a099c17f894b1152237c48289151d2e02ac16182f304fe2f3a4e7ced51bf60a5413f8e4084cf0bfc133477d9ba245643134677858a3b42133c6771d56099c48b877d04be25223bec67704ce21844328917146e0aa612b88f484cf273c33b826705ea245415489110efa29fa154c82b105a3c1c24d845f0552242451b8a0f11c928de2c78f8705ae333c8e24a0f858a01cc8dd8ffd0259273e17a9209060a0944628426784ce3aac33b49bb96d23d0c6a34271815629c2133c267122e22ac4dd8271129126ee13389171156253c16089bb124a101473c87170eca382c77f8aac93770aa433b479b9e0e126a133c2670cee226c4dd830501761e6c47b49bb91360aa44848405060a226c05d88f701562f923c5c06d1591099e18282f50f16099c447d20912091e2e90488a8855311d43b8858d097a0aa42279227074e361c313478586e61e1233bc2ff0cee0c14361c6c3122519de17f8f07111e1ae43c58676911f1e2c17a830714ba24523c5cf0705fe0bd43c58a0f0d7226ec7d68305111e29f448b488f911e273a4ddc9bb1135283e17f830714d22452500cc1f24a232223c5c2ff0f151e7e75e8ba68f3716fc507478b84ba244c12e8917060a097447b8a3705ea170454487f10fee38943c5879f1ec21e6c2ef890b06ba3c1c500849a946f09741838914941f17648a647cd84ce240a361c25112051a661678663146d19de17a83050cee126c507893a8cef2a04361891687f719ac23a8ae9052a1a621cdc4411bfd03161b983fb098e11ac0628f8b07361f3433b8fb48fcb158c30e405d88da1f9402cc08700b201746d2488f911e094447e4a6984a2274234dd24511f90e7e2668a6916960e7c34d477d8efa2aaa53fc8d1122e3eb42dd8a890d3e242c55c8a7f0fe109a613488ce9563198c15d4aad860a241a555c5bb15112a7612f8944948f0dc421b8a47075d1ea61b8847307511b0e48a869f0d861fc43d488d0951b13243338f7b1c3d2a2e63b80f316752a065078a7d84a2241a52ec2cf129e384c46f4a3981d603c45904a0190ea2422361c4b90d85273e235890b152e17ac1648e86937722ac4dd88a89393032c4e1c31b1b2526964d283ec9377223c45049a587d610fc24a84e2934325342f5892c917707c47cd455f8abe22ea4cec4fb1339267e29c82290bb5267628285da919316b410f85390f79230e4cf89a107e2269245dcd3716c60e4469746318d5618c46c6487b880e26723f6c08d222211dc01e83a68fcf01741d3413d8b5a04f23efc0111fc1082652f820913d904f6356813c8f7f2e445e8841f17ad1eb676c8ef680bf03dc02f814d223d1e9e0f881ee8ec703ec823473780b21f7a038c8c500e2264a382c6591f4d191623b92271c1a22ea2b6c5331b91157e2af856c8adf190c516456d9a620e545b0455f871a0e3c5b24549833e067427d8007032514962a485210ada418c85a43d5833a067c0088a008787125c27043a1832e23ca1c9c78312590e268b9891080532ac4014436f82e2393c3df8e2f050218c21b5c0110012) (ReplayFast.packedGroup 6 0x11e2008c01100ce056c534401180ce0b4c180801102ba150c0bc90530de20ed415e866e82f3019c008815d1e36019c008830102ba150c16982bd0de20ed422f815d03e20ccc0bc88df0742253c4a583250cce20f43a987570eaa15c439c87ff1d52251c7cb8eed2112248c257877d0846456c2b580730ef2044c31d81c5125e0bec2ae8cd682f31bc41da81790f722a2446e4179929a238416387510fc2445a008c2d500ce0cac19f82d306020af4008817912b22aa41da846d097a21cc43f877106ea02343a2871316d603b45ed4713917a22fc8c688ac8ddb2dfc5b8841f165506a65a381a9169d19be4ac8aa882f3004412c8aac80230cac19f8f790cde19c432f844f0882019c16986b3099e0c040088fbb0dda420c15e8179135a369c24f85ed21de06441ba823312d20ed4414904700861c4c1d482928e271eac8d38dd9055609d4389845f00da04b438a875115011c4e4538895115218e43e0417985a61c4c0bc826111dd05e6180832b067e019c16986b30dda3de43388fbb0cde113c220801121061384443849509323a3c83d8a3d050236841f4912902f21eaa389caab112d0cae16a806706560a5c14c85dd076a3e5c3898a00955b22a44538a8911550cae0338a7d05a60af455685dd076a0cac189916b15512ab60338f9709e52aa655488f493633a147bc496f929216ec4a7487d8372070c65f47c1864225ba033c7c100ce0b4c41ac94312822a9447647c193620b4c15e887d24de23cc3e087590e3a3d2441a88a89557096c452487d9362019c4a782d311ea0c042328329204a1ecc38c8f4910fa22aa3f9c6610d3e1fca53fc94f203e237a3f9c6390fe640224d8c9b100ce0b4c15e88ed11b225043dc894293630b5403382d314fe23d44d888f094ff019c53f888e954b46ec191875b1f5505be0b788ec94ff29fc46e88e1151346ec19187550ffe3c9a53fc4b5203e25348338ea3058d223e4a5894f211a237a3dcc69f1c32199c3ff87551d3d130e47a901f119905be0b7893e86cb22a43dc894e833726c447a416f91b2250444789430eaa1ffc89e406785a60c0419586b31c020d94008806702720b844788835023e0a1414182810986066c0b78a7e89870cac7bc806702721acc4de84470dda1344261487f852e0a641408e8f1c71019e16983651c02019c478825b1289004600e8010885f06cc59640118022002400c835e86cb0cac35984d106ca10bc09c86ed1ef221fc4de4a81832e0ae24aacc15037606e459b488f858e2362217c36505a6019c217825b127a0ed47fa8946885f0ed44768ff511e50d96180832b12aa0b8414282830502223c7bc8441085e066c91281eb06c929fe18087ab09e611bc1b2842e911f0c04447495585a6019c54088db14fe096c4aa4a8185a60cac3598fbb15020c8466f819711dd2a06169832b02de0c846a786171a9929fe46688df096a3daa0b7ce01065605bc2ce4a7d86020d1a538cea911b529a6180905694bb253446e901f127d294e83686fe86cb294c1b28043146d294e05b89690a6e28da294d21b0149019e17f832b0d6626b47dd8f7921ea420c267834708a6113c338866f145a05848778191046603dc07d806686bf420c880416f88de0b5416982ff0a5213ec0b7835f05063a3a1afc5291ba60d7a51bc22b046607b42e94089851636f4217401380260222267c2ff099d00e601d803905591dae714858d0ed5281608582ac9103031c44049d182ee05c4152496992d208ca4e7c041016d262e6de8a52930f0b5c156487f888e130a11bc87f046e081c20f8bae8cf32fa45e7867917e1230e90b8d1883370bfc19490830d660b8491290e51bfe365414282830882066c21785cd2109223e196887d82ae0d1a43dcf5b1fd91da63d9878705923aec2b187688f1703943c54525835a14922d8c1190b6102ae1f880aa907b0b2455847f790f6230a3e2c01506911e7617f8f128f130bfc802462b85fe18aa3c2c01510f90aae17f82aa855b0bfc15642a585fe0a92151c2ff05451dee00a91de8ed30bfc77942458b660912029c25f00a5105e17f841681bb0bfc06e472d85fe44fa19ec2d712f1092e16c833c836b06d4125443185fe1da214ac2951969054e26981528853031c4c543078666261a182c30308610bfe1838295802a0a5417f8940852b0c1417f8295129d0c1618282f50e590c163c482ff85fe005414a830512850bfe17f869f060a005417a8e11121d0c1621482950ef60c1453e477b852a10a417f891688530c1421482f504a2223a214c4b505ea0c1417f88f70b8246fc19187f108521fda27ac4591d950a5627a829504a21f1234dc2d70ca23c6227ac4f5052a0c1491c83130d360bd423290250f761dbc71a46c1858239d227ac7850f3a0c14481429585fe1dec48a8465002a20f40b184f50d8240943d98719139e2394162812d18c201cc14a83431211273e41e8465204a1ec470587af119612d417a88d112220c1447b85bd0d8a1234738483da40a13d241bc2c5215d13d63c284f48d830bfc3bd82ff122a119418288f70f0a0bd441b86330c86194441590250f62382c36085bd122228b49014837860a23dc3c28f8704aa24423e2c015106d1e7600a87c50cea1e7441bc30511fd1f3623780831e0216441d88fa88f8b19d43ce89d122e21eec3b7920b0cea0bfc3ce84f48e43)) (q (ReplayFast.packedGroup 6 0x1d54093891d1d5a23b40c284311d75049e17f801100b200bc87280c90a8a0014147816e81930d0402c802f000a049c064885d10b205e449182ff08ca0044872894f141e130c0bec1850b1e06da0bcc02f00221daa093c2ff0022439409388e108ca05e2093c02f019246a417f801121ca12d41898545203e419c3d788cb028a3fdc06089310d6225e40cf883702f9032606482ff002243940938011050d0a3e3e68dbe850f2384206894c826f23d4470894d22ee2492064c3010192004402c802f21ca001444741278a8a1572053c15d0f8900be0178137024e211c42180a710b60a1c8e5857d051d029e0178137024e24fc06a830f019223644a18011014d04de02c801114d9049e09b8127005e0c3c064835f23aa0d921afc02f076a12c4232830f0192049c1af921111b50d7e1da84b108ca422a09bc02f024e0c3c064801108f201aa093c02f01aa21944308127129a193c75782870b920cdc1e64127805e0c3c06480d50022252409383b522061e72093c0111b0a12c423186632172108c26140c9a0c20162035d08d11b500be1808059002248dc017805906fa05741af894111b2380425d8a831282250c34f88451082016400881f1066638847b28e4d1ea21c643f88133026220d436286bf02ca03240c282f90c6624a4156875f1e66043c37b891d00d611a4093402f86be380401788df129e46e44a3402f86be38040f8833308ca40943d78e250a86119481287b10eca1ebc46584b512de218c42f894911c215442038143026e05145f7848b026604c40174551864223822a1d01f14e10a3e147893c879b252412d88f486bf0fbc1af854514b90d7e02c801110760d7c1f78011128625041a2869f062613ca1afc3ef002213541a2831306be223c0be8f450a850d7e189846300220f341af454580b2004441d440d86420f3623184170e4a1ecc8b6814286cb407c46e432b881a468a074c0c3018e235202cc05901d23aac19540e9879a0d942b58059065612fc0ad91fb01d222cc130896a81d301642b5815b097e47ec00885451c8e18cc0744545916a22c423cc32308f23aa2074c2c91ea603b40748bcf180a21c488f43658a8a016406a86ad06ca1e14453894d0cce0dd44a24545879a01642a28365097e391c3198d891eba1f821b2c13f06c9151602c856b1fba12fc72386331b121f847b288aa8a5311f45374431907a158c30143cd81aa01621bacf5f091a1e821b6c32314c90c2e7a8823f146905e600890c7068903be0e08b78814f0c940bc407b877e4422017c3cd078e032417c802f1f05016602c80a7030a0044195847501dd016619580a7030a0bfc008805921ca01ea0bcc4171c4103be0bc897908ea05e48858593002a167407741798afa470a077d10b0b1228da03dc9cb00f63c1c1ba829480f716443234059814e0614008836d00f611b425e8179142a281c2a8855500b2076a03dc0a7030a00442948a8500f603bc7ad8431061514a60c280dd06eb42dc43d436d814e0614239836d02f212f400a84cd06ea14a437f436d814e061400a801106da061406e858b217e35f451b436d950a020488584fb0a8a0db414a466f963e2bbc20f8a488c8f1dc423984bd20be189c80986fb0b4e3e9c460459da46a254213ec6b702760084176827d147915ae00887c50655150e4a684630a851576191819d1e2d150e8b884238cc61ecc801876886570d041b240a7814e0cac479434180220ca44bd432b814e0cac211815b112e23341f7834089e73d3c23cc4170ffd108e053801111da0fbc47a866712fa48521a0c34111e90fbe18083ee814f0c04053441180c642ba1b2c1610655029e1f783650656056c0538411154a3b6c46f441191c2065c16283211d021c9438c87551d4e46b21b2c3ef106a0d94552841086cb11941b244119156253c25a900a87df004487243a1858a31821bec01106910d7e46d911b11c10cae0088b04838b198431c913b1e4d06e62e48d8d1c9e473a0cec46508d624fa0bcc18f0012005423684bd14a5029e4548aa5115500460ce80a7002205e435680d505a60c04142905d107e05f20cec2d5002205e441f801102f20b4c05382850532191c19580050d5a035418083471d1e207c17484cf1a5628845228223037206a44bb80fe814f004418081c51c8e130425f86d1067e0ca40bc80d505a605f40538281043e0c12053c3b5230e25cc4bf819d014e42dc5198954838b00447a38301002229f43688e4720f6087c74784c1102e05e400280d5144205740ab90830d5a0b4c267827b050636340be83b51442057418081c5037325cc07c81b90b3a219c1be87f6838b06a44bf819d000e28ac43e86ec837301fc03c835e82fb130c476417985aa05f400882d302f212fc7238285053206e419f859f09e645ac5648b3c837347f457e80d50d5a0c0440f82ed025e12940dc81c5138225cc4bf89770346018c1f78473118e359c0e18b74838b3b048cf417985aa004435680d505a60c040bc81c5050a41740cd41c580222a4c008817905a60712163c29720e505e6169817905320b1c195c33f230e0bee4b9916a858f05e414280110d5a0c04176907d068d05e60088a9302f1096660b81b3183906e646688f111ea3c3c47741a9835206e453d419b91e2066c47641c581aa391c257889711ea23bc20888ec82f30964555406788ba) (ReplayFast.packedGroup 6 0x2a4441984052509021e17a882d0676021c1afc46524e10cee432830b13fe036a043c087083a49ea043c00f002e0c2c548808706a20cec407881511420d645b8886d243e202a19dc00f002e007c00e877f001e005c1858a91010e0d4419d806f06b22dc219dc30b152220ca196c84f04be20b2185c80d05eb221c19491a8856b07bc137c2ff03f108be845881a83f307e4117805084a72034008805104a60954408423184463c22100c23104020142088c04f022200943a886fd0e9a08fc15d82b50cca09da0a0c45909623b3c3d78e250ea20c640a04267859611642588ecf0f5e1d4418c91dd03621c7a0e8ca4b028904267c392030d3615ba063c69f05820c2a028c0c711ee0c5402840c7818e0424133415782ba0e6a084c32100a301440848e0103a223fc0ab80c7120e0bd4791826e85eb074447f82f5120d074608481571e3504260ab81091202240c0e888ff18a2496486b836483a3240c02881091202031c0e88267a4ce233a0e8c463236a46cc77d87e90eb2099a0abc10912020144063815d02ae23fc4678465236a46cc3f4875903a2240c77d82679da63aec41e806911c6158c0ca90de83a3031c028815d065a23fa084c051018e042447f826712060744196c157119e407c700890684df407c467426783a2014408488ff0cc6031c002890502ae45c446787af059244e20e8c051018e042447f9267119e407c29389068213031c0028905002a1bc40ae905311fa496448183490c720af4169868480a323dc02888ff18a20424481836503a2099c48382cf247d099e0638a4104ce233a0e8d2631201042608485df00a223fc0e888fb1e72125c7d78aca8213014447f81d111f60ecc08480c721023ce44678d4d1ada125c24c8bf30196303c7bb8f550e590746084805111fe314435c81d10bb216fc6b541d180a223fc6d380c71f5a464c084c05111fe31440e888cf04de240c0848907065a23ec79c8f07092a125c24c88fd0826117c39683d706e23f4a196c05111fe09bc4818109120e07441f788ce821323dc41388230d663ebc19688fb04be0fc4480810911f10cb647b8da706bd09be47b805111fe0744467835f04cf31441b291e9120e18e46d388fb0fd646f20e8c0c702b23eb492c83f111f50146137890711ee099c0e8890300a2241417ac4651e2d09be13381d112061acc13788fb044e101c480426f8d66209c41183f907fa23e44808faf02130d0c2f885ed1c5d014620389010212479c0284109904e208c2038901021223f46c287af1c4a1d440a0890683a323dc0e889071eb245fa0e8c26f120a1ab417a88cf065e04e408f81d085eb459c47b426f91ee0bfc7a2890704de0b041be8ea322e1099e26a88f7018e099c483846509ba1ebc3dd87510ede0cb44818699059e233c19d82f506fb0b8413a9260865b099c48384d511ee0b0447b832d04ae238a196c2d7240a058c630426fa2ce233a133c8f708ca13743d787511c4a050692b82c104824772063c8991302031c4838899028223fc1e688f9081e199c230832304ce23f425887f9091a0e74467833304de0cb2133c2671202031c48383230cce22640a088ff079a23e4207846106fa240c413882307be1fe434f83dc87bf099c480814111fe0df44818827104612d41eec1091209099e06389071132050447f83cd11f2118439e40c79132099c1be890313fe031a1e6c3cd06fa240c1ef814111fe22641ee87b30e323d2477888e287bf0df4481866b120e0c8c32f814111fe226441388251042208c1ef88f908c2103c8e48e6d0e7a1ebc3d88905120238943b286e30dbe179c2f4847d09121a8c08488fd09b60d641e385230f910f7e1be89030cd6241c191866d0cd2197c413882307ba1ebc7128fab0dc63aa448285df12023b0c2c6861c87bb050447f8d8311310df61ee814106f90f761ee890707be19cc46743df87ba241c44c832104ba149c47b43dd828223fc1ee908d119d0f7644c832304ba23dc196c32918dd05068fa832d12063c1c13792590282241c330836518a2005447b835911260af41a4432da3ea103478d426784c224020a0d1f511ee099c0638da7120247d46288f0706ca09bc86b9258818f23ec0a08907018e47d444c88ff07fe119426e87af11963a04467867311ee0cb41be92391205031e0a0890711f6226406383dd01be0f7c5fc840d9e0e09ba1efc33302be2fe21eec8991c5626020a0c8fb1132031c2f583dd11fe0504467840d0cce0f7c92c815b13010f761ff846507ba3be2206c47d0d3e314444088fe828317ac0a088ff07df059434f8c50879b260444c437d91fe22640b384631b062d3447182d308450d9678388fc86bf097c4804341847e20f2193d1571ece1ffc31987192282377a192ca671c3d086610c8286861f4a0c0fa820f1a190c060ba901c851f1b3c6ba86171ad90a1e57c86110c2a35c210cc60f0c2e35a210ac917064e23420dbc1b7042a084c5d141b7972e086461b419f8022001405d417d83ea2e3c20f8bc082f330ec0f98c5a82df081c1078c368193070c5984089813e3fe42da84ac80b30a34044402f9b72222a008c0c900b200bc002854500222502093c4690ced00461a081270a8a0324421884702f22474234801111da283c1f78942802300440be802e824f1514064893f11b20bfc00890e512860c947d587ff0f0e))) (q (q (ReplayFast.packedGroup 6 0x7c40c9451b8b8e0142277c1f10bb1135e0f885da817b07c405e423384660142193c5d100a106260c48050861b1734028419183220142115c22b00a102c60588050816702cc02841eb83d601420dcc6a90d9206e2138c271127a0c344a488a51d56251c19388db02b23eb4495860105822a942f588ef05ae317a193ceab018e251a186c0bb122109c64528271017624f41868159128a11ac48882cf1292236c2648661063e3d9c86a87e10e2a434453b8df10a3a043c0129183126a104c7108a350f460e2c0da430d817624f44a2812b097e167c186895d133226447d68661132a29ac19191810dc50c364a488db123e19847d68a0b125509c605d893d128e22944a289490cc209c47cb812b061a18e41938fad09ae264433f899489af0b3c803891e864f25944ae82cf200d0c362ee893484e30564138893512220c9c46d4271922247a446d40bb927a0c340538947114a004402885d9017609c2186c94910960c344a284bf15fa391c46d86331fe506e62e881b889570fdc532843709dd07ce54c81f503e6297a148c20f17cd07de0088051060602a40cdc007176d03562aa851a800f07dc18183450022162c29e8193001222e4327828d01aa0ca42a4859509561cec14884bf000e448c41c819a800f00442c5853d0606165401189e903f2064c004828d09560a442d981f700a20d142a48329000e001406c820d09ad1656008858b060614f40c9800913d201443a582488b1700446dc8adb0a72064c022865b001227ec1818051076a1d2c0be456f83ea083c68443058ade08341078bdd17d6107c5c942918d5a004450b41f780220a44008829906060024368874b05020a64182417d8e1605f43df81f71842107c678417d841a05f215ac6ad056915be3df8211184a34cc20f8d3e82df05bc634820b185d0c062d9830a801f003c18041b9801e06e213ec00f04f915ae00790a48abb003c4d84551801e18c22a2c00f0f590dbe007836e82ab003c0aa411d801e04722a1c00f136911c600784708a4f003c4fe4517801e28fa28ac00f13a9092e007824a8a23003c31a450d801e1c02284c00f1c9d0cde0078336848b003c122449f801e127a280c00f21dd13de0078ec289eb003c37544ed801e3132067c00f019d130e0078656861b003c1864491801e1b6223ec00f1f8111e600791d08863003c72f4423801e466a207c00f12bd103600790e887ff003c83c43fd801e1b1a09dc00f02750fe600786aa87df003c71743df801e192a1eec00f1d310f460078dfa879b003c742439d801e1aba1b6c00f0f8d0d9600786b686ab003c6cf432d801e3632185c00f0a2d00860078020849f3c9c3ad883c814f004402880a705a60c2c12788f48617029c16a86f1014e0b4c15e83b502ba0054185832d000a43cc554432d8de2029c169830b057a23c41da815d002201444778f1d065a23ca1a9c921247e248a196c4b90b7a1fca185c011049e014217ac4b922a9094e5048b56845f07d45a0422d80224002100c011176e01420f7c201046607ba10bcbf1172a2f7a0dbc1b7042d074600a8e328357173c028411982ea05c41e8903300a1036e116849100a1021e333836c80f713ec849401f801e193c16a801f055a3abc42d852d0022175c2d6830504f20bfc4e88a1900a220a4819401f8c9e3abc42d852d0022175c2d6830505fe0b54145801113ae008c008805103ea303200ec8db203e252200bc465062e0b048d9812c801f005c03d84c1003a003c03d801f108e0354432908d07390076939881a801f0cb400b807b073a3c1c00780050d32003c52a881a801f0bfc00e850d001e07bc00b807b098247ea007c00f003a01ec05b80870b9e07e2043c00f003a02dc124805080f7021c03d880904ba20b2043c85d0356021c08c80c109da177c1a980db06aa1e6452a839d10ca206c7b0831f1e7906ae03d882c810f0cb403dc0110a1a140485685db045d007e9438017802e1444043850103a21974284836510ae007c2ca81ab1aed007e00b808700f62c3412940178616036c03d84ed0bbe369c17a8087001e007c00e801710ae20cc432877f06a33d8470488748617036c03d84ed02320d442808fd520263af430d8c2a80f70c2c41681d110ba01ec276437d863a3c9a03dcb3f01b617d40e880870bbe0f34423837d0a22140432e835106ca21946af8b87063a01ea1e6c087079a097c44643cd908e021c44183cd04ba204a1e6c08701b613b408c80d3135a177c4348e1b11210e76043885686fb074425884b511090d960e88087001e007c00e801710ba215c31c877e8617211c008850d0a02074418585d500220144286801d05fe07bc187430b85ea14442808515061628b487a430b876a13d443242f583a22172117c351185507460e882f50616021c43288571036423442341d18616288425f82f506a23c74117888703a230ac2e7825100a10bd61b28011003a143418186ad05e90d961b29275108d0d96185800f003e007400b88650efe021c42b882d06773d646c2430b81aa20b44d68b3e85eb07bc15ac32909ed08be2fd888683a303dc08c408783a2004400e80870a1a14042eb90ad056907461968087810e26b4276811914aa177c060822f20a63aac416881b10ca217418f869f03a108be5488833135a21940438a55108e118438d822e810f021c42388090616) (ReplayFast.packedGroup 6 0x189a005c00b073e0c9404481cd02ea07b409084e9002a08cc6d381370a2a189434885f307dd04de2ca80f90de603041998257026e079415e83310552051439283530e3211a409683dd1a920e546a3435386a6246a1eec33301f207940ef8331057a034437980c11546051439287190252069408783a30096129c26780ce826f23c416786f08243005419281cd0b2a002c1cf8da701121bcc06084cd0876115c23a812109be18941f18a9b0781048608280690552364c0a28921126e1c941ac871918c60ce4096400b873e0c940e680151b7a0484005823308da4562090cdbd013e00543258bac80170e7c6de81cd01a20c946d380890666005426681750cfe08cc005830d22b213ac25e83351e7218cc1ee86490a020cc440f828502421b942d1813711e23d9c46643dd87461924280439f839a0344192809f01120ccc0ba8a950f4e0e7c07c8f96873f369c00a90d91faa14c42bb839f009208cc31f835c873f0cc413e4325839a022455f832508e60ddc7ea8043214640ec07b85dc864b07340448a091b4e1bcc04f80c1002a32b407b8f1b1e3a17747df8333064a0aa425d83fa864b0ccc154812b028a252c49089370e4611a41ac857118e2318c35e842085530c9447041cd84a21b7c0448da7039a1144227837f06ee1bcc15483dd129e25340ba825d11560b3c0f59163073e24ea1eecda701121bcc0e6837706e21b7c26483dd0cc23c1c36385df19fe1ff43ff88030ae21ca429288df11ae21d446943dd9b4e022437982a90dbe252c0e68377124223741b884691ee2091c8f5848715190e7e1ee86dd073e03fa292c46b24aa050a154c6c70bbe3ce424a81cd06ee3c1c3be867506fe1b7c04483331b4e133430382a90b1e3cd4198912d043e282429242a98552114421f844f088a274c3b3869f0dc2200c394825711d623344738359028a08fc67146fb830e08ca192c32511b907361f484951e7202246d380151d1a0ccc0af86f3130a0732379c31b063a2382378caa911d507361998d2d18160ce411f8d1b19be0b6c0e681cf01fe282431346df9c0a1b1c21f85a1131d022636f8e051e3a10ec21f808907d2129c2ea85d0811312fc26681490112263a36fcfad1b4e005430386df1e363ce4783849507461bcc37d80d7029a1bc412e86751156228444e831d06b234b46a582f71f4e37447df81a50a491bee37986df1e7212547838fad1b4e0fac1f485df06e2097445588a10d3e104c22f8f8e8de71b7c79c849507463c1c23a8fad1b4e05d44a788a9063a1bcc1f58d9707d216cc4919089089e01bc20286f7971a2db4293808c8de73c6c7d688a91e0e05343788923211201bc20289ba8de33ce424a8f071f8e16341bb901321b216f431887ec8dbf1b7c7d686eb84ba229a36fc6df1b4e3eb412e88ab06fb0b3c18e837d247e1ffc51d88a08dbf3eb43db435386a6249236cc40512d91b3e00a924317591b262d6852d09ad0f066a68d4b07822f6a150c2a109350bd645488a711560bd445046c787da0fac21f8efc8d8b04ec17846af8d5e165c5ba44ad935226ac25646b7974e084464246af8b2e28e2180c54f06010c9636d83250cc20b3c46f831d247e485446b85dd11b10c9616788df066623840b186af11ae11b425e83248d5f0c7491f443391961ebc3938793220a10cc387460d8c1a184430a8d788c1b35ac3068d6c8a4b32dc2928d4e8483331c1208d0e8d570e0c045452599be14945ed469b914210241fb89a28cef245c48a926f121d109e2138d7e8303060464340e79742039c5fa40ab8bbe02aa19dc90b04be24aa143c20d13f1086610c8613050d0cb60eb8626856b1ecc38c927c8543244c48a82f5122d07f6150828d026906e633b8daa8177454426b408f9a062f7c0fe8cb880d719a433683f9065a1b5a00ec1b9003a02ec04783b509622524181801f128a0b240358323056a1ebc85542b58cce1d4471282b71e9e09d434e905c811f252400e80bb011e407c46d408f811e06e600e80bb128e49bc4a4408f803a196426084d305fe105400882b5027a3dfa00ec91112922abc18e82710cce007449a8de30d3500765578271003a251419d8948803b252455782710d56007404781b88d5725243338aaf063a09c434dd215128d06e60a0893480a306e402841f183e229e2044c1f1011100be0f8802e801f003c028427d84fa0142342c96900a1004600880508cff262c028467783e226722a8c55100a102b60f880ac827b07c409e466583e222e21eac1f107a9196e0f88e4288e311c402843118622014232bcfa900a10c26184805089f313e402845178a2e014219ec33d00a1145628a80508c9707c43a5464783e21ef231ac88900a118c64d380508c3f07c46c0460383e23cfa300c1f10c3d17ee0f88cf4854f07c415345a183e216821ebc1f107ad0a7e0f8829e8bcf07c437940dd81ba0142280c50100a1176e0f891d2853b07c414e45d99d7201422ebc1f11d2d17560f88ff88ba31e1402845cf83e241021ffc3ff00a117360f88de48b932a4c02845c783e2275a2dfc1f113e916f60f88f548b6b07c46da459d83e241ba2cad03700a1162e0f88de88a9307c46f7436d83e20db2196c32d00a114f62e48050845308a40284187830e01420c7c18f00a1087610e80508447088c028421f843e01420f6c1ed00a106160c280508327)) (q (ReplayFast.packedGroup 6 0x1efa056c0050b5a004426b85350a6e2c4485f864a8147081c4f3400580c205842d680a300221dcc00284d68147007c04ec53900220bfc5db406185fe027400880610b5a135c29c801f2191018605182ff002202742d687730a6e14d463e801f0c96378c0048019076a046c03040a3813a16b41928385060600242e580a3003e0802051c01105a6064a04ec01105fe009e124801f8022007c92180fb015a0bfc1a4818b0a8d007e00882ff01be0acc02089fb0c06007c0cf899f0b4e008c31281cb03ea3324600824d1a21007e00880a301be27ec29c82ff09de0a7c45d80110bf60fe400f8041017a027430182b3054e375c32d83eb004e3bdc6d9844114a1009e1fc8dd7076a009c08b86c5051a21da06fca090022029e17f8546814700440c582ff0ed90226103822e80c3271c60a82131335011629c8045032500be0088015176e00440ab9242800f001c00a8349000e00bc1cd80a6805f018400385dd002a0d1c189802f07360222017c02f1ce50226008867501110186003896300220394921802f000e177400a80a300c2056a051c0071f2e0394169808d057a028c03680e901ca037c59440a381ca0a4a039c07300e100be00385dd053219d400880151e3a443401780db045a06da017c1f121fd001e008801502ba490c051800705322eda003c15d0022490c051817d002a2edc0088333002a00bc24d8fa705a6001c14b8305037316b429c84d6805f004423684bd05a600ba0bec015019a07e429c829902b612f43b8833482b70334008833309363e9c14b817c8147121c00a834502b6057400884e700260eec2d6864b01464394173843d09ae06e42968624887b12fc21e8e0489cf05740089243002a0922243c15d0022490c00a815b03f2004c311874f0b66439430244698fea163423b8e0d007a326c8bd44579e0e11d46cd858d06ee38343fa90a31f4e361c119443387e63b92158c6d305621b421fdd02d1c390f8e319830887bb119460c906887af0c6c065843302890f067ac8ece86fb12cc907431f863e24621b7c5130781017625e805c86a711844ec42158de608521a6c0f721890cf601a8e4a860305d4180415782ae029a192c7a700210b360bb862d06150abe27f836e84570c9c2a8411795420072066c2490455023e06f808e818f097402a408f87ee303a02ac0551e721254047831d1d5622a434f80cd113a045c44f83a304a20cf406340cd811e015475588a9202a0b5c063caa5112d023e199805508ea4204270808f00161b6c00a833120f5023e36d90810de63aac04780cd018e0aa6497892301960bd2066c6db08ea3c1c128858d1c46189428d86050ab215cc322408f8db642043798eab11be235434f811711a6405416b8aa51199015636d801500aa023c78382af0552139c0ac8fad093213a422191ed019a054418981ef059a3a0c844869f0db60d4c08b831f86b2249a0f7d1591f4e3efc1b384fd03dd0b360ac8c72855f3c1c00a8ec51d82449440c88d3154634d46aa83f111aa1e24005850d1a0607d42e8408f802a229c4038661059e0df445484bf1d82227478388a1224a0d6468e87891416227c005850d0ba21b4c9218299011d01561928661063e43543f090d10ac60b3c38a907f055e01a478382cd099218942ef8cff0ffe200c3948525028a050c1b8834d00aa0e2c0999043105e1bd448d4325827e1b6c199832512423b043b8894b092e126434f872d02ca002c49643259e0e24dc19287230e5615c440287610c66392470f894a864b0c7c09f86db066605140a180c1025e0c94496800b0e5a125c253839f9f9a1382192c3d30f9d0bd6508814483a311d400a81d10da23a94158c6a909ed0abe18f90d5201d08ce5d6823284e7125c139424b8ffe014a0b4c1691875073616282ae826f03945d940d98ac63a2a04ccf7307c101c65b38b7f0d7a2dea009c0610016057c78d89130132002c030815f10f2004c44d80d900e21cc427480e7892a3f32038c15f0bba126c44d809f21b645d4656912921b20da4038863905622a2c36c87ab053220e206cc0d9013e45d4894865681b30b7c82480b581ce03ac0788b80813301840af85d507ae10fc27440618026005400885d507ae10fc1bf8e0518460fac2d992430c4e135c29c8bb68027369c00a8175002600442ea92431e0e0f5c21f837f06ee381461183eb0b6616d43ef80610d5e14cc32390bb04960c4c044c8a90b820bd2009c8791b4e005400980610112027c86d86850c7e0f72044c089073e0fa2044c43f02be13a2038c993132e23144b880711825018636486ce8027002c05a80130baa171c1eb837f18460362009c061016a002c0ba8089026e00ec04c80131b3605ea009cd99002628c209bc0b500160366357889a8133057c78d40898b22075c484889b0b2e3282030c185013e03640308f6321b644a410f853302ea022404c83010c45026629985070d6a026423a836e811311cc1f1903c801704dc0e68089013e002c06c80611ec61e9c86d8325002a1a1403a8c2a87c7057c2ee4137839a027c044800b01b201847b187a722ea0ccc894821f026e0f7631e839f892a1cc209bc3331b4e18fc0ef82628017002c1cf8f07026d0f061f789b6826f37446d38089064a1bcc19983310781002e783800a824304ec211400b839a027c00585bd0c961872005c00b043e) (ReplayFast.packedGroup 6 0x1b4a18fc2ff17a10c3e17f8c62860f0bfc36a40db85fe036a182c2ff15a10bbe17f82ee85db0bfc176430385fe34da17ec2ff18850bce17f8b3285d30bfc17442f185fe34ea16cc2ff1a79082e105812885ab0bfc63642d385fe0c3c00842d185fe3192154c2ff244905de0bb82aa854f0b2c1688912853f1f2c17e429d85fe1dd20fbc02b015702ac1c781f516b1048e01580ab071a07d468540ab83ea340a015c1f51a0d001e01581231b4e001c7608015113a0bfc2dc8807113e13b42a280ab114100ae0158007800e0a740088005114e22a471182d503ee194c32885c106ce2a1c6ad429d8246013445341238246226a003c0070c0e00ca003c0071135008e17f802285270bfc659428d865e0472145c3cd1c790a2617f81ed04820b82138c8711e2909362df821c848314bc16642278666059c33988a3112a089c8b388a6844f1acc12f88a5044e0a2444a4033914a090401988a8848301544558807092100ce17f88a500aa22ac02688a705820ccc18388950caa0b6c120803318d9090602a88ab100e0bdc28b403385fe0ccc0af824111560cbc019424189aa1b6c02a825f04e107ce17f841903e605d42d6830a847706ac020800512ae490c4fd81710b96009c2c890390106372c437829d06f20fe20fdc2ff03f508e617f8c66846f0bfc187422fa4861582116c2ff0da107de0fb869282df0bfc0b741f7824a163c2df82ad05fe07dc06d4221977233341e28cd2842f102c204893c8427001409242118aae4472104c9bd1f7226fa100c0fb017103b637680ed042d07e6016842683ef026c2c541f183b2022a0f4c5b30ab90746281850f0ba61a520e5c9b7061506de0e98664833f0834592419b93c608345274197804a06d20c9c23518ad062e52d847f0a5105f60cb88e482c3090411d823519d5057620388d881ab072c06a415b81661bea092c12502af0844106812985fe3502092cbed041e0bfc5ec412380aa22aa028c6d100a21b4a08dc4b91e3d045e48883f51215037e313817b0c4502b601d808d010a11cc3f3409d879a1ba204cc4770d2243c41f740618b721f92026c061009a38040144015802a2aca00fc01f041a0822026cf0702ae4814056809908ea138424b8faf0bf201342fb83ee813348e4189847500c23aac3a1804d0c6619ac00a8f1b09c2125c2578faf01be177c04e809911b6045c46f409980f617fc2ef87430cd6046c49a892b0132117c8de83710e4615c4210835704420e9c07d830103f1046e08b892f22d2403208bc5bb1ad60fd419d409d85e60aa404e833b021e0dcc3eb8098821f097c48f409d813a05143938793063e0bd47ef891e81bf2344488890b01470ecc06583f51eed026646d892b237a032c1d9809880e71e4c1f0404d8cd6476400a80ad15d2391423a80610ef61d0c051804d01b615b43b8828104e50136574854f002a02b4722847500c21dec3a180a30cd601342b6853308f2091427a404d88ea01341e18df4809b2ba4056801508ea01843bd804d0e8608cc04d80df0b0e055c72280a31e0e0af41718f1b05561d8c0878117023624e448d807311d5046e22f81290e2e15c4240825711cd045e484849b024a239206fc54f0cd613d41ce8244814719ac0ea857d0b121acc91c80db048a150a026ce4515d202b400a804d03aa15f42c48543014602be2d985a701b5028e0568ae9009a162427a8e4503aa1dec0308475002a0ff472082e3014501360268ae900c200543598df51f5e16642b6823301b6026c1718d7d05550136335806115d2161c2bd80ad08f213d42a182451c8a11d43bd8743002a036c026828104e6368a026cae9015a39142c3804d09e902b60308475002a05c40ba80a30c9e1dea051c74301b5027655180cb063d01863358475002a1acc90185f10bda0dbc2708499141a0fbc1e88ae8809b0cfc28f402b897e001439d402783ce0bfc013828b00560134030821d1d6901862dc806103d227ba030c3bf078a27c2026c02705160bfc25284a305e200ac0c2802705160a5c10f8ab7154e39fc222843b12fe25cc1d6402b887600ac22283a68057111421d85c70751009e013828d05fe129425182f1009a00ac222843b056601844f9862f074d01864f783bf13e1013601580270532129425184a10926013415989eb13c2048c256404d89461294013828d05fe0bc2013c06105fe009c02680a302e2106c222843b07520e9c2e3809c81470bfc0b88415088a10ec45083a9158a32940758a12804f01841598a9903ea01840b8821d004e329454c82391451027603c83fe80c3111421d83a9013a028c030802b13ed028e20a84a505fe126c05185390076128c015833913d6074c1408193043e0bc2051c2ff015d01860158060813b0bfc25184930dae10543378939162e02741e28aed0d7a2b0a04ec9ed0d7a27da030c9e1083e27ba017c25b0711009e21d84450751007e0518208800b0bfc0088027003e00442d68005013a135a002c303000a0ca41a2801f00220b4c0cd40058b5a05d40308011000a057401780ad2496037c27785cf053e0f7c19b81f681bf0014017806102ba0044056924b08ea16b40ba80df03a20f7c0fb82d923c5037e00884d705aa47da056c005015a12fc00884cd003e27e409e402f805e001c63e40ad800a00542d6801f0022135c29c85350a6e2c441da80ad046e)))) (q (q (q (ReplayFast.packedGroup 6 0x1842ef818903920c6c06590450f2a1cac0a2408f9e0e24dc03085df0312072418d80cb027e0f4c1d983f707e2229c02e847308be051439287270e321e4c16583e106e20ea481e8a251d3901860a381c901963c1c1d98937096e023c02e837307e21f0c1ac845b0f1e1e443b28781078e01841cb408f831207240658771092e1ba432f91850e4a1d540478f03062e0afc74f408f8392032c09f83d3011e229a0e4c8dd039208f449f83f303120c541978d4c847b06240e4893f24ba25320e4c18911ba051c0e4803303db031c4a641c983123e5c0ac86ea828f251412f818880e7032c0b28147149a1224393843700e501fe237807f06c10626002891282d73f1c02e414189860ac2095c6ad060d043e002812a80b31a9c6eb403380ba0164087832f028200cc0b58a031e221b0c2e485df0bea263c3198929226224ca0b5c0330696016408781410586017449e86631cca1f843a8816785c209d4070403382820164087803300ba250452088a905c209d484a87150ea203820a0c2e104ea0164087805d028203847518cca8283100402e40e18586298202cc0050066016444d82ff241a03840a089bc81c30014906891305c209d402e81fb0aca198c164915314861f843a8823d056d0166019805900b901c6002890a80b300140728059138a01c46d38709137a12fc0608483125d01c6002920512250166002832f00b2244c77582fe80b3379c0fd403383920174170827502ce016408782c300e200cc33191530fc21d443a040718392059c12e80599efa00140268913000a111c229832f1e6e1344220816b009a016418b88b705b607340468edc80b30cbc1a381e90d86062415481ed088e114c79b84d1088205ac338865f05c20164002889b065e0d1c0f486c3031219c402682a9051216148a180e104662c4491a849b00e218e40798d6e80b3017488582bd05060164803849a82cf3df4002832f08a6059c6c54267831e08ca0e4d205137a01ec0a0c32f068e19cc36181e901ee0c3431880df046501ee19783471b2a26f40f480d300f5049e13780cd0a72174a017c005005d043e902805d021e0504093893f08c240943dd876f0d81049e49f82f70d6604e4197811f0dd641a43d98719024e097c18b84f91289050652086ea821f043c0a08853129624fc3bd80150a6a07a20a0c04d241a2502087c05d240a252c1978a9d1e22177c2fa8392805f00bc18b406785ae0c5a02ec05d04a20e2202ec05d021e0e2448f8925039205046d3804d1246246449080670586198c78391bd2456246a0f0c31b1c6107261c4898f04cd043e1c4810f0712031c0a0405d84be0e2202cc46d00b212f46ef81c9050a0b3414583cd0a9e01740f04389800a24220f2c58f05ae06140f2414182822484418838902120f4612b83168713099c491891d06be2492133c141123a20c4490842d1236193c90f83d10f120c5c2e2850904ce103c4924141923a459c0a086b311a604e4197811f0712094412b84f9062d050633a891d02822482169c6611bee451412883e2828324943308463063a3b2c6fb8251124645140a0863305a6246a033c0671232247446982cf20d21ebc3a8841708ae249220bc91d1dde41a2033c919082e234c48d82cf087a249406380670bc2247a21ec2cf0c72117433191470fc21d444c482e0882f234c23684bd09c605641c4c25d11390df60028166859701a4041812d05960c5a19dc7af213224fa18bc005082e0cec47a831d062e23b41be88f1057e118c7a28df704be23cc7f8842707110df620b833b11ea199c18e831711da0df490a88f286fb0cec47a831711da10f44778ea9100638dc1be443d882e0cec47a831711da207421688eb0966361492e87af0f6223a471287650ae20f0c70e88e7091210043b083590c660f1c2dc822c884f18cc12885c886770cec0028417062e23b421388f320d21ebc3a8843d11e20b3c39088cd08af298c170443da40a105c18b88ed084e23cc83487af119623348de89ff11d1109e20b881d062e23b425984651d9e1ecc3c38251084e17244c688f0882f00144724263800a03941314317862e0cec00288f5018e239218bc00511ca013418b88cd065e0b6c0e6873e862f0014472804d11e20cec16d83171b4e23a420b872523790cee477800504be239217fc005122907ee0028910811307ec19d839501120bfa213c1ab144e08b220dc185130d0c261a185f10bda0fba182c6b30cd611c46fa42d389820c22143c287060902fe26880bf0dd237041e641e9937e0cbc0f482a8842706c40e18ce480230ecc4d740058022084c20d82b3000a0b4a20dc01105270a74105c41b04160a4a20dc20f198510362df812487fb27ec05c42ff85fe157a0cdc2ff0335074617f81d082b70bfc0ad43df85fe457a1e8c2ff1639007e17f801e878b0bfc8bd405185fe0142057c2ff015d0f0e17f846880e30bfc03841ef85fe07ba139c2ff04e50efe17f86c485630bfc15843bb85fe115a035c2ff00d5046617f811884fb0bfc13e43b585fe1a121cec2ff11850e6e17f881684930bfc124438585fe1442170c2ff05c10dbe17f85d886ab0bfc8f2423385fe08ca1a4c2ff23390d1e17f9082868b0bfc506433f85fe103219dc2ff17610ce617f907a866f0bfc60140cd85fe033219ac2ff1d1d0cce17f835486530bfc5e9432585fe) (ReplayFast.packedGroup 6 0x6602080bc8013001400480190c36017c363814d182100260678089011a006430d849507ce0dfc1d184bf0932125c1ae8f0722b21b1c296808f0b1e051c06e81d505de2824004809f009609f206ec019011e163c0678089097e126424b8f070a5a0a5406e81b905dd023e04480190c3612541d1835d0a5a166c0448495068e0ce400c861b07ce113c1d1852d0b5a0fbc04740cf8032186c363805f069a0464044849507ce113c1d18499092e14b417785ad011e0b3419a408f801226dc007408d8032186c24a83e706fe12fc02f835d0d8e3c1c07c808d1eb6075c0ec808f0559023600c861b0d8e017c07c835d0119023e2c781d903ae36c415140898032186c02f835d0d8e14b4270843f1ec6022402b80f9011a0e947ad857903ae0ab416682a28113006430d84e1087e0f9c25484a71ec610ec296834705de0bb450481f104f2022400280190a5a138421d843f1ec607c479c8f0704f2282430d835d22b21b1c7d6856b000e012c14186cd03b60c5c3c581cd1685022600280191e72186c1ae8f0722b21b1c39880cf00960a0c36681db062e07340c1405f89d23a3421f8c3880330064312805f092a022403090c11e29022602f8499092600640b686250be6169c29c81f1061609ec199405f800a039c6d3833100be3a3407380191f5a053400386af248608a202fc01921b23c1c8ac862509c210fc0b6815108763a3407385a70b72133403080890356017c50482e505ce16bc07f808f1381017e6d380cd00be0fa425384a9015a3eb413840898b4202220b6c17302e201820a8c5f30b4e05b2073c6250be6169c00c90d91e0e4564073815109c210fc1a3816d8a020c2c2d085390111054625f8499092e039c31285f3068a0ce428081b90539039e00c90d90c4a169c27f841901ce054419c8a09002607c40ef80fe82a3126424b84191b4e13340b6838103c2054426f84550cd2084417641e18886052c274416d893212540b640e78c4a169c74684e1087e110c07381e120ea0fa20f0c51309fe02840a4842281cf0014270843f0832144c27f80190c4a17cc266873106ca039c25483e903c209ec17441e1883213fc2d381f103bf3ee403040e78b5e0bbc50480fe815b001439640618f56077c18b401f81ea03ec4d240198032039c01b830d248603ec27480bd087e29d200cc5b900c200640d5851b061a3c1c809801f011a046431285f30a020d94047c005019a002c31285f302323c1c6d380130a4e09ec09c82ed06260a8200fc0191e0e361c03081850159006600c801f02e218942d385f306da08f426b401f803218942d380cd003e07b200cc539053900262d687a70bb6002400c8a3080c3018429c829d061901867838d870b72369c809805d03de05c431285a70be60c2c11e84d703c2031c030894d1276356404741e18c4a17cc2ef81e0847b05c435484bf09860c920f0c17106163c1c6d381e11e7211d424b82ae83e3087c0f6c1ed09ad07be78390131b0e16e46d3810b01f21b1c3588119019a177c2d3830b001610640f684d703c2145423a83ef0d2107b626681ab097e04f20f0c49b00b200140d0891503bb198431c84b903531a7c58a8f6c8343001448b410b81860172073c10b01ea03ec27480e71d19042e7839013246900fe27d84fd0c0a3c1c01f854100860da41bb84731b363af481e403f89f63c1c2c085830b0a0c5c08582a5055600fc85b81a103e206a2085cf0703ba00fc08541dd800a0b6c15641c9869235ba0c4c679041a0e720bfc659045905de002882a82cb13043268324811302240aac3ab00b9051e28181710a2619740bb40c3990231e41c68c7280ff0b5c0ee4061809a11d478d84e1092a018454a8f4b06ba0eec2c680f90c890186063804d1e0e24ec23a84e110c2002c78d805d153e01847d688ab00de101403f814d067101fe23a84e1092a0e8c78386c707d217bc22786f680c30014026847509c2126424b800b0e5901660c48061125a01640a38da703d901660c48a9d0312016446e8061125a01fc06986ea811f061418b407f927e01fc49b84b10312016446e860700c224b442a88510a96253418e8d850f5e1ec43d98e250eca1e0470e8e1f0cce095c24486a30d4a252c37185df0bd2366402e835909b610041e386330b72148c7bf87a5092a46bc1a9407f80fe1bac0c4407f80b22374030892d01a6152c4a6893f098a01fc02e8461011e0dc432087af0f6638940c48e1d0cce4622047c46103120c74030892d01a60fb42ef84b309b101fe0c48061125a034c2a5894d063a105449f885306ee3664871846f00fe11942ef81550cbe449c19d4059927e023c0e4893703c201644a584b50186229c0b2805d08c23b3c3d788cb02fd05960c48061125a0ddc2378f0107a1030e49f80c324b605920f0c93f203e25320e4c93f1b0a1ebc465808f02ff091c0b2408f927e01844968853011e25340e489cd02fe030424a833f1296059446587af20d107260028189127e023c4a6831b027e017423081c900b2252c0b190250f5e232c0a281e1002e030445380690205072649f808f129a24dc6c287af1196059449b805d00c224b42fa80c1225e10041ac83b903de354a0b2d1850311023e0c4831b0eee1ebc8db86e30dc210d481640618312018449f83d7039101860e483d300c226844a6807382ca12340394061811e)) (q (ReplayFast.packedGroup 6 0xe540cb401385fe004c4a7803384ba0154134401385fe0c54026805908d6198c1348009006624bc46f80131e0e131c8de80cb00d224e4392872b05ea104c3c3843900ba11cc5234033801224bc026805903960bfc18a81590066001c13f806d00d20c5c2c88f890762195a0e5c25105fd06e614981b9024906d6327822d03560a4c0e58249045a17142e581710a123b8c0da41cba43e27ea0dad21f0b9617140d586470c9606d41b583d500c106460c88232838b074c4fd407b80f600ca0dac52d0aea0fbc28481ca835331e430b8c80831f154c2a783ec82eb31e430a8c8482bb005c087815c82cb2ddc1c78d5682bf0e541c68b6f04062d4a0a8c0ff0bb609220a6c2f3038608e20a4c3ad00b9050e20383f5125104ce14982b3046d02ee24b85a907f202ea098c299058d044e0dc821e82230bcc5978b3716762ce42d28613011103f61198535016d02d608080b5000d03be0df80ee81eb03f4242800681bf0ff40bc40d785a20c3c1c68238819f12e431c82c91c0e044c331845d1fee0c8439187250ae21e1c38c875508421a0477d82bb06b606d205fc185011d02de1199115019902b686c805c813f18ec0cb402986ee0172003c029000e02da014c09f019e228c455802906be22a2014c0ad013e033c4038029010210b445088ab1146497444f83c300ba109c26d40298c0e00a2056c0ad016f020412f80ce815b027c06788a300b2118c455831d05a612bc1e0409f844e033a04cc47300b9025e3b8805c8117100c0b540898a461af414f85c28103005c452404b80660cbc025407b8b1a0d0c3358477207e0c2432880990a0a150a02fc2d700b1012e1a380170552127c2eb8634807f065c41e4017807e24f400b801d00963bac4a2846303f612cc072805f11b600cc170838304ea0b3c76787af0f661d443c387190cc63aec72891471df6015e02b82b880bf00fc49e8017003a012c775894522ce07ea025c1fb007e24f4259801d002e1a9c425832f11b60f5c8b3892b00b205947d889350bf217dc6c28459070a1ec402585b90eca095c18b8f3300ba100473040578a3a065a01fc01d002e12fc3b8805d0ef618cc01f87970ec23c1c49a403f803a005c25f803f11b60c8400a877b0a6a1a9c42588cb02863fdc097892b017e17dc027c5f9098500961908d890fc2232c3a883410289005e00b88db00f6007200bc1fb128e12ec00b8945059e057c2658663004a24d420980571cba0e1c44987e100d201741ab87a9089900964a384bb03f6005c4a28f0702bd005e4268849128e0074026893d20ce1ebc465831b02860514098813307ba0b0400b8025009e044437c4057803a01344a286630592362480486330ef6251a025c48b08f6380a01fd0910065007e45780f12522303a009c92f1392237a005c4bb035100266d3800900ae004c01f800701b6002c11980f5003e03ec2ef8f1b1e3a016402583e9092a076a025c0590bba3eb41bb805d02a2043c47088d7029207343b0403f81ca004c02b8009007e08148238232807f00fc02e80e50026015c0048081045e0ed201fc01300ae00241c180e5246a08ca009c09700ba012c783805f0016369c009843f08ea168402c849b131e02242b181a105fe12ec31c86610115004e02f804b0012015c11985490bde263c04d803f07ca114404b805d0be63c1c00581751b4e138431384970ac6027c0098d7d1e6e0c4c17182ab07de016424d84670342071417f409f8012017c0258057046615241bf81751b4e3eb41ff808d099d00fe02b8009046600fc27084e9092a3eca01fc00900ae08cc02f8da7009617cc2d081eb1afa004c2f784cd09c213a43138493092a0fa40f0814d08aa0cd43158241007e0c0204bcf0700ae00241bb84731faa40f4021823281170d64745405f80ae002406d40578116001c02b80ad012e017c24a83a3092e124c0b88009099a1abc13786270c461bbc04f80130bde16f40c780d703c215ac13e80b703fa1104122408b80ae025c004808b04de03fc04f859d0309022e02f8495015a025c1d18497001209bc313862301be14cc18085ef08ea0aba02bc05f092a015c1f4837f0115015e02b808b807602b4004832d011502b602f84bd1f4e12541bb84731e963f541d3803b03ae389c274409780be12f47d38495012e3d2c75e8fd4812f025c159805f1f5a126424b8da7015902de0b8853303da0c2a04bc041248602dc04b81ee83db0abc0f641ef80be12541f48451087e0fac2f783a3092e124c0b880090c4e14cc18582af0a6613340f6c1850c11076e7d685dd0b3e043c02e88e111be0d4446b41cd9c123d82002c005054d060e00282a082fb00140be4117800a045a0bdc005156905ce002867682db001410d4163800a08520afc0050d31056e0028a9682a300144b04029800a00a20a4c0050731051e0028b7c824300144ab40e7800a058a06ec00502bd0346002890e819f001444d40a1800a2342047c00505b50236002833080bf017c044c0090c4d017e79c877100be0e7c1dc8089000e02340eb89cf0d5d0236299859b02f6154c1f6408980be0e7c25484a70ee214cc79c8da71f5a1ac42cd81d701fe0acc056405f8ee214cc79c81710012012c2f7817b01423a3402f80d101ee09bc2de815b0241017e0258e8d0be617bc29984cd000a02840b8815f029210c2025c0090c45) (ReplayFast.packedGroup 6 0x21400c89fb0a7200ec06f85e7036e03d201dc1a7145e00ea00cc085034e00644e0860a8033006416e808480330064042805b034e053404a897701e9025610e82990222070c63d8c7f0112315a00cc1a701be1adc04d8018810b016c0d780950532040404281070366032462340898b4a0222083cc7b01931af41168012812b032414c8101010a069c4fd8539052e06dc12c821f012a06cc0c94095987e2e6461e8629020e025413b874d0e8e1c343ae8caf04d60be20d7c28100b5040662481b318fd032606481c3085d032662281b1166d021617e81b30471016e0d3805b038203240d98c4080b731740df81af166e25cc622403b845203d402d803b010a0402103c219040b1884040415180520542101c13f010107ce09681f284031e0c12387c2804f055c013805c83ff026427141fd8c72104c3318d891ea6224c3f08069070e0d5c226837102a107de040813f03ed07ee01483ec83ef00a40ab41f381fe055a0f8c7af0f661d443c3883d1e5e13c20f7c0ef005201720f6c069018d078602e902f02a1076e082867281cb00a41f4408183f60974040408581ca0212082c0e506f9037607280dc800f041400341018202001a081c103000d020e041800680f301e400340f781ee001a03ec07d000d05660ac800680ef01dc00340d381a6001a058c0b1000d02ce059800681f703ec00340f981f2001a0dcc4bb1f09057600b81b8803f057400f410f821e08e2084c10905a1074e09c828c839b0d1c24f41cb802e08aa053c323014d037e06f9248838b12cc21941ab802e135a0cfc01709dd066e00b853c832f005c0d54189802e0c9a0bfc38306cd057e1c1836880bb0ebc02e4157874e01720a8c3a900b905062c8805c827f163402e40838106017209ec57f00b904c61b1805c825b15ec02e412b8b0e017203cc07900b90496237805c82170dec02e40ff86f20172077c47700b903b6265852481ab005c18840c7a0d2119415a40bd858202f2062c2f7004502f67668e1e80a7014c5ba40ab8b260172053c5eb24ad01ce34e869f0026005c2e8406d802e263a028c5eb00e500f686b85b7002618cc3bd401d809214fc6e58fa702621c1400b81851f4e36f42378317007a012429f8dcb02e2014403a83250736172406a81ff0d4e00747e381431a4606bc673403d9f4e36f423780490a7e372c0b88027002e00f4382822d064a06ac3538185003a016418b856701de3492035c0ff000d00f600b864d00d61a5a013c03d004e0f12022ca050549009e0bf8de31b0d005e0228017248604840764017802e01140538027023201b405e8045004e0314149406d804e09240558c7d0089009e02280270e8a017403680fb141207dc01140bd8b8a15e40a040ab853a0112013c045014e009c2bd857f0aee1732013c045014e14b401380bd024202aa013c02703e502ae09280aa817b0114053852d07f202ee0b882928157005c30f40a7808a01b405380fb01561d1451980430a6e21bc275844b06f217ec23780170176187a055c06d014e03ec01181f50756017402280ab017a031c1c78a091a09031e5048d00817b03ec01181f504a502ae07d802303ea0eac02e80ab071a0e545048b52815703ec5048b54814f029c2668045002e138421d80c6814f011403680e709a603b2036c06d017201b405582b302dd01b6055806d006e08c4053853913f6020c2e381c52142042a036c0ab00da02f2092c041052502f64b380ab017a01040bc4123840e30c2087c207186904261038c3281571adc00b80ab2492066c09e40ed802e0a1c063c13d049102ae4f2802280db026c32540539ace0e446aa4045802e04aa019c40901a1007e10b8006802f007c26082931f4e01b401980c7002e0174022838d00a501160ab82910651005e036829309823e9c00f80330156011424a84bf018e1adc07c8f4b0286189c00b40c7803e01b414984c11f4e00cc055804505660802055c0230756017405582b302be15ba019c01f09820a4c7d3806d0b8e00cc02e81330157008c029838f041e067a029c15700a500ce14985c7008a007c2608fa700da12fc24a80ab2072395400b805902863f1c7a58e3b0b7a00cc0ae40ab8526007c2064045803e490c092401f89820a4c03684bf092a1b2c05580072486101402e80071f4e092463e801f0c4a3f1c2e38591008a03b434d401f849216f400f40ab85261b2c055824918fa06d402c80c702a2171c0e98188818f0a4c05580c591920922055c2930a721b2c2608fa700da12fc24a8041056627ec30180c5036a08ec02c805d0156171c0e98123073902ae0558022818b005c45d83eb028501b6036820d004500ae01582f080db008c5f28293056600aa029cbdd041e0c7a025c007006703dc1374013802600cc46f804b0ce6253a025c04b05fe014c063894080a7014c036800680a71b6c0728052806704fc062803314fe2502019c0c5129e00cc17f40c58096004c0848941009a00247cb8059125e0174062810f000d042602582ff10b2459c02c81090ecd01b612e82fe8097251c12f82fe80270bfc009894101ce0df4072805304be012a029c46505fe0c544a7866704a209a43b3805300b2163c03687ff0f660fea036c2c10e321d5409682bb00d2065432b405384be119418a82c10e5e1a0c029851d0ffe200c38c87551c6e3bec53b883d09ba))) (q (q (ReplayFast.packedGroup 6 0x1c2002c02b000a03fc0a6801f004a13540738173065e05d2002c03f000a03e4034801f004a1354073864103021ecc0b98719031a3bec02c403f800a01a400f802500e219048bc87831d92177c2b18204800b01a40128083000a00fc18b84b30fdd00160418079005608cc00280f9003e07ec0d78225062e05f416280bf044100fe00f81a3004900ae07081330176005c00f829d022614e40d585a7049203dc020860113f600ac03a8a3101ae022200fc025007e19043d7878d0402009426a803f0c821ebc3a8805701ce007c02c831500b6059c498405b804a135432087b30e321e1c3d787510802039c26280d3144620f411f8a1a80af009400f8059007e3d6432040559b123bec13a8056807f009400f805908c612cc18a8ecf04a2095c18b808303e202240028154803f00940c68013003e10040c68013096a031406391b100d2020418b401f81de080c0f680c5034e017400f8005021606940304025819e01fc0ac805502060024012804d1262032c79c84991e0e0c6c04682f50406016c03a809f06aa1812012c059019e01fc036801302b2015408182c91e0e0c6c00480f1124e00947fb80cb0c6e1c944e182f50f0e1c643aa8ebb007e29da078c0f10cc6401a078c4cb01e1040e03680130012235447084c7009a3c1c02c82c30cc6235c80380f1813207f2070c15d049102f607f8190813f03bc03d8d87003d01fe07380cf013e48140c6894300261a7c16083191c3e38443ff82f70eaa03c48ee8317032a0614081807e813f04e40678059033a027c19786b305c209d408f80e10eb21d4438e87e11df6095c52c806904a2067c18b409f819e0164167819d1286132433080bd063a378c499841304961e1c38c87550f46362452c8a771df647741c5809e817b250c067819d00b2004c34f82cf063202f4708824f09e61fec03482f7032a023c0cfc5630cad033e0cf80a10352034402c806d002600240388f0701960c8424d82f5019d06a60d480d0835f03bc0fb41a9801201340b181a100e201cc79d41a7840605520d1c3f300e1067e0ac80d083170684050818b01a105260d189750291065e04c8156812b181c04a408183ca0202019c033010101ce0398080817302e404041938c0e33820c6c1b5010103f630380fc816f181c05b41278c0e049a0c3c305010106062a5808082f3181c0e8402f8c0e00ba08bc607022d015602a808082eb073404041718c0e33420b7c607033d05360cb808080db01b404041438c0e4732052c607014905063038c92827f181c91141238c0e11f208dc607222504463039106821f181c63e41098c0e37aa083c5f50101040e2c780808203181c2fe40ff861a020207acd7305b103ce12f80d0812b153c668407b81de07ca03ac6250101017e312809480931794038401d8bc6068200cc05f062d001600e8005002601d40248185062e006455292050341012600e8185000a05c429f80491f4e00c403a807b010209b418b407b80260c5c092813f003201ec0798943018e01a405c805d1262068c1f9821281e70c5c078caa5002500167d3853f009200c40f380bf000900660738018800b06140928317000a0484208831681d70164009849b02da046a06fc1050031030e0738006812b0a3c040403380660fdc04a40b9827e07ba04bc5570ab21154269824301d22872042c105000d01f625f8096807702cc133403581320542004c0090101006e0ac84e3092a034c1f484511365003600d800d13060462011c495094e3eda00fc0ff00b9001e0118c790032007c18b8081028200ec05c8083000d007e011801f003206a40558316804731e401184030101008e00f8c79080a006401183170c62163c03e80c2803f021400f808118f2008c00c83170c62050406f8c3b017201f4639852b071e00d459e87dd03b20f7a03ec031016601f206fcc7903ae061c59e838f006231ca06bc3f100e1021600f808118f20064042831700460c3405c803b000e01f40618082807731e405c8081010a008c1868019062e189411180b318b6035c11a808318963ee401d40d78062030a05cc0f301d603c459e879f17f102560048070803f06a463c801f0c22321a00fc09518f23c740a1860700b2007c19b854f0fb63384205808301a6040a04ac175002606a404a86071cde488c2d580b8819314dc0ab40b9817231e40a183e70e0600a204ac2d50a5a14bc04a40b998f213a42018098816b06f418b407d800e020c03e8030810b06a402dc6270101008e02d808521d6008a042ca090bb602d202dc08500b61adc05c809b0b6a0f6c103808982820202042c05b019202240bc816f0b5a067c0d5858501090226064805b01ae1adc0448041031a00c206bc0c9002e044c29c9249008200c406b81f50045035e629838d071e315c2e38b2e8193005c1688109041e07d463a811318a90226044820f004502262a68c710b8e0e3c59c40858a6e043c06b838d0245016e18b801980b602148c380190112186c06481808113181c0d380c901be0b5462d8c8507420a640448c888193032459e80850362312a064c0c9010a461a064c0c90741038e39b86aa8193006414c862f045a004c16a8095990a1af464440858032025400c8555034e371c00c80f5010a069c1269264812b15540d38974810b069c17d405b84b6020201dc2df02050066071805b034e) (ReplayFast.packedGroup 6 0x31408785b90026000c00c8223016e146429b8021000200cc02e84bb17c20c0c02a8cbb15e2354457a89dd0d761f541de8093091d008612e800d0042011c0ad82d7062e0214021886708ea0522010c4bb04ba01543ec8e37004a008402681a10cce038200cc0330056003c08785b90026000c01680a70a6e0064029805d80da015c08980f301a1014e25d805300b2056c01287b10f6a1d943ea836f00aa032c1d9807f024a01c418b808302a1014e16b83171382219a00cc02d014e14dc00984bb019a02a400785b90006003400c80530eca1ec401282d704c5014e006801309760334054802b001e043c2dc800307960dbc1d980710052014c077815680a7004c02c815b0c722c4406f810502d1006600680530eca1f4402a80cb00860062029c00d02020f2c24d8357008f2c440424037807e019a016c05f005703142dc856301ae14b428785ad0b4e16ac0158059023605ac0198113009201543e98eba8057150c019801d1a2200bc11a81cf19d9009602c815b0d0e2c44068400f801e00fc18b80250a5a075405b4025806200fc18b800f000600940008119019a169c0e38160804b000c6bb402184ba00aa007c00f0f620084012831700fa00ae84d80d0804b003c3f182d71b120162010c003004201b46b74021804202640878223018a000c0128111014e00a4064402582c243840d2806500b9008600787e3057a158c33e8059015600ba007c117017a043c11180a91c161d942dc80130006009405980b1097606e401586bf00da0d5c34e800f02aa035c0578a5702c1003e03c802104f20efa001c2bd0c6600dc00185630a5e004c02c867d0fc61d94705804703aa03f40548025001e16e408780bf018a088c14d828502360494139842b06ae00ae25d83ce804b003403981b8801f000c02381d5041600dc297800f0236153c08e400f8006011c0ea80fd016604f406d809b03b2045c31982bd0ac6004c01b80590cfa1fa471b829b050a003c8b88004801f14bc04c800f0c920784228810b004204ec0864003805a011c018805305320a4c06d8117016602c4142829b040e000c0618135004201dc03082090205000e14c80470062014c1498207022e02cc0588285053600ac012800300ee03ec010813b10d60432015c08301320184015805c80a70a6407e4047811e00de14c82d70d1a04843478047006e0c5c03187aa806f011c32886530c860a6416b868d0d12048434791ef01fa00dc071811700be01ec057830a808f0a6416b868d14e6011c18b8b0b14e606b44b98a8e808f2c2c05a89da805b14d4053805e8007000c0aa805b00de0592001c05302a90006087822300b6027c29081bb00022f9404881f88003027c0dd85210102043c111805b0ac603e40358127121a00b439a8707000600040918b728007016c2b18053013e0204087822300d6049c48687330e2214840dd81f9000600b402d85630a6e30240bf8047083a048c08a8c28824f043c111805b0ac6048c5f140f980b603e4607409f813e016c65e40f981f231e2091c09f03bd03ce0148196800300040fc403985ae106c34b866d030a011485b8039143d009e04c8029004d00160798004812b0254002411f84aa0012024c0490009007600e8004823b183400240a38146001201ec03d0009004600880048237064c00240fd81fa0012045c08b000902de05b80048233049c002411782f20012017c02f0009044e08b8004822305c4002410f82de0012084c32b0009041e1ba80048207050c00240a5814a0012080c68b000903fe786800481e3127400240e982820012070c4490009037686b800481af04fc00240cf82460012065d1a30009031e7698004818b046c00240bf8222001205ece7d000902ee7ef800481733aa400240a792a6001204fc10f0009025e7328004811b379c002408982120012040c60f000901fe2b3800480fb09b4002407584ca0012039c5bb000901be30a800480db100c002405b8c2e001202bc4070009015630c8004808715a400240418aca001201fc25b000900ce12f800480630984002400d88160012004c101000b002401f80330009002601f8005001a01bc042800900e205ec4ef879a801b001463c80dd007e02140048071001a068403980990062016479c8b0102f617ac2558c0f1ada0c4c0a58097069e0ce2018c03f000a021403e8013001201c40068429034100360068031000a26f415489bf03d21b0c0f58107026e260c05e400d801a0012018c031007e0014050919901a100c6018803f84ba0012018c0050012090c0748033181d00ae0328f14804b010c0af80310a76377a002c005000d007e04c84e8800b009400f802b000a05dc05880b301ee135401f81d301cd00fe00f800501f6009426a81a1007e02840c5908d0346100405c8058807f007c01580050342199c01284b302ee02c405980f709aa04e408e846502e60c4c767818d07b21ebc3d980590ea21e1c38c82c91fca3aec77d895b2376066428e838b2139001608c802b000a061c01284d5031a007c0b94005800a007c012803f00d6030402b80590966118c3318ecf0f5e1ecc46587510f0e1c6402080a105920b8472880551d75015e002806b003e009406086410f5e232c3c687c300e2034c05080418642051201fc005003e009403581a100b212cc855908d0f5e028471280d3014e)) (q (ReplayFast.packedGroup 5 0x44775801301e2158c00083ef0d250046002832f0341003e0058007000a26e40d0400b800a068400381db01a500261b880d121361ebc3c6800900e201247d04009801203442228451087e015c0038005034213441bf80d31b1e339c11f8c0e8013034484d87af0f1a113c2288007000a06840088071065e38f41f28f36800f002c0038009000a0684026805900020b2400980731a4e0036062811300920444690400b8142001c004801300e6000400281a1009a0164268800b08da12f41648ec70e4a39c409780a51a4d002e0038009002612ec00281a1009a016424d816d01ba00140d0804d00b2198c00580691ea5002e01a80ad06ae0362004c177000a068400a818903360f34353809d0ef60284051804f00e1001e068805701ce31e2002c00f000e01c400280510142021c0ac40078012001c36d801d1ad900262ef8007000a1b6c00680590cc2002c05c87ff10061ca401881590142058c0768145003e0dc41f483b70012153c0138041047e156c672400d8db603a47558013014e01cc6b5400b8cc219d4009807300163c1c0ad4007800a1b6c006806d0226056401480071d56009c02c866100320edc00f83ed031e002200fc0a10db603040b1814505d603fa00cc06d001a022c072854f01ee022431f826e800f01b404c8113002601cc003805909c23c1c24a849b0116177c0ee40079e0e000400280190ca2001a00cc11300da05dc00c812d0156033c036800d0a160edc04580e5014e0c040254019822601b402e8fe703dd001e036812b00ba3e9c0988044800b0064002806d003d001636d8019000e02840b1801d000a004c03984bb0d3e396c3fe88011c161f5435f80550c6600bc08f85630bba060c23a8038800b1b6c00c801d000e058c05086b9002e12fc002846b0cc200fc07f8107062e1ffc40081ff0f0e1f540208097019619ec15e85b90c6600ec2ee80d48033001c050901f01a1001e003800f81a2015c23284dd0f5e389405c4007827200c4003811318f1001e069814f003500160098dfd00b1000e0028003028e001a001c05900ae000c25d80730d0e1ed43ea8031001e006401980a08033177c4df80330039003e01f831700aa2e1c08485630066068404180a10412078a001c6b9000300dc007856300260af402c80010066034425d80571bf100060198f070002004c03981290976016400c800f0ac6000c15e849b02b603ac22e867d0fc615c470584250d7e0be4350875f1b6e1d2419e90f919820a0468a4019801e000400c8075062d00660ea820a801f0004009800301ea004c02d81c88003000429c80a700590006000802b0bbe017a000c02b001e) (ReplayFast.packedGroup 4 0x6600140d08003009a01640038001007a126c20a84bd02a6000400281a10006013402c8007011a0562000c003000e00140d080990002004c272803102b100060018099000e0004018801a8003000c00281a1009a016416481130d720004039800d1a3d000e06880570012002c00780130022000c86e4011801601c406880490f05000e039807101a21ec43b281c506ae1ed43ea800301de055c2b1804901e1003e0688007001e004402c846300ae12cc34387b30f0e031c18b87190f621d9400281a10d4e005c00580711b122e0c3198fb70982126c20f83c9030a02a41194011800a48340d0400f801601c40688005034205dc0c4819b079a003c02c8fb1009202543c180ef0c9e1a42007c00b00e2034402b84b30d0e1ebc3a8878d001e0c4c1a080ba801f05dc00281a1033606241e68e7a8017034402b84b3000e05dc005800f0bbe004402c800308c61a1c00987b30f6a005c3c387d5018e0c5c00a80190b72042401880830b6202cc035401982ee00140d0800f0bee17e400880030026130c005800900460fa200ac0d100ae12cc00880590d0e1ebc3a880050342000c0098663001e17e42fb817706261b9c261822d1cd6072a008c0050342003c2fc85f70bbe001c068805702ee119426e87b50faa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28437 : (runProg 6 (evenMask 217) (s28437,get4 s28437 0) p28437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h24 h27 h38 h64 h76 h78 h87 h88 h90 h93 h102 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s28437 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1103,(R Z6108 u16 16),Z1103,Z1103⟩,⟨(R u38 Z2060 38),(R (R Z7106 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R Z2837 u87 87)⟩,⟨⟨Z183,Z4620,Z183,Z183⟩,⟨(R u90 Z1335 90),Z6374,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2303 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3076⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5098 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u93 Z1547 93),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2509 113),Z7613,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3327⟩,⟨⟨(R Z907 u26 26),Z5407,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1833,(R Z6885 u16 16),Z1833,Z1833⟩,Z2665,Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4129 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1130,Z6156,Z1130,Z1130⟩,⟨Z2176,Z7218,Z2176,Z2176⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u65 Z233 65),(R (R Z4762 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1353 90),Z6502,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2322 109),Z7439,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z5162 u14 14) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6713,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u49 Z2526 49),(R Z7756 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩,⟨⟨(R Z985 u87 87),Z5807,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1877,(R (R Z6926 u16 16) u104 104),Z1877,Z1877⟩,Z2681,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4169 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z6218,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u107 Z2229 107),(R Z7310 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2973⟩,⟨⟨Z300,Z4806,Z300,Z300⟩,⟨(R u27 (R u12 Z1419 12) 27),Z6570,(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u109 Z2361 109),Z7484,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z5185 u14 14) u78 78),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1663,Z6780,Z1663,Z1663⟩,⟨Z2574,(R (R Z7793 u64 64) u128 128),Z2574,Z2574⟩,Z3546⟩,⟨⟨(R u24 Z1007 24),Z5980,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u38 Z1956 38),Z6964,(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R u38 Z2754 38),Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4186 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z6318,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u43 Z2247 43),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z351 u87 87),(R (R Z5072 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1497 93),(R (R Z6628 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7547,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5275,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1772,Z6849,Z1772,Z1772⟩,⟨Z2626,(R Z7833 u104 104),Z2626,Z2626⟩,Z3602⟩,⟨⟨Z1039,Z6034,Z1039,Z1039⟩,⟨Z2022,(R Z7022 u104 104),Z2022,Z2022⟩,Z2795,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3980 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1107 24),Z6120,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u38 Z2064 38),Z7149,(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z2841⟩,⟨⟨Z190,Z4696,Z190,Z190⟩,⟨(R u90 Z1340 90),Z6390,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u45 Z2309 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3082⟩,⟨⟨(R u65 Z437 65),(R (R Z5148 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1554 93),Z6682,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2513 113),Z7623,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩,⟨⟨Z922,Z5474,Z922,Z922⟩,⟨Z1844,(R (R Z6900 u64 64) u128 128),Z1844,Z1844⟩,Z2669,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4149 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R (R Z6166 u64 64) u128 128),Z1140,Z1140⟩,⟨Z2202,(R Z7280 u104 104),Z2202,Z2202⟩,(R u49 Z2902 49)⟩,⟨⟨Z247,(R (R Z4766 u14 14) u78 78),Z247,Z247⟩,⟨(R u90 Z1357 90),Z6526,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 Z2326 109),(R (R Z7452 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R Z5173 u14 14) u78 78),(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R u93 Z1601 93),(R (R Z6747 u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2531 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3465⟩,⟨⟨(R u24 Z990 24),Z5954,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1885 u104 104),Z6932,(R Z1885 u104 104),(R Z1885 u104 104)⟩,(R u113 Z2712 113),Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4173 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1160 23),(R (R Z6230 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2234 107),(R Z7318 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u23 Z317 23),Z4872,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u27 (R u12 Z1423 12) 27),Z6586,(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7500 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3189⟩,⟨⟨Z752,(R (R Z5189 u14 14) u78 78),Z752,Z752⟩,⟨(R (R Z1677 u88 88) u128 128),Z6795,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u49 Z2579 49),Z7798,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3557⟩,⟨⟨Z1018,Z5998,Z1018,Z1018⟩,⟨(R u38 Z1965 38),Z6992,(R u38 Z1965 38),(R u38 Z1965 38)⟩,Z2769,Z3810⟩⟩,⟨⟨⟨Z141,Z4244,Z141,Z141⟩,⟨(R u24 Z1216 24),Z6332,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7366 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u24 Z359 24),(R (R Z5081 u14 14) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1513 93),Z6640,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z7560 u64 64) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5294,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1779 u102 102),(R Z6857 u104 104),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2647,(R Z7837 u104 104),Z2647,Z2647⟩,Z3615⟩,⟨⟨(R Z1067 u29 29),Z6048,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z2044 u104 104),(R (R Z7030 u64 64) u128 128),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u23 Z2805 23),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1111 24),Z6132,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2069,(R (R Z7169 u64 64) u128 128),Z2069,Z2069⟩,(R u24 Z2850 24)⟩,⟨⟨(R u1 Z195 1),Z4728,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1344 90),(R (R Z6400 u64 64) u128 128),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 Z2313 109),(R Z7405 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u12 Z463 12),(R (R Z5153 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u90 Z1563 90),Z6692,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u113 Z2518 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨(R u90 Z927 90),Z5757,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1853,Z6908,Z1853,Z1853⟩,Z2673,Z3683⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4154 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,Z6178,Z1146,Z1146⟩,⟨Z2206,(R Z7300 u16 16),Z2206,Z2206⟩,Z2942⟩,⟨⟨Z276,Z4780,Z276,Z276⟩,⟨(R u27 Z1365 27),Z6542,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2330 45),Z7459,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z631 45),(R (R Z5177 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z6769 u16 16),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2551 113),Z7777,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3491⟩,⟨⟨(R u24 Z995 24),Z5960,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1889 u104 104),Z6941,(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u113 Z2719 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4177 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u23 Z1203 23) 24),(R Z6282 u16 16),(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u107 Z2239 107),(R Z7323 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z333,(R (R Z5063 u14 14) u78 78),Z333,Z333⟩,⟨(R u12 Z1433 12),(R (R Z6598 u64 64) u128 128),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7526,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z773,Z5201,Z773,Z773⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6809,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7818 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3572⟩,⟨⟨Z1025,Z6014,Z1025,Z1025⟩,⟨(R u38 Z1969 38),Z7002,(R u38 Z1969 38),(R u38 Z1969 38)⟩,Z2778,Z3827⟩⟩,⟨⟨⟨Z160,Z4359,Z160,Z160⟩,⟨(R u24 Z1221 24),Z6342,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u107 Z2271 107),(R Z7379 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u24 Z369 24),(R (R Z5085 u14 14) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1517 93),(R Z6653 u104 104),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u49 Z2495 49),Z7598,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5380,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R (R Z6868 u64 64) u128 128),Z1784,Z1784⟩,⟨Z2653,Z7843,Z2653,Z2653⟩,Z3620⟩,⟨⟨Z1095,(R Z6078 u104 104),Z1095,Z1095⟩,⟨(R u38 Z2050 38),(R (R Z7036 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2818,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4122 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,Z6142,Z1115,Z1115⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7175 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z225 65),(R (R Z4753 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1348 90),(R (R Z6446 u64 64) u128 128),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 Z2317 109),(R Z7417 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u90 Z505 90),(R (R Z5158 u14 14) u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u27 Z1579 27),Z6702,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2522,(R (R Z7740 u64 64) u128 128),Z2522,Z2522⟩,Z3434⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z5785,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1859,(R Z6918 u16 16),Z1859,Z1859⟩,Z2677,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4164 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z6198,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u43 (R Z2225 u11 11) 43),(R Z7305 u16 16),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,Z2958⟩,⟨⟨(R Z296 u102 102),Z4792,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z6558,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u45 Z2335 45),(R (R Z7473 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5181 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1636 24),(R Z6775 u16 16),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2555 113),(R Z7785 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3512⟩,⟨⟨(R u24 Z1001 24),Z5970,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1931 109),Z6949,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4182 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z6294,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u43 Z2243 43),(R Z7330 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R Z347 u87 87),(R (R Z5068 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1457,Z6618,Z1457,Z1457⟩,⟨(R Z2457 u16 16),Z7534,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3210 u128 128)⟩,⟨⟨Z812,Z5207,Z812,Z812⟩,⟨(R u38 Z1742 38),(R (R Z6817 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2613 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨Z1035,Z6022,Z1035,Z1035⟩,⟨Z2017,(R (R Z7008 u64 64) u128 128),Z2017,Z2017⟩,(R Z2784 u102 102),Z3831⟩⟩,⟨⟨⟨Z174,Z4588,Z174,Z174⟩,⟨(R u93 (R u90 Z1286 90) 93),Z6358,(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R Z2294 u76 76),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3067⟩,⟨⟨Z384,(R (R Z5093 u14 14) u78 78),Z384,Z384⟩,⟨(R (R (R Z1540 u14 14) u26 26) u29 29),(R Z6660 u104 104),(R (R (R Z1540 u14 14) u26 26) u29 29),(R (R (R Z1540 u14 14) u26 26) u29 29)⟩,⟨(R u49 Z2505 49),Z7603,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3323⟩,⟨⟨Z883,Z5401,Z883,Z883⟩,⟨(R u107 Z1818 107),(R (R Z6877 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2661,(R (R Z7850 u64 64) u128 128),Z2661,Z2661⟩,Z3649⟩,⟨⟨(R u24 Z1099 24),(R (R Z6098 u64 64) u128 128),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2054,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2054,Z2054⟩,Z2830,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,Z6110,Z1104,Z1104⟩,⟨(R u38 Z2061 38),Z7129,(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R Z2838 u87 87)⟩,⟨⟨Z186,Z4684,Z186,Z186⟩,⟨(R u90 Z1336 90),Z6382,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 Z2306 45),(R Z7392 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5099 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u93 Z1549 93),Z6674,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2510 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3339⟩,⟨⟨(R Z908 u26 26),Z5410,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1837,Z6887,Z1837,Z1837⟩,Z2666,Z3656⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4130 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1131,Z6158,Z1131,Z1131⟩,⟨Z2177,(R (R Z7226 u64 64) u128 128),Z2177,Z2177⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨(R u65 Z237 65),(R (R Z4763 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1354 90),Z6506,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 Z2323 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u12 Z579 12),(R (R Z5163 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z6715 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2527 49),(R (R (R Z7758 u64 64) u104 104) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩,⟨⟨(R Z986 u91 91),Z5838,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1879,(R Z6928 u16 16),Z1879,Z1879⟩,(R u49 Z2682 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4170 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z6220,(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u107 Z2230 107),(R Z7311 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u23 Z308 23),Z4859,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 Z1420 27),Z6574,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7485 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R (R Z5186 u14 14) u78 78),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R Z1672 u88 88),Z6783,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨Z2575,(R (R Z7795 u64 64) u128 128),Z2575,Z2575⟩,Z3547⟩,⟨⟨(R u24 Z1008 24),Z5986,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u38 Z1959 38),Z6967,(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2756,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4187 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1212 24),Z6322,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u43 Z2248 43),(R Z7363 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R Z352 u87 87),(R (R Z5073 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1503 93),(R Z6630 u104 104),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2483 u104 104),(R (R Z7551 u64 64) u128 128),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5280,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1773,(R Z6850 u104 104),Z1773,Z1773⟩,⟨Z2628,(R Z7834 u104 104),Z2628,Z2628⟩,Z3603⟩,⟨⟨(R Z1040 u88 88),(R Z6038 u16 16),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2038,(R Z7024 u104 104),Z2038,Z2038⟩,(R u23 Z2796 23),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1108 24),Z6126,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u38 Z2065 38),(R (R Z7151 u64 64) u128 128),(R u38 Z2065 38),(R u38 Z2065 38)⟩,Z2843⟩,⟨⟨(R Z191 u76 76),Z4708,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u90 Z1341 90),Z6392,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2310 45),Z7398,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3092⟩,⟨⟨(R u65 Z440 65),(R (R Z5150 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1556 90),(R (R Z6686 u64 64) u128 128),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2515 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3376⟩,⟨⟨(R u90 Z923 90),Z5476,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1847,(R Z6901 u16 16),Z1847,Z1847⟩,Z2670,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4150 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R (R Z6168 u64 64) u128 128),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2203,(R (R Z7291 u64 64) u128 128),Z2203,Z2203⟩,(R u113 Z2921 113)⟩,⟨⟨(R u38 Z263 38),(R (R Z4767 u14 14) u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u90 Z1358 90),(R (R Z6530 u64 64) u128 128),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2327 109),(R Z7455 u104 104),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u12 (R Z589 u11 11) 12),(R (R Z5174 u14 14) u78 78),(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,⟨(R u93 Z1602 93),(R (R Z6763 u64 64) u128 128),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2532 49),Z7771,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3467⟩,⟨⟨Z992,Z5956,Z992,Z992⟩,⟨(R Z1886 u104 104),Z6933,(R Z1886 u104 104),(R Z1886 u104 104)⟩,(R u113 Z2713 113),Z3738⟩⟩,⟨⟨⟨Z87,(R (R Z4174 u14 14) u78 78),Z87,Z87⟩,⟨(R u23 Z1161 23),(R Z6240 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2235 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2983⟩,⟨⟨(R u23 Z320 23),Z4885,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u12 Z1430 12),Z6590,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7517,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3201⟩,⟨⟨Z755,(R (R Z5190 u14 14) u78 78),Z755,Z755⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6796,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7802 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3559⟩,⟨⟨Z1019,Z6002,Z1019,Z1019⟩,⟨(R u38 Z1966 38),Z6997,(R u38 Z1966 38),(R u38 Z1966 38)⟩,Z2771,Z3814⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4252,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u24 Z1218 24),Z6334,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7368 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u24 Z363 24),(R (R Z5082 u14 14) u78 78),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1514 93),Z6642,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u49 Z2490 49),Z7564,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5307,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1780 u102 102),(R (R Z6862 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2648,(R (R (R Z7839 u64 64) u104 104) u128 128),Z2648,Z2648⟩,Z3616⟩,⟨⟨(R u93 Z1076 93),Z6062,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2046 u104 104),Z7032,(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u23 Z2807 23),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z6134,Z1112,Z1112⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7171 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u24 Z2853 24)⟩,⟨⟨(R u1 Z199 1),Z4732,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1345 90),Z6424,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u109 Z2314 109),Z7406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u12 Z474 12),(R (R Z5154 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1572,Z6694,Z1572,Z1572⟩,⟨(R u113 Z2519 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3418⟩,⟨⟨Z932,Z5759,Z932,Z932⟩,⟨Z1855,Z6913,Z1855,Z1855⟩,Z2674,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4156 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),Z6184,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2212 43),(R (R Z7301 u16 16) u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2946⟩,⟨⟨Z285,Z4781,Z285,Z285⟩,⟨(R u27 Z1371 27),(R Z6546 u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7460 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 Z633 45),(R (R Z5178 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1625,(R Z6770 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2552 113),Z7778,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3493⟩,⟨⟨(R u24 Z996 24),Z5962,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6942,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u113 Z2720 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4178 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u23 Z1204 23) 24),(R Z6284 u16 16),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u107 Z2240 107),(R Z7325 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2988 90)⟩,⟨⟨Z335,(R (R Z5064 u14 14) u78 78),Z335,Z335⟩,⟨(R u90 Z1450 90),(R (R Z6600 u64 64) u128 128),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7527,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z774,Z5202,Z774,Z774⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6811,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7820 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3574⟩,⟨⟨Z1029,Z6016,Z1029,Z1029⟩,⟨Z1996,Z7004,Z1996,Z1996⟩,(R Z2781 u102 102),Z3828⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4568,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1227 24),(R (R Z6346 u64 64) u128 128),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u107 Z2273 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u24 Z372 24),(R (R Z5086 u14 14) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1518 93),(R Z6654 u104 104),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u49 Z2499 49),(R Z7599 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3317⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5383,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R Z6871 u104 104),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2654,(R (R Z7845 u64 64) u128 128),Z2654,Z2654⟩,Z3637⟩,⟨⟨(R u24 Z1096 24),Z6086,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u38 Z2051 38),(R Z7055 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2819,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4124 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R Z6145 u104 104),Z1126,Z1126⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7179 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2867⟩,⟨⟨(R u65 Z226 65),(R (R Z4758 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1349 90),(R (R Z6448 u64 64) u128 128),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2319 109),Z7418,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5159 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u23 Z1580 23),(R (R Z6706 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2523 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3436⟩,⟨⟨Z972,Z5786,Z972,Z972⟩,⟨Z1862,(R Z6919 u16 16),Z1862,Z1862⟩,Z2678,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4165 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z6202,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u107 Z2226 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2960⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4794,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u27 (R Z1385 u11 11) 27),Z6562,(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R Z7474 u104 104),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,Z3165⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5182 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6777 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩,⟨⟨(R u24 Z1002 24),Z5972,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1939 u102 102),Z6950,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u38 Z2748 38),Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4183 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),Z6296,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u43 Z2244 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u90 Z2992 90)⟩,⟨⟨Z348,(R (R Z5069 u14 14) u78 78),Z348,Z348⟩,⟨(R (R Z1464 u76 76) u91 91),Z6620,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7538 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3211⟩,⟨⟨Z813,Z5271,Z813,Z813⟩,⟨(R u38 Z1748 38),Z6834,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u113 Z2614 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3579⟩,⟨⟨(R Z1036 u88 88),(R (R Z6026 u64 64) u128 128),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2018,(R (R Z7015 u64 64) u128 128),Z2018,Z2018⟩,(R Z2785 u102 102),Z3847⟩⟩,⟨⟨⟨Z177,Z4596,Z177,Z177⟩,⟨(R u93 (R u90 Z1287 90) 93),Z6362,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u45 Z2299 45),(R Z7388 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3073 u64 64)⟩,⟨⟨Z390,(R (R Z5095 u14 14) u78 78),Z390,Z390⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z6662 u104 104),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u113 Z2506 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3324⟩,⟨⟨(R Z904 u26 26),Z5402,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1819 107),(R (R Z6880 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2662,(R (R Z7852 u64 64) u128 128),Z2662,Z2662⟩,Z3651⟩,⟨⟨Z1100,(R (R Z6100 u64 64) u128 128),Z1100,Z1100⟩,⟨Z2056,Z7069,Z2056,Z2056⟩,Z2834,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z6114,Z1105,Z1105⟩,⟨(R u38 Z2062 38),(R (R Z7136 u64 64) u128 128),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R Z2839 u87 87)⟩,⟨⟨(R Z188 u76 76),Z4688,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 Z1337 90),Z6384,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2307 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5100 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u93 (R u90 Z1550 90) 93),Z6676,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u113 Z2511 113),(R Z7618 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩,⟨⟨(R u90 Z920 90),Z5411,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1840,(R Z6895 u104 104),Z1840,Z1840⟩,Z2667,Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4131 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,Z6160,Z1138,Z1138⟩,⟨Z2178,Z7261,Z2178,Z2178⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨(R u65 Z239 65),(R (R Z4764 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1355 90),Z6514,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 Z2324 109),(R Z7447 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R Z5164 u14 14) u78 78),(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨(R u27 Z1591 27),Z6727,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2529 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3463⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5843,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1883,(R Z6930 u16 16),Z1883,Z1883⟩,(R u49 Z2688 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4171 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),Z6222,(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u107 Z2232 107),(R Z7315 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2978⟩,⟨⟨Z309,Z4866,Z309,Z309⟩,⟨(R u27 (R u12 Z1421 12) 27),(R Z6578 u104 104),(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7492,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R (R Z5187 u14 14) u78 78),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R (R Z1673 u88 88) u128 128),Z6788,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u49 Z2576 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3548⟩,⟨⟨Z1013,Z5990,Z1013,Z1013⟩,⟨(R u38 Z1962 38),Z6969,(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2762,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4188 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1214 24),(R Z6326 u104 104),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7364 u16 16) u104 104),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨Z353,(R (R Z5078 u14 14) u78 78),Z353,Z353⟩,⟨(R u93 Z1506 93),Z6634,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R Z2484 u128 128),(R Z7552 u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3237⟩,⟨⟨(R Z827 u78 78),Z5281,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1777,Z6851,Z1777,Z1777⟩,⟨Z2645,(R Z7835 u104 104),Z2645,Z2645⟩,Z3613⟩,⟨⟨(R Z1041 u88 88),(R Z6040 u16 16),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2041,(R (R (R Z7026 u64 64) u104 104) u128 128),Z2041,Z2041⟩,(R u23 Z2797 23),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1109 24),Z6128,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2066,(R Z7160 u104 104),Z2066,Z2066⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z192 u76 76),Z4712,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u90 Z1342 90),Z6394,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2311 45),Z7401,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3093⟩,⟨⟨Z455,(R (R Z5151 u14 14) u78 78),Z455,Z455⟩,⟨(R u90 Z1558 90),(R (R Z6688 u64 64) u128 128),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2516 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3378⟩,⟨⟨(R u90 Z924 90),Z5489,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1849,Z6902,Z1849,Z1849⟩,Z2671,Z3680⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4152 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R Z6170 u16 16),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2204,(R Z7294 u16 16),Z2204,Z2204⟩,(R u113 Z2928 113)⟩,⟨⟨(R u38 Z266 38),Z4768,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u90 Z1359 90),Z6534,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 Z2328 109),Z7456,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R Z5175 u14 14) u78 78),(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨Z1608,(R Z6765 u16 16),Z1608,Z1608⟩,⟨(R u113 Z2549 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩,⟨⟨Z993,Z5957,Z993,Z993⟩,⟨Z1887,Z6937,Z1887,Z1887⟩,(R u113 Z2714 113),Z3756⟩⟩,⟨⟨⟨Z88,(R (R Z4175 u14 14) u78 78),Z88,Z88⟩,⟨(R u23 Z1167 23),(R Z6244 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2236 107),(R Z7321 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2984⟩,⟨⟨Z328,(R (R Z5057 u14 14) u78 78),Z328,Z328⟩,⟨Z1431,Z6594,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7524,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3202⟩,⟨⟨Z758,(R (R Z5191 u14 14) u78 78),Z758,Z758⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6801,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2588 49),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3560⟩,⟨⟨Z1023,(R Z6006 u104 104),Z1023,Z1023⟩,⟨(R u38 Z1967 38),Z6999,(R u38 Z1967 38),(R u38 Z1967 38)⟩,Z2773,Z3823⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4280,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u24 Z1219 24),Z6338,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u107 Z2269 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u24 Z365 24),(R (R Z5083 u14 14) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1515 93),Z6646,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u49 Z2491 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5373,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,(R Z6863 u104 104),Z1781,Z1781⟩,⟨Z2650,(R (R (R Z7841 u64 64) u104 104) u128 128),Z2650,Z2650⟩,Z3618⟩,⟨⟨(R u93 Z1077 93),Z6066,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2047 u104 104),(R (R Z7033 u64 64) u128 128),(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2815,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z6138,Z1113,Z1113⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u24 Z2856 24)⟩,⟨⟨(R u1 Z200 1),(R (R Z4751 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1346 90),Z6440,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 Z2315 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5155 u14 14) u78 78),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6696,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2520 113),Z7728,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3432⟩,⟨⟨Z936,Z5770,Z936,Z936⟩,⟨Z1856,(R (R Z6916 u64 64) u128 128),Z1856,Z1856⟩,Z2675,Z3688⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4161 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u23 Z1149 23) 24),Z6190,(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u43 Z2213 43),(R Z7302 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2949⟩,⟨⟨(R Z294 u78 78),Z4783,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 (R Z1381 u11 11) 27),Z6550,(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨(R u45 Z2332 45),Z7463,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z5179 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u24 Z1627 24),(R (R Z6773 u16 16) u104 104),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u113 Z2553 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩,⟨⟨Z999,(R Z5966 u16 16),Z999,Z999⟩,⟨(R u45 (R u38 Z1898 38) 45),Z6944,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,(R u113 Z2725 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4179 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u107 Z2241 107),(R (R Z7326 u16 16) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2989⟩,⟨⟨Z341,(R (R Z5066 u14 14) u78 78),Z341,Z341⟩,⟨(R u90 Z1452 90),Z6602,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2435,(R (R Z7530 u64 64) u128 128),Z2435,Z2435⟩,(R Z3208 u128 128)⟩,⟨⟨Z776,Z5203,Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6812 u104 104),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2605 113),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩,⟨⟨Z1030,Z6018,Z1030,Z1030⟩,⟨Z2006,Z7005,Z2006,Z2006⟩,Z2782,Z3829⟩⟩,⟨⟨⟨Z164,Z4576,Z164,Z164⟩,⟨Z1254,(R (R Z6348 u64 64) u128 128),Z1254,Z1254⟩,⟨(R u107 Z2274 107),(R (R Z7384 u16 16) u104 104),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3052⟩,⟨⟨Z380,(R (R Z5087 u14 14) u78 78),Z380,Z380⟩,⟨Z1519,(R Z6655 u104 104),Z1519,Z1519⟩,⟨(R u49 Z2500 49),Z7600,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5399,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1807,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1807,Z1807⟩,⟨Z2659,(R (R Z7847 u64 64) u128 128),Z2659,Z2659⟩,Z3639⟩,⟨⟨(R u24 Z1097 24),Z6092,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u38 Z2052 38),(R (R Z7062 u16 16) u104 104),(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2821,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4126 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R Z6148 u104 104),Z1127,Z1127⟩,⟨Z2155,(R Z7183 u16 16),Z2155,Z2155⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R u65 Z227 65),(R (R Z4759 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1350 90),Z6494,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2320 109),Z7419,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3105⟩,⟨⟨(R u107 Z551 107),(R (R Z5160 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u23 Z1581 23),(R (R Z6708 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2524 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5797,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1863,(R Z6923 u16 16),Z1863,Z1863⟩,Z2679,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4166 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z6206,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u107 Z2227 107),(R Z7307 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4796,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1413,(R (R Z6566 u64 64) u128 128),Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3176⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5183 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1654,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1654,Z1654⟩,⟨(R u113 Z2557 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩,⟨⟨Z1005,Z5974,Z1005,Z1005⟩,⟨(R u38 Z1950 38),Z6956,(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2749,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4184 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z6310,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u43 Z2245 43),(R Z7357 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2993⟩,⟨⟨(R Z349 u87 87),(R (R Z5070 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1493 93),Z6622,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7544,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z823,Z5273,Z823,Z823⟩,⟨Z1755,Z6843,Z1755,Z1755⟩,⟨(R u113 Z2616 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3598⟩,⟨⟨(R Z1037 u88 88),(R (R Z6028 u64 64) u128 128),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2020,Z7018,Z2020,Z2020⟩,(R Z2786 u102 102),Z3848⟩⟩,⟨⟨⟨Z179,Z4600,Z179,Z179⟩,⟨(R u93 Z1299 93),Z6366,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2300 45),(R Z7389 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z400 u88 88),(R (R Z5096 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u29 29),(R Z6664 u104 104),(R (R (R Z1544 u14 14) u26 26) u29 29),(R (R (R Z1544 u14 14) u26 26) u29 29)⟩,⟨(R u113 Z2507 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R Z905 u26 26),Z5405,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 Z1827 107),(R (R Z6882 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2663,Z3652⟩,⟨⟨Z1101,Z6102,Z1101,Z1101⟩,⟨Z2057,(R (R Z7081 u64 64) u128 128),Z2057,Z2057⟩,(R Z2835 u87 87),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3978 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1106 24),Z6116,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u38 Z2063 38),(R (R Z7144 u64 64) u128 128),(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2840⟩,⟨⟨(R Z189 u76 76),Z4692,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u90 Z1338 90),Z6386,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 Z2308 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3080⟩,⟨⟨(R u1 Z414 1),(R (R Z5101 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 (R u90 Z1552 90) 93),Z6678,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3357⟩,⟨⟨Z921,Z5413,Z921,Z921⟩,⟨Z1841,Z6898,Z1841,Z1841⟩,Z2668,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4132 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z6162,Z1139,Z1139⟩,⟨Z2201,(R (R Z7264 u64 64) u128 128),Z2201,Z2201⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨Z244,(R (R Z4765 u14 14) u78 78),Z244,Z244⟩,⟨(R u90 Z1356 90),Z6518,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 Z2325 109),Z7448,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R Z5172 u14 14) u78 78),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u23 Z1592 23),(R Z6732 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2530 49),(R (R Z7765 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3464⟩,⟨⟨Z989,Z5854,Z989,Z989⟩,⟨(R Z1884 u104 104),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z1884 u104 104),(R Z1884 u104 104)⟩,(R u113 Z2708 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4172 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),Z6226,(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R u107 Z2233 107),(R Z7316 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u23 Z310 23),Z4869,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 Z1422 27),Z6582,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7499,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z750 u11 11),(R (R Z5188 u14 14) u78 78),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z6792 u64 64) u128 128),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2578 49),(R Z7797 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3553⟩,⟨⟨Z1017,Z5994,Z1017,Z1017⟩,⟨(R u38 Z1964 38),(R (R Z6970 u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,Z2764,Z3800⟩⟩,⟨⟨⟨Z139,Z4220,Z139,Z139⟩,⟨(R u24 Z1215 24),Z6330,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u43 Z2250 43),(R Z7365 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u24 Z356 24),(R (R Z5079 u14 14) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1507 93),Z6638,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R (R Z7556 u64 64) u104 104) u128 128),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3255⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5293,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R Z1778 u102 102),(R (R Z6855 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2646,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2646,Z2646⟩,Z3614⟩,⟨⟨Z1042,Z6042,Z1042,Z1042⟩,⟨(R Z2043 u104 104),Z7027,(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u23 Z2802 23),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1110 24),Z6130,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2067,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2067,Z2067⟩,(R u24 Z2847 24)⟩,⟨⟨(R Z193 u76 76),Z4720,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u90 Z1343 90),(R (R Z6398 u64 64) u128 128),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2312 45),Z7402,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3094⟩,⟨⟨Z459,(R (R Z5152 u14 14) u78 78),Z459,Z459⟩,⟨Z1560,Z6690,Z1560,Z1560⟩,⟨(R u113 Z2517 113),Z7630,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3412⟩,⟨⟨(R u90 Z926 90),Z5494,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1850,Z6904,Z1850,Z1850⟩,Z2672,Z3682⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4153 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z6174,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2205,(R Z7298 u16 16),Z2205,Z2205⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z268 u14 14),Z4769,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u27 Z1362 27),Z6538,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2329,Z7457,Z2329,Z2329⟩,(R u109 Z3143 109)⟩,⟨⟨Z618,(R (R Z5176 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1614 93),(R Z6766 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2550 113),(R Z7776 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩,⟨⟨(R u24 Z994 24),Z5958,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1888 u104 104),Z6939,(R Z1888 u104 104),(R Z1888 u104 104)⟩,(R u113 Z2718 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4176 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R Z6258 u16 16),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u107 Z2238 107),(R Z7322 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z330,(R (R Z5058 u14 14) u78 78),Z330,Z330⟩,⟨(R u12 Z1432 12),(R (R Z6597 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7525 u104 104),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z772,(R (R Z5192 u14 14) u78 78),Z772,Z772⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6805 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3561⟩,⟨⟨Z1024,Z6010,Z1024,Z1024⟩,⟨(R u38 Z1968 38),(R (R Z7000 u64 64) u128 128),(R u38 Z1968 38),(R u38 Z1968 38)⟩,Z2775,Z3826⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4296,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 Z1220 24),Z6340,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u107 Z2270 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z366,(R (R Z5084 u14 14) u78 78),Z366,Z366⟩,⟨(R u93 Z1516 93),(R (R Z6650 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u49 Z2492 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5379,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1782 u102 102),Z6865,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2651,(R (R (R Z7842 u64 64) u104 104) u128 128),Z2651,Z2651⟩,Z3619⟩,⟨⟨(R Z1091 u87 87),Z6074,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2048,(R (R Z7035 u64 64) u128 128),Z2048,Z2048⟩,Z2816,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4121 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z6140,Z1114,Z1114⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7174 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u24 Z2859 24)⟩,⟨⟨(R u65 Z221 65),(R (R Z4752 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1347 90),Z6444,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 Z2316 109),Z7414,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3102⟩,⟨⟨(R u90 Z495 90),(R (R Z5156 u14 14) u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u27 Z1578 27),(R (R Z6698 u64 64) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2521 113),Z7737,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3433⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5777,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1858,(R Z6917 u16 16),Z1858,Z1858⟩,Z2676,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4162 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z6194,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u43 Z2222 43),(R Z7303 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2957⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4789,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u27 (R Z1383 u11 11) 27),Z6554,(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7467 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z5180 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u24 Z1630 24),(R Z6774 u16 16),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u113 Z2554 113),(R Z7782 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3496⟩,⟨⟨(R u24 Z1000 24),(R Z5968 u16 16),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1930 109),(R (R Z6945 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2726 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4180 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨Z2242,(R Z7327 u16 16),Z2242,Z2242⟩,(R u90 Z2990 90)⟩,⟨⟨Z344,(R (R Z5067 u14 14) u78 78),Z344,Z344⟩,⟨(R u90 Z1454 90),(R Z6606 u104 104),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R Z2456 u64 64),Z7532,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3209⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨Z1731,Z6813,Z1731,Z1731⟩,⟨(R u113 Z2612 113),Z7823,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3577⟩,⟨⟨Z1031,Z6020,Z1031,Z1031⟩,⟨Z2015,Z7007,Z2015,Z2015⟩,(R Z2783 u102 102),Z3830⟩⟩,⟨⟨⟨Z173,Z4584,Z173,Z173⟩,⟨(R (R Z1279 u26 26) u29 29),Z6352,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2276 107),(R (R Z7386 u16 16) u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3061⟩,⟨⟨Z381,(R (R Z5092 u14 14) u78 78),Z381,Z381⟩,⟨Z1534,(R Z6658 u104 104),Z1534,Z1534⟩,⟨(R u49 Z2502 49),Z7601,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5400,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),Z6874,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2660,(R (R Z7848 u64 64) u128 128),Z2660,Z2660⟩,Z3641⟩,⟨⟨(R u24 Z1098 24),Z6094,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u38 Z2053 38),(R Z7065 u16 16),(R u38 Z2053 38),(R u38 Z2053 38)⟩,Z2827,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4128 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,Z6152,Z1128,Z1128⟩,⟨Z2175,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2175,Z2175⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z4761 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1351 90),Z6498,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2321 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z556 107),(R (R Z5161 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R (R Z6710 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u49 Z2525 49),(R Z7755 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3439⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z5798,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1867,(R Z6925 u16 16),Z1867,Z1867⟩,Z2680,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4168 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z6214,(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u107 Z2228 107),(R Z7309 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4798,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1418 27),(R (R Z6568 u64 64) u128 128),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2358 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z724,(R (R Z5184 u14 14) u78 78),Z724,Z724⟩,⟨Z1657,Z6779,Z1657,Z1657⟩,⟨(R u113 Z2558 113),Z7792,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3522⟩,⟨⟨(R u24 Z1006 24),Z5976,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u38 Z1955 38),Z6962,(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R u38 Z2750 38),Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4185 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z6314,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7359 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2999⟩,⟨⟨(R Z350 u87 87),(R (R Z5071 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1494 93),(R (R Z6626 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2474,(R (R Z7545 u64 64) u128 128),Z2474,Z2474⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5274,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1771,(R (R Z6847 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2617 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3601⟩,⟨⟨(R Z1038 u88 88),Z6032,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2021,(R (R Z7021 u64 64) u128 128),Z2021,Z2021⟩,Z2787,Z3854⟩⟩,⟨⟨⟨Z180,Z4616,Z180,Z180⟩,⟨(R u90 Z1334 90),Z6370,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u45 Z2301 45),(R Z7390 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5097 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z6666 u104 104),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u113 Z2508 113),(R Z7612 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3326⟩,⟨⟨Z906,Z5406,Z906,Z906⟩,⟨(R u107 Z1828 107),(R (R Z6883 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2664,Z3653⟩,⟨⟨Z1102,(R Z6106 u16 16),Z1102,Z1102⟩,⟨Z2058,Z7098,Z2058,Z2058⟩,(R Z2836 u87 87),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28437 ok28437)

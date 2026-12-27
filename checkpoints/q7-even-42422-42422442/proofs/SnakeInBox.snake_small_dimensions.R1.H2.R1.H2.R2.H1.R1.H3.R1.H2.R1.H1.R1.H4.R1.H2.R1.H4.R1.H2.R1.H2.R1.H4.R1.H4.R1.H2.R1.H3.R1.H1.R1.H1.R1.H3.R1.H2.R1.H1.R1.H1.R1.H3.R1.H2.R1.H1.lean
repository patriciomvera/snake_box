import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s26887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 1135020364117164060) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 101166210285606) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722499121)) (node (node (lf 900799099506311300) (lf 136352529055856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477585) (lf 9150593972437638709312) (lf 4362477585) (lf 4362477585)) (node (lf 2023641) (lf 15973466222) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 44533509398537) (lf 14227767324) (lf 44533509398537) (lf 44533509398537)) (node (lf 1405189058262908968) (lf 765699906978791436) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 1826975) (lf 3440925)) (node (node (lf 105014166282383) (lf 13825343566) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670170696942895236) (lf 127553281785876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642281) (lf 3424599))) (node (node (node (lf 1335443) (lf 14228414548) (lf 1335443) (lf 1335443)) (node (lf 94569476931722) (lf 7379472335485979164702) (lf 94569476931722) (lf 94569476931722)) (node (lf 7583965201) (lf 1062952877561839658) (lf 7583965201) (lf 7583965201)) (lf 68727597867109)) (node (node (lf 1155085) (lf 139647641436176) (lf 1155085) (lf 1155085)) (node (lf 11289920813158002606098) (lf 1135020364117442638) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 14564368585) (lf 14020088513050675347548)) (node (node (lf 936828446616682632) (lf 138549069316126) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1414197356559417370) (lf 9002776796880513089548) (lf 1414197356559417370) (lf 1414197356559417370)) (lf 1892581) (lf 3391789)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 11409817642) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150634525732254580904) (lf 3211625))) (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 9371900839435329765406) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 942163) (lf 127555966140464) (lf 942163) (lf 942163)) (lf 9298276040563618513108)) (node (node (lf 1171471) (lf 9371657637358869921808) (lf 1171471) (lf 1171471)) (node (lf 16443220133) (lf 1310803) (lf 16443220133) (lf 16443220133)) (lf 2056413) (lf 14093884496544902529118)) (node (node (lf 116558232961156) (lf 116559775957036) (lf 116558232961156) (lf 116558232961156)) (node (lf 139650796011678) (lf 12751831052) (lf 139650796011678) (lf 139650796011678)) (lf 7047258181) (lf 3522875)) (node (node (lf 8412490009117514285188) (lf 1134999473395925020) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443753096) (lf 747687701318516772) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 13356032135) (lf 1008898686447255592) (lf 13356032135) (lf 13356032135)) (node (lf 3288653839) (lf 9372062976718496792620) (lf 3288653839) (lf 3288653839)) (node (lf 9002984002601856041108) (lf 12617973816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528306077753)) (node (node (lf 113810124955783) (lf 9298059812248247402512) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642841239) (lf 6125057697579801018376) (lf 105015642841239) (lf 105015642841239)) (lf 8389369941) (lf 3227913)) (node (node (lf 10671579283) (lf 113262583201856) (lf 10671579283) (lf 10671579283)) (node (lf 106115624272032) (lf 828740400520232974) (lf 106115624272032) (lf 106115624272032)) (lf 1892455) (lf 3391821)) (node (node (lf 22542605918217) (lf 1008911876090232860) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285802479628) (lf 101166076067876) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 7584211023) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 12214255651) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 1135023662652096540) (lf 101716168335497) (lf 101716168335497)) (node (lf 7583965263) (lf 8560226090190170095654) (lf 7583965263) (lf 7583965263)) (lf 111225344864161882050265136)) (node (node (lf 1006739467) (lf 86871082516496) (lf 1006739467) (lf 1006739467)) (node (lf 26941055115281) (lf 1144019866925006912) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023647) (lf 127556503011396) (lf 2023647) (lf 2023647)) (lf 1007731)) (node (node (lf 79724190736521) (lf 16912449564) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719529) (lf 10738565132) (lf 106115288719529) (lf 106115288719529)) (lf 1585320401457348696) (lf 3359007)) (node (node (lf 8191210140627843104910) (lf 123159530176596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302181895) (lf 11141382182) (lf 5302181895) (lf 5302181895)) (lf 108807751488355205487591464) (lf 3490139))) (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (node (lf 128654337392778) (lf 7379562407478526738462) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192721) (lf 7674728333653995716650) (lf 62128917192721) (lf 62128917192721)) (lf 139104933028083)) (node (node (lf 3020038157) (lf 819734300642738192) (lf 3020038157) (lf 3020038157)) (node (lf 12685090995) (lf 1135023662652325972) (lf 12685090995) (lf 12685090995)) (lf 16711885001) (lf 139104664527037)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (node (lf 139101174472877) (lf 104463000272908) (lf 139101174472877) (lf 139101174472877)) (lf 1876131) (lf 3211569)) (node (node (lf 1368227) (lf 774706000279355420) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 1044936279357980728) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235) (lf 3285391))) (node (node (node (lf 13221666949) (lf 100066497314844) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 7379562412976084877352) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 114361960628272) (lf 1990867) (lf 1990867)) (lf 8523800631)) (node (node (lf 2080497675) (lf 6715389541134645952528) (lf 2080497675) (lf 2080497675)) (node (lf 1098981675520901284) (lf 116011631607876) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 2056403) (lf 1148555359906676926)) (node (node (lf 3691241495) (lf 138550008840236) (lf 3691241495) (lf 3691241495)) (node (lf 21475369016) (lf 127552744914956) (lf 21475369016) (lf 21475369016)) (lf 7315693605) (lf 3440961)) (node (node (lf 6912663591) (lf 954857684640038940) (lf 6912663591) (lf 6912663591)) (node (lf 13893197963) (lf 91270471270436) (lf 13893197963) (lf 13893197963)) (lf 139104127590573) (lf 3539321))) (node (node (node (lf 79791760605864921497911300) (lf 954873085252239432) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449436199) (lf 900825486107148352) (lf 7449436199) (lf 7449436199)) (node (lf 974937) (lf 936856487249707076) (lf 974937) (lf 974937)) (lf 13872496543862660726840)) (node (node (lf 927828394321764486) (lf 1134986279256981520) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7010591510958326464662) (lf 747672308155727880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369885) (lf 3244301)) (node (node (lf 10478164980977407000588) (lf 136352327729216) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 7674674275065304383502) (lf 1614019) (lf 1614019)) (lf 16577798375) (lf 3359055)) (node (node (lf 57727649128487) (lf 1144019866924613660) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465414) (lf 1062953976670814244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 12885426211) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 1135030259721961500) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 104465013538858) (lf 62128917192783) (lf 62128917192783)) (lf 7852679219)) (node (node (lf 10403029131) (lf 105562780467216) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672337) (lf 9371873840927309676616) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777753) (lf 8781695128555888640080) (lf 1777753) (lf 1777753)) (lf 16980599019)) (node (node (lf 114908697059465) (lf 100066161770526) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711688377) (lf 855774098549407756) (lf 16711688377) (lf 16711688377)) (lf 1013431976714764496) (lf 3490079)) (node (node (lf 123705863954577) (lf 139652204838996) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503843527) (lf 103365502828586) (lf 15503843527) (lf 15503843527)) (lf 128108608430249) (lf 3440993))) (node (node (node (lf 2483134469) (lf 16644333688) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416811) (lf 864777997390446622) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085524113) (lf 1071954575231434800) (lf 123709085524113) (lf 123709085524113)) (lf 139104933028069)) (node (node (lf 95117487743115) (lf 79172353622032) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443220147) (lf 1144037459111051360) (lf 16443220147) (lf 16443220147)) (lf 1007699) (lf 1139548161054572732)) (node (node (lf 7748434236364146507923) (lf 11275206696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 101164465455116) (lf 140200686117047) (lf 140200686117047)) (lf 1892515) (lf 3359031)) (node (node (lf 88255274378863047984037892) (lf 954849988058529820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 1556640) (lf 114912455598217) (lf 114912455598217)) (lf 16846282987) (lf 3482023))) (node (node (node (lf 1006706695) (lf 116561319460892) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674276) (lf 1008898683024703528) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 13153894448) (lf 64327135043605) (lf 64327135043605)) (lf 16712130743)) (node (node (lf 43432789794823) (lf 9371720687753653223440) (lf 43432789794823) (lf 43432789794823)) (node (lf 1499191) (lf 1728700) (lf 1499191) (lf 1499191)) (lf 2056347) (lf 3260675)) (node (node (lf 10671546503) (lf 113261912113206) (lf 10671546503) (lf 10671546503)) (node (lf 106115691421881) (lf 765699907113009166) (lf 106115691421881) (lf 106115691421881)) (lf 15638241477) (lf 3547567)) (node (node (lf 819747502366670982) (lf 864791188308672540) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5033730061) (lf 8707628904894762926116) (lf 5033730061) (lf 5033730061)) (lf 138554371817644) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 1135017070347386952) (lf 92918464454791) (lf 92918464454791)) (node (lf 1360147563424301070) (lf 927847083871420480) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 679959) (lf 1044949475376562256) (lf 679959) (lf 679959)) (lf 136905641238745)) (node (node (lf 26939175854093) (lf 9372080975723843518480) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651826838) (lf 9127198728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 138553499295956) (lf 3522833)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (node (lf 5704851525) (lf 12617629710) (lf 5704851525) (lf 5704851525)) (lf 16040911047) (lf 3490127)) (node (node (lf 31339370061861) (lf 109958679560220) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644899552838074382) (lf 8781415882289246978086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139654017630414) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468488) (lf 139646433361948) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7583965257) (lf 8781451913285289263146) (lf 7583965257) (lf 7583965257)) (lf 9224480056519836713138)) (node (node (lf 13624270987) (lf 123154966773776) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 9372081006510169096264) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288969) (lf 130857453863016) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347548)) (node (node (lf 114909770817677) (lf 116558836432926) (lf 114909770817677) (lf 114909770817677)) (node (lf 172626681348122) (lf 846770197829599244) (lf 172626681348122) (lf 172626681348122)) (lf 1013431976446263456) (lf 3309861)) (node (node (lf 123156108132496) (lf 139653010145376) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874309) (lf 1044928582776586282) (lf 57729796874309) (lf 57729796874309)) (lf 136904835670185) (lf 3539297))) (node (node (node (lf 9463472261) (lf 16912449603) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 900806794409476126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 12348489776) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712114389)) (node (node (lf 774698310208405636) (lf 6346391609265000529936) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443220153) (lf 116011094310920) (lf 16443220153) (lf 16443220153)) (lf 104576584825608356753915930) (lf 2089087)) (node (node (lf 1243008891726479364) (lf 100067101294636) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 139650863194294) (lf 12617613324) (lf 139650863194294) (lf 139650863194294)) (lf 1990851) (lf 3277113)) (node (node (lf 11342749829) (lf 1134993975837704220) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769540) (lf 13959954512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15772246187) (lf 3309941))) (node (node (node (lf 11208302727) (lf 139651063988252) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 927836088755142700) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470204565) (lf 15838576688) (lf 134704470204565) (lf 134704470204565)) (lf 17114783927)) (node (node (lf 87420906365063) (lf 8265006115321614434320) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015777091735) (lf 15838576723) (lf 105015777091735) (lf 105015777091735)) (lf 794717) (lf 3350935)) (node (node (lf 2080612379) (lf 136351656640566) (lf 2080612379) (lf 2080612379)) (node (lf 869299194305118368) (lf 8781397854696597929998) (lf 869299194305118368) (lf 869299194305118368)) (lf 15906676901) (lf 3424585)) (node (node (lf 1035927981061849222) (lf 1135007169977434140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315529741) (lf 936838887815643172) (lf 7315529741) (lf 7315529741)) (lf 62129856929871) (lf 3506557))) (node (node (node (lf 110510650499205) (lf 1117009268907638868) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703085) (lf 954868681635692608) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038938879508502) (lf 15839232108) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1121531563521802424)) (node (node (lf 44533509398543) (lf 12214255644) (lf 44533509398543) (lf 44533509398543)) (node (lf 66524816023607) (lf 1044938476770623496) (lf 66524816023607) (lf 66524816023607)) (lf 778271) (lf 3293461)) (node (node (lf 1288081172555022350) (lf 138551887888456) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 117111478853765) (lf 765699907515662356) (lf 117111478853765) (lf 117111478853765)) (lf 1908841) (lf 3424597)) (node (node (lf 57728185999397) (lf 954876376337989660) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 1044926379994775590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856913457) (lf 1135014318145765392))))) (node (node (node (node (node (lf 90119) (lf 13087604776) (lf 90119) (lf 90119)) (node (lf 101716168335525) (lf 1144027563506122780) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712209) (lf 1071960076548161574) (lf 1712209) (lf 1712209)) (lf 62129454063665)) (node (node (lf 900812294115631238) (lf 1135043458626453624) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583834161) (lf 9298167925027583557696) (lf 7583834161) (lf 7583834161)) (node (lf 1777815) (lf 8560226106682844512324) (lf 1777815) (lf 1777815)) (lf 8523849851)) (node (node (lf 10035389090457605750796) (lf 15033171996) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953526455) (lf 87970325856268) (lf 12953526455) (lf 12953526455)) (lf 1843297) (lf 3473693)) (node (node (lf 105014032031887) (lf 136353267253326) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026937276495052932) (lf 765702107344224292) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129453998121) (lf 3359067))) (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (node (lf 128654404575394) (lf 774706004842872862) (lf 128654404575394) (lf 128654404575394)) (node (lf 62128917192777) (lf 12617859114) (lf 62128917192777) (lf 62128917192777)) (lf 68727597867093)) (node (node (lf 1946263563) (lf 711647907975233552) (lf 1946263563) (lf 1946263563)) (node (lf 12282388627) (lf 1008922872280514644) (lf 12282388627) (lf 12282388627)) (lf 16711885013) (lf 1711436585663037532)) (node (node (lf 936836693155233932) (lf 139648580960286) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1414197356559417370) (lf 93467883945996) (lf 1414197356559417370) (lf 1414197356559417370)) (lf 1925349) (lf 3506477)) (node (node (lf 352291) (lf 139654620758136) (lf 352291) (lf 352291)) (node (lf 99135754527523827993837576) (lf 12617777200) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1117020816129196200) (lf 3228009))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1008893185466564638) (lf 95119232770189) (lf 95119232770189)) (node (lf 679955) (lf 129754989428784) (lf 679955) (lf 679955)) (lf 2023543)) (node (node (lf 2080514063) (lf 7084306408210998558736) (lf 2080514063) (lf 2080514063)) (node (lf 16443220117) (lf 1728672) (lf 16443220117) (lf 16443220117)) (lf 1810587) (lf 140204578824383)) (node (node (lf 1237015) (lf 123156845821996) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 107761535320076) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 3350935)) (node (node (lf 1368103) (lf 819749693805658140) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 6789149506826970382372) (lf 1663051) (lf 1663051)) (lf 7584194605) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 94568939651116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449485351) (lf 8265006136212335362102) (lf 7449485351) (lf 7449485351)) (node (lf 9003002017000365523092) (lf 114361557975096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543863466164312)) (node (node (lf 711647915559436422) (lf 9371846788543219826704) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802505322675) (lf 738665108900970504) (lf 135802505322675) (lf 135802505322675)) (lf 6241820701) (lf 3293449)) (node (node (lf 10671579275) (lf 116561118134336) (lf 10671579275) (lf 10671579275)) (node (lf 106115490054304) (lf 103363622862862) (lf 106115490054304) (lf 106115490054304)) (lf 7449944167) (lf 3440973)) (node (node (lf 57727112241189) (lf 105560632983580) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285399777292) (lf 1044938478649671716) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 8523735119) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 12215148598) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 1144030862041055260) (lf 128105521160359) (lf 128105521160359)) (node (lf 5436465169) (lf 8781587019075087368230) (lf 5436465169) (lf 5436465169)) (lf 13577312605488510795824)) (node (node (lf 2885787659) (lf 92368640737296) (lf 2885787659) (lf 2885787659)) (node (lf 62125695672361) (lf 9298276011418640646208) (lf 62125695672361) (lf 62125695672361)) (node (lf 1630359) (lf 129755526299716) (lf 1630359) (lf 1630359)) (lf 1007723)) (node (node (lf 88520417992845) (lf 17046683676) (lf 88520417992845) (lf 88520417992845)) (node (lf 136902151184567) (lf 6272631652368769122316) (lf 136902151184567) (lf 136902151184567)) (lf 1585320401457348688) (lf 3408159)) (node (node (lf 8191210140627843072142) (lf 14227996756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6912794631) (lf 93469226172458) (lf 6912794631) (lf 6912794631)) (lf 108807751488355205353373736) (lf 3318163))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 7600923336363444011038) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 8781587021274110623786) (lf 123709085573321) (lf 123709085573321)) (lf 16712114419)) (node (node (lf 1946263557) (lf 864770297587531792) (lf 1946263557) (lf 1946263557)) (node (lf 12416606373) (lf 1144030862041284692) (lf 12416606373) (lf 12416606373)) (lf 761931) (lf 139104127525053)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (node (lf 16980091053) (lf 1062926485121531916) (lf 16980091053) (lf 16980091053)) (lf 1925351) (lf 3244337)) (node (node (lf 1400995) (lf 864777994168942620) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 127555966599272) (lf 110514274869385) (lf 110514274869385)) (lf 16846266603) (lf 3375473))) (node (node (node (lf 13221798021) (lf 107214597963804) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 7600923341861002149928) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 129755123646512) (lf 1728659) (lf 1728659)) (lf 16712130803)) (node (node (lf 43432789794827) (lf 774698308261478416) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098981675520901268) (lf 127555966140499) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 1728667) (lf 1148553160883421374)) (node (node (lf 3691175943) (lf 139649520484396) (lf 3691175943) (lf 3691175943)) (node (lf 21475369008) (lf 129751768203276) (lf 21475369008) (lf 21475369008)) (lf 6778560549) (lf 3473729)) (node (node (lf 88859811120682653817520134) (lf 94565516541980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 765702099828031524) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 138554371817700) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 1008916280780783688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449436175) (lf 9150485886046581620800) (lf 7449436175) (lf 7449436175)) (node (lf 729111) (lf 1044942878306795588) (lf 729111) (lf 729111)) (lf 13872496542763149099064)) (node (node (lf 927828394254614662) (lf 1143993478645940240) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076653869361651925158) (lf 8560036922513145774088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305045) (lf 3293453)) (node (node (lf 1279072873654468628) (lf 138551351017536) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630403) (lf 8560117990604973473806) (lf 1630403) (lf 1630403)) (lf 15638257863) (lf 3408207)) (node (node (lf 31338833174537) (lf 927851479636181020) (lf 31338833174537) (lf 31338833174537)) (node (lf 100948774286038799349235726) (lf 8560226089090658467876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139654017663206) (lf 9663963152)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 128105521160329) (lf 1144037459110920220) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 1062942977795948586) (lf 53331750412305) (lf 53331750412305)) (lf 16443662515)) (node (node (lf 11476770955) (lf 109960827043856) (lf 11476770955) (lf 11476770955)) (node (lf 35737416572945) (lf 954873079682203720) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288981) (lf 127557308317776) (lf 6510288981) (lf 6510288981)) (lf 17114816755)) (node (node (lf 114909770817679) (lf 105563719991326) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711622825) (lf 8707601870102859120652) (lf 16711622825) (lf 16711622825)) (lf 8302034753247350751392) (lf 3522847)) (node (node (lf 123708011454623) (lf 15033303136) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893165191) (lf 104465014456362) (lf 13893165191) (lf 13893165191)) (lf 136904835899593) (lf 3473761))) (node (node (node (lf 4630618117) (lf 16644595832) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 9150449838557864919070) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751240) (lf 936849882931986480) (lf 123159329751240) (lf 123159329751240)) (lf 139104933028053)) (node (node (lf 95117487743109) (lf 1116971880478375952) (lf 95117487743109) (lf 95117487743109)) (node (lf 12013838485) (lf 9372081019704308629600) (lf 12013838485) (lf 12013838485)) (lf 1007691) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (node (lf 140200686117023) (lf 882808890453426188) (lf 140200686117023) (lf 140200686117023)) (lf 1990891) (lf 3424567)) (node (node (lf 10773348923200854310916) (lf 1008893184392282140) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107668906181) (lf 936856485370658884) (lf 128107668906181) (lf 128107668906181)) (lf 16040943819) (lf 3506545))) (node (node (node (lf 2617319431) (lf 123156241842204) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 9298167911833444024360) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 1044949469739221040) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783987)) (node (node (lf 5301854223) (lf 7084369458605781860368) (lf 5301854223) (lf 5301854223)) (node (lf 31339772796967) (lf 1827004) (lf 31339772796967) (lf 31339772796967)) (lf 9224371956932425629850) (lf 3285391)) (node (node (lf 12282224791) (lf 116560447045686) (lf 12282224791) (lf 12282224791)) (node (lf 106115691421857) (lf 1071944681774759950) (lf 106115691421857) (lf 106115691421857)) (lf 15638241445) (lf 3260741)) (node (node (lf 1035927981128999074) (lf 900819985864507420) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7315480589) (lf 828752495148138532) (lf 7315480589) (lf 7315480589)) (lf 1135037413930598572) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 1144024269602144328) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288703017) (lf 9150512907644345892928) (lf 3288703017) (lf 3288703017)) (node (lf 974919) (lf 1071971073140834384) (lf 974919) (lf 974919)) (lf 136904835801273)) (node (node (lf 44531361898509) (lf 10603446300) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 101164197019656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 794719) (lf 3424531)) (node (node (lf 10551960965571011592206) (lf 123158724870216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 6778691653) (lf 1071961174449176590) (lf 6778691653) (lf 6778691653)) (lf 16040911015) (lf 3539279)) (node (node (lf 26940786647049) (lf 1117002666804314140) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405666967755) (lf 828753594659766310) (lf 131405666967755) (lf 131405666967755)) (lf 1144045712696983758) (lf 107212047613968)))) (node (node (node (node (lf 1204363) (lf 13422362691) (lf 1204363) (lf 1204363)) (node (lf 1044936279962452104) (lf 1135043453861691420) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436416017) (lf 8560118005998136262698) (lf 5436416017) (lf 5436416017)) (lf 2007157)) (node (node (lf 11476885643) (lf 9664593936) (lf 11476885643) (lf 11476885643)) (node (lf 91882494649641645356941328) (lf 954876378217087054) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8120967257) (lf 134155988795496) (lf 8120967257) (lf 8120967257)) (lf 1711436586065756268)) (node (node (lf 114909770817673) (lf 123155906297886) (lf 114909770817673) (lf 114909770817673)) (node (lf 172631513251882) (lf 855777397084340236) (lf 172631513251882) (lf 172631513251882)) (lf 843877) (lf 3326245)) (node (node (lf 123158188531870) (lf 16643981424) (lf 123158188531870) (lf 123158188531870)) (node (lf 44535120437257) (lf 1062942981286101034) (lf 44535120437257) (lf 44535120437257)) (lf 1117020816129425608) (lf 3162467))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 9298059819944828796958) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159329702032) (lf 12752224304) (lf 123159329702032) (lf 123159329702032)) (lf 139104664461525)) (node (node (lf 94567664820362) (lf 7084261372214724771856) (lf 94567664820362) (lf 94567664820362)) (node (lf 12416491669) (lf 90170691575844) (lf 12416491669) (lf 12416491669)) (lf 1827037) (lf 1720444884832141406)) (node (node (lf 1243039678052057092) (lf 105564659515436) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1144019871287656606) (lf 882809989965053964) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 8929278100447367282850) (lf 3359035)) (node (node (lf 15369314469) (lf 1144001175226662940) (lf 15369314469) (lf 15369314469)) (node (lf 7969930299079227113608) (lf 15570567272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 3342709))) (node (node (node (lf 13355786375) (lf 774708756708950046) (lf 13355786375) (lf 13355786375)) (node (lf 3288686631) (lf 1008900882047959084) (lf 3288686631) (lf 3288686631)) (node (lf 9003002018649834406084) (lf 15972810800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577781943)) (node (node (lf 113809185431687) (lf 864770300809052176) (lf 113809185431687) (lf 113809185431687)) (node (lf 101717107859607) (lf 846754804398145544) (lf 101717107859607) (lf 101717107859607)) (lf 8389402717) (lf 3514795)) (node (node (lf 237595) (lf 138550679928886) (lf 237595) (lf 237595)) (node (lf 106115624304824) (lf 855777397218557966) (lf 106115624304824) (lf 106115624304824)) (lf 16443547845) (lf 3457353)) (node (node (lf 1384489) (lf 900825483422728220) (lf 1384489) (lf 1384489)) (node (lf 7315431437) (lf 1044925280483147812) (lf 7315431437) (lf 7315431437)) (lf 62129856897103) (lf 3539325))) (node (node (node (lf 110512261111941) (lf 1144030866671910996) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477609) (lf 9150539929242110165056) (lf 4362477609) (lf 4362477609)) (node (lf 1777875) (lf 15973449838) (lf 1777875) (lf 1777875)) (lf 9187586568371679461560)) (node (node (lf 26939175837705) (lf 12885426204) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136297) (lf 12617580552) (lf 66524279136297) (lf 66524279136297)) (lf 1843423) (lf 3326229)) (node (node (lf 88521357615247) (lf 139651399532616) (lf 88521357615247) (lf 88521357615247)) (node (lf 1026937276696404162) (lf 10738630676) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 66528037642343) (lf 3473749)) (node (node (lf 57727112224777) (lf 1008919572671741980) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191291231262545068174) (lf 1071947978161651750) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856716849) (lf 1335324))))) (node (node (node (node (node (lf 155655) (lf 11544059948) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 116555749425180) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465225) (lf 12617826342) (lf 5436465225) (lf 5436465225)) (lf 13577312605488510992464)) (node (node (lf 900812294115631236) (lf 1144052856904466556) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583703057) (lf 1116998268758130752) (lf 7583703057) (lf 7583703057)) (node (lf 1728711) (lf 8707800059272789360708) (lf 1728711) (lf 1728711)) (lf 1024123)) (node (node (lf 10035389090457605750792) (lf 917532) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12416639145) (lf 882793497290637324) (lf 12416639145) (lf 12416639145)) (lf 12986944728738600517712) (lf 3490077)) (node (node (lf 8191075032088930599054) (lf 138552290541646) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 103365100175396) (lf 5302198343) (lf 5302198343)) (lf 66527500509225) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 15033172003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 9150359766565317345310) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750363153) (lf 1062953977073467434) (lf 53331750363153) (lf 53331750363153)) (lf 13724918087124272316500)) (node (node (lf 24740957921293) (lf 756683904920027152) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953267) (lf 9298167936022699835476) (lf 16308953267) (lf 16308953267)) (lf 15101272265) (lf 139105067245805)) (node (node (lf 936836693155233928) (lf 94569274638376) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953559213) (lf 828739301008605196) (lf 12953559213) (lf 12953559213)) (lf 1990885) (lf 3359023)) (node (node (lf 417827) (lf 139654889193596) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 130852622024752) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1117020815994978472) (lf 3309929))) (node (node (node (lf 13221601413) (lf 89620801110044) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 1116979577060458526) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 130854501072944) (lf 1745107) (lf 1745107)) (lf 8523817079)) (node (node (lf 43432789811215) (lf 8264898028930557345808) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443023509) (lf 747687703667327012) (lf 16443023509) (lf 16443023509)) (lf 2056415) (lf 1148555360443678942)) (node (node (lf 2080563219) (lf 11543642156) (lf 2080563219) (lf 2080563219)) (node (lf 175926222979120) (lf 8707800028486463782924) (lf 175926222979120) (lf 175926222979120)) (lf 7852630117) (lf 3375425)) (node (node (lf 3691323431) (lf 900814488306286620) (lf 3691323431) (lf 3691323431)) (node (lf 647243) (lf 7674593222366639472676) (lf 647243) (lf 647243)) (lf 8389500973) (lf 3449251))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 7449485327) (lf 7600959383852160712768) (lf 7449485327) (lf 7449485327)) (node (lf 729171) (lf 127555697705016) (lf 729171) (lf 729171)) (lf 13872496543863466164280)) (node (node (lf 927820697673220230) (lf 9371873810140984098832) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 100617327796375) (lf 8560027915313891016712) (lf 100617327796375) (lf 100617327796375)) (lf 1024093) (lf 3326217)) (node (node (lf 86871821664394) (lf 123158187999296) (lf 86871821664394) (lf 86871821664394)) (node (lf 565315) (lf 1071934784022118414) (lf 565315) (lf 565315)) (lf 7047274535) (lf 3457357)) (node (node (lf 31339370061863) (lf 1116998268757737500) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124504285802430476) (lf 1062952877159186468) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 140203773485263) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 123152819290140) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 114360350015526) (lf 53331750412361) (lf 53331750412361)) (lf 13577312605488242360368)) (node (node (lf 5033517067) (lf 94567664025616) (lf 5033517067) (lf 5033517067)) (node (lf 35737416605713) (lf 9372081002112122585152) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023575) (lf 130855037943876) (lf 2023575) (lf 2023575)) (lf 17114833147)) (node (node (lf 114908697059469) (lf 92369580261406) (lf 114908697059469) (lf 114908697059469)) (node (lf 136901614297257) (lf 738667307924226060) (lf 136901614297257) (lf 136901614297257)) (lf 1585320401457315920) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 136353669906516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 801734202898137130) (lf 13893181639) (lf 13893181639)) (lf 136904835915977) (lf 3375457))) (node (node (node (lf 4630585349) (lf 1335408) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 7822284265248361283614) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858284177) (lf 9003074050948594499626) (lf 114912858284177) (lf 114912858284177)) (lf 139104664576213)) (node (node (lf 3020136461) (lf 900799095143366672) (lf 3020136461) (lf 3020136461)) (node (lf 12685041829) (lf 9372081013107238862932) (lf 12685041829) (lf 12685041829)) (lf 1007709) (lf 1139548161054703836)) (node (node (lf 82814444134824463330082835) (lf 116559507521576) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138551351550124) (lf 9395634188) (lf 138551351550124) (lf 138551351550124)) (lf 1990887) (lf 3162419)) (node (node (lf 1466531) (lf 900806791724777500) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 129754989854828) (lf 128106595147913) (lf 128106595147913)) (lf 15906726091) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 105564055535644) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 8265006128515753967656) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1556528) (lf 1744981) (lf 1744981)) (lf 17114800375)) (node (node (lf 5301723147) (lf 9150359758868735950864) (lf 5301723147) (lf 5301723147)) (node (lf 1098979476094877844) (lf 127557510332520) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 2056395) (lf 9408965512754617893054)) (node (node (lf 10671546515) (lf 105565330604086) (lf 10671546515) (lf 10671546515)) (node (lf 175926222979120) (lf 130851279847436) (lf 175926222979120) (lf 175926222979120)) (lf 15906709733) (lf 3506497)) (node (node (lf 100616656707719) (lf 1116987273641295900) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315529803) (lf 846770199440212004) (lf 7315529803) (lf 7315529803)) (lf 1135037413930598572) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 109964249923656) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449403407) (lf 7822347334334842257472) (lf 7449403407) (lf 7449403407)) (node (lf 680007) (lf 1062957276816310340) (lf 680007) (lf 680007)) (lf 136905775554793)) (node (node (lf 1187857) (lf 9298275985030361579536) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 103363220209672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980386013) (lf 3375377)) (node (node (lf 1279072873654468620) (lf 139650862661696) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663171) (lf 936852086116188174) (lf 1663171) (lf 1663171)) (lf 15638257831) (lf 3440975)) (node (node (lf 57728185999399) (lf 954873077803057180) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 129753378816036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 131407344877774) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 136347495825436) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843434513) (lf 1098971775351783466) (lf 62127843434513) (lf 62127843434513)) (lf 16577880243)) (node (node (lf 13624254603) (lf 113259361976336) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446953) (lf 1008916275210747976) (lf 62126769446953) (lf 62126769446953)) (node (lf 5973385289) (lf 129756331606096) (lf 5973385289) (lf 5973385289)) (lf 17114816747)) (node (node (lf 88520417976457) (lf 109961766567966) (lf 88520417976457) (lf 88520417976457)) (node (lf 136902151184553) (lf 90169349013516) (lf 136902151184553) (lf 136902151184553)) (lf 1013431976714764448) (lf 3195173)) (node (node (lf 123708011454609) (lf 136354475212896) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 882798996190953514) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 4630683653) (lf 16912449571) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 9298023791147809767454) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912791167120) (lf 1044936275599491120) (lf 114912791167120) (lf 114912791167120)) (lf 16980582645)) (node (node (lf 774698310208405636) (lf 1134986279256293392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12685090981) (lf 1135043453861691504) (lf 12685090981) (lf 12685090981)) (lf 614427) (lf 9335178535360133824700)) (node (node (lf 46731190509587) (lf 138549740404776) (lf 46731190509587) (lf 46731190509587)) (node (lf 140200551833759) (lf 1044938477039058956) (lf 140200551833759) (lf 140200551833759)) (lf 1925315) (lf 3506487)) (node (node (lf 11611218085) (lf 86868935032860) (lf 11611218085) (lf 11611218085)) (node (lf 128106595131529) (lf 13154648132) (lf 128106595131529) (lf 128106595131529)) (lf 16040943787) (lf 3539313))) (node (node (node (lf 9597689991) (lf 13087146012) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674252) (lf 9298275998224501112872) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762089264516544363790356) (lf 13959299120) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247)) (node (node (lf 87420906365067) (lf 7379562399781945344016) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512781245968597014) (lf 13959323728) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 1810525) (lf 3293443)) (node (node (lf 12282159239) (lf 123157516910646) (lf 12282159239) (lf 12282159239)) (node (lf 106115691389089) (lf 10738581518) (lf 106115691389089) (lf 106115691389089)) (lf 16443613413) (lf 3375433)) (node (node (lf 1035920284480454790) (lf 954863182198259740) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7315529797) (lf 103365099257892) (lf 7315529797) (lf 7315529797)) (lf 138554371768492) (lf 3441021))) (node (node (node (lf 110512261111943) (lf 1008919579315667022) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477613) (lf 9371873836529263165504) (lf 4362477613) (lf 4362477613)) (node (lf 581655) (lf 13960183888) (lf 581655) (lf 581655)) (lf 1121531563521933528)) (node (node (lf 26939175854089) (lf 11274616860) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 882808890184990728) (lf 1515577) (lf 1515577)) (lf 778319) (lf 3178773)) (node (node (lf 1288081172555055126) (lf 13422690376) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 97926681115941660810297348) (lf 8781587005880947834894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 3375445)) (node (node (lf 57727649128485) (lf 1135017065582231580) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 103365233475622) (lf 131405666967695) (lf 131405666967695)) (lf 62129856946281) (lf 1008913528579162128)))) (node (node (node (node (lf 1335435) (lf 13423370312) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1144050653250650140) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 8781478934883053535274) (lf 7584096337) (lf 7584096337)) (lf 68727597867123)) (node (node (lf 13624500363) (lf 136349106503696) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 9371900865823608832078) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 134156257230956) (lf 8120901705) (lf 8120901705)) (lf 1711436586065756252)) (node (node (lf 720655664502898824) (lf 10604118046) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 172631513251866) (lf 7231889365801174908940) (lf 172631513251866) (lf 172631513251866)) (lf 942183) (lf 3162407)) (node (node (lf 123158188531856) (lf 16912449648) (lf 123158188531856) (lf 123158188531856)) (node (lf 57729259970569) (lf 1071950180540858410) (lf 57729259970569) (lf 57729259970569)) (lf 1117020816129425576) (lf 3309923))) (node (node (node (lf 11074084997) (lf 17046683683) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 9371846796239801221150) (lf 59926672416781) (lf 59926672416781)) (node (lf 696403) (lf 107764756545584) (lf 696403) (lf 696403)) (lf 16980549861)) (node (node (lf 94567463469188) (lf 7379409277394614468624) (lf 94567463469188) (lf 94567463469188)) (node (lf 16443187365) (lf 14966833312) (lf 16443187365) (lf 16443187365)) (lf 1810643) (lf 1720444884832075870)) (node (node (lf 14295408787) (lf 109962706092076) (lf 14295408787) (lf 14295408787)) (node (lf 139650863194270) (lf 936853185493598220) (lf 139650863194270) (lf 139650863194270)) (lf 7315726437) (lf 3391803)) (node (node (lf 11611185285) (lf 864783491727163420) (lf 11611185285) (lf 11611185285)) (node (lf 8560226109437932765320) (lf 15839002732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584194661) (lf 3252619))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 3288686607) (lf 1116987273641852972) (lf 3288686607) (lf 3288686607)) (node (lf 8117540287063797563540) (lf 16375513136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2039929)) (node (node (lf 113810124972175) (lf 8265042144118633463824) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802102669479) (lf 765699906710355976) (lf 135802102669479) (lf 135802102669479)) (lf 6510321693) (lf 3178761)) (node (node (lf 253979) (lf 139650191573046) (lf 253979) (lf 253979)) (node (lf 869299194305118368) (lf 7674611224670521081870) (lf 869299194305118368) (lf 869299194305118368)) (lf 16443547813) (lf 3490121)) (node (node (lf 26940786663461) (lf 927847081589604380) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285802479684) (lf 11006246948) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 69826572574799) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 123158389456992) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288670225) (lf 9371900858127027437632) (lf 3288670225) (lf 3288670225)) (node (lf 1827033) (lf 16376103028) (lf 1827033) (lf 1827033)) (lf 1121531562716496056)) (node (node (lf 44531361882121) (lf 13422362652) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023593) (lf 127552476479496) (lf 66524816023593) (lf 66524816023593)) (lf 1827023) (lf 3375389)) (node (node (lf 105014166282395) (lf 116562057658446) (lf 105014166282395) (lf 105014166282395)) (node (lf 954873085387358340) (lf 9932505108) (lf 954873085387358340) (lf 954873085387358340)) (lf 66528037642341) (lf 3490133)) (node (node (lf 31339370061833) (lf 113257214492700) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297806) (lf 11140464678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129722695761) (lf 1597468))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087637548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 1117009263874179100) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223439) (lf 12752044070) (lf 6510223439) (lf 6510223439)) (lf 13577312605488510992432)) (node (node (lf 1138699) (lf 9663905808) (lf 1138699) (lf 1138699)) (node (lf 35737416605737) (lf 1135012667536048192) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023635) (lf 114362363281476) (lf 2023635) (lf 2023635)) (lf 1040507)) (node (node (lf 10035389090457605734408) (lf 16643981340) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16711622839) (lf 1062937482385784844) (lf 16711622839) (lf 16711622839)) (lf 12986944728738600517712) (lf 3522845)) (node (node (lf 8191210140627843104918) (lf 139651802185806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 765703206855852070) (lf 6912860231) (lf 6912860231)) (lf 108807456308923179341512744) (lf 3473755))) (node (node (node (lf 872488965) (lf 15033720928) (lf 872488965) (lf 872488965)) (node (lf 1053936882281627786) (lf 7822239229252087496734) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843385361) (lf 12752076842) (lf 62127843385361) (lf 62127843385361)) (lf 13724936101522781798484)) (node (node (lf 1946296333) (lf 774698303697944592) (lf 1946296333) (lf 1946296333)) (node (lf 1089971177395601554) (lf 9371954912317672259668) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 16711950553) (lf 139104664527069)) (node (node (lf 936836693155217544) (lf 100066832859176) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16980123837) (lf 103363488645132) (lf 16980123837) (lf 16980123837)) (lf 1876163) (lf 3457327)) (node (node (lf 1351843) (lf 756691601501437980) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485861384) (lf 1310768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7315742763) (lf 3342697))) (node (node (node (lf 11074183301) (lf 107212987154460) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884139) (lf 1134993975838375966) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728707) (lf 1540144) (lf 1728707) (lf 1728707)) (lf 8121147447)) (node (node (lf 5301739535) (lf 756683909751963664) (lf 5301739535) (lf 5301739535)) (node (lf 846777896962130068) (lf 1728560) (lf 846777896962130068) (lf 846777896962130068)) (lf 1728715) (lf 1148555360443547838)) (node (node (lf 2080563207) (lf 136350985551916) (lf 2080563207) (lf 2080563207)) (node (lf 175926222979120) (lf 114358605185036) (lf 175926222979120) (lf 175926222979120)) (lf 7315693637) (lf 3408193)) (node (node (lf 30239321546759) (lf 927836086473162780) (lf 30239321546759) (lf 30239321546759)) (node (lf 15772278987) (lf 8560036937906308562980) (lf 15772278987) (lf 15772278987)) (lf 139104127639725) (lf 3506553))) (node (node (node (lf 9740061023700435124228) (lf 1144019869408149568) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2886000655) (lf 8265042170506912530496) (lf 2886000655) (lf 2886000655)) (node (lf 729159) (lf 1556668) (lf 729159) (lf 729159)) (lf 13872496543863466033208)) (node (node (lf 927828394321764490) (lf 1116971880479064080) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642742935) (lf 90169080578056) (lf 105015642742935) (lf 105015642742935)) (lf 761885) (lf 3195149)) (node (node (lf 1279038238836817932) (lf 12885819456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 614467) (lf 9529851918) (lf 614467) (lf 614467)) (lf 16040927463) (lf 3490125)) (node (node (lf 26940786663433) (lf 1135012667535654940) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 12617809956) (lf 1695823) (lf 1695823)) (lf 140203773452495) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 1117015860944044060) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434569) (lf 103365501911082) (lf 62127843434569) (lf 62127843434569)) (lf 13577312604388730732592)) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446957) (lf 9298086864632337252424) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798002143725928598) (lf 8707908152260916215888) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599027)) (node (node (lf 88520417992841) (lf 94568603549726) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526441) (lf 846766899294666764) (lf 12953526441) (lf 12953526441)) (lf 123709890896033) (lf 3473695)) (node (node (lf 106113677910161) (lf 138552693194836) (lf 106113677910161) (lf 106113677910161)) (node (lf 15503794375) (lf 828755800662409258) (lf 15503794375) (lf 15503794375)) (lf 136904835915945) (lf 3408225))) (node (node (node (lf 1409392645) (lf 1597552) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 8265006123018195828766) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573265) (lf 129753781469226) (lf 123709085573265) (lf 123709085573265)) (lf 16980549875)) (node (node (lf 80999653353768227677749252) (lf 927820693310242832) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685041813) (lf 1135030259722092640) (lf 12685041813) (lf 12685041813)) (lf 761883) (lf 1139548161054703804)) (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (node (lf 106115691372703) (lf 7674674273965792755724) (lf 106115691372703) (lf 106115691372703)) (lf 1892547) (lf 3309875)) (node (node (lf 10773096719422698307588) (lf 927828389891653660) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035269) (lf 1540256) (lf 128107132035269) (lf 128107132035269)) (lf 15906726059) (lf 3457393))) (node (node (node (lf 1105927) (lf 107215269134364) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 864783494948585512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610181) (lf 1071964470836232240) (lf 64327403610181) (lf 64327403610181)) (lf 16712130791)) (node (node (lf 2080497671) (lf 9297933711458680799248) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675520786580) (lf 1540179) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1663131) (lf 3162371)) (node (node (lf 12282159251) (lf 109963377180726) (lf 12282159251) (lf 12282159251)) (node (lf 175926222979120) (lf 134149814779916) (lf 175926222979120) (lf 175926222979120)) (lf 16443580645) (lf 3522881)) (node (node (lf 127005875314855) (lf 1144008871808172060) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432397) (lf 855777398694952996) (lf 5436432397) (lf 5436432397)) (lf 130307833233580) (lf 3375485))) (node (node (node (lf 9740205152083120300036) (lf 1117002671837872200) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1360147563826987046) (lf 8265069192104676802624) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 974931) (lf 13154877508) (lf 974931) (lf 974931)) (lf 136905775456441)) (node (node (lf 9346855575561) (lf 9372062961325334003728) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 1044909887320358920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353237) (lf 3457297)) (node (node (lf 1279072873654419468) (lf 113263120072776) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1613893) (lf 1071960074937548814) (lf 1613893) (lf 1613893)) (lf 16577847527) (lf 3457359)) (node (node (lf 57727112241161) (lf 1008916274136809500) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 765703199339659302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139654017663182) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468516) (lf 138546787516444) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223433) (lf 11408900138) (lf 6510223433) (lf 6510223433)) (lf 16846315699)) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 1135017065582559304) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120901717) (lf 130855843250256) (lf 8120901717) (lf 8120901717)) (lf 2072701)) (node (node (lf 114908697043081) (lf 113260301500446) (lf 114908697043081) (lf 114908697043081)) (node (lf 1116998273120780456) (lf 765688905688498188) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1013431976714698912) (lf 3260709)) (node (node (lf 105563922088080) (lf 138553498501216) (lf 105563922088080) (lf 105563922088080)) (node (lf 1646665) (lf 936842191719497770) (lf 1646665) (lf 1646665)) (lf 128108474212521) (lf 3514795))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 7600959365160463040542) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159329751184) (lf 1071957873766367280) (lf 123159329751184) (lf 123159329751184)) (lf 16712114405)) (node (node (lf 79174300680324) (lf 1143993478645252112) (lf 79174300680324) (lf 79174300680324)) (node (lf 12685090965) (lf 1144052852273938544) (lf 12685090965) (lf 12685090965)) (lf 1007643) (lf 1139544861982818492)) (node (node (lf 46731190509573) (lf 139649252048936) (lf 46731190509573) (lf 46731190509573)) (node (lf 105565935550622) (lf 1062952875548573708) (lf 105565935550622) (lf 105565935550622)) (lf 1925283) (lf 3178809)) (node (node (lf 95119098552453) (lf 1116979577059786780) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 1044949473497514064) (lf 128107132035209) (lf 128107132035209)) (lf 16846250155) (lf 3277173))) (node (node (node (lf 10134560903) (lf 138551552344092) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 9372080988917983051816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 15570108464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 113809185431691) (lf 7600923328666862616592) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015777091751) (lf 15570108499) (lf 105015777091751) (lf 105015777091751)) (lf 6510321749) (lf 3318163)) (node (node (lf 819742003734659206) (lf 12214730806) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115557171361) (lf 7674593210272011567118) (lf 106115557171361) (lf 106115557171361)) (lf 15906676933) (lf 3408201)) (node (node (lf 8486322021408760414342) (lf 1116992771199516700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436383245) (lf 104464610885668) (lf 5436383245) (lf 5436383245)) (lf 1957999) (lf 3473789))) (node (node (node (lf 92918464454789) (lf 116561319690324) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 8265096213702441074752) (lf 3288702993) (lf 3288702993)) (node (lf 974871) (lf 15570796648) (lf 974871) (lf 974871)) (lf 1121531563521933496)) (node (node (lf 44531361898505) (lf 11543085084) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558569) (lf 936852085713534984) (lf 35737953558569) (lf 35737953558569)) (lf 1040479) (lf 3277077)) (node (node (lf 1288081172555055118) (lf 136352864600136) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 125908377215173) (lf 114358739402766) (lf 125908377215173) (lf 125908377215173)) (lf 15503777959) (lf 3391829)) (node (node (lf 31338833158153) (lf 1144024264971190300) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 936839987327270950) (lf 131405532717199) (lf 131405532717199)) (lf 62129856946225) (lf 89619862257680)))) (node (node (node (node (lf 1597579) (lf 13826023502) (lf 1597579) (lf 1597579)) (node (lf 368683) (lf 1144052852273938460) (lf 368683) (lf 368683)) (node (lf 6510223377) (lf 1044938479052324906) (lf 6510223377) (lf 6510223377)) (lf 66528306159701)) (node (node (lf 7453250302387237781643) (lf 138548129792016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691405331) (lf 1117005965339525198) (lf 3691405331) (lf 3691405331)) (node (lf 15101272277) (lf 134156391448686) (lf 15101272277) (lf 15101272277)) (lf 1711436586065690716)) (node (node (lf 7674566190327676371080) (lf 136350046027806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 172631513186330) (lf 8707628891700623392780) (lf 172631513186330) (lf 172631513186330)) (lf 106994141370981130044981282) (lf 3375405)) (node (node (lf 303139) (lf 17046683760) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 1098971778305130538) (lf 57729796874249) (lf 57729796874249)) (lf 1049465172316979368) (lf 3178857))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 954849989938020382) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 114361826410544) (lf 680003) (lf 680003)) (lf 16980549845)) (node (node (lf 94567664820356) (lf 711647913478176784) (lf 94567664820356) (lf 94567664820356)) (node (lf 12684927125) (lf 130852622024787) (lf 12684927125) (lf 12684927125)) (lf 1810635) (lf 1720444884563640414)) (node (node (lf 14295408773) (lf 113261241024556) (lf 14295408773) (lf 14295408773)) (node (lf 1144019871287656606) (lf 1062953975060201484) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7852597349) (lf 3506491)) (node (node (lf 15369347237) (lf 92366493253660) (lf 15369347237) (lf 15369347237)) (node (lf 8560262142083443769480) (lf 16375873652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8389533805) (lf 3375481))) (node (node (node (lf 11208417415) (lf 954870333990141982) (lf 11208417415) (lf 11208417415)) (node (lf 7449485355) (lf 1144008871808729132) (lf 7449485355) (lf 7449485355)) (node (lf 9003002018649834406036) (lf 12617924658) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528440295481)) (node (node (lf 113810124955787) (lf 900799097828081680) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015642841255) (lf 1062937482117349384) (lf 105015642841255) (lf 105015642841255)) (lf 761941) (lf 3211529)) (node (node (lf 221203) (lf 109964048269376) (lf 221203) (lf 221203)) (node (lf 106115624304800) (lf 8781415869095107444750) (lf 106115624304800) (lf 106115624304800)) (lf 15369543845) (lf 3375437)) (node (node (lf 31338833174565) (lf 954868679756480540) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124497688330010636) (lf 8560118002699601379364) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 8523751535) (lf 3383707))) (node (node (node (lf 756683911430455428) (lf 1117015865977405536) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703081) (lf 1008911877164236864) (lf 7583703081) (lf 7583703081)) (node (lf 1777863) (lf 1071971073275052112) (lf 1777863) (lf 1777863)) (lf 1121530463204868280)) (node (node (lf 44533509398541) (lf 13825064988) (lf 44533509398541) (lf 44533509398541)) (node (lf 1405158271937331240) (lf 6789041407241773760524) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 2089183) (lf 3391773)) (node (node (lf 105014166282391) (lf 123159127523406) (lf 105014166282391) (lf 105014166282391)) (node (lf 1026930679425286276) (lf 12617678868) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66528037642313) (lf 3359063)) (node (node (lf 57728186064937) (lf 1117005965339246620) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125265038) (lf 8560118003799113007142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722695729) (lf 10940039198))))))
set_option maxRecDepth 524288 in
private def p26887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fc09e80249c2713bc35a4e11814e05a2707c7950f2e1d346b34e0d850630ea705c4f309b61a0c6ef42eb8fa61f02174c2e9091a0baa704c7050f2e1f6265dccbb02e9381e32c8de989fe37a2702c30306b9380e21e862308ad38063228d6e9a7705d469d834c9bff0fd40734dfd89ee191434382990d7634e669c834a9b03130c25d8d809bf7188c6c24df98b121f026fbc6451aad3526279849b09b635226fac7d30e7937ce21e837108a51cc63ef87308eff1f7c3bf84789be3194c32b853a9a7b34f46d54def9aee0d326f6c4b71ae11d3e3a8874e9bd71f943b7c7b10edd37a634686c69bcf18fc27786b09bcb029c5844dc189f237026f1c0a7160d378624d84dd0a11377e35d8d750a11377617c84f3093613746bc85089bb712746ecc57f0cd1375e27b8d6a8a0b126421185049bab15b42cf4dd38d1e1ac26a8c6831ae134b60ac868302d634b46a84dc18d063704653445f89de117a6e8c7df0fba35c26e7c6871b9536463a2874d0fbe1e5c38487951b2205d26e6c4f70bbe0a0c1a587450fbe1c243ee817508ee1afa686c4451a19372e27b8dca8e271d443894dcb8f1a1e543ef87970e761f743a6831f0d7a372612f834a9b8f13443584dc58f8a1cca6e1c64f0c9614ea6e0ccb91ae136fe69e81749b7b1f4c3e8869e9adb1a0c6b68d709a7334e43ee4dbb85022e9a6dcc4ff0666061c26886c69b07360c3844db787ea17b26dac6950d2614ea6d9c01b017936c622486930c3136be06e83fa9b5b111422f4dab8292357a6d4c4db09e61d143c687cf0696142c300869e9b4f1d3438881769b4b15342e64da3814204726d0c44508b5367e3cb87949a3716a468d408582b605aa041c083001202126cec4ed0d61366e140834a9b331c243ef8d978e8a0d2a6cac5670a9a167a6c9c4f9018605e26c8c46b0a11363e18383369b1b18ac31b853a9b170a0c1a64d8989f205d26a6c43d1a99357626d8d5c9b0f1e3c3e987d11b0b1a1434e4d7f89ee35fa6c1c7df0f19354627b8d509b03054c0c34d7f8a121e343ef8d518e121f746a84d6989ee35a26bec16301aa06126bdcca91af30d246bbc7950f2e1d326bac78d1ae71f7c3ee4d7189ee192435d4d6f8d7635b63ee87df0e8a0d226b5c5df0d7935a626d8d351aae1f4423487d30f1e14226a7c4fb1a9d359e141834a9acb0e341df4d638ee21a726b0c7d30fa1357e27c815d02e91dde3bb87578fa61d5a6aec6851ab71a746acc77119511de63e287789aaf13dc3418d350d7635563e88d538fa61f826a8c17508ee1aea6a7c4a71a85353622b87790f8a1c040b54d4b8ace1b126a4c69d0a121dc63b887d08e231e5c3884d478ca219e26a2c7d30dfd350e27685149a83123433c410580ca04123e3c7950f2e1f1a69fccad1a7b0d2469dc7091a731f7c3a24d3789fe19343634d358d061a72699c283174d34c60ac8cad02d634be3848d2d8fbe1bf22eac4fb0ba934ae3268d298c72349e25186788363058c0c34037806e06c2692c3c9197d339e0498ce68aeb15dc2ba848e9a4716d42f54d218cb21b1a36cc1a90aee1b6268fc093016934762a6859c9a3715342e74d19895219e2113c5af0126092411347298e521c5267fc56d19fd345e3548d158aaa174a05fc09b09a502ee05d800b017d344e254848e99db15cc2da8ced03b134462d7822284af16a412b4d0f8ace17aa686c4eb08bd342e25485990cf50dd604b822486cb0d9422883749a1306b4295853303b200541534d07835a004c00d81d90a5a0a9a682c08901e202ba681c4a1091d1eee2a7859e8db301840eb467f8db21eea33bc677090219fa3d1c7bd0f4534062d485cc99ff01740ec46e78f9a1b9a367c6cf000d1ee62db84d28e5b128422f46b78f961cb21e0c3c10f711abe35784c10d6d0e0e1b4838299fb01842474cfb8ace167a3dbc5670b391d4e3a987a90f6d1b4e09587530da61bdc09d4cf980ba0752394c7cd0e5133de0e881d3002614ac114471d8f961c7267ac5cb0b5b16ac2d684d299e705541784cf18b5e0892677c72d0f961cda37cc3690096157c1bf46d782760f0636b86f8800b06940f682d3078200141504ced80260892375c78b0dd533ae0d3804b0abe0702674c5b9013a089a673c5b504491756275849f0a2517462e885230ba933963768ce38fbe1c22670c5510b35337e2ab86ac81d311e438687c50f01039e073801301d1337617e82f9124d336e17d894c991f10642bf8c8e99b3184c2a7864099af025c2d7822899ab19a4669c34d19a31f0c3e287488eb71ec43ad4ccf89f6129421885128b4b245448e857f123d168e2d285210b45333627d8445093e123a572c1e903ba2b921ffc4fb094e14521d9c4fd07fd0ea61d983a9091d332e2da85ec996732cc0c68cc982c600921e0c56503950ef61e0847f0779331e2d985b109a5162e3c785898fa61dda28dc58b0a361622662c4dd02d2141c661c6ff0ee31f4c3c746db8db61dc2660c4a509f610ac65f84bf0a210ffe1c683fe997f0e3427d842b07f517c62da82288bdf17c429585ee997b13e40ae868702ee32ee35d8cb98e221e5c3f34cb782b60c7265ac09b044d32ce0a68161031932c62a7859a995f029c0814cad89f205646534cab8b8e172429d4ca989e6124c26b8508994f05240ba4ca5812202542694ca3833e06c2650c041016d) (q (ReplayFast.packedGroup 6 0x34462ef86be99ef17741f44ced8aa20dea66dc4eb0a29331601d803f08b932ce0aa805b80b6123a572c6391b411f7e09984608fa7053c01247cd881216fc3e5c3dd07d21da43af47c589b6356a3e1c4e91a591ef62798d908f63140465947a989e633123d3c15d1cb90a4e14a8e46850f0a1c14940378a9600da3cec4e91a691e6e2798de08f2f06ac67b478b835634423c4c1ab19d91e1e17e8cda8ea3079c572417789f205da286c4f30a190a860d282a08367067c0d943eb89ea0faa22bc43d08ad114e21e84528a1713cc285417389f205ca0bcc4f902f11af627b86bc8d8313dc36043f189ea0fc21f7c4f507dd0fa627a83e887db13d41f641af833e06ba3a0c7510e811e063cb87808e0b1e5c382475d8f2e1d72370c7bd0dc11c563e687148ecb1ec43b246ef8f621bba23cc7c508f104b63e2812c8f0b1f143e146d18fa61b423b0c7d30ec11c863e987208de71f7c379473b8fbe1cea392c7df0e491d0e3a187a68dc71e2c37147398f521ce237bc7a90ded147e3e5851e8d9f1f2c367451f8f36147a3c1c79d0a3d12e63c384b88f031e2425c46f38f0612e2368c785097111e63c08478825b1bcc09640078da2001a747c64503971a1c0ae8cba834306840e5450589e61412283c4f30a0d1afe27b86be86ef13bc1bb4d4b89fe352a0d8c5010361350e27f8d4299ff06a467f437583560dd267cc1a919f1339e0d58ce699af06ac66b4e8d8ae6332a2f8c1ab0be10dee1b4837a87030da41c046198892186265ac1ab196904c622581308383069c0e041d78352075a0ecc1a903b108860d582208a2f13ec28b451589f61452289c4fb0a25144627d851083ab06a40ea41d38352074a0e8c1a903a1118e222846288bb111422e4461888a11821e5c36d07950df61b4837c86ff0da41bf43fb89fa0fea28cc4fb0a310e561b58394845306ac11442238356088a112c1ab04490ff627e83fc87f313f41fc440189fa1002366c4ff0d991b1627f86c48d9313fc36442a7835a0a9a0c5c501031506162808184830f14040c341898a020622363c4ff0d8d1b2e27f86ca9d171a3469b4db18662381a329c6531b61089e0d5822699d306ac674418d8a020632744c38f091d3a1e08d808286ef111431d83769a97195c6a54e858d1a348273ec4fd071a123a73ccdf50e1535f62808d7c875b0eb424746ff89d23612284c4e909e614243c787d30dfe39de27480849b8305646e04e4d8fb21d9e3cb87669c471df43ec47578eae1d826bbc0d501b20092384c7df0e12329a6a4c4f30a111f7631187ae8fa30bec32386668f5f1a146a447958fa61f4434e445f8f82198a22dc45b08be1e5425389428f2b1f74346845f0c9a13fc36285d71276249473e8945052a0d143a587b10f5e1e542768511080635ae31a86750d5a15e42dd86088f2b116c4a1445f88b624ec22f8945124a0a544a38943094a16042d18c5688bf24ec4928e4d0fba116c4a28295069e1d2c3d887af0e921f143e1868d09fe251c4a1858109da1444201860f08be16ec23486ad0c36199222fc4ff0e921d2c3e287b10f861ebc334860d0c86175c362445b8fba1a3449d89250a06116c248845f05ee24e44a28d21052a066c5d3445f89ba13cc4a28295068a35dc284445b88b6137473e827b068a1d1c3a687d30f2e1bfc3ca80850266117c654894088b7393422d8e2314b9116e726829508b6251a3eec93b124a39e43ee8491094e39dc4a147dd924a24ec73c8e7d127624944a584f70d0e251414a83470e8a1f7c3ee8d6a82eb36fc23581749b97124c6e54e838d221a3c29d47598f8a1d62740c6350cf139fe31a86749cfb0bdc73289389cf7392c1a247078ea21c1a73cce4d128e38044a54e779b96252a700c4f70d0e380273ac6690f7e38563ef84f71c2939ce27d8d429c330bdc70c4e718936372e0ad84dd09e61a1c6e585089cdf1f1c3344e6d8fbe1f746a94e6b8f1a39a63ef87dd1ccf1a1c6eb4e658ca218d418386789aa71a1c6b8473d9ca6354c39e4e6389ba1a1c730c15b1aff35fc72fc46b08d232ea72ec49b0d0e35fa6d7c501071a10b46d74e5b85f6191c3344e598f1e1f4c37f816c9a43140419a8d209caf02841f04e558ed21d52729c6870d7713dc35d4455887a1152728c0a702d9393e24d84dd1bbf191434384f71bbd393617e89469a7713e469d417589f20d343a287490fbe1f1438487c302ea11dc3344e4b9a8a1d1a724c5d707651cce38687c50e663872723c58118ad39161c283a48ddb1da43764e1189ce3842721c1331c83128c22f4e3f9a361aba6a6c4e31a9938f617b8295069938ee33e856b091d38e632686789c6f0dc41d04e3589861ad2719c72f0dab001c3c586d49193029c4644e31887a04cc22b4e2f814205a2653c4f9194d1df63cb877c8de31d4437847698fbe1da2149c2950526232a716c4f70c8a38b2678c1ab19e138b62ef860d0d7e38ae6b987aa9c5312dc256816a88bf111422f4e2788d611a416a4e25814e102c0814e2384f6116a710c7b10f5d35062418d409c371604334445b89e6386a1bbc37708b51cb622284ef0c7e1cb222fc63308bd387e17e8e189c3b071416a4e1b9bde378270cc27b06991c9e3d887269b7f13e46df42eb85d61f426d3c4f90502030c6d3834a9c2f35843a34cbb89ee32ea6b7c4f71add38563ee86ba827b) (ReplayFast.packedGroup 6 0x3f8e00480b69fc312841df4b9d84ba09945ce4fdf8a56166a6bbc041008a1172664c5e3070a0f1477a4187830e35dc0a8c187031606240a88cc89fbb01dc03880249fb7023c0724fd98b0e1d0c38d4f69812e17c21c9cf69194d036e1c980db07f53f5e11d8bce9fab39e418e418782c205340c34fd387ea10da7e8c039016d3f3e1e283ec9f9b09dc6234fcb84a23f2612c8f2f812608a2386cf2f0e1939462738e509d6705447594cf788320f141c28cf69f8f10bc4c14fc5885e145a7e1c497093a25c2777c5e1153936e677785150902120c6dc4eef898613041998eef1f830ccc3634fbf886201f425283be9f7b129421885189f770dc45da47358e221cd275ec4df06e23af23c0c7810fb13ee610f8c269f6f1a543664fb58b8a1a7a7d9c24f19ae09627d8c4830a292f365e68fb31f62303a7d9c22d04722c627d8c233164d2f365ea8bcd045e2c3a7d7c57f1c593ea624d8fa89f5b12b46a44d758d7e35d42834fab8292247a7d4c497131115ae2b58569091d3e162a78f849f4f140427f83408f8f1f1c2834fa58c8a191c4ae42258016089265dc4af095a32ea7d1c4a50a293e860ad84e902d93e7e214850a9e5313747944f719ee20ee27cec15b02d93e6e31186450d061bfc6aa86ba9b2705246c94f998e0a1cfa7cbcd831ed53e561e9869e9f27188c3334f919ae6394a5a6cb4d12893e3e18886769f1b15b40ec4b4d969a25027bfc6ff1dbf35843854c51801602025a6c93b18a2064c0ca88f7169a3b7c7bf8f83111a243c7c5c6451f13030c65e4f83928e3e062538e649eff2d346d8894a9dbf24ec47b8edf18a1351e1858d469ef71bcc37e4b4d832624e44878b4d129632b438887e71eeb19246884b4d83263b7c4878939032a201c4028631128e125c323868d02b213b419386b10d66186c31e8b4d127a15fc33187098e121efa5a6c88d094a144405d85cf0856029c2d4893f0bc22d32318c4ed094e18c276fc195111a25242e88ede98a3250449d8f7b18a236c44a1894b1c3739ac6544c519f023dec628893b1efe250c4a389391952191c3c687911ae61e1470d8f7506663e0a03ac07500493df63c68ce31efa243a70dc2f5061e386a7c3c6350ced3e162a686ae9f0324ec7bd88f71f023e14185832f1ee93e1649d8f81128624ec6d8890f1cc6252a7c0cf7f128632a43c68d731f0224e47c1cd5312953e061998e8a9eff250c4878ca90f1a338c7becdab12713dee4a088f709c6250c4a48ca90f1e35847bcc6850b7e1a7a7bbc4bf0a213dd6193835a9ee7024c1124f71807e0e0a7b7c36d09a53d6e7ad8d489edb16bc2e94f6b89ae141a7b4cd8319513d9e65c86be8c631a343268e8b0d8a0d541a98e390cfa1acc31886290ace3d4a7b2c5950ced3d8e1858f629c1719247054f638ca238e4198867d0d8e1b2c31b8f618ace36d27afc6c70d9638e433e86950d26159c2a7853a9ebb32a47adc15d1eb31c243c64e1b9c3624927abc15d02ed35fe0ae86871afd3d5632286668b2f16442cb853a9ea716a429d4f518b3219f27a7c17103313d360f98c3898a32504249894296fb31442288b7c9e97179c2f2853a9e93155c1bf4f3f8d8a175c79f83ee9e8f05646c44f458b7e0dc464541cb8292072a7a1c7cf0d313af62298ebd07c937e62298df90cc53d0634286f29e7f1dcc38981769e7b1bf467187691e133c240b94f3b818605da79cc55b06f53cde18e8f358e821f6a799c7d50dfd1f2638987c89e63367c6a44f2f8f0a199a1fcc38d07f13cb625983e09e571e143ac8e5c9ddb16fc77683dc9e5305640b54f278fb23c966cf850a9e470f143794f21808a0df278fc0c502ed3c761c28de088ab135c249841706e2115278dc05d03b13c662c28e5a9e2f1a3478ac64d0d893c4e2dd86ac9e23165429d4f0f828605ca786c55f070533661638cd9059d3c2e3b787929e1311d41f54f07880e3782782c5e10c093c0e2d485ce99b7127c66d4f0180b2085a77fc335030d3bf63b787e50d7d3bee2b385ec9df301141bf4ef79c461a6277ac3e91de737ac3604ef1811e02e2777c48d030d3bb625986989dd7054c32c833505d93ba632c83350d993b9e060818c9dcb0f84771c7650e053b5e3228ed69dbf02ec2df8ede9dc318e418986789dbf029c5a54edd8ede1c3a718c61b1c613b6e34186c09db311dc3334ed78bba1b0276ac4ed0a21186632a82a50c313b4e25986c09da30de41dd4ded99c635cc6f68ca69d9f19143604777807602021d3c52d0c81053e1d3877708a504c60a781309d9b11443314ecb8d0e3b2632286ba9d8f178c35f43f7998e0fdc1e54ec5871a0fea761c6451c153b0604780bc8fa705543e94ebf894e14422c5c58b08a53af63b2877a88ab11542c48ebb8f1e141a75cc7810fcd3ade1f486050db71b6c3d9475787421d5c1ee4eb589ba0212759c14d00493ac63228eaf8d061aea756c5bf0c1504c615181309d57156c1bf4ea989da145a753c4a70a311ca6651872905353a9625a83ea9d4715cc0ec4ea188c61be41674e9f8d1a1b2274ec6d50f053a6e38887e71a213a6632c86c69d2f12942884e958aa20dfa749c10f00ee1ec2679c1cd19e5397672e86629d2313ac24f85109cbb11cc1d04e478d1a1b126f0c3c507d10ace159820705dd36466d08dad027e0dfa6adc3dd09661a7a696c04906fd))) (q (q (ReplayFast.packedGroup 6 0x15403f4e9986623a62878c5230a661902877c497131543b68768250a187085c861821aa1db148c7e450dfa1c6437a875c285113143a632c86caa1cf1a147a08f4288fb11f426950e58aaa155c23150e38a4a14cc2e54f4189f23d0280fc3c5080e178c80f86bea1c316ec12a50df8aaa190286ec355175d436e34686b2a1b313f41c68d02a1af087c60b4f019e02086a86ac33106b54346869821f21a1434e3428fb49e033c0404050d19e6a0c7a867c40714e143360608400a1970e3406b50c9871a21222c5c41706e2162c28350c787fa10041c6843aa18b0f144c04ea19b5a128475050c380b20762860c1a7058d42fe10f831ea17b38843a550bb82ba369a85cc5e1216e1b6c3054ead8842178485b86db1d5942de2f08fcea16b13947bc8e179c2e0d2a859c0090016038a858c4a5085635920bac15d02e942be143828d124942b676e83eaa1570a541478924a1531a7c796c4ad1e590ee632d8391199901d6252842b071a0ee41df803f00e9429e2df869aa14b0f141c2909ea1470c140da8214a1430dac223848e816302c40598024909706b40d482ee90930efc1dd8551070519ae21e84df0da101be4258849004901b67e786db0c190006036800100dd199633284690cd537ae32285dd0d7e37ac7e74f4182ba3d02309c2cf058e184c1534fb18312062c2618fb09d8b10b4762509f8c8a1a1c2ee8ef4a13b0a3c1a3509b8b7e15fc20c83c5070a3ada6abc64509be188c6ab5099894a10ac28950978b7e1714511509589ca188c1b88d851c46114a849c42f0a2611fc24183fb099e0612737c6471cdd42462728f789bb312646ec4f5f861e3d7a4e1c3251385423e7d4898c9dc3128c770412d888604b2846c32721010b9e02f82e6983f024c60f4eff812e088230bc4a71c71067e0a98efe806f067c01b46158c2a14cc29685ed0c2e1b3218dc49f063536e60c98db89d7f13b475f437789420dda845c29d0642087412a82ad04a5422617c8d3e8c6318c46a7473f863a1cfc6fa87110fc241da843cd9902ed42163c990839c42183a681c4451a050fde67184f90d0a357c0ae84710de50266269809907ed1f2e1e287ca8f9b0f1427287cc87d31a1c1f450818c6a1aba34cc7e11ac21a6283fc49f09d6368283ec36906d614bc29384a508620ee41dd807d0b3941ee3118c9aa0f30c941b1500d8bd61002575c4d10d651d46419857f103907be806887c83c307bc0f08751178e07cc575507782ba41d635d907388ee3622577c32906c507860f78aef17b607845fc507189ae39647b54f979f2e3622837c15305e13d7e0da821a982709e4609487390e60dc443d43c9836a0b2206bc0d707920fea2d5d0290b9616ac3624ead88423ab218dc4eb08b90c6618d84b706313c462c78f108b63159c2d8853a8d47129c3268f5e8d371a6c25686a2a0db1c4c3f48ec6a0d71e346b9848ca0d30114833c5570705041e0328106957b0d0c55e5065801e02f2797c0431e5d418e0498220a0c3154c02181c0a0bf15b40e9505d8ada0b5c0e942118aa6084401e81c0a0a70834829505b8dc61c6282cc52b0b9d415e2b681d6945328b41b88a28a0ab0b7c16b82cca0a715b402c81d6a0a315cc0e9504f80ba0742826c05903a1412e02c90498ada0752740c3111d01072e32481caa08f136c6bf50458dd602ba821c78d19c641060698176957b13fc27d8501067a066c55e4e6189d21a14730503f81420874129503d80b215cc0ea41a180a6068281dc5f90ac7158c2c3503989fa13fc2f7503782b213740b4503589b235fa7b5c4931ed540ce2b98cf8a06300c40d7445985921164163502f8056328a7ecc5630a863f648164db78b5215cc6db502d8062328a815c3b10df112362f186bc85cf123436286c70ae60b9c0ec4ff1807204247f850298b52172a813c1110875409625184ef0c66368275ec4951d79408e2a685550ce93fa624c8fe888cf119c23a85071b063622810c153065e063c0c543e98822177480f86c108d211cc2838f0b07d1407e3f287e70ede367c1f484670a0d40762ee8cf70c923bf26bcc4dd1af2352280dcb2717aa08fc6214fc99f92088a80cc5950cf5405e01f8551076a0dfa80ac5af0ab209142e74c1f8486010c05e4ae99c421e4a570c4ef070502d6007801d0169156e2ab855b0d5d07be0f781f503d2080457041ef83de07ec0f18ae895c7307c62341ef83de2b8a60fcbe704722ce25f1cc1f17c608b46205013859e04bc153401b8016006c0a05011801200540a0500f803e004405e500d90fe15fc4354f2f8ab207024e1c30f06b521d62da8f2e90db21d420b841d10d921d643e886b081e21d2464c8c91385402e1938c66a0131bc43cc4f9789263e5a737c2fb1cdd401e2bf8c76a00b3e142ce4cdf89de18ec66f8da09d77351475d500397ba2c5411e8beca0032ef411b8ba09fff087c5d04ffd99d216d465accb509a51f1e3e386689e3716d411141ef83de2f02737c49b0b0239bc6a4416f8ae63c6a0b3c167095e05ba7fdc41f083a226a7fcc21f18453fde1f684ab0a0d3fd626c841d0a0d038607080df00493fce0228ff1811e02da7f7c093016d011e023804b08b93fb629785350bd939b629185ec99770524323849b1cda32ec6a44e6d9cda1e327f5ce210c153fa626d85069fcf12cc1f44fe599561aca7b3cf671959) (ReplayFast.packedGroup 6 0x35221c1c55b0705384e31f8e129d4313bc7504f2b92e625d447e8e0f0f352b067958ac112d545ce26086c68f2b1a14270879495832b048b98f2b12c6188c79591751c6e0dc47de895ea2eb188c79988faa2e7336c56051718afe1d5e1e287569e671de47994e1d829238728b7c5570aaa3682560d16f1e562b044b2473382921ccc653516f9e5623ea8b6c041028145ae2eb8f1ca2d3459c55d8ee31e59459e27485c51576382434f50ab92ce10745dc842d22522582560c49b22ae2b043c78d4502b213e434290ab1f4145962bf8585149d458e29585cca2ab05748a7c685043e170418f8f350d3d44ee29b85cca27339e418f4f93892e3e4a88ac62308850bae24b84e10c4644d41758d849e33127478c50f58afe23f2877c34b218b392c0b650af8292256a7eaca0906e227d27d6cfad1d913e56140828311d13cae0658ba705062672672d1151f752aee27380ad02d9231e0ae8ca712b51d7614e831c8e7f33940bb46d782ba1cfa238cf2b069105ae0e28b88825304ac36b40cb819642bc094862302b21d72094c1590252126c8ab878d0f32338c39d874f227504a606588c702d613a40ac816d005e1a14094813b0dee1c5c37a8825105213e405680a3128611c41a482fd125e06d43678147035e357c55d870b1ac23e543684129825204ac7ea44718e8a1d1c6718470a17736143ed90b58e9e359a857c9030936453c8ab50ab8f1a1e3c6b09154a15316fc87a48c79a8a1d1c37e873b19c6056489d472f85320d2a143c287215e42ac46346d78dae1cba84aceb10fd21d3c3f08df50d0619140ae912719793c7e0ae8f1e9ef30a341a544719ac2351427c815909d205b46c4869f08e20f4c3684eed91ee06d447a4e5da176225a6ccc0a502d935de02e80e2937f0dc472e8f1c809b35dc05b404786f233146bb80470099206e13d89be8197032c3f7c9050fd70a0c85a475d8d0a1bfc3e787db19c61cec3a7913887ef36646c440d18c461e0a065ccdb09d205641fb875d10321fac3f788971dda188c06880cb112920662df84e9014e10840b687030e0e1d943ed90a88ebb0fdc66d875d086213a40ac88188ebb13a40ac875d085e20667bc87cf0fb2338c382817702da030405081228ebb3f0c3ae881b103225bc4b8862301950fde66d84e9131643bc3118783212a1f3c4ba83f701a2431278ec4051e393f567ea8d5ea2c3034c1419086a2bf0a04141889aa15b26044ba83c5070a034c8568176a2bb126c8ab416b82b205aa701c4e11c05456e207860ca2b31a1470b869c82d713a40b5515789b6352269dc2831a753b662358ed89e573cac6df514f8f1a1e64671873b0e9e453a8aac4e51f2a1bca6adc4e51ab5454e704816c9e7b03141e28f3d02d93cae3a4846b1e5545460ac8da6a29f057489dc685227305dc893c34b21cf097418f44438832110a772c0a71dca3942744c5bf14191c36656864705f21c32524c5810afe292272ed1271c6d395e1b88e368887137c1b8857f088538de24b84df08a537e632d8e8882eb0a542c082fd02e9320e6418bb38aae0dea221c49d08851f5634683370d8d1e0e2728d848ef718f4317853a8eb7352c2cd46d5892e37e2333c61b0cc5199620c8e368bb72ecc4b145d9894a10ac288457d84a2093c2dd8e568887114c3bd85890eb61f0472e44418b0219921f5ccd30ccd03460ae8d850f9e338c1fb83c3227605da065c4090b7e0f1427284f902ba1a146c290e70f9e1f643ea846508da11bc22084430ed244943b387850cc60fac2ed85d907ba0f842be80cb01a21e0c01986d49e571e1476c475d8afe16fc2728f79212a1d744be4eed9f86139444b889306e2188c2bf84191e563bb25d9c37117651d5e1c2875687c739341f14e45a2720f8a3aec385078a10643e787d90ed21d9c3ae83eb07c2391406080a100ca0472467c5bf0b86233a8a6c5210bd9343624f8d0ca29712941c6842b0775452613a834ca28f108414290b89ee310ac1c684a51ee242c2373c6e70dbd45162e183e099cb33940814bb3976633b45db4eed8ec61f5477651439e961b128a0c46d0da144fe32c86c4a27b0f1487340db885e036a89dc0c1197d44e61b7861b20fd44de30d82f5059544d632382f90ccd44ce2a6859a839b0c140da81cca2630f1433550d389ca434a897c6230d39434634284e521a144b621683b2a25715fc20c860ca253102406990b69dbb087412741738812034c0b98edd216d449e3b7877a89731dbc25c5125878a1da4379912388da378279bcf371b0944860ec83910ae6100288fc5270a5e166a88ec56b0b35446e10a8cff04354036297836b0a6a0db480651198a5214c42ce5117861e0d8a786c04b1e1944561be837b0df200fc2a8821aa227156c1bd51119a9640120d2c3b70b45068e0d181a50645304e10f85c31825443e0da82cea027404c164510d811e038a885c65b0caa32aa841c57f210544260e881d300be15d2595c5c3052202a459551078fa6123a6f5c4091bd544163df91039ae63dd204ec09d0451073603881cd042912ae0d381ab049d0f962e18bbc87bf0f7c25583e49d4318fc7505101843608542b68cb0a1070a1471647d7a1061f5a87fc29d064143f60da82589d2b0ebc74a4e03892e380a87dc5af0b9543e62a6859b0a56172a87bc5af045143d62e28a5ea1e7120424182ec80ab)) (q (ReplayFast.packedGroup 6 0x13440c651cf83223ef22d0c5510b413a5e2188e96a0170ccc80551cd9d72123285cc5bf050642e28e5c16103093b660a986591dd20bc42f38cf89b7b16fc274868319ee36f43b546278ed2338c0ac8ed88b7310bc2dc424b849641821e0c12b08a2184409d83c10c4d04e60958138a3932bec1ce8c6ea38f05bc2b980e71fda17bc2f68d210a4636d246fc603073e237a6d1c4091b4547163238732a013416c01b47c789361f1a28ec191199d040e8dd90090205068638e86b70342147415051c398ae198462e4ebb89ca029c75d8fa0a383014401380ef00d12f9604b8228961f2f9458740478942011a8c7c78d0f321cec3a7831d06920a748c74e158d0605641fb834b08ee38521f7c7691ae60fba092c4e91a8a358473b81251b09406e37e87cf1cee1bfc092c133024938161978e0497bf07d48164bd397a62f7c0f48bc297cb2f9480d8239166d2f9611f823b164d2c3e5f28b0f203546fe3468d9c8b6f16dc11151bd865642028ddc4d9083e142a8dcc4f509b23c8a712cd391d951bb61e2840b018e0fb43768e249de713bc34686ac9da70d0c05146cd8cb21b321f7c3ef07da11cc7694dc98d7a372418f45b981ba16e40c884bf09860fec245818482f305e40bb847508ee12d425b8ef307e146de8cb8f74a36b03b42128a67084e29fa8d9c149236305641fb51af8b5e0dd26c1cdab1b0645728d6c4dd1a9146ae05d8de282ab055417651a98b2616346da4e5f82ba1a1c72f850ca21f136c28550b7802e0074071509389b6443a684c409216d16e60c89092813b16e404e4d0785be341c68482289993101466451a78c9233220a7c495029d46962c686749b0f136c6c39156a347128c3198d46a0eb05746b98ce30d0e41d28cfc5731a4535de04b8d769bdb37b48cf4ea58826142c752878c9e13034c7844e159c2a1d12839cce31ae61af435f84b720e536a66b98da8961f08f458751a18c9e19f28cfc78d0a1546766c1850aa3373c4410d51998d061a7a72dc98f1d162632699c41101a6178472d817894cb29946998a6894cb108c53251979e4a1f9a752c76919c603140bc817708ea3a928cac31106b5464e6718ff6a19710b48655191860a086a8c7c2f505d93dbe2238f6ea2fb09d41a5444185fa110246ac4290a19041e0508106884b109446a842914d11096212842311b543060d690c0a24f1dc434f510f8d0a42ae2e0869ea03f034c44a4ff782ba3cea7acc55b1d053c2636285d71cb605dc25784b50a0e3c2c1f64efd8cb20cc43654ed9878a03147844e5b8e1e338c3b7878d1fed39267ac85069a67108c6994e2d9db21f82532c41114c9387613f8e2c87230e442474da38bba3bf46f04ce580920eea560c4d9203d176e2c08e5a82d3191c17d8e1c824717744ee40a382462b0405184ed199e259c4af84190afe05a44b6846712c210bc2ea85da88cf1064852416989da333c4af89670afe10643468d4319b6145c2408963085e1b1422189610bae186c1e283850d5a16ec75b40a38146048c89389651cc625b2051c123224e259424d84e71a92028c4b1878d0ed2338c6d5894d02d224a418290ab19ca257a1d2c32b221d05a6091849b224e139c6a487910eb205640b4895f082e16141b88467074105a6091849b224e139c6a4878d19c61e4c710815912ce10742c081770182034c13f89610c1a10b472440a3a24e048c4b2816903b6126c2738d490f221d643c78d450f1a338c408881502b203b48be895f082e36242338147028a05b405180ab0d9e1b7403383a50afe259a0b4c12312522b04277912712ca126c2738d490f221d643c2878f1a8a1e34671815922fa257c20b85851b1205dc233847701820e841d2866306de01946d1861b08c604cc0b4517d9b56253432c8445094236240bb814301a639f44b05127824623ea23cc41919ee17741e283850eda3bd42588478a15b36b423184a10df13b666fa831e9a67103453847c98c8e0be43e4461f9ade3b641a44123824645f4699899f0c8a05647658687197a1f843f48df50e9e449a091c123072e2b0432e868d215a15fc30f84ed177646366a58cb1a26632c435650ad9582048c1cb917d0c3e13b428b842f08060564856518b85f225528c4c3711311187e8c48ac10c3e2e9a8c4d17d0f361e643a78ac1069615ec8c2411d816204728c3c28f0695461614182751289460e3de834aa303108c286517da2fa2b028bfc47f07f545f65d38baf065609d447b43818abe0e02159c219056608528bdccbb11f11f2665687c91bb53aae22e8eab1b5945e6798874c9ceb191473a4f97881a3e5a789c61b1e2545de09987a89f5b126c3a2874d1ae6367c7d64f2b835a06a41794ed98e8e35147144de99b0632b26dfcae90c19048e0918ac109da05746678517085e25d48b0896e957b18fc686453f9a8612046f441258c363432091c1231e56240c0ae8ac1157a14fc17e892f0c3e01f484380c101a625fc21681248c3f09d44a1857b86562eba29fd08912aa0574414882509f238046df83491332050c2358477028e05143a287470e9219646718d450f0a05dc76c866901820324069853f12fe0e347628d030786262427389930cd6187c042857b0d1604dc74e41239e5645dc3c6878f0f32338c6a2874f02ba05dc6b380c102ba241426e80d302da2604050842d024545de24d917589b2) (ReplayFast.packedGroup 6 0x1d3c6cd473f8e7e46ea36dc385080a0a0c2f0912b0db63782658cd4908d6357a360c4090b7e1a0c8cc85dd0d821f3a3afc75f07c12ffe2ee8bf31d9d1e063c0909097e7427c8a087e0972f24f42528b971ce617444a485bf1f7a23dc05d8de311192e7e69c86bc973301046d98140972f272c7de80bb1bca232a5c8c7810d3d2e3e75c8e52960b02ec5824b8d95ba19da5c5c19706862d325c3c33521d12e0e2d4914d1e052de63468d4b09da3e8c6584a21944628942bf8a2096a3212c3bd40e78302039a581c37116752c0607691aa8d6f056406186b695bb3a44686907f0f3f012474a475382b23ca46978d888e7f330c7284735831e0d8238ec343169a0d8237dc4dd02b23922369c173081211d479f46b7850a19fe053873e8caf18fc77946258032008c0ab90a08c232ffc0fa8bf28a8f19348ee8f610d8d151627f90512212132478a451b85ae41421e0c7351b250e060ae91c483a3074c82886571c8d05460e9904f03a214bc004815082cb007c01181651edd0d960ca8fc48497139c79e41a18d660ae435640358bc61bb2014cde7056e2af2002c5511df1000610f8b9124de2e0c0008b950a8e092c1cb8365057e00d45bc400184960e5c9378b83045633ac0ed8029171e000456e8211040a2e645c58b870a7a17fc2b2858717221e7c16082ad0e3a1adc5cf8b8d0c220012000c029171e49bc5c18001173e0b045c84029a4de2e0c15a8b90800349bc5c1804b045633ac0ed824b072e16ec0d08b87040e40045c58b99160217fc3308b910a360afc3d28b790dc600a400041a1a4de2e0c1158ceb03b6092c1cb805307022de4014806b0dba06845c682ad1721068609581a0870349bc5c182bf17210d9615f82c116f22e7c1b282c1173e1144369424b8ea62b749378b830b7608ac8008b8b16022e441c0824b19d62e645ca839d040224aa1c0d26f17062e4415f81db24de2e0c2dd90011602010c5c882c1173e15143a98add16f200a41e08b950702113415682b5171a2e3c095861102761bd437d81a10cfe2e1c312820724cd1b4e36982ad17190f06014926f17062e441608b9f0a8a171415683c117191d4e9378b830b7608ac01e8211173214f48008b8b16022e443a98205170e09845a881091de11d4e11582c1173e40045808211173233ac5ca82ad057e0ad45c68b79171e184401a86610ea60e645cb8117160549c602b807e800301ac000805101da3bc45a8526f846a2e82936c451176949ae01f8f48a4d302a40568886a4cf19845cc5265a4c2498e5848ba7045e2e82930c22b01752c0e115900101762c065818b0704622c0292fce4b1acd49760ac8f3aa26b056426e918299a3125c311834919a244d292dc1250e8d396626e815b014a39642854dd79e7632e46eb4f77894a10ac7bb83f8a0ef1f84385868720ed463e0ad918ea4b312a4328830d1ea1495e02e80e49d673acc2474d97a0ea365a1f7c3ef1ed549566e28e268c331a3c30c4fb589d23ed2929c7691e3949460ca83fea49f13ac24f863920fe48746c8524d832a336a726ce4d0d3d391638187070eca1f6c34f869b09663912925c18f06c50d660c78358a4930a74923c1b505994916251863924870c4471c5241827e011a91fc013016d48f625381930a3148ee3268d0aa47340443bb5237832639ca91ac15b0de548ce09e8daca46313bc269522f99c63d1a35dc6fd1a8a35cc3c786bb08d23522916ccab237948ae0ac816d0dfa338c6b992299e8e11dc75752278d0e394c912c7e11bea48026f7c79b05fa37ba911c56b0b3d488625e848e9e7b0564053840b1e790f2e2d983ca9cf339e48ff521f8952167a8a1c3110952193471c867d0c6e18ac8d49142a43b154433a521b895239f290cc3f50bdd45ce326917307fd485e0d681a905d130ae2df8608981730ac1338c0a96ef30341368b7699d31a0c69c8ec8996b33a42d78cb485230c9c31f84ef20fe1abc35885570d22173a145c091016d0a26143893b0512293c14888c285130a2414588da979708dc5e551638a42458a90ac2130b45484e2db8f1b0d89344e2cf859d0ca2344a888c4a309de15a2701c6230dfe388c7014cef8d1a44420a7c371029d0c061808cef054140b62a4823f20591b063b48d731bc211cc360521186161944176473385f61cca855c4e92155483e20e850aa41b399c905cd5521211a8672686a0a413129c18884ed064e423431a91df0ad11cf639e91fea40f1cec8ff5205807a01fa3b8c7710a191b5e34386d6a4070ca41ad520182b642fa8ffc685217d47f63428cb6a3f731341a88c38a3f3126c7615179a2f20d2a798c4691e6147de3f086baa3eb3484268819d033d11b6385870f0da21dbc23683f0a3e7065c6a751f18dfe04cc14e861b059947be671873b23db439c7ab51eb85f20d227d7c2831f5d47a673390b50fd1479e03081d49b171e643a78d8a9e6f1a1479b43ef87de1e326efc49b1bbd15a635886770cf215a474151e598f22f9c11a8c229cbf397c83a878ca3c702b459c51e1a0e6365a755ccc51d55477e31b854d0ced477632686caa3b743942318dad09423be28ecc56d19f1475e1d7837aa3ab08ac2e7475388a20d943a9862483af1b640eb805f091d16861da85a0a01304ac09d42a18c220a82016c02d201201a20d0c2d303410eee7f98ff10775474e0a986cd23a3)))) (q (q (q (ReplayFast.packedGroup 6 0x14d400f82291002034c10f8b5a8be7056c40f8885054e1fc4415882306220fbc407864d09fe189440084a902923e5c40e43ef86661cd2153c1cb102d09c60e588170d72221440f85350a5e178c2f987f110562d4c2808b59018209c40a98f830f8212a4411881d081a0fba138c5e30a72008c2978019054e203c0ec86491d8e1f943938271043e201c40183251805200e0e2825b100630c418a82d3186d09c629a801f045209c460c81c505a6200c1878c1c96b314d400f82290a72008c297801920420a9c40781d916b22d7c60c8bf105a60c4460e4b5f84ce09745fd4b5996be2d6412d8b6496a714bc29a85f3003e207c00c880101d6034c5b98b6f06a614d400f822916a62e745d24d699ede2f5c5e7822f16212b668cb8d5283d707f40f58bfc910b207c56c81cb102e0f147c984a709ea208c3fe880102b636e491b8f83110a210c407866b0c9247da56cc1cb103e2b6440b8d4f09da0da4812817109f606540b28681078a057427a88230fe219ac3858f1e95b3205c7c98ad910461fc441d87fd09c23cf256ccf9302e206549288fbd09822b6441d8823105e207442185dd0f992b6625384fb0c9a3a6431241cb9ad2129c56c81cb1076399440741cb9ad2400440082d1094e13ec312864d0396210a56cd0011002207c34b85350a4e0f14272882f0b9642442df87cf15b23d026b4cd6910554006800882e910b1a1c3428884a00335a440f84f510563e4c3fe882302b610f427190010fe206446a7883b078a1a143c050018ffa3e4c4118f0989c6056c14c8e5f814e43ba6b4cd69103e200472f84db1e1240042854f0982ba410a72fcd691002207c1b4883b213e409472f88231086124c326868d1e1135a640f8d69214a20ec7f68f16a14b193428090a5101e054c19a87c1104642f43c6873b060e0bb414e91fd0ff9429626d86850a72008c16882a7214a1ff40ad8d7922ae0bd417b878d0f1e1e64401873b1a8a35843a7831f1f42021434e834b045e04cc30d9247100d42f68008f6aa14b1ff4232868502b641ae20391b90f1a443a6b4c36920d6136c42187fd02b635a430d90a5101e354c70587e10922124c6a288230fbe0212852cf830922373c8ab506b9076207c1b490251086208c343909f20d63daa84fc81f200310444174fe78d0e177435e487b86d221ec81288849fc70cd47454f9386d218e483f47c18946194485047959f26188c3ca87c09fb736e47e2c68d02c93ec619290fc9f1b063c197836082d7063c0b54f838ca214040a990a0898b1324262848e897712ec25e856a9edf3dbc11c823318213dbe594822d16352bae2618aea9ec3178453a4ef3823202ea6e2c4a70ce91f361c283710f9932be0608cae927f10a472c475f89ea0f14379c6f30ebd24f615d86d99942093a265c08f1fc63f6a1a8d15708d23aba0b5c32706220d8a0a8c92506a20b44402818f02a205aa1a8c18f124a0ccc1a8894b1aa61f846b082fb128e0bd40e282d11ec2252417a892511ee1bfc30d867720be2ff413f894486a30ccc4a58925038a063c16885010c92354c3f187e71b8a367c71382d502863bcc4a383510db2413c828818511ee130c26584cf07fe44242008943095224fc26e8507081a24f2779c925038a354c3f18dc51c4e1e142ed894486a307146008c0706a230126b8c1f117f934e688285da973f08547c6821a96f335cc6a28e291ae129661418b9e8f9313646a987e71b3e101c2854479929211e43e48b8b0322353c5cb85b909da1474739848116f229643468db91d9e1b1449d8b831a720684632857f128929662dc819116f22e5c276851708063bcc52f8a590d0e469a779c94b214a24fa778c7e50ede3c725c5c7c908f2252447b8ef317163bc47b78d3912753dbe17a8f609de33bcc5cb8b8b1de236e491b8491128e252c3438e750b0a24941878f61864e0d8a778c88d1de224ea779cb8b032624ec69c888d1de3056c1a487471a8a394269cc2f9128d320685e860a9717353c0c984a7111a23dc22d8313127618d471c894512960a6469c8d528f93320449c4479929211e43e4819517153af60538ebc8d6f108435b47c9990224e423c8197121e24ec4a488f708b625142768e97127a1f244a384a70c6a0c4c71c81cb12953ae62178c92944318cc358447999022524510890f08f22de66a7894688f313e46a78b9709da12740518365127205243238945127e15fc23c8bbb16f2252a510c949190239cc24084ed0a2e2e5c1cb8d4f1442252c487893911ee32b438987e91eea2512510cecf1c8e2eec6ff8a2116aa030c44647d589021f52640c9491902252c7c189451b621a34690893b0cba13b41418eb9072e15fc62b8ecf8d1a463275ccb97032e3a5c49e4e499d2e065a6feccb3198a01fa6f5c385081e17747f38ece9717065c1488b8a9b13077c61a46198c5e1862640c9491b12320449d91851c4932064a28dfd09da0d94640893f121e034c6f54dfd8c8a23dc44689450bbe37f449d8c81121e056435f8d5f99723cea640c9450bbe1ae42768193065e357c28b9219190137f66fe888c9bc70a0c7124db3850238926c4c9491b12251c6a78db30686468c5a64db3911a24ec14089451b27177c6974d89929213b44a38ebf24a210bc49d86b9128a177c2f7918518b5357e0c9832f1f6134be3438b9e99d7064c66d4cc38f32) (ReplayFast.packedGroup 6 0x423c7d484931329300e5d38353188d2ffe0ad84e922a61bfa5fdcc4716e209846024771883a1dc48484bf986a60d5c3514bdf86162f7c6a3454f8aa2153c6d04bf788461bea095ce170d3d04a6095802f02520a825f8c19b175d2fbe2ba885097d71934253861717bf153c33e4bdb9cee3e648fe4bd982de30125e9cbf504da31123a0c7410f312f4639d874486fb16fc3eb909086f71a1c1a48d6f1e621d32112c37d044a0dea5e3c2470f152f162a891d6978708ac78d4bc18ae607545d2c0130be12e7610b81ed12492e0616f8ea296fb06040cd4565807e419a0f1c54303c615942c34b75822e094a223c5670892111c2a68f52964f16a42f64b1f80a203d4034447d88f611f2589cc43164e08dc6074b0b961608e411e822f17a12c2e5858b13045a2c7a585c23104762c2a5b9c1590d06375a071c5210a4617aa00fc019003e038a5b7c4951be52376210841d11b92d1e5a38b43190e0f646454b47968e32541eb8b4a968f0f541ed8b4696cb0cdc89f833c84af17ac691825680d700ac0d7905b00d52d7e276902881fb009c07e806896bb04bc0a04b5b862648ea5acc37b1e7248725abcf4b1e2d2d4e3118e5695ab023c08683f524ad237e08088de959706a48e34885883e3aea434c28510d1220e274919884d305c413448818cb2484a43fc23917bd0a9e26c82a690fb19346e248798b523692439c20b20b921c6806806e90df0934797486d850209dc49d42b3860a0aca435c4f5224921a60638eac80db1024036485d818e451a42cc4992301215e3068ae91ed521567bf8daa90a33e9c0ec805f19f9207e0ae8e791fed040e20f8102903b05243a94611808a41a47f08f4883f32df462e41e983f218445ec81e917d518460f181dd18a507e66048bf703ea2f120f6c1f9103a2f4c0f281ed17b507e640f861103e207e45fc481f97862f040ff8bc6903b07740f18d88901f16bc68b48079ff622642108992844b148c11241899dfe0622400c549205d1fe60ad9166831306240b182208feb06d466c47f389da065c28b47818902391a3b6c15902920be469d445d8eda1f8c6f542c59b420b1422e4751832a3ef218dc15902ed039620384d908d211cc2838f0b1bc101be07288330ffa207c037831b0936056c26e882f0822141c3c68ce31ae6118c3c0875110851e0640f831b105e137424d84110a0e1e3c6b09091107514e627f853888c71a1c76b431b905620bc3c0836910461ff418d907f0e6a118a3c0c81f087a137c3c087fd0fe3056c38e47818ffa20ec0ad806f103e1fc426f83c508121e0442147f189da13ec7ed478189ea1a1c5ff4751a01636c44008ca7101d17a6181835a8a73402c7e24415843e09ca1f5c30321a909ce0e2827317dd01be29c881700de1ff43cd87990e9e07be6b3882e80df03940f7806f20fa20aa037c81700de1fc44178f090ff90fa632382f907d501be3fe881702b601bc44b887704e30a642738e5e80df01bc40f8011003e09c42f4887d0fea105421b83e88bd30da418d907f08c704cc30d852f107509c60f784a108c501be29c81ef102e0da403787510f3613743c78d45010a04cc3c085e9094209c22f4c5e9112d1e0626e879b0f1e351404281330f321d3c6b087811b36225a3c0c15b06d21284230861b0dfe39443fc47518936214442a87f3094223543c78d6108c6424442b446386d213bc231406f8a72205c40f80110046007c00c84d70ea221543f984110532377c28588590f1e1e646b0874f1bf6215c346878100de200e17c83448f03207c26b8ea5108e3fb477447518fe217a6661879a8a730394419452f89d239dc38387db1b09118e31f8da083df0394419853903de14bc415881f105e126c208850d0f1e351423181331d6a1ff2231c4ef06d218fc231452f905e14e440b8751103e17a42f080e510da10cc88f852f0afe3fb4648452f90da10cc43588691ed61e343b4881f1f9e14d400f852f003208a42f69129181631fc42e833503b117a64368433103e0da429a852f0bd2325c64385dd10e51d46072881f10fe220443c84111c1e3daa0f7c53903dd190626d8e0f0a0d07be41780e5103e07bc43f886f110610447f4878f0be7358484841ef8ffa056c072911f103e10cc4368ad5192607bc2bf88710d0a41aa29cc0e5223e205c40f83690be620bc3c08539063641fc16187fd02b61d4441d8acb09d21c7229cc781105e20cc88f85390a4e19043a8882320f620ea3c0c82f106613ec88f8011004613b434681651a421cd40a0878106d21d444118c9b1702114464447818ea2203c63b82f90572319239ac3690c7e41fa38ec68509ea0f143c045f3905e14d429785e901ca447c40f88430bba1d4464c458b97da2d2c1198c2e88bf139c77244398d0a463a209cc23188e08c463c43e9816e029c5a3427189de1172134c5030335072e19a91d282af1a746b0845e81d70cd4690815323a103960e5881701d603b400c8157103e09c420983e9110a14d400f852f045209a406381d901c909a67f68efc81cb007c00c80e50a6a14bc21c85ed16ba2d5c1348b7482af0fa432684ff095242847f6802300323bf4365833302ad0c5625483151ea10fa6138881f108613641e283e9105d0a9e249858a84e3221441540eb84e2210c3fe82a7103e1fc492285f306160cc47c6801f003203ac8ca83250e3a)) (q (ReplayFast.packedGroup 6 0x2ca47d047239aaa3b2a38fc0ad0b86087c13c82410e3e1c8c39d87671e5a4802777c27f18ad074e0e989009d53002491f473d8e7a178c2ef8a9a93ab10ac28c473d9dde2aaa0e9c9d503a61cf40c98ea9080613b47d18d4f1b72262c4b88991131a119c4be85b92106225a0e9c9d502b61cf427684e71232262c0e9897d06ca1adc44b41d389f20f1420481d313221a1c2ee8fe71f8b1f843f286d10ede448a0e9cdb103a6254a298c5310a6e17b24eac73d13aa36e44c78991241a262a78fc7cf0bc221aa4eac98f1232262c84887cf19c63c7c84887cf0e7a302c83a89d5112d3e7e19283ea9e4b065483c4ebb8c9a3a7681185aa996f0c4483c49d5832a2644198830306c1040e0538102886f431c21b473d920227544c4873d196e402c4c884e702d63a6c44b8953083e2b6265bc4e71232398c4c88db112a636ac671878d0a1610744c5473d931e1a14411882102b6139c74e8f25132232dc4a98d530fc237d439e831f064a3aea792c64d06663f048ee86951f8a12447cf4e9d8d0a056c48c91671cc625044c88e9d1e4a254a74dc32f1d353f2e25f84cd0d613cbe056914493ab26247e58c091e5e28245028ff50f1a338c6b989d51f33399c50549d5a01636c44d88dab13a93cbe4c48fcb1812262c4c78ff50f1a35cc7cc8db11e5d3f5e1518fdc9f9726246048fc58ee2262a7c8ce511f221bf27d4c0c11a1133a63428ce89f3f0c4432692430cfa159c6c64d5f82b23cec65c8eb09a23357c6884e2f859609540998e2e8bd30cbc2f44b3f843e2cfa7ccce6713213c9e3428f272155382678d85b71e29366634284e9215638246cc4f978d0e48947334f93843a43827c3c42721053c2e0ae8dd69d5b2f4485f4e9d86620c2c785468b8b7640fa258cbd10639067e756819e871312c43458e9d02960e243bf4f7189ba3e7a7b7c0a5051a43ba7adcf370f353b7e6d586851dbe42aa7a9c7990e9e45f2658c6fd1a8a338c3c78cb09ea319245f64f4d86522eba585c21f16153d0e84582cc9e7b056c6cc475d8eba0b2a72dc2d102b613744b1898b1ace1d143a3874d0f7a1cec6a28d611b3e2464094879b066a396a79bc78d0f1e1cec6a28f359ac204a273cc6870d0a2ab265bc4dd0a06262c4c886871cce39e43f087e702a60cbc6fa8d9f196e30246a44cb7a4220a7465b4f3189ba26446ef898c9e5f140c604815b09ba254c4c58f2f2016263c8a78f2512813cbe26e8f5b12313c9e79a92009e4b1a140ad84dd064a319c19989191b562cfc3858ebb843a3aea6ddc19d1b753c7e6d589528e7b056c324898f0e7a2502785c32506b53c26792874c9b9b37345564ee595c63b5e1138ff89d7735146b0816d0d3e02848704eb59bd21e6a756c4d11a413a963c791ac9d370c9c2f44e7b850644d273cc5df123241cc3c691ad08d611a474d8f469cd310a48db4e53814a059a726c3070d4538b630d857910f938ae2ef828323c104a68fe86ff1cee04a47d04d6f82b61a148b3492b9ade24aa70bc259049e45bc87d4dfb864a3f2a162c6f905892fce73487ce88c7118c1e28bf2986b178484d4c1b979a093c49241fb924a2bec5f381fb18ed2dae5b58c3504ba306a6b8c009002602f2603d1c3187130066238b139626308a5f0cc0704b6309a5e4cbc9182e2d9c1338bfc97932dc4573c25d184507de57381f720a6077c61c81dd1801077e0ef8d7095cf2f845ee81fd03ca2b9c8298bc895e707dc5f08bdd03fa2b9a0fbc1f715e607c457841f783ee3d326f9c5071bd71e3c6a28de182b62aea687c3111f0d312e29d8c2d89de1a3c31686b09843003c010814121812f5e00e9064963313d48984b13845e2ce2118cb1304622c641178b3696333084118c23d04622c625cdc44524612c465888bd6972710641b883de961700045cd41898312087c5c9458b9616162a612c15b1821305604d8184982319145f6c687043e38b47294be98936141a590cc15164208f46164bcb8ca235041784b17845a08c45f6423384662f72586c5a91a1d162e2c58b0d047e2f2a586cb0d046a2c5a5ebcbe917ad011e27780468467305c1198b2c965341d437e45218a422ca25f4cc4b046a304259fc15d227236aa588cb1117d208b46124b1184623f5a290cb3f04762c4211cd003047608e45a543a78a420e9a2cec5530b3937162b3921e8f031e04739415585d215cc0aa4da18bde038c7b846ed8bc21bb26cdc0c71a112dde5bb8c9683a705240b9415583a6075432c81549b13056c79b4d6f86e224b2237ceaf08de1a0c27b84e902b248a4915870b1ac2220e36883d31105351e9058d52924f249c4864d3b9c1e32a2696c4db212210747934ce9a3fe170439d8f42924f249c47a8ce9125d348e6568ce30e8a359a674cdab0e1635147d0868519c61e346b084e919bb443c1ec869e99ab32b43858df523fa0a746b084e91a6204cc69f91371b09307621085bf1839330e004830f03722e7a653c1911a9d328e715860499370a046744c998e8e366a64ad0c50689324e73d8d98979f0be466a4b5d96ba0b2258dcc9316362f3c11b8b10963708fc11a8b1a99272cfc5f482331849324662e8cdd05ee256263fd07f1a5a343262ec92919ba24ca629c54303f6328a622c903083a241261bc9050bc223fa618c52120b1307625a84b71c9a0f8260ccff115f5302e0ad88189813) (ReplayFast.packedGroup 6 0x46f42e48d631a8a1d1c1a28843107e0bd42b44c939f02257434b80ed1716029431a84ed094e0a642718843107e056c79e870319261d9417a82f70cf219dc49b864f0b2a1664741897b0d5a16ec5c944b182b61a1c258475d82661d726e8c4ed01da1a5c7b7832b06961ac43a286811ba10f2619583c891073f5c44184e302b6226c82dc2811cbd3f5e7eb82c323d226927ebca591816220c16188a09c6338c41634575891e15d48f34f6f97160d2c7b78745096e3742729ce53171538b68f48ab291073f5c716888320b347a44ce488389ee138c21e868302b6296482c891d245641d483b87cf110541662dc898120871234810cb190fc13f5e16189a505861fac4cf4e2d9c5a3f5c6e589969faf29646e589929b931cec6b987471b9138b6161899f058630a627182831332124c8bc89988f7719e43dd867c978f06a40d38214972b2c744ab4a598bbe1a0c52c4b1d8bbe2962258c4b1069520ce342812a90631c2c33fcd451bea19fa161c2c32042196471683431fae247c82189a109da186441089771336391c276868d02b620c44198f3f13063d2c31e86ad237e155c5e385c9128e087c20c80ad06e230a45ca8ef316393cfe0698385081e3cfa821c2c30fd6266a81fc191033d4086161895913363f5c691891e9faf0b0c4cd8e2d09c60a0c81089a1069626343a287691fae029c44e4fd789da06442dc851d0f02260c8b589769f070a0c0ac91829e873cac18282ed1fae086a716c2c31c5a1e6485a899a9e470aa41794e6d8cb20cd48374e4d9c8e171c6f84bd397a62d8a716c44d1812138c6a48994982b17c47b48c149ad7339c5874d6382b639423dac7b512a934ee6b1915696df1f3c529c4f51e451ed617b892e859b06b40078021034e050416647799b6a3c52380c133014216ec7a1467f9ac23cc21d4c4c303090c064938a5285870d0c16183010752226c8af8701032e247475381590186100c33f4701a2be0ea444d8bb512ae056c253864d09c6029c7288c950e020bd417b87790c2e19f4498861b0b322dbc4ba43a9894e0d0c1d481971a860ffc2608f150bae457c3da8e2d06951ed649086b7113d1b2e2768f170d1a18d47f786b10d5a33041958b828753457c1d48ebf08063c5c2eb84ed0d1a129c326834b0e9638846b543a9a2be1b2c1a587471a8a138c69d815b010a04cc1d4861b22b2394444f43a9894e193427f861706262b1c5d381f902fe15441d492228d97457c253864d0d961b1c2eb84c10a22100c69d85790c1a42d43da4d3b894e193443e867d0572311a5e8c7ed0d452ed6253864d02a60cd47c18f2b1c992d7e44c915112350c06161830122be124c27191788603264c44c8299068606745d342c386022f4465381910b72473c8b983350585114678a861710fa0c4c6a58e6d0b3d0b0e25383ff09823c5425e91730c9a11345ac851906862ed41618451177e2ebc196863705720b045af867d1a96167c5bacccb10a20c665ba821485872dec5d782c3056e185a169c26f05a60c625e8c30109c62f4481f84931a921e343c787990e7635146b0874f1a76255c0428349069604cc17a82f7126246140da8f31133a18d41d2503f932640844cb8f1713260a0c81f832b188d40fe4a18f1b21ad408634284e302552f4632684e302a60cd47458bd10926352469d843988722672806c5830c192f463268153066a3a2c4cb8993060e0bb414e8d6717a247f2278d25f010902662788098a007348c4aa5001860e363430b4fe196321c2a369c0d30da50e4e30d839286030d0c1808fe1123a056c800819b12362ebc20e9071015a0cac4874fe19fc2400675f84311fdf13b478b868d0c6a185c43e86ad062636527f0c1591d160d0c0cd83371fc2124c8d6878d0f1e1e4c6718d451c423d1c55d81431e2e175c346864d0c6a0c1c30c8677109615e46a58fed105e48b44a24fed850610743064fe189c6264c1418e49175e02b419589429c5b16fc3a3874b1ac238848538e2d0c0d04ae14185bf02550c6e2df860686030c0418d89210fd624723c1c2f506910c6e32684ff02b20c6c4ce883b132e20dc14184a7210e0fdc8b080c1028642bc4c2842f0a2212f425f83071c760ff430b85e51b190c6e27187eb13260c6c30d861705ea34fc183895686371a140ac878322b21f3c671873b21ce0c6a1c9c3070c2d0c0624991750f321d3c3c78d611a8a1e3439d84e302b6359c1a580851af23f6c4ce827b026a0e4c8fe83011b093f6e4908fc59a5a2472798d1fd23e239da78fc4ad1e79396e1e2840909ce177c27b815b1cce1a1c7e24e4982b243ba713c1c51c4e176a6c5c78f1a8a3e724c6c15b21dd208e78f90908edb1db44c548219c923e8a3b6cfe11b163f6c410898d05f2191c3b68919050613b40ad83470e8e1d246a287851bb625c428e8e51112d20866c58fdb1fc2254c4c6882112323a146f18990904320847158990904318640ad882310421a3489f8d6722c21d1c4be8d451e961a5c31e91bf0656378423c4d8b93163f6c72d898d13120be46c5879a9cb7074c4a989891cb63cc2376c2850dd9118e34384f708c538d6346832b01ba179c2f2818d19561dec71a4fe98f9e466279acdf51e693f9e14191b09fc3074c4b1898b0fd6263a7edc1d312c538761418c4c9aab160470e4a93883a105c5494b29836a3ec47f782508ecf))) (q (q (ReplayFast.packedGroup 6 0xadc6f3437f85ee0dfc48c815909ba1ef44c589531c7a24b21bfc4dd0c6a0c4c91d8e3915261244283878d19c62464656895285ef0bdc48d89991c56264a17bc68d16b62622093c2b71a55012601482c3024e01241bf83b51c62056417b43b59c6224621bfc91b1c62397217bc73f112d0126014812705860dfc0248159215e3e541fb40498092190c1da804905ee190a1bfc12706fe187a25ac06f09fa1f021f1c5c5015a459c7da84b507c511862f0915a824f356c26e87eb00520d0c0cd81271c623f6c1da89a5133a256c7b38ded0bf62e9a1dace311cc22574691899e824f00a46ad84dd1fb6049c7c1899c824f1fac16180291ab619d425186390fbe0b447ed83430336137473d8cb11e6e3e8404291ad0a16028409984990806049c23083b512e919d67ed815909ba18e433a90af0f7a3d1c4ce895b1c7a0d24671893505ea1e3491d885912f119d673d89571a7e0bd461442f78c7239ec4ab8cad1a7e338c17a82f70f1a24c48d6923b093225d2321d0031325187e014891a867f3ca43a98d4508d63a92143c4dd083a46746564049923226244a9898b131e10746f4910e80530b0c19f861f0c861b2c7c087b51c8204cc39a872f00520a1c405883f0053390481280490c661cd475f84a71d2a19d433b864f00520adc7ac480b86f6202a143ce410c663afc34b84a7051a0a1c5c581ad003a069c0d5832b127a0b22397c7351d7e129c45087ed050e3904099837b111d0a1e7209025009218cc74a86750cee193c3258313245a0a1a365c8970d963a1414089911b26262a365cd4f0e5e3a2c0c086ca8e5f264444b872f10d7255c138c15b04e11cbe6a987e913161d3c39746438c3e190c43590590f6a269254dc4451bf921ae30f8643067e21ac4c6c125193121ae3da886b0d06056c0928dc9203521ae4758819a4b6359a3dac63915ba21f2321c2c3131e0b0c19f8643112d1d76720813309611cf625186392465190e274815b20b50dee1bd834a8c3f0cfc30f837f86fe1374729889a8c3f187c19f83431b75187e19f88988aeb029c26e8d8b23750dfe05384dd050226321bcc37908c10d460538c1d10310cfe161837f067e06446538cdb06a111a631c8d910a9e1f7a1a8c1910b721ae42f7873d157e0d448f48aa886a3139c27b868314b22a6c0ad83c523990cfe1bf82c308d20cfc720813310d60d44258895486a321ac720813306a212c626e86870d7602121bdc74516f21d1a1a8ce41026618cc343815b0c92187c6a982f50f6a1f843f48df50e9e264c18e9187053a0f244a1433f88d20cfc1bd83511c62256a1bdc6390946111428089550ca2054c18386430aea24bc25882ee86a31a0c26e8f370d760d4479a87e0867f0cfc26e875d153a24d417b837a953b137427b86831aa2382c35d87e108ca3e740ad8ad9079e1b423aec33f09ba18e41a1831302b61a1c6a986bb0fc202146fa81330eba0c74924832c867f0b444cb8d6d067e1ed2435c4a31cc9190e328830d1a4d0cfe274863906860c4c77086431d5e1f846a2833e872b38ec1ca446989ee26240ad868709ce1aec7ce8dcf22ea142c2328469079e2e3a072c5e301ca2b02228c41d236d0dfe1bf87bb08a11f7e32883070cf51eee0c88cda8d9b11148b78cf488a30dfc1618451155616e454e8409194e2ab4273815b1cf242443e7873d10d511460c885b9194e2ed48e7864d07fe130436284bd094e14648b98343175e114419682b90c6e0b0433e85ab0ace2dd43dd437f85860dfc36689991322390409984dd010a35143c7850b083a267a366c4e706fe0b0c36684a3133226944cf841d0a161e3c6a287611ac21f7a366caad154e34b4555437f85860dfc3668cdd8d1a2d6e25184ef0c66392c72046cd9312139c72f457784ce30121bfc7eb0946111432685010c720dfc0a983350f820c1c795848f1cda0bb433d857700c215d41528b5b0b2a36d41ca8f4b0d990dfe273864d1ab6394c4ce815b0d0a43444a2837f0e8e1d346a28d611b3e33747ce437f92ae18e425183491c320bd449890190cf6342c0da8e1d026611841bf901700122e7a6adc4e7132e20cc4c947dfa14e186c2df87df0d3d2a9620490b895470fec03747df9ab638a41b787de8fd70b0c3f5898b1a5a263a3f5c2c315461fac5524e5f9316394e20e8f091acd201640281ab1ff1392e71c82b70d6138c632883071a51387626e80851a8a1d1c3c78d490932359c4ba4dcb890606121d4c3a90a25371e07684791ca6392c7bc4d63832e2eba19cc37118dd0b0e161833923d2266a66ac949014a23b2649c4c31b8d1c4671882c88d7b056434390771b2e37d418f825f0d7a09743f387111ead0b0e1618339134512c614e827b096130a6656870b1ac237d46a283431a7a335479882f7065a06d4493488385020d160ad84e31cbd0cfe6fa8d610eba3cc40da832c8673220c614833f06723afc6a78f811ac6255a19cc2c3110630a419f899f194e138c1a186351f02255c19c8c9311350cfe4418c2905860d141a18f81067e38721a2cc2911060b0c1418d93194e0d144504c299ede0b0c6148dcb133d3dbe61489928ebb056c343875d01093d9e3248f6698530b0c8f48c289ba301dc5cf4d6385860d0c4cf8197085e056c3438981123a3f846d54c938d2e319c1958b8b051a37421a2c63509da129c14c8c930656) (ReplayFast.packedGroup 6 0x1db4161898102b61a1c8108eca82eb0d14138806709da05d474b80291d9e099c34b85a518ee0cac23c828f18ad0d16133891c84e3248c133c2c300ce13b40ba851d0b7209c43468d2103221e042eb851708060d1429f8d43090635f41e5847d030630540148ecf024a1db424b8ba117762d542bf8267171215cc2f685a90d5a2ef430d85ff07d2253a1a2c12500521db4271806709da0b0c4ba8981070a0dc44df8f130f9509c62dc806709da147441982c282eb0214285817500ce3a1444441758a160b0c09280290eda019c24b868d09da1a5c8af888f05f20fa430d91bf0d5a0cac23c926918722cb415b906903f10216450812500521db40428344823f2d741d2408585060a04475406780ce1af408f808500ce0494014876d124216e44c2815b0d0e410a08fc7f1010b019c16181250052355c3b6406786f6142c278811f02b2138c1618839106a26741418d6702ea45841fb90870e8e1d244c2847508ee05140a380c1019235143c28759010a04dc36786dd00ce09c4660897884e3125c2bf8ecd04e1047e3c1811f107e13c481f8920823f20fc278892109e2256c278899d05860be432381910b7213c41bd84e3092e26140ad86430e5e0a0c3a28935179e32543b4857f014225e4218807d1f52047a41fc4f10fe3142c44f478389e22692397c6470b020a545e744f186f61cbc2784441852a1102397c1590586188c271868501a245648f787ce8a9f110c4a744f186f6142c39784f10586153c81f80d10fb61d3c6b3891c8a9f196416186231112054c19a80d100921f6c14e874f0f060bb2278c2c310be13c4488854f19a113c616187f1050613c23f8c5b90586138c21e84f1107e1fc44a8485f85d6223a41fc623092e0fa2397c37b0586142c271843d1142248c2dc815b0d0a03445b789868a17220c1bd44fd9e4639b2220c2fd19a61102278c2eb12ad0dee09280290ed90bde74182f682cf457c3134125824a059c55e813309ce13c20b3c125157a04cc31f834306f6247427e899f0586056434b90751b2e41dc34387eb0dae1bf46fa82f505fa0a740b3831f12620f24117847886f7049427582c306f6267c322850b0b7214744c0872f12e9142e44d812506f6142c4cf483392f6267c36d89868d831394360481986863242407c65117bd202e6f782c28c4f3894161440b8816189a3f5ce0105851f7e6ee82c28f8300ac6294247848e203a3ded08905851ed62a1887e8ee7074c4ef475d808a3a523a9c79b058500a632e80288e7f18cc8884713978e466a345c3351db1190e8f582c2824b049466d461f89d6127c12c8251012601322a7c2f91221142e6d982c289630a0444743a38b8a190a162cb7104c2311a138c57f093a0e8a092c2c304e20b144ce899f024a3b2a22dc54f22390b1616182711032378c4d24271858a09c44c6899c84e309c4162c2c508b6064440c889e88b70b0c275849f088a0d0c0cb88191242139c0ac908912b6196414191611ace39241fb9087130a1d1c0508143018210bc73e8d45024202140998eaa858b267444d819102b61a1480d891d19c61cec8f6861e85870b0c01482c50ed90dee31f8cdb09d6127c22284fb0d1a195c8df8cdf0656173c78185ad02fa1b22162c37b058a1c4c285868d0d2e2af46f381330656371a1bdc50b0e260b1422d84b105322af4099837b0d15116e22d886a8e6b0abc1588d0c8e5f178c7788ec68e271c4c014889d0f760b12389c713005212c43978fab1fcd1cbe22d802912b11c4e014891e8ceb0adc33a46cb8a9e166a345c029134519d615c8d0c8c8713a40568e451575116e01482c308b61db230fd25b0695116e22d850b8052268416280291032266a237c46f024b04943f0445b80520b0c22d876c89fb18fc83f8abd027e13b432b88211e91116e16284fd08b6127c1628029068613b44d1899b123e350c346865902b2065c28886d31f8d13f622d80291d0a268a22dc45b005212c4715891e896300a44cd445b88b60b1424f82c509da00a444e81910a29116e014827113350e4627e865b0721114627380ad04ea43ba1dac15b1d5a45221c9c15b09d21a147d0831f0d161a7a1bfc6871b52354a17bc32b1956384a162c2c505ee0b0c014876d0c7e13bc01484dd05861db44cd828309e245e409984911b590bde01484dd134220cc4cd42c5805226520fdc2d9244501262748d8880530bdc02480290c72343409f907f09d6129c1a18cdb1d2220840cb811902363a541628f490cee0c4c15b8259161e07ea17bc04900520b0c1bf82f71a9e3afc32884ed0686065c410842f1232262c1c9899112e225f41c28cf71b461dcc23b87131e8d0e4e0ac868d12e23cfc4be437f858600a402482f7123205641bf83931b9a2aa21c9c98b050638544c8437f89ce0e4c4c790bb13150bde16182f712a646cc141898a85ef00a416189188093012401482c305ee0dfc1da84511c8204cc19f84b11245114617b837f076a137448c8d7f13210ed6183861909ba18d41a1868d1c7238c433b849109520b340ad8d4b1526141c3c78d45157611441da85270b2a48b422d445180de48b44a043b589ba2d5c42f8f8310ed0dfe17b837f076a114472081331cc61374698895c88a31d7449143b585ee0dfc26e83b51322262c4a9841d1bd90ed626e8a27147e1144520437f8c9a1a341bf8e411a52)) (q (ReplayFast.packedGroup 6 0x2dc405f8ae68ea713b47678c77120a43d4483472f86f6240c39787fd0ff64822397c37b12061cbc27687528f0728642f08a028ea7241c482890b0c4e31ec2f783650bb2221c7c388fc8e8f0dc44fb472f86f62b44569868d120613b486d80bf184636c4623817584b6097412f8174817f16bc04e80bf0451031645580c513b91c8643489ae8dbb27fc299c15d0e390dee47987110a662ebc48181950dba22d41bd8a168dbb24142728195159e16fc63c86dd110e241c210815d18ea1c7428788ff0bb243e480388fc8e2323ec386c7ef12111b7632684a71d3914ce299857a8d7b13948cc45a58b7e28d22bdc33d18cd14ce299857b032a2eba2bdc5a5188e1af44da8a170af6286235ec285110d190e5b88c191671189e2ef890a8b4b311c48285bf050a22d22c4c5891396171450b45898b7e170c23c45338a6616ec2c48a1113660fa450945899562290c557857b89ca41d47f445338a6631e22a7c09d0f7114ce7448a108a4b097c63d42bf85820afc856450b8a4a14cc2e643e987d2424227ec9630c4625a211fc22b17ba2cb411f823286b30cbc1ac44f1a0da4102258c42f168a3c84642447d8b8617144ce44719c462d4a231c5c516951146142827d14a111066308439a1ba319a1fbc02912c90fa683a87ce876b065457743a5805225b21c9d19320350dee1428c4686ef09745b8434989ce1024231417b82f632fa1a2c5df0bc629c219cc27d188d0b0e0508f9285533da463d4293801206dc6e8427183260d7a137c193175d08fe678823f18b1099e1bb84a11bf20bda120c7d321b1073e0a983350cb213f208fc1b50656047a0bacc7b17b22dc20b3c64705f219a2092c477245d02160b1818c80d7137479e4067843e09ba014c08500ce0b0c1a180290336059c051806b024a243a0b3c02905860d0c042819b00ce028c48d413b8d0642aa042c2c3010a1914913806b00520b0c7388942810b01ac042813b005204941a18999066a3a141968275187504ee042813b051e0b0c01481252316087c84e87470e4202b42e182408277021413381259ea61d4a042c06b1296049474282d100d600a44a187530f1e35846a2878d0e760b0c0428948824b01ac01489430fbe24e2033c167027605d43a987990e9e461c0ba87530f1a338c033806b024a22320bac06700522d7a09dc16700ce099c3a987990e9e01ac09d917d111904ee3a9878f1a8a1e3467184dd1e7a0496035925d121d019e033802906860674035812509ba1d4c3c78d450276067c450413b80520d0c0ce806b033e3cf44a54125868606744cc894311323a14146832d1745019e1618067005201ac16189431132462c8a487471a8a3c7c1da406b824a0b0c6f1806a824b0b0c0358e7104cd01ae09d81cf058600a41a1815b00d6066c48d80a31b4e2262035c12504e23a1409d81cf024a0b0c09d80292316255401482c30c8e190c3a487851bb625cc3a287310f7a246c11583430506389c497832b036a2e8c0ce807d15da30ec5ea806b030201445b14125827600a40ba8125123634b4490412580520d0c09d8271058604940a983350cb234845c3819f09a21a540ce818d021603740878be50bda15cc2b38e6d05e6428c14982ab0552306a092c13b024a0b0c014899712aa0c768f585f30e8d09c609d80291332073e7078752827704ec0ba817100520d0c0e74175858600a41a181710336032c0ac89970ea61e340518ce31e76227a09dc13b00520d0c1338175039f066c2bd417582ea267c3a9878f1a8a13747ce80a10cb20cd45c3882f105a054c3cc874f0586126c6bc827106960bd4498915f1cda0bb40da81cf054a0cac71a8ccb049d05d63ef895682770b0c09d82d102ea099c3cd878d0f1e1cec6a28d61063a0214490431d85861e6c32c833502a610e2138c27b1015099e0148992845f33cc0a98f4304363a4c6be417582760b4401482c3134a26643ee8f5a8277049401482c3105220944cb918b12aa056c34291eb0c8e1d143a387950e621cec6a28d61063e0c7473b8fa10726022c14f802f036a04ec49786f5038a1b3c0a582d480cf13743cd87990e9e019a092c2c30f361e643a7878f1ac235143c6873b06920be44ad80858fba04a2033c49b22f20d2417c84b0805308bc092802902ea019c3b684e302b21a5c0428479051e02b48774085858608bc0928029068605d403384ed010a1db424b817106560ce434691bf1d2e186c79c8ecf04e2099c703913f06860b0c03384ed02ea05c41178125005202143b6849704e2099c74b832b02b211046a6847118de04cc17a892b036a073410b8b81058d0ce6033832b045e05d40b88343067a3832117c125005205d4033876d09c61a5c19c8345045e11e21a2c12500520b0c0ba80670eda0ce4271849720ee1b5c3f5832b0b120a7417a82fd0e2206d449843398672019c34b847902ea05642284339824a00a403384ed010a1db4195899f237e3a5c79c833912e908be0ac868720ee189c6a28df51f3a08bc18f4085810a1af40ba408582ea05c40338343010a0cac6b1408580ce0214346837b227e175c0ba817106861fcc2018345005204943b684e302b21a5c23c8881051e461c60b90ef0e9608dc7f5437b82ea1ef4285888e868b142c44d42718e1a0b0a133c8210a9d05d613391e902e9099e0ba891d02ce47a42dc81250052) (ReplayFast.packedGroup 6 0xdec28180b916722b8c0188027072e0edc63b85431319009e1bd8003000a02e493581dd18dd000e002837b188e000c0168b39004e31d40298069077a0da478684a11aca0efc1c78089006e00cc2d78b12811300141228c2304be2c9c63d406995f600b459c8027000a311c03481210112023c8d78b12811f009c63a8c47000a022468d8c7b0bf6272a044c003005a2ce40138c47000a15640d382451312308c63783691e1a097c63d8567205230b4655406998ea311c07d880106f5014e37c83d718dd009e57d8c47005a2ce40018005004e0e5c0288c770402014c80a8c01107d014e57d8c47000600b459c80fb004e014463b8201072e001402988a70f162c4a029c00506f6140c115824500d2308c4c78b7080a30014623901512f9009e57d8c47005a2ce407d8027000a000c2ac86f918de014463b91c90a82014c37480891e060dd463d408984560914057808b18450146623800506f6140c80a84331846097c63d8d9507ea081c2bb40378ab2069c62585d28067101c4e3402d988e000c60f8c23000a09340218ec106ed000e6238afb17ce07cc04780ed005a0e5c0018c7500662ce457180fd0e3240c2019cafb011e00b462380051dae0e5c5f381f3005606bc38c86e31281000e1cb80ed188e2f9c0f9802b000a00dc59c8ae3006631bc1d78c770a861ed402987190dd2000a01bcc4717ce07cc015810d16e22c7c36f86e50e2a1d0c01b8c770a861f0481d822b11763fe201bcc4717ce07cc3ae857b18de08ac01b402d811e2bec0168c7500a22b8c59c80ed188e2f9c0f9802b011203f438c81ae8113105c1bd4051805a31d457d895106f610744f8402d800a023c0168ae316722bec6238be703e600ac04487a0805b03b457d8c4717ce07cc4a9810d18de2dc4028854b18ee472446f822b0059152e623857b04922b9a047cafb188e2f9c1bd8503011e2ce457180fb0a960e5c0198c6f0bea200463a45f5872e0ebc2fa454b86f6140c4568417087631d2047cc4715f600141bd80bb0456023c1cb854b18ea190c400c41d1161152e5f38c470a06152c2facc770bea1f02047cc4715f60dec0478c750c862544456408f8a0610ea01cc3af0df100160028b3918f2023c01c880112e22bea400c039000a2ce463c8c47047a2004414839707b631bc1d78c77040220fe292806916e120a60028b39107e31e2400cb39004e31e4623823d17ce07cc81680898e321bac0448b710a4b044c5d74039800a2ce463c8039011f0f6463a403980722bec0028b3918f20dec281885f087500e60028b3918f2311c11e80fb07b2229c63a83db10d631bc1d78c770bfe22c2002c005123200147f88b71007220a46234005988e001460f80431846253c04741398a4a311a047c08f016d001657d8c4718f22f9c01581f30476200438c86e30272220c6238005072e250658f894082732bec63c8c4717ce08ec0f988010e321b8c015837b0a0602ec1288093016e01040228b7f18de0f5463a813918f63f4c21d8b71072e2c7a09ccafb047607cc40087170dee098c602802b0272319c6838c5e937f096c60240b9988e00e408b89bf1a3e02e4611808f811e0dda4dfc503022e0924611825f18f63f4c1bb48df97ce150c57d8051188e07cc0158c6f23922c7c01686e51ff21d0c81d88bb99ce31ea2bdc54d0b9e3c0c2d7857b18f517d62a181f300561c6438d86e30e862c7c81d8b711fa631ea2a5cbe7188e15342a5822b1175152e3ae8c6f0a96140c21d839703e600ac81787190dc62c7c5b88fd318f6097c1138c2285bb0b742474005988e31e463a895107aa2c7c6378b71000a2ebc63b810b11bd158e2fa85628f4b097c63d825d04b62dc4602820520651b9e20f80ae81fb009c37586e301fa02ba034c02701121b9c58f40038dc602bc00180688223308c3d28b710222263e7e985248f4b098412f8c050f4a31ea4bec97d184526363da81f50e321c6c37587431a0a40ec5b88c7b02223f4a029c2010f461b8481d8069163e31ec0298b711b6e30124c4c3d718e925f612d8c0504ba15b41038cf916e100ce59c8c4701f600cc5f38ae303e600dc0168719000641120eecb390066311c1bd850317ce2b8c0ee87190dd634145b8892b204e31d20eec0370f6a076c0ee8c77180a15346ea497182362eba3d2c205207903f600180fc8f4340c45f343758402097c61185af073a150481d87a10f4a1c5437187b523822f9c5b8824506e902fe05f824e92a7155c77c4951873e0e6c63b800518dd253e12e894196e224f60858bae925b099463d492b87b20f5c63c926b18dd246608a8bae9177173c2d78ff8910704645d7487f8a4a308a43bc285141921ae0508c7904b220fe1ed883e90bf0f641ed8c75076231ba044c08901de02ba41fc6f918dd15de2bb8b709067298c0e28a4c905f29dc1b88a66905b087c47b4829816e024c5734825974a3a8a3f9c26318090dee1bd89030fe606445d74123824627a23f9c905175e064c3f9480b89da436a3f9cc470fe30a1414188aa8fdf12944ea47838bbe1e0a3f5c175063d1f7e05189068f7b097c61140c38f7a030c06988d68f7b22ec0638a2a8ea746244b9464381fe03e408086428e5f31ec5b8857b84d6308a1bdc37b0e5e2fc43a9857a8f7326b41b889b08ea713b44108ad115a61a3435987531a9e3afc0cb8113188e))))) (q (q (q (ReplayFast.packedGroup 6 0xac02f841d18e9017e00180290a4a230a015c009188e006457d800300522dc45fd802b18ee080452785f918f62f04573402b801200142a68bfb15a22b4c2034009801200646338b7d175d0026623801915f6000c014800516e203d40158c77001231d4301839f14fe236c5348121077a18441c690ce8013311c5b8892d17f600ac63b8c4715f62dc40ed800507ae467c7468227015e2ce41228be704361ed4633871905ae1b8c75182a9238200242168f49239100ae5b88c47125a311c57d8b7101ea00640018029000a0b146028207041600ac63a83d7044e048446d841d11b100ae002854d15a20f5c8cf8e8d07e6319c683809b20521a9c1644019988e081457d801918ee0804015805f206631ec2fc89308057311c57d801918ee0804102800500be05d463d85f9005631d41cf825f184646bc0fa822704562f9c7ec8b388057081402f8c4715f6006463b802b01f62ce45d78f5f1de500ae623800502ea31ec2fc8201000600a412f8c23235e07d4115802b17cd05d60b7830904060d6a02fcc4716e224b46238b71040a00142d4857304ba17ac02f8c668033081400c8c7b02ea311c0028cd70f7905d663d81f116e100666238ad315a2001400c820b06b62c34198882502ea308a02fcc230662209200cc54d00be0062102cbfb180a311c002825b19ae308a101c5a90ae617ac198816e8227090c08941f5848a46ba0f9c2db05b9075e0ad845e8033415c00c856d1a3a15342cf84a9035216a422390391b86075a07bc0f710a5053654280291429026e27f86c30135044e6388af7073a31a2015c54300561ca207bc02910c901860a691ca80b30dac1b68aa28027004c6284031862a0202013c5c91c990016002800318f200a402c8027188e07d40ed8207040a31dc57d85ff00c200c459c823d01f60a6c39586e11ed22dc478d91c1072e21aa030cc79004e00140fa820718ee14f402c8c470bfe081457d820303b6000c0148c7b03e60d8c1ad826516e203dc0308b3901da044c11e829b18ea1cac1cf87a30ac507ce013800503ea081c63b8c79188e17fc0f98b71036a000c014893b10da08f446d893d167107d600280591782001402c8c7b03e22dc467c852b17c907ce63d81f184ca311a013c059004e04e62da8fc8804f07c409c8c47000a31ec013825904ca319c5b880f7222d009e02c8c4718f6099401341f197ce31e4623823b00b2000c014893b04b2024c2f8800300522f9c63c8c47047624ec12c800518f609946338b7101ee2eba09ccbe718f2311c11d8059000a2f0463d813903e2249412c826518ce2dc482780f705ae0d8a0f8c13918f22f9c62381f103e607d46308afb18ee21cc829856d06be0c2c2d08c6f04120f5463a4209876e3a1a09ccbe7178231e46238003005231ec2fb8a4f188e07cc0fa83f480b331e45698ad1000a016409c8c470bfe31dc0d2c207082d04e602c8c23000600a463c800517ce08d462382510c0217fc2fb893b18ea31dc63d813904160d6c1eb8b7119fe0cc490c4139800600a449d892503e207cc6308afb20a60c2c0d24059984631e4002813906ee01641018c4706c60d6c1eb8b71030203dc59c825f18f60f6463a81131bfd03de08580f680b30ddc09c8c791846000c0028be7046a311c1288a5b09ba097c63d820d08660164104835b1d4600cc1988a231afe297a106c0030052308c0ed8c79046a1524623820b041a0d8c1ad8afb00560f5c3948b71014e03b407b8b388867086c1eb830902de2dc220bc553080f017c82f41399846000c014800506ee101c1028c4708262bec49d83d704aa2dc409c8ad518ea040449e88da880f31e4611800300522f9c11a825112750dde6118005188e101c8198376880f21fc62343f598ee412c57d42618ada401207bc05d03024432030c1811aed014602880f715d9017e2b6904900c2017a002cc05188e09840028c4687af2b9c623409b89a6026c2f840f781ee30fa154d1c1072e10ea131c8b10052236a130c26104c60aa45b843ad8cda19c41d643bf8cde19cc93883ad875a020a1c7c63f1e190dee014890486eb29fc0148a0c80bf017c68942e78aa633ea13dc42711b9090e1218c6b073e2bd2121c39907362be20f1c5b70d9107762da8efa81ef03dc5b141c19036278a01bc7f1006d06be0d7828104f622920d7c9bd04fa22aa088d06103820c4431b8676821b13fc10a8b9f05ce33f207ec5530f6d02e62808eb2815f22043c4405180a22bdc07c8ada811f085c2b990c28113249c4e04087890e132436240699e1a0ebc748405384fa22c2028c10101ea2db201bc8b10502278a019c32f06b500c61218ce6805b00f402c820500fd009e77f8b70800b26fc61140038006001462380270ab200f40188c77006631d43218603005a00dc0e0807d116100de0138003000a311c12287a5184500b60168b39006631d449580028067000c013803d000a156462380371e0607040198c7a806f000c0138005188e0dec2818245022100ce10287f280630144013cc47000600141bd8ad115a62f9c0138c75005a2ce4571803107ae31bc1b490170aae1594935803f18ee12841cb83ab0a86180c3da81f51fb21c6438d8c7b0dd61d0c2d48d050dce078c2c38b71010e30142b081a902de14ec32a9106805b311c0018ff116e200141138ae6804f2f9c6238003000a) (q (ReplayFast.packedGroup 6 0x2bc19d893b044a02b459d8a2902b22aec37e8ce3195a25321b6c1d7000a47cc106436b83ae0834276882083af0014106818503ae329c014832b015e24ec44880ad09ce00a44b1828d8052259c4af85c31e7a3b8c5c941d7830a001410684ed0bb2329c75f840300520cac057893b09ce0a3453c889714da170c1e281d6851b13dc014843d051a235c1e2815b0d0e3dec6f0428d887a13dc0148961078a056c3438f7b1e7908360c28029041a25b2131c15902da1bf43838ce30fb632b4131420d841a0614014896b129a351c4b342638406255a106c005094e0614014896b05b6259a0c2c90b11f600140c28263194e0a320c2c90b030a23ea0f3c5d10b122ef20c2c185041a079a146c9051c5623ca0f3ca171c5626e20c2c005094e098c27d85b9239e064428a84bd0986079c3288153030a123c18380d90729079e2dc81e7140227d450b901d13b1079e2dc81e6844b2ecc78682251635098e48588fb051a47a4131428d920a0a643138d2e83eb02a41468b2c83cf23fc360890481f7139435083dc815f19d431c8b8c800b079c19380af03ce001492680fb064a268434281f503a6139c1b883e3128d07d63a88976800b079c19380fb000a23b407d800511de1a0c0f380af064a1fe446641e7815e00a44b480fb815e00a407d832712da02bc07d832b0d2e0daa07dc1e703ea0db419289a5249a1d4407d436d83ea0e9405741f583ce02bc0fa924d03a63e6c05781f5064a0dae612847883eb079c05781f51f3600a43b68e9119b613ac15f86750862046c57989290493440412441f5815e07c6014896a83cf02bc00281e7064a07c44788d6f11a107c605781e7064a02ec00281f1112e336c33a8193113e091c056846f117107c6057800503ce139c19281f10d0644bc3ec870503e908b62e880bb111a11f49348b4a83eb378444641f1815e19140f38325244e11e20f3c0af005200144484121870a1f2a07ac6a918b102be4838005015e0c9c192890902421d4492680f482471a1477b8b5281eb0d0c3b98123139e03d44fb412386860daa090c8b7114e1c8c86940af83ce07c40908e9119b6065c2178431015e048c4f189dd2136276a057c697015d04860f388fb0242242a0f3c909065611e40f388fa83e300140f88cdb0322221a0f8c1f109ca07d41a183250ee6064c002822d0ea2188c1b689f71b0a388c72b436d8c4637da116c0bb114e49a458441f583e200140fa91cf06da0484505839f13ed07d600488aa83e300140f883270326287c45a8fbd0c8a16e434389f5199228020f8c00503e20cac23c84ed110e473c0c885b91f86145c20181f5141628644fb8a0309be1d1c2e1917083eb473c2dc81f513b6277423389e283e305d44f34005845a0fd400281f119b60d4c19384eb01da0c9415f815b017613f427483510746297227ec4eb093e33542a18478845b0fd400281f119b60d5c0768325017608b40538247966214f45ff422d800a07c466d832509d60afc1fa835708f2029423c80ed01762cc458a8b2d0a7a08b411c84fd048e2c8a2a1cd690a4245bc7b64541864e24221fac005064e03b419280bb07ea121a29ece910c36198483f8d0d0f3e2d221fac0a911ed07c600281f101da0c9405d80a716120fd400281f1064a0d0c6b78b4c8a572dec9368bbe83e307c448343f5800a07c41fa4525864e286a27ec0ed017611e40548b4e83e3001419381f1014e03b4002832501762c241a98b4083e3242c00281d3000a137c1a180ed064a02ec48486830c461a743ec877d16a607c45a68b9683e302a40f844878ba216245a541f18b8a2d3c5a590f11a2d00160028969000a25b447d815b0c8a3e42002c3d10052242c0028ecb0fd21d3c0148f7903e111c666f8c7e81d313e40a4864701d236aa22fc02912d1116e50d80291515111e5438029142d10ce1428ba685731934253887d057219f220bc6751a550b6e328830705b619e21fac32713410f5e5c380eb1596073a091c12313c50db61b689e487ab00a448543d18052241a1cfc47101a10dde343831e86db27a41b5c6830ee600ac3e78d731d610d7e2bf89d2868b1024274868502b6208a18ec1ab0b15020651680291361015e662844501060204780805708b50c2e60588cc861313a44b4876d09fa10f471b83d11e810b7648980a312d103ee07d89a285b7186c5f9879c85af354c4a642c58cba36ac42a8ce30c46406c3b642a99f2e251a14dc15b1b310a2653d8a6b041629ca132c3a1070a258212fc5231fbd09761a28f6084b716fc4b54241a1960902124d07f043608541d7856d19c10826014820911f9090e01488f9063a241a11ac2b7055e0bb2106c02906f62964485420b8bc21f32104c57f08320df2102c0d31549080e2df86bc84031b6c50041f58052242c484890500523b2c3f4874f230e07c619588f683cf00a4482890b051e38920bac029121104860148d571201040601488f281f725ec4a5899101eb11c486940af80522424485909511e5026e3c38c5c80bf1db43b9402b89c244ba004c029110d001601489091936242a001c01915f600146238009000603b407d80f502020a2459c8b7118ea09247e9887e80070024623801915f6000c014802b00be30148198c7b013631dc10085f9149d026e015800900be4764602405f8032000c014800915f6311c0f38a4d149e) (ReplayFast.packedGroup 6 0x3c0c2ac8275047d082e0c28ed509060014346913f0656196427681f51d2e3fbc76781d717061ab40d082b105823ce41778573168e04546b8919103a907d60fa8185830a06543884185800a06141a1832506a602ec2e8820b094e105c92191dd169a0b04131420b830a0c942e880bb06a60d5c14c800509f6082c2228e91093e13ac15f873500ae09242d1815522122e740f1858a82ab055477e420b830a0c9414b85d101760d4c1a180a9000a074c5a6820b0c460bac0f1cf1b03c50bae2c582c1043e2c8214cc0a902e200140c28343064a0d4c05d85d1053206ee25285d919823ddc1c6842b0bca130427590b3216e3bfc00f88490d8e2d3402a8df10376162a14cc325052e16242e880bb0152241414c84eb057e316411c88f6853313941a181d3169a10f45958533115d0a5e45a8395142d098e78d858a8417207c4594185815203be0b881968153001405480ef09da145c0c2842f1ce611ec346832b09f61e047fe869708f22e0c5854185815203bc739847b000a1a3419584fb09da1e047fe869724ca11e2057c0af0d5903be0548cdb000a061432683ff1d4e130436285d701de3ef42178201136226e44da89ad0f9a26ba100cea7085e3ef42538005057219341ff84c10d8a3aec6a584bd22e636e40cf832d10a2332c2f685230b3e0c4c0da831881df0614253800501523a9c15c864d07fe13043628ebb0bae336c5e284d5040226e44da88a30b7e03bc3dc8c8a81df16fc75384030af21fbc1db8599135e269c1e2829718561eac3d687690ec23f3c1f080ef15bd08060028ea70572100c2bc8db9006e24241be8904830b02a466d8005030a3ef410089b1137226dc4da9115135908067de8cdb1b7208044f289e70ee6278c88a89da840316e41008263140e27cc0a6820b13fd098e2dc820106d627e450286db13d9080650d8a17040227d20c2c0a919b606144d889b9136e26d44519115135a1fbc390418599b600146dc818513ca279c455877313c64454434824393b61fbc4ee4185800a067c13180051b720614121814c84c7067c45a8a1b13b2285c17c864705320d1c3a287490ed21e146ed89f50fde366c50040a981520644479422d85723c5c31a8d1b0d5902a605481f5864e23ec19580bb110e1a5c19581f508f1082634684ed09f6111424f865719be3c0c2e78e9f02fa16b2101cc81069d075e24f863f08e102a600280a903ae080c4d58847108a2fe20ebc0a9000a0ae448488870686075c2608f150bae00dc2bc834b0e96388418d890483af15e425385110806241414c837c8153075c10189ab11460c9405d89a90152121a101c0051b7223ea0ebc9090686065c4838185800a061426084eb1a42240417588f8830b001444389050532090c10485d907ad02be160858a800b075c1cb8185000a02bc66d81d30406098c1888325041a17441b889a52152322a0ebc185000a02bc66d81d3087a08b42738ea70806080c13181d7064a2e5c1d18751085e2a6451e8a91015a17140ac86850ebd0e8e0578185064a2e5c0028cdb03a610f411684e71d4e100c101826303ae02b41d188c111e2238c0ac85c50fde1a143af88e4874702bc0c28325172e08b410182630ba22c042e285c3156d02be0c281950406098c0028343064a02bc05d8b4d0ba2267c59588a0845b242c101c203074608b41318005030a0c4419280af041a074c21e83a507be3eec0ac8ea70806139c5cb80ad07c610bc1f486830b8a1d7c4b743e989ee2a5c54785c3078a1a1c37943e38ba202ec23188e087bf00141d28ea7030a02bc0e9843d045a0c44106832504060e8c13181d707be0dc42e88921212e322a1efc4e7117a28ec0ad842f14721c7451b43a5830a001405781d3045a0c44106832504060e8c1a1819506a602ec5a680ad1606224a101c3a307c6056472887030eca080c20d80a701da08b41318005030a0d0c19280af03a60dc41d283df08fa2d321f1c2030746029c076822d030a0fa466d81d306e200141f1818487d30614076826303ae00141a18325015e02ec2e88b4d16562472101c3a3045a098c0eb83e902b2394438387db12f2080c4ba43e989ce28e41a88a3a87c70c44192820d01762d0a1d2ccdb000a06141888325041a2c12131c327030908b613181850ea20c9c116426387460e9460583a304c61fbc1f1824b13010f8e0eb891c84c70e8c1d284e903ae0614002835706a60d4405384e9123a056412582631ca2260432892590dfa33047bb903319c6030478782f0874b0e8c0eb8005074a353c3f7833b0d6e075c1d280051a9e24821d2c3a3030a1d440eb8005094e0c9c1a9899d1242029c210824b130a33041c6842b07762cf21d1c3a303ae23cc1f48904874715040c2439581761744595847886772a841258a4683af00140c284a7032648dc66d81d30676075c3a885b9134a25ec4c3820b133d0db634292348677075c2dc8005030a064c3a88cdb03a648f420184a7246e0c44192820d0ba20cec1b5836d06e2322c23e85bf12890db64b78e5b12e90dae48288ff11fa30dc3e6433b92120cec23c41d783ae061400284a7246e08b6192822c83af075c0c28193064a02ec6f2433b8e3e2672112c47d1695083679c8ced0ced075e0028185064a129c91b819303cd06160c2802912da00141068ebf1a9e0db408c836b03ae06140148f810656))) (q (q (ReplayFast.packedGroup 6 0xc94051802906a62d3418e86a2815f13ec00280570c9a129c0408db91d76028c19292430b7e02a4312861b09ce05640578b0119d22232062c057000a02041ff84c11e2a0c9405d84a724860b0415c839701de16345cb8ccb0b1502be0408325014602ec02b8311000a105c2538ebb00520d4c5a68b2b17a102a60408325014602ec02b84a7000a490c30d841700523bf41988f1b22e60bac5a6409f86220cc490b8f6280af020419380810146015c92681d30ea20c940578947013e251c2e8899b02b6139c056843d12ee02a41b88419096102be04083250146015c2e8924d03a6139c3a880af018a26742e28623024625d2062c19507c9015e040832700ad027e2e285c31569015e04080c519b60d4c27580a3064a0afc2e880bb00ae03ec05380e90a42297202bc0050102031466d835706a61cd404f8e91085613ac15f84fb093e015c124815501460c9405d8db9024202b4053814c8243020466d835709d60afc19285d106a6028c290824708f1027e0518081064a02ec2e880c509d60afc66d8353000a36e404f815b01f6394407486fd148a102c54f40fb919a02b429040e981761744595830b0729027e0028081018a336c1ab8353064a1cd405180bb09d63a4421a9241013e174415f8db901d2048445f88cb01f61482090c08119b60d5c0028db90146029c123833a81d3020419280c5000a36e405180e9024202b40a6c0fb117104860408325018a03a446780bb0ba22d2a07dc0ad11920b1423c40e98146020419280bb19b60d5c05382470729027e0378efd1d32196490b82ed05d2133426887d31e362b2c04f40c58102074c19280a30176174406280e881df028c0408325017600146dc80290fde0d4c0dd40e9815e251a062c0ad044902060518029018a02044b4832b000a1a34276822c8103028c0148005010203a405180c508bd0206051808102b2053427380c500520014226845f094e193415c8ebb0af2259c12d80ef16b2257c20c8371092a3214217875712c103be4098967102e193425381711d2e164c2c691a9097a1de42a380ef12c239f47a5833705b218ac6a040ef8c9a1b4a040c14d018a028c00280fb0242105c0778080824300a451987bb0ed903ee0a680c5014600a4002844d01f6129c3268ebb02422d640778a31145216946454121814600a40a691cf122503ee5428a3308b6473c2dc828881df064410040e9882e258a062c0a3000a1974062817101d21db427580ef0d1a20840eb40ef81461974074876d19b63a4433a84eb057e03140ac802909ce03bc74b842f023609242d1896b12ce29245798ad70e3a292a077c0a30cba03a43b68cdb01de0312074c497089a028c06281710cba00a4002812102ca1a5c276832b104211e476780ad01f6170c4af841906e215fc5c980e90ec610bc3ac826482cb028c271844d018a056432e802903e2188c4b3825b0d361f3c3ec87050efa0c240b641218146138c06281710052065c090869709da0cac7d18479015a0a3444840c58cba028c01480c50eda244c66d800502ca0cac104416599b606440a6c0a3024300a427381f112ce00a41a88890818b028c01480c51226473c0c880a302421a5c276832b0a2e11e4201871f01f5048601480fb03e244544af40fb8052259a06bc0291225031605180291122031434b832b08f2028c014896708421c7a062c0a30052224405184e30052259c1a8896a815f11e4311844d00522d345cb8f3316a502a64c189a112ee1a142e284050ebd028e00284fb015202bc66d80c50d2e13b46a7868d064e39cc19587811f46145c23d84790bae3ff42019265085e028c2e180d701f603d45038ed300bd03ee4ee8ed313fd03d61b884df0241035e4ed8ed313e5028e0518a14818b02bc66d80c51f7a001406b82b90af23a9c21783ff09823c542eb80f50c9a129c5ac8ebb120a23f47a2890081eb282450b89f5140212541c28f1d1caa199206bc0af018a3ef466d80a901ea0c940e985d10b12053407d842f0a3211fc06b822102ca285460989cc82cb188c4829115193a30bc62c89c505822c5a07dc4df087a03ec36e8a1481f7137c21e862301f6445489e89ea81f727c44fe8371078a101434280fa829b02bc66d80f503a6137c19285890ba203147de80050a4a285c4fa8fd5092e10642bf814d0eae28020a6c41906ca10bc26080e9190a352c67040f5815202bc3ef80c5818a0c9405781e6818b02bc66d80a902e20014386884f13c61dcc4f3884d115610f426f842102ba1a1407a89e507fe0ae48b984c11a963c542eb80c50bca400419b40c589f203144ee83c509720fb207accdb0ee6137c21e91150e3a090a057c185064e02bc47d40e98afe10646418c8e815f00140c284ed03ea3a5c7f780a9064e3b3c34681d706561a5c23c84fb015e05942018119085e03a42e1828f01ea175c043890718b21aa465a828f180e0ad411940f5920e03d48e1820281d3053450289f113fa255c7e1843d070a03a20b2c1710faa3b52057c005030a07d4195869708f21a342768881227e059408c842f170602ba0b2c18506560014054817103ea1a3489f8e070cb213b474b8fef1d9e075c27d81651daa120c10585e50bce06843548f03047e156408a8b99232241540f088f483431ab40d08b50847f07d40c28ed508fe082c06b832b0d2e11e4002868d227e) (ReplayFast.packedGroup 6 0xa4095890480af056c34284f3067e46b46c3878d0f1e3cdc671873b01de04dc09a8f47063e47f404682a1028e38ca017c8311b55008e26b85c1224e32a2008c02f00ae0c4469581d3064a004427f80670662008c77e8e99021a21e42b384c9099a1a5444081550bda0abc15882ad1c722f2c23f8407206615441fd813f161600140cc81190b15019e033802f015e0c9405d8005132e255448d8685167d02ee0028942815f00bc02b83111a56193419280111f820ccc34a81e302a22d3405782c11a2a2c42057c18f0666477471c8677095221e417380bb0b15019e0178057062234ac0e98325002213fc057833100463bf474c810d0ace175c26484cd0d2a05542f682af056238e45e5847f0386101c819855107f6100c26b84930a0e1e34392873b027e04a44ce827900cd04a60a78129123904fe5a6852a815f02bc0178057062234ac0e98493064a004409f88371076256c4908909133a1bec0a48d33084626148a18978827f074c26b8493000a249c0a58945027e09fc60140af805e015c1888d2b03a6193419280111f820ccc2db91dd20a205445a68165029e02bc4ad4165926210544ab415186660d820a7cd59212504fe5a68bb0805f00144b2896b005e23ec4b3813f09b60b442268f37241d04360e78b87206603aa017c00512ca00bc4b5894d122604344b3414d8b8202b420e9168821b36ac2f9870a805f259c47d896b021a00bc326813f02b625ac34284db0c72128c33d82b71b5a096c25f869f0ee21f3c3ec84650932294c6cf895f12c23dc46d78890827f258c2498770824710442f08856821b259c008892912d615e413f825b212210743eb40cb84fe2ff2008c005021a196418280cb00ae0cc490b86c70d261a540118f11002220aa011c3310cb23e3c33e82b121e50046086865901960cc402b86c70d2a1a4c18292171c62477419288791e22074c008861b029e20ea008c023002205041b481d31796081c1b081f9169a403c11c40cb8246032a094c15d23fd00be0178968821b0014086813f00ae265c094861b061e34ac0e984e1064a00143428d850f9e1cec4819201128504a61878d2b064a0b3433b8d410b1e165409480051206250c4aa89931dbe246a09fc00512ca0436091830f00ae34ac0e9813f0c3604340a689211eba256a0a6c30f1a5635740e9410d8246015c09f861b061e34ac326810d1f820ccc340814d0b6e3ee20a7c6810f8905360e984d7092634ec4a4413f8246015c1878d2b03a6135c249864d062a043433b8d41059a163c2ca8129027e052c48489791242256c5fb899c8297052c0ae814d229e24120a6d1ad0f1a1e3c6718d611b56424c4ab414b91e63c9c48e413f83a6124c4a48f7d22ad04a60e9864d1f820ccc2688db5031a008c00883691dfe33fc0a08be103f1048e086832c824319341898d0b12be108c4b3410d864a23ec192802f12d606d4192810d12d20c4c4b18ca90cfe1e3a086c32512d218e432683131a1606d4192815b0d0a1374086878d0f1e1cec6a28d611f4239dc380869e821b455c24c895e81a3001407d402f81a2001401780fb8052240a068c65d00ae00bc065c00512c9013e17c8d7a805f013c0178174809f00bc32e805712d500be027802f0cba015c01480cb11e5013e8ae87990e9e1e3c6b0802f0cba015c00291eb01a20cb4045833502a6073c32c823501d2013c8fa40e980522402027d15d0f321d3c0f781a90052013c70f88f4811700a447c402f8cba015c01788fa809f196419a81b5060a33cc1178eeb05460a940588b871a4203ac7b485b109824394129402fa2ba1e343c78d451ac21cec3ee812909e6136c8ae878d021a1e3c6a28e7702b605b4017873b0e621ebc310861d0d0a02043ee865d00ae03a449d849b05a2191c0d191fd063e0a7c2d3808b20121bd437b851f0d9e1c5c2b081c90716013c0a580fb036607643bf8929036a2b12086c367087e0db2065c269019503ee32382fb038e0b52077c43d09c21b42074c22b00ae0cb2054c2fb18c9015e192805711ee02a402b832511e60ccc0f18fb8818b04fc25083788153015c0028903120e24240ae915d240e1e32051c4e50e39015e192800500ae02a44a489470146243c0c783ef033e0c3c0a889388147028c4a140af882a24d2054cd6f00ae0c940548921031e0ccc0c440a99ade00144cb89a1093646b43c68ce31b56256c32c83310e761b1c3409200814745743ee8d831e6d0206893915c80cb07b44304057864a001402b89491286251c446849b1109015e03289a100ae2272032c4e7000a35bc4cb889f0936107c6f94057800a201c14d8e5913250016040832700ae0204253800501460c9475d864d1b7213ec03280bb015e11e44ce80ad0152170c31280e9160d02be040832500ae129c0028ebb00ca02ec92182c10c560c445f5864d1b7213ec05780a90c4a03a41ff8ea7018a130421a8f151e963c6c2c588628153015c25380051d7602a4032c0570102129c00292430582186c1888beb0146105c0e984e7057215e4192864d032a1d449288ea722e612f4260840306623c5467d8f1b021a019408b858b029e2e5a057c0570102129c00292430c56186c1888beb064a3aec3268db909f602ec0548625015e03a41ff8ea7018a130421a8f151e363d2c175885a81d3015c04084a7000a490c1608311082e)) (q (ReplayFast.packedGroup 6 0x17449d80671ff2418c8f1422f9e2e38fc33b422d8d1a0762104c2090dfd088630d8220844b0ccc1ad41c98d0a072476442098412186c0998221853a075a10dc33318cd05b60b68c4680bb0174199820b80ce319a104c15b1f421a1434f82c306410176281805c840713a41b6408189b60202088c04302210806033901282bf019c309412d82be04b207ac40501e907e6076827a80d301a437c41f580ce30820f8c06707d507be002836283cf019c75041e380ce11620f0c0671c2507660338de683af019c16541cf80ce0b3a0e3c067059106f603382c6837700148df41a380ce2b4a0c4c4f5071106160338b2882cb01c474941559f4e2fba094c0670fe904163278e3a8003000466c4103800a319a035c4a308d1010603381bd059e0104127405d80d6267c02e81031d36255c26e8ffb15b1040e035899f00ba019c0c78e0502d6255c4cd86871aa6126c3f181890f0a0bd41878f551cea24c430d85851f9625d46d787c9130101ae02e84dd00ce05940c281c7037622842148f710f1e1e643c98d450de23884035895d1cde24dc1878155036a04a408285e116ce068c4c3826b04da005460b8bfd013a4482035cf710f2638843c78d450852019c197815300d6252c4e189370b02183c2dd8aeb1dce040a0e3ce6b0f3506160b2805d1d3606144d181bb1142343c84684291ee215e42dd9084830b13740c285df0c6a343c8468579161a16ec64f8807192e181421d83af0f6640946468d9f03a6113c283416580ba1374033818f1c0a05ac0b28fa51c9e055483c841d05ea0c3c3e38581126d05560aa894a82cb019c0c78e050a0213744d18189061e059413f89328367111430c8266825310a409441a3836a0c3c033815b0c2604cc708418589ba2274734895882cb256473387e71b3e24cc0e2841d0a0e12440d18c0882530a14083405d80ba267402e81a1030a255c033899f0d06071c6a8405d834201740b2894902521374033818f06c632dc187827f14aa377c52b4165834201740b281bb09ba06140d9827f050a223c4458f75061e07263f081b19a8a37d46b081b0838f1f846fa81c382b61faa0ddc285114106ce142888c83631a0c033815b23fa34d48cc831f053a186c2dd821d1c5d068e222910917e904a64d28129113d06860338c46820b0304082911a820f183430585790b76086c08382588313019c925418580ce17a20b6c277113501760b284dd02da26744cf805d0d0a1aea0b6c93f1f2e22820b2c18f02a3019c5d741279c0a019e0028067120600140338001064e0fda090d07511e5019e000812100520cac8c2806706961d1439d874d1b3e054409383d1093645e425684af105a0c7a093c001024e39020a8cca901d1019e000832b02424614014834b0e8a05446b9806702ca38c41a587451ae60f543438d531729019e014834b0e8a1cec24d8fad22f2019c4e74165942a399c50e41518e8a1d346b98d9f19523e64502412180020c9c47d8001064e04841958151127504860908001064e0cac002819b05ba00140cd893b02ca1aac1f280ae82cb24ec4898e6312da13fc3468f1715863ff47ff412182420004193832b127625a46f5879a82a3224449f80ae824305440008327065625b47458f17066a3c6c090415180020c9c19581511275055620e871e82430004193832b1276087c47d8635015e0554090871e82ab253449d81d104e624a20a8c0af1f2e23ea0a5c3031f1901960d4806481a301dc66140859dfe02141104011984a247a000c0d1000a0004008814b150638b4557414b800a00040688a11064a252455780111f2e2aca068c0d1000a00440008998825b0a7c096413f945e00a44d940d181a2000409f800513c229641ba413f800a00041fb80d1800200144c98325000200144a1800500023e5c481400180220344000813f151a00a450f413f81a20004223800101a207c43438b1d13cd04a67358f7081a300044ce801101a200044d28325129204a4292812b8c8a2fb42578dde82530c947cb894881a3000400889a5000204a419280d1129104a6718814a81a3399c2ef821f04f23e5c3f087e523f627646fa872705a500060948001015f0dec4b34001815e03440948325000204ac8fc8a5c825702bc0688129064a000434184db133611f4040400189b635fc718891d03a632a43c78d450686136c1978001169a063c02ec9051e7a226a000c6510606136c0a98d81031606c41788eff00ba04fc0e98ca90f1e35848cc8001128904a60578129060e1944068812b0052399c26d87e10fce35846cf8d350a0a186c68c88fc829b056c8b3890e8297386c0e9413f860e194442584b50e7904ae057812901a238c40958e1b0ee504ae16d84910ee104a60688683163a034409483250256241c24d8770825747e4154412981a247e44b440d181a200444cf40d180220f5400880d1064a252c84980ef8fb2367c26d920e81a300444b640af815e0dec057801107aa00a41bf88f8815f034405780ee821b35fc4da40af815e255c48284db1aa61f846b091991bea3514192815b06ee251411b8fa0815f351c05740ef8022267c008890b064a00440ad814d12950346008896712da351c4a640bb944a398c4e640af815e2fcc84940af864a24e2033c4af095a42fa008c06701a20042046c3130c6e3d92033c01100522424008868509b6) (ReplayFast.packedGroup 6 0x228c142825a806706645d388871fee338c3c681f710ed007e019893504c6022412186510152129c33e81510066064c0b4801f052e24344988b73126d0a5e019888a848700cc0a8808901520a5c0c98242852f00141f540a9806605a4054805d118a019c02e8451188d022601981510112064c47a823f111502260198169049200cc044424980ba24ba0b4c03311e9027e48388f902d223ca019c067006501be7bf8ff6803f129c4078e991dfa027c2668cfb00de007c65f4033867200ca110c1590c8a3442019c1510492064c0198263052e2284444889f0f8641d409987cf0dae088437f429787d609241318339052e223a124c03301520174623827d1131014e4c9829912a900ce0a880530066064c4438909121623cc482821b8d063c2a0fbd10f08522412019c15104c607dc019819883ef23e4124888680a73e7c131821b1b7213fc02982ad094e193430b867d0a8a30e456381f703d62bc401e927107590ab60298c39055a0abc17d88f88437054410d8198855f09244eb42ad914622a445982fb07010aa64ce86b712410a96197835c8543399c4dd429f800a0d7214dc9230d6e267a14cc2fb038a3dd469c92550fc50a5e00284fb038a31846028ad105f64424253889c851f242c482842909b62b620e4c9990392265a146c08113290a26131836284f7283c50d89b7208e2872032d11900c9022618080810111072627481c884eb056413a42778e121f4213ac6470e6509ce6928fd084e3171c6558dc3234909b60ed8911049307141244169878205a2135c081132d09a648591f9120d099e49b8e63121909960028bae816f0014132401d803a003c05b84aa84cb0cbc138426380ce10e2124c27d04922ff212dc199174d09263cb9051209e305c62d826b16cd014e13f8052848f0aec856424391ea222c4998937121a357c49a423f92621adc486405ba4e2016c03f42399966481211bc4eb249a45bc30f404d809a385a119c01f10e1080e14586cc8103020402e8921010208cc101849b235a1e3467188c68467137410187a7010207c44d2420383ae2684040c23300ce45743c78d451f4213cc3c6868504060202119c23300ba075c48f423380ce056402e84dd0a0613cc3428baf00322b3c0cc811b022a31d459c83d9079e2e420ebc1b30047008c73181d71349008e0eb80228413079460241d783ae398c696899e83af01747e241c38606075a0d9d245000d06266df8d48800f15d40034135883a1bea067c63501dd02a60cc81508047017449040078046001c03381d319521e34671814d1b560fac4ab40578b0202a2003c0cf03a632a43c68ce31b56008c02b8db1101220340034057819e074c654878d19c636ac02b813512b61f744ac4135819e015c0e98ca90f1e35143c6873b1ac20c0c09a88351072001a09ac4930fba053c0c48946819f015c011805d1112019c02e80cf026a0c3c677891f121a04de2c08eee826b36c4033805d123e2444281801918c20bec486807d06c6245408d842318e9033e0e9805d124201743ee891e80af008c188806703a6124c02e8503026a033c654878d19c636ac1ad83311012203402b895a826b0c4432680671e2e343c31a8db11d02159c7c2822f0952167c88b811f01a20662067c06703a601744908685019e311c0e187411951033e188806721a9008e01181d31cc6267c420883d000f32a43c78d450f1a338c0148f29026e04d46d580671eae03240678c470882001c13f873905fd008e02e89230046074c02e8ca90f1a35cc7338ecb1489053602e891c8047008c0e9805d02b605340d98ca90f1a338c03386351f96423468789231b562574732847f161a43340bb41b39cc6017470d891c829b42342dd8d0f0af2074c0a68ca90f2638844c3899f08223c120a6d08d0b76343c2bc805d1cc6245c48e84110bba3dac57486048047074c01181b31349008e18884930d0a05344cf8ca9004608244a5414d8d0a0c44249805d1cc632a40a682098f1a1e3c39d8d451ac206220d9cca90f1a35cc02e8e631cce291a0c4c06709ba0824284412d836a023a077c1ad034e071a066c52d074e080205fc4230afe1f1a02ec05d005202fc4488503033a10cc4b340bf80ba02bc11c80ef0d1a017401481b312d2126c11b894d02b608cc03385011fea1e443c285db125206d420e80cd12c6111431f84ef03c202fc050917723b5033602e8029046608dc4a681b312d2126c7fa87910f0a176c49481b50f1e1d843c6864702b613cc121895f047e13741198067083a12cc2be86890ed2017401488151022056c04e8daf12c217846848f07019a11d41c3812d048e16ec2de82590312028409b87a8848f1a242598f2d07ba02ac1b98188848711541538dd90266186c17a81ce825b04d4096423f8cd62c641e18daf12c108de11b8e85047306cc02e84dd005225a46ef896c846f01740338503046e000c0cf80eb021e067211bc02900ba06cc4b5896909363b0c4b641b3836603bc119805d09ba00a44b3920f12ce18d43c687931ae6388416b896d1e2e46f42eb85bb083a1814305857904fe19dc1898928836703bc1838fe302a6194442581530466017428084dd0052205c4b3896d1cce1f9c6cf8ff50a0a124c4af81b312c508d618981ce84072b3c1e9820281df00a426e805d12d61a144b3896b04b603bc34f42338052)))) (q (q (q (ReplayFast.packedGroup 6 0x64194826300a60d6447980650936241483a878d1fe9019602980650031014e09080531c9e0174086892280a72414046812100a60314485412180321a340ec800703a6402c019cca90f1a338c019410d933e257424d8134806736c401988f8818b45ec479408d8936191435c8503188a189c26c8d7480cb36c4485401980ce0062020c1a700c90066005826324960062017c27f20190066090800b051206544cb812100160a240ca80410032139c13180c5133100660058263005e0d6c198864d02420a240ca8041003202342d5810c82430204020c00b05120654481812104c600bc1ad8331248a074c47c804119510066131830118c20064623904d0411033606681d28243041c26d8908820f23cc6bf890a819b32a448581210f1903160d887e1013f399c4c9402f805e027c4d089a3241a266a04fc0c5013e00bc13180810391027e017809f018a09ea04fc00b04c63c94481802f121247e4485402f818a027c14683eb019a031448d80cd018a027c1318107036a25540178996820f0334062809f060209d44aa400d801600341e38ec4819b0314040809e818b002c1318f24813f241c481826306b60cc4484809f11f10036005807d001902c614e82a3064602c476e40a9818a090204fd15d00831e3467180339b5623ca013c041003b17246e2400b8016009c00e8f81019a04b400ec09f019a02a400580270652098c1ad83410302041c438801d0c6a42346878fcb0b92171c586873f1b8610dc0208e8120be12a40198b76820f002c01381071f020334083812d8326002c013832904c604bc253864d1d01041e0a4812c804f033400580271b6205a40c98107026e247c48389a302b21a1c6eb899a826f2274083c00b019a009c6d88169032604dc27681c705363e2c48e8f87020e245209bc00b004e05a4066819309da36c444488a102ba191427888950bb2224c09b857f113504de005816909da009c6d888a1019a064c444832902ba191427888950bb23a3c23590750f7e04dc331861b008206d424f823718fd04de005832904c6009c0b480cd032636c409b81c7039e24344988221126d073e13e8c39039e315c2c0865f123a3e244cf41cf958e13ec80282610b46196c0ef81eb094a2f7411c8af0838f23cc7c5890a826f13b444488a11116191465e901f0bb2226c2d1813682e73a0c7f24169804e027e096800b04c60cbc9014027819a027c0138169032624420b4c027025a23e402e89548253374c100410782b617641a4891680a701744854027804e014c00580cd032604a2029c0cd0332014c4ca805d120d014e0668199013e05a40138185019a0664005832904c605cc4cc890321d6014c73385df04921f943778e21036a201c08341859326017448241738936235402e878d2206242a0b4c88902932264053c05d110d009e04f800b0652098c80580a909da14e486d85bb0d1a13fc44487ff123a23cc1368285004e029c210885d121a2b1c62a8b2d122e37fc7548ca5049a0fcc8908fd10429027e04f8957111e1adc47c409f813e22744cd86b7120d027e0b8800b0652098c04f812f86820d6a096c1990199027e0b880cd00160ca4131868d025e3d3c27681bb0a72436c30d85c90b8e057404f81d90c5e074c0fa853b092e009c6a58277025a08fa04fc5c70d1a08ac04f87fb0ef623d4776808f804e352c047412f819a002c0a481710652066427681bb0a72436c2e4815d11361fb43178173004e3d2c44a412984c60d04901405783b633bc02b40cd9e9a002a019c41f00650226198829e806707e420d8a94803f07fc57e400d8b2e3d7a005c2630016071c0068033025e073a006c089003e098c01981ef0326270c1a081b504c64914006815f202204a2044c01f019a019c4e18033036a098c0b480890061033606681850065073e154889e838f002c4844033801609ac484400b803e00cc0b4800a825f00140c982a48027153c114400b803e00cc00580b7036a0014131835b066200c40fa82330112129c0fb8d8d002606f400d812f0b5e1b62097c01f19423ec2009c263003e00cc002800b036a0d6c018808903ea02dc1988233094e07dc6c6925905be428c009812f1fa23ec2097c5af025d022600f81b521e2437c6fd4041836a098c0e7808900362d748b6804121ee3ec2018c1cf038e2d7417182e105be00ec159400b8066007c0da800b0061061600f8169836a002a018c01f036a00cc002826320f20d6c0c980cd006240441a0812984c619345cf83150eed00c61319079032600141ad81b502be0d04006c00d002a098c3268031173d033600f81b504c60334861812920222e7c01d801f036a098c0c290e321be0802026c5fd1881002e275849f000a05a4005804c8407430c2cd913321d907de2c791a082d313ac00284fb0c3e080c70b410d8d0a056c0da806704c63ec412880a1043a2ffc7d0861b0dfa071c39d90fe806700cc00f81b504c605a4099810c82d32f6c297829d0c36071a086c1bd021a073a097cfd1049d043630d829d009102a6131806720f208940cc4089839e04bc0e34033811200cc054832f110e04345068285189904364438033120a242c73581f68153221c05489b3141a086c50940a989b602a40868a18815310a4887878d1ae6464c15040899206221c019828f11f100ce00f80330666270a019c033136a) (ReplayFast.packedGroup 6 0x8ac83141d784ae00520e7c22b1e050736115878a825f04bc00a41c984560842077c0ef0029071e2e380148387093400a41b7836e00520dfc245002906d60da8014837b08ac2e840bd845602f20d9c259002906c61298014835b172400a4193849e0052059c0b30029063e910851082cb1a3c35281648083010400a40b7814a02ba05aca8900522862052c905132602dc066800b002a029447487f711d604f40ad8c1111cd0296066800b002a0014052818f167202d44ce813d05221db42718f3d0dfa41d44cf418f800a09bc48e40b7932602dc0c7899f0016005405287671239063e066889a816f264c0c780b712ae056c0058015019a3d44475418f9326002c00a80051f9905962e481648313052433d41878eda2814503857f13d905e627686b482e715b42ce416b836a0c140de4169975a2e1411d8ba2808301040b94165808209c2070c04101c1057e02082408173010405c414f80821de208ec0410239052e0208164829301046e1414780823f720a2c0410a8d04f60209208826f01048d4413580821c4a097c041221501d60208074825b0104318412b80821a8a093c041030d04860208f4a821b010474141078082363207fc041027903e60208df081e301043d840ef808232aa068c0410a7500960208024819b065413240c98a5244ea062ca6514ce29bc2078a7e817f10948da88d8817701048b185cd0a6e16a43bc40b1800a3672055c03b19c902a605480898112204a054c0290ff5027e32c81a9035a0cd40a982f2811f06ac0d384ab179a0052046c25123ca0052044c06700162012042c00b0f15019602086af23be13b4253856880b3019c63e405780ce31e2020c5350a4e010400582230b9e403c019405389da1762020c81700521ff2019c067004708c412a8014803b1a345104015803a23dc014893b002a06cc00384a3088a00cc1b480230c6613bc03383111d0242342ad8c9301de12242d68dc28067005447b802912760074003902503ad00c60338635045d007600e8942802b251c00e894311ee005402e8eb5121d005600a8938803b019c47b8029003a2d345d7401591ee00cc00a8029006224ec093890e802b00cc47b8029002a00c600e8b4c802b23dc0198479005224ec1818089006211e400a86230dfe1f3c83a894a806300a449d8a6120ea1f0c36b87cf006100ce47b8029127600344a140318dfe04cc14e861b0385009e2468cb902f1005600a801d803a009c49d924d1119007600e890f004e33ac49d4027805223da00ec8f7072611e200ac1d3127600a44e44011802203c407c8b2e80232da407f8afe801b00346d8801d002a009c00391a3064e311c0188e63002100c613c899e804f00346d8890b002a04ac00e800d004e241a00ac00b11ee002c0068db1129600740068007234613740058db11bbe005200ec153065e0174005882d010a309a00ac0bb14c100360408909001a052c00a400d83e2003200ac031002a001c00e4031802a001c0e980671f9a00c2006c01509b60032018c14f116100560f88e31002a09a200ec00b11ed00666b591e4802b1a5c040400d800e041a005c00b00320ca4131801506b6003431a8053036a047c01880d0801b006413180150066003400e8db1234642346878e65161a12a41068993133224bc3a9827f0bbe313a00ec01900ae005432680191e2e4234687801d1d01005600c8033001a265400a804100160064194826306b200cc006891a8083010402c800b00320ca41318015006600340da806502b21a1c04f9075104e20ac3f0877509ce37d404683c9037a186c31f81331812115c0e9408d836a07340584059802a00646d8805880830064019800d1326003400c803304c600546d8808d125e0104047800b00320ca4131801506b200cc006891b0b02006431f800b002a00cc006861900ca41d441587ab0bbe09fc30385bb03c21a446fd81bf05ee196c72d912b12fe02a44b9408f803200546d8800b0652098c1ac8033001a023403281d3125e246c2c084e3087a13dc0ac8687013e41d42ef827f1aaa1f843d586d1079a181a046c01900b300cc0068998802b0064019800d132a006400a80578652002c1318aef06b6063c1a04015803200cc006832904c6005402b8992802b098c00c822d03ea002c577868d065206d400a8b9f0236043c08a807d00b23ec40478202802b0054808815e80af255402b892e80cb0064019800d120500ce00582630769009e6d891a3019900360068019004e001c02e84dd0066014c6bf891e80a7098c31f80ef09de0ca48469025094617241b485688067001c11689a3045a098c31f80ef089a0ca434b908d10f6172439f40278032002c013803302d623ca019c00d120d009e81a800d0032002c0198027137605ac50e4027801a0064194900b0d1a07644db8635211a343c78b8027248500ce485817100321a340ec803303a500360068e4f00c90036131800b00320ca40298db106b2248c032800b00320ca4131805306b236c43cd878f1a8a1e3467180070c7e03bc30c84dd05a20d0c0ac8f4702ee210c41e8841133e11d423b8145028e030406480d3130e079c099903701561b3c39b808d04ce0bfc00680bf12f502363cd87931c421e443ac878f1a8a126c2c0841d0182137413f80d30312183c4c385d7225a079c4bd813307420f6c81b40658016)) (q (ReplayFast.packedGroup 6 0x236186808c80ef02ec623407186be255a026c62d0c760342018c0310c020132018cc710bfe30fa012c2290be23eda00ec05d0ee500660338313003206e40da80311786035400e8181004900760d3812702ca061200cc0670032033c0388be5003901c60338193003a042c0124019862600c403380cf003207c40fa81df019204d4593821700e201dc06e80d6803b03541898067020a036400e86351fc6080408f40d98626477c81440d5836a06e40338bc301aa069c06b81e71801035e751833502a603c206ac1b5178602660338bc8804b0c4c06b864d0046140406c80d51ed205bc08481a7037206d401281270062112c0b086c31dc20262084c31300ce0854084822481af027c18683351dd6054c09380670296062c06e86150372033c09a40af815e23ea028c0511066017406b410782b605744d540f3883a04fa073c20702e5035e0e289d0816702cc0db40bb814e015e11e8056814f019c59c40158d5e0054358404189da129c00281f700ca18a402040a5810210244b040a38ca2486c25e85d88127328c35f408d8ca2129c33e405184422932011c0a300a202a425380050176023425e84c11e2a18ac31b8121020a193427f82bd0cfa07740d280a70045023605d8005014a041405d8005014a023407980931e2a1a5411440a5894e014432680a5057a19f2052c051015215743158005094e028c05280bb07fe074c06b80d1028a159c073819681af0514106817d032d0336002880a8177129c02886351d750296054864d094e002c09680a5204602ea052c00b03f2028c00280a48147033425380a31d760144326800501ae473c0c885b907fe130478a8105057a19f40ee817f082606d2082c0cf045d035e25380510152035c217851109823c542f385e5020d035e09584a701463aec02880a9000a13fc088813709821324340869507fe144419b810702320c1c08280230286087406b815922723d1a09bc1110052244c04081590052193436989608223028c088412b894e028c75d80510152001469b812b0d2a0af41174111810223ec4798909040a23fa051c63500a1025e3b783f080a30014054887d0c2e014425381bb1d7604f417a85790c9a025c78a84c1026e0ffc2889251060e493c0c88403085e044447d8961010203a44b5843d02b6028a088c029022226d469e8956822300a447a8909052a0df204bc005015221f430b8051094e06ec75d813d012e023401182e70aa604448e78d8f0289025e43e8567000a02a430b84a703763aec09e8139012e0b9a09cc005094e06ec75d8138827b083c2c7859501e6023443a814e80a3185c1898050819f16d42d4808c80a3014443e817f00a221f40028695019e129c26083ff0d2a1324028861710fa06ec054800509fe1b0c1aa8ebb01ce04f20bfc0051e2a33ec6ca82e70a4608ba09ec22f066e154c0fd40e789fe05fc117856b0aa6053a067d1dd1b2a0b9c117405190fa164c2c680a9028a053c04b85990c2e146c25381bb1d76001401180510fde029e2658bc8812f332c2f880971a49014643e80a9026e166430b8593028a0d542c6814f0a36129c0dd8ebb000a13fc43a808d00d2010c0e983070556084c329914b01a2039c2d9828b09a6143c0288029035e311a028c20317ea014446981c5118502969308022800f04f40058067000e227c04285c518f1001e09e80a511421a340338007113213b404286b2800f0294450822d000e221a052c0cf110e029444482371cc622646a780a6819f221c0148891014a08dc0cc80cf014f309444e40a58d7208dc05380091122221c7cb80a4846f002c09ec0091121033e09e8311019d066e0cb8fbf0335070613f81c083a7019c56840e983a603a44b14085810a002c0338c01001608ce0338ed6846315540e74147961e076c8f240619afa01840a3414b80ee052c093420d8d2a08320c4c0a9031108be7e4808c822304440054179800a05e200ec4ef003906c62c581b08427084c1df422b8f060032112cc01032506ce01488fe804f034c2f1802681e72c3c0d9409b813620644b4401180222c945b080f31865088e17e8906836f06dc0d9422180ba26f210dc9e500ba2a02108cb09177a08f45d3420d89fe331c78a420381020a14448419589ea11b20a6c0c5005205320c2c10b004505b60338c7a82cb1564101414d829a27ec20789ee829b108c20889ea816f183c574850c815f01744b240ad80ce3002040c081123a02dc4cf80af1b720612040c0af02ca226c0a6800b120a0204002924d0ea2262c0de847d12ea02b41b88b371e4231b2040c905029a02044c94165829a2674057881f001505360578067016e267c005822d120a001c4c9814d0f0206540b6414d816e267c033822d120a001c4c984ed21b606ec31e81cf001502de35c800c816b192c327810d01de1ad2006c905016a0294003800d12ae02dc4cf8dc1197620744ce8e43133502de05a814d014902d61bd89e3016a05945188e63016d05961bd89e300ba02da00ac165002908261158f7282d705ac00a42038456340205dc22b0175032611580c884030a4c00a4031845600c200cc22b003107fe7d980148017002c00a41f9845638220fac22b22c507c6115850a822308ac088411f823e005208ec11d002907be1158ec083d708ac5eb41e7845635c20f0c22b1861077e1158da483b7) (ReplayFast.packedGroup 6 0x35202bd26100ae03e408a800280af023402b8b0a8143029c86580b080af023402b8c1f019102361198057842207349314043808613bc0678f0d014202ec04680ad03ae02f41cc814f00ae052a05ec13500ae0572056c0a10086000c05684bf09da0234108810f1d8a02c4040408d8086033c00180ad183e023205dc0cf0392000a056c04324c202ea021c0cf015a033c2ac80a109da12fc02181ef080602040e783fd0161029e20c81d68143029c05e80a1017502f605380a1034902b680a80ac814f029c9308003022e036201bc909005200da04ac42b03ad00ce10b8032812308ac0148104800703e40ac8003008a155c83481eb017a024404a81bd03c2043407840038256000a058c41d081202c401489fa8257056409581bc827b3a5c0eb412b82b207840958ebf02b2051c079817d1d2e44ca095c12b02fa02040ac80f9023210c40de8d4f03c2075c02791330afe089c0b4412b89f605f40ac80f9034e010c2ac812b023210c40de8d4f03c2475405e81d7028e043412f813d194904ae07c815910de020407981830b22159c0eb816d0255060e07981590306129425391328307056476a81bc82fb498407c415981f2033c60f80d4828f13b4001413d827a051c1ce815882db03642fd816c82f317640eb4149857a091a00fc1fd003d026e0a481c1025e026a0bac0810b7e00da07dc0fb00f103ce1de80f282df00a4605803682cb0e340eb41618cc616ec0bc415f894a075a0aaca03005202fa038c4e500e104fe27d818e822712941c683bb04e5017e02f804f00ce00dc27286230c8a0dc436a40f38226075a005c00b01e5041e0058106824f002c0cd40a58016029204dc00b013503de00580f6823b002c16e41058016097207dc00b0b49030e00580c281d7002c41040cb80162d9205fc00b14e902de00589608163002c53740af801629f2055c00b12c9025e005894c810f002c4334079801628c203bc00b122501c634186991db5019e005896c80c718fc06840618cb2054c73e4027804e12dc030404f87a2013a030c0d3004e410427884b30e1e11cc04b4051885a0e34028865902bd014625080791da1011e1c6842b094a32fc1d98d25098e0f1c2f5856f0ace02e46d080ab008d013e0058968806707b40e2401d8b7600ca00cc00b032d0026005800911f6002c00c800912d6002c004801d0046075c027896900460e7c3b6404f803a336c0c880071816020201bc00b12d50026004802911f20cd41054009801200640ba4009803a00dc0c8800900830a040d0403780ce0be4323801d0f2a336c074401d80060074075819f021e041200ec01d00ce197400181d701160be403b9215010a15fc1bd401d801602ba00cc68d03b2018434b8041006e006400580bf03ae05bc21d801d190d01063468d2100c2075c32e8041005201442bf8071030e013c4c940518cba014404240418cba014403081d7008215fc00581d702de322400ec82f06e20072028c68d02ca1d6a00cc00b0d1a018434b80370436010478a801900161a3469081c503a2014406540618016008c05b8969001602dc066802309da3b3c742868d09fe075c04381910b7202c429f8d430f02071c23d847f090614c42f68d7d0ae60f2c26981610306018c0308317013645945d4406380c60472043c0b7004608b402f8089010e03342dd81d7086a3b542408e470bae06da043c1bb019a1554276868d0c5e04843c08e9f02fa021a062c00b11f502de011806709da3b3c0eb8085013b15fc040406786f60f440118067018a00dc0eb8193016e0f42033c0fb01ba0f4432681b903960dec141813f024e02741bd8401050611fc245848502aa019a0dcc3d1005203ec0d08019037107062ac85ca8373002c0e041938932190207dc1b907a100de0148037120e02de01180fa806f0f440eb849902ea00dc17a80810c6a064c21182830cee16ec2bc80b6806f002c78b868d005218d40a884d51a921e643a7834d006e00640e0c1c1038905e630d817883af075c005895e80cb18d4189806483af00a447e419d801606720e2c00b11ea00a4494412d80160c5a095c12d02560e6c0a54041801601020dcc023020b002c0824199801606620dbc00b01ea25820a6c1b50469031600580c5029a00a44f889fd081a264a0d7c00b067903e605681cd0175021e27f80870d8a16b407c410b80160cda067c10b019d06960e680ac80cf019c5e9411380ce044a018c067006102ce03380b28333019c5f8419380ce42020c2c067070500560338014816b019c05a406580ce0192047c067011d04a603381288303019c0ff417f80ce3f2a0b9c06703ad05be033911282d3019c5f1416580ce3e120aec067166905660338acc82a3019c358414f80ce2cca0a5c0671879051e0338ac8828b019c359414380ce31ca09fc067187504f60338ab88273019c0c9413780ce31c209ac067188104b60338c3e8257019c576408580ce31da03bc06718c1002e03380850016104c0ed8076824f019c39740b181621e02088c0290445000e03380028217019c77241098b82019c10f8279181e073462140b180ce13b4058823121b504160ce815081e3068c5cd40d980ce31d206bc06717550356033841281a3019c35740cf80ce051a064c06702d102ee0338076811b04545854041932601744f14005800a0c340468f850081))) (q (q (ReplayFast.packedGroup 6 0x75c1c6812721310046011804f001200dc0008015001a003e054800f00a2075a007c6ff0f9e338c34284e9000200a424e815708ee3d1c03b400d8032035a004c023000213b407581d71d9e005432c8e47008603340e385bb037602a401985e7009a1db4011804f0afe186c20c8eb91d7a001a001c1d70a3a001a000c005000200a405b4001802a00040258445093e00240068153077213ac001804f0bb2014c0eb400389d6000c035400980c20022000c04b0002008c00685b9000e00547c0816e8007054c0514001802a012c02785b9000e054c014800100260034001802100861294215914b2192004400780450302011a001c00d000600d40eb84a52162452c2ec8cc11eee01a47f984bb02e5004e0a98659013e0024252838d2162452c03084c50aa211240908ee88003005402580390b72054c009813100020c1404184a5071a10ac089808f003600ec32c813e800300e400a80130262012c2dc81530152006c01d865900120cd473684a5071a063401684c501be000403a868a8077003401a81d719823ddc07080e31b4201ec3db4035809e00a42bf805e803700e400a80130262012c02785b9000e00a4742800d0036008601a81d68037010c2dc842b0226011c070803d0301004e00a804b00721db42dc81530a0204cc00d90112472328401d807f094a0e340a08021089602e41c8865500aa010c27680ef036a004a02ac04f1c0600da029c6cb0afe021201cc04b00a6002400685b9000e00e40b74053899e130c0bd9098807300240eb804b0b72001c00a80291f02013c01acf8700cd00ce01480b7000b001401c800500ba0662002c005006a00cc01b804f07ce003400b85ef081230d44348c97007f075c2188006806700d401b8015006640fc0038869010100ce01a8037000a013c01981d7186a0202019c033000e00a401a824b01f6217403c4033806a00dc1e284e7002a00a401f8e970066041c260913f02ee175c3428194807f034c0194035800a013c1f38015005213b401a81c5007e033474280810b761784204827f0b0218243d587691a123c7409e80c2807f00fc01a81c5000a013c1f38029001a005c13f858100da034c03b403f806a07142768005009e0f9c0068017081209fc2c0860d00da1eac0638769000e3c7428e81d6806b02042768043000a0f9c00a85e1006a196434680cd1c0e3a142dd81c7019617b46a585730ae200fc3b680f501d6075a01fce9119b6333400c811b05b2086201ac0291cb6019a013c645070a15fc24e845d1dea3adc3c2868102c100161e284e7002a009c01a85e1081200fc21881d71e3a1dac3b487610f563cbc01781c500a636f401b80a90009014e00a8027006a102401f843103ae008c2f08f1d0ed21eac01781c509ce0f143b587611e5e00a40438005068a00da01fc023006a17841f385ef0812050a01ac0230019009e01180070dda003200ac0150101007e2f18026802b00540858103007d005600a803f00aa001c02b8037003e00a401a8067019a014c2dd885d016d00d601f801500aa001c02b8037003e3dd43f286ef0d72001c1428029011200d405b8047084232ba01ac2850069007e01481d7084e007c7ba85df1f0e1f940278e21005e07140448064803f002400f405780aa302c0034055807e473c01f85b90322005401481d70012041402a804f1a9e129c01b84e700ae15e42c181c500b60e14207901d0b7e1f343e580af06de13ac572405b807e00dc2538029020a00540aa805b1eea0c4c30d87e10cf63584327813b036a430a02bc0370052041402b81550c9210642df809280af015c92987aa80b700dc0aa85bf0c9201c202bc029081e05d430240558012075c01f85b9002a00a4323857f093a01543df8667007e16e40eb80090052041400a80550f56015c2dd857f093a191c3df866905ea3c640e2875500b60e142078461074209e41b780b320fe047c0ba405b8b7202da02bc57f0832181202ac1050ed235cc7ba8f1d017d00fe01f804b80ba00e201fc01500660a1c01cc029015500ce0148076803f00a403340158052025a008c04b0abe3c345708149071e010c0da8f0d0df212840e280110072012c2af8ae1034e0054034815102fe039c07e868d001a0fe40588c5518c6079460640119e1a1be4250804b0abe2b840d38011008600cc1c781510d1a06d4006804f038a1604632801f18ad00ce0218633016a19ea00bc0910019004e00981b0802300fc0c280630022405c01f8043035a15949358ae109420ec41d58033002e0154289880717710156748819c802f005c03e8081025a071475f8055035203dc20e81e880ab01f4096863f0942010c00a40178e5a12840d1844500860c140f981c5002e01cc040805501fe07a476a80a080ab0c140e28081035607a409c841d022a333c07b401780862a6c03f8017025d00ce2b2926b03460eac01f8043035a2b8400890170152078c02a812f1a060b9401940558c7e04a2008c03f0086157c0e98f0d0df240ac57084a100ae071c04680070386069c0d18149036a016c02a809b002102360218057037e071c37c8f0d094200fc2af8ae12056069c80b807d00e60e3c856814901fe062404081c52196013c2c0808d021e04dc5b58111014902368658ccf01622eda02bc38f01a1010e02b8043011a03e202bc057034902360a286910412) (ReplayFast.packedGroup 5 0xbc22a82a7038a04cc30d814c8017001c016804d0f2638843c887850932005c006809d0052003c0058005170e175c00a400b800e000400540078062005c006804709da008c00c802b000a00dc00d803d0039000e0038002802f005c0b88198802f007c0238039004200c400f803d0046001400b8009078a0154013800f1f02013a01cc031007a008c0018ebf009e001400ec009078a007200fc0230072001400f8008804700c4023802302be00fc76a40238062008c02781bb0c36012c31f80e88073025400140378086016a018c043006d009640180248053059c012401580ae0092005c0530049000e012804100ba005401484bf0016000c0d080d9007600c2005c015005212fc0bc8025007201840054015804a018400a803900be002e0058c5480c305c40cc805f808600dc276817900bb00f406c40438086009200dc01500ba133c010917f0035017601080151b96006a02dc0371a9e013a028c0390049011e02080248087011c3ed874f00a100d60218035006d01166b98044806300c40404027804e0202009c0130101007600e80808017002c040402f805e020202cc1230101015e7f6808080ab407404040539f5e0202028cd670101013642c80808097110c04040499a120202023d091010101167338080807b1064040403b883a020201cc283010100d60848080806703940024031850602aa000c001188900b60008902804b0004062401d8bba009a00dc0190a2612fc00a83fb09160ea2009c1530806196419a81cb031606342eb80130036058c3058025003900ae0af803f0a2500a60b283fa802703b40ce40078026001a010c42f000d006e08c800680330644003401581ba001a009c42d03ad004625481d6801f022c04b400d820201da004c1b3016d00161ea8066800300140008198800b001400081af041500160408005005202dc011804f001200dc34284e9000200a40068579001e1db43118497005601dc0ab81250f9d003e0048037001e186c68681331cee1c1c3ed9090801f00040088019001a15e4011804f001200dc00780148023008c004803700221db42ea842f02de001a008c04f000200a400d400d8046013c0048037000200a40088013001a1db400dc62300ee04740378006801b13ac2ea9099085e075c2bf800c8027013c34284e9003210bc02c86230eda34340998e770e0e1f6c018869e8023008c0278009006e1a14274815b00020054014861b0dfe1f3c3ec873b0efa00443b683a7087a125c701845300ee04cc1b7806f22aa3d040038049063e0f0c21780db023a0a7410e80f302d6043c0ea80988023008c027800109d600442c0857f038a)) (q (ReplayFast.packedGroup 2 0x2fa43c687930ed2388402480c100263122005c007005a000400780110016013a008c031000e00b402380050006002402880330022337432680e900b215e473f400b80a213645f487990e9e0092002c007005a01343c6800b008a0012005c031006a002c0278007005a01343c98e2100023c5c66e85d701d2) (ReplayFast.packedGroup 1 0x62005c023800d000e00b400084d9000a000c004803300a2002c7f18335009e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26887 : (runProg 6 (evenMask 217) (s26887,get4 s26887 0) p26887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6293 := (m.poolC false [17, 18] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h29 h30 h31 h38 h64 h76 h78 h87 h88 h90 h93 h102 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4056 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,(R Z5176 u78 78),Z1008,Z1008⟩,⟨Z2048,(R (R Z7530 u64 64) u128 128),Z2048,Z2048⟩,Z2856⟩,⟨⟨(R Z189 u76 76),(R Z4712 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1209 23),Z5780,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2229 107),(R (R (R Z7816 u31 31) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨Z372,(R (R (R Z4915 u12 12) u76 76) u78 78),Z372,Z372⟩,⟨(R (R Z1437 u12 12) u26 26),(R Z6919 u16 16),(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3454⟩,⟨⟨Z758,(R (R (R Z5038 u12 12) u76 76) u120 120),Z758,Z758⟩,⟨Z1781,(R (R Z7286 u64 64) u128 128),Z1781,Z1781⟩,Z2646,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4098 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z5213,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u38 Z2065 38),(R Z7601 u30 30),(R u38 Z2065 38),(R u38 Z2065 38)⟩,Z2957⟩,⟨⟨Z247,(R (R Z4750 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1278 u26 26),(R Z5848 u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2270 107),(R Z3183 u30 30)⟩,⟨⟨(R Z402 u88 88),(R (R Z4935 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u29 Z1491 29) u30 30),Z6969,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,(R u113 Z2506 113),Z3528⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5054 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1858,Z1858⟩,Z2678,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4119 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1119 u30 30),Z5302,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7655 u30 30) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2993⟩,⟨⟨Z300,Z4783,Z300,Z300⟩,⟨(R u90 Z1351 90),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u109 Z2316 109),(R Z3237 u31 31)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4960 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R Z7015 u31 31) u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R u49 Z2525 49),Z3596⟩,⟨⟨Z932,(R Z5086 u78 78),Z932,Z932⟩,⟨Z1889,(R Z7399 u88 88),Z1889,Z1889⟩,Z2749,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4294,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1154 23),Z5507,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2205,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2205,Z2205⟩,Z3067⟩,⟨⟨Z344,Z4874,Z344,Z344⟩,⟨Z1398,Z6779,Z1398,Z1398⟩,(R u45 Z2335 45),Z3353⟩,⟨⟨(R u109 Z657 109),(R (R Z5014 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z7108 u88 88),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,Z2575,Z3672⟩,⟨⟨Z992,(R Z5152 u78 78),Z992,Z992⟩,⟨(R u38 Z1967 38),(R (R Z7452 u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,(R u23 Z2797 23),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4073 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5181 u78 78),Z1023,Z1023⟩,⟨(R u38 Z2052 38),Z7552,(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2863⟩,⟨⟨(R u1 Z195 1),(R (R Z4734 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1213,(R Z5785 u120 120),Z1213,Z1213⟩,⟨(R u107 Z2236 107),(R (R Z7826 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z380,(R (R (R Z4919 u12 12) u76 76) u78 78),Z380,Z380⟩,⟨Z1444,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1444,Z1444⟩,(R (R Z2458 u16 16) u64 64),Z3460⟩,⟨⟨Z774,(R (R Z5042 u12 12) u76 76),Z774,Z774⟩,⟨(R u43 Z1802 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2653,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4103 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5268,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2069,Z7612,Z2069,Z2069⟩,Z2973⟩,⟨⟨(R u38 Z263 38),(R Z4756 u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u90 Z1334 90),(R Z5858 u120 120),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u107 Z2276 107),Z3202⟩,⟨⟨(R u1 Z408 1),(R (R Z4942 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1560,(R (R Z6974 u31 31) u88 88),Z1560,Z1560⟩,(R u113 Z2510 113),Z3546⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,(R Z7357 u16 16),Z1866,Z1866⟩,(R u113 Z2708 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,Z5373,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7661 u31 31) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u23 Z314 23),Z4801,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u90 Z1355 90),(R Z6574 u30 30),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u109 Z2323 109),(R Z3261 u128 128)⟩,⟨⟨(R u43 Z531 43),(R (R Z4964 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z7030 u64 64) u128 128),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,(R u49 Z2529 49),Z3616⟩,⟨⟨(R u23 Z954 23),(R Z5096 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u109 Z1931 109),(R (R Z7410 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2778,Z3864⟩⟩,⟨⟨⟨Z164,Z4600,Z164,Z164⟩,⟨(R u23 Z1161 23),(R Z5757 u120 120),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2213 43),(R Z7776 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z351 u87 87),(R Z4899 u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1407,(R Z6794 u88 88),Z1407,Z1407⟩,(R u45 Z2339 45),Z3375⟩,⟨⟨(R Z693 u16 16),(R (R Z5018 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7131,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2603 113),Z3680⟩,⟨⟨Z996,(R Z5156 u78 78),Z996,Z996⟩,⟨Z2017,(R Z7464 u31 31),Z2017,Z2017⟩,(R Z2834 u120 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4081 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1031,(R Z5185 u78 78),Z1031,Z1031⟩,⟨Z2057,(R (R Z7570 u31 31) u88 88),Z2057,Z2057⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z225 65),(R (R Z4741 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1217,Z5801,Z1217,Z1217⟩,⟨Z2242,Z7834,Z2242,Z2242⟩,(R u109 Z3139 109)⟩,⟨⟨Z386,(R (R Z4925 u12 12) u76 76),Z386,Z386⟩,⟨(R u90 Z1452 90),(R Z6938 u31 31),(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R Z2482 u128 128),Z3465⟩,⟨⟨Z812,(R (R Z5046 u12 12) u76 76),Z812,Z812⟩,⟨(R u107 Z1827 107),(R (R Z7323 u16 16) u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2664,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4110 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1099,(R Z5273 u120 120),Z1099,Z1099⟩,⟨Z2093,(R Z7640 u88 88),Z2093,Z2093⟩,Z2983⟩,⟨⟨Z276,(R (R Z4764 u78 78) u120 120),Z276,Z276⟩,⟨(R u90 Z1340 90),(R Z5865 u120 120),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R u45 Z2307 45),(R Z3207 u128 128)⟩,⟨⟨Z455,(R (R (R Z4948 u12 12) u76 76) u120 120),Z455,Z455⟩,⟨Z1605,(R (R Z7000 u64 64) u128 128),Z1605,Z1605⟩,(R u113 Z2514 113),Z3572⟩,⟨⟨Z906,(R Z5067 u78 78),Z906,Z906⟩,⟨Z1876,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z1876,Z1876⟩,(R u113 Z2718 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4168 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R Z5408 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2175,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2175,Z2175⟩,(R u107 Z3035 107)⟩,⟨⟨Z318,Z4812,Z318,Z318⟩,⟨Z1360,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1360,Z1360⟩,(R u109 Z2327 109),Z3323⟩,⟨⟨(R u107 Z556 107),(R (R Z4995 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1652,(R Z7055 u16 16),Z1652,Z1652⟩,(R u113 Z2551 113),Z3620⟩,⟨⟨(R Z983 u87 87),(R Z5128 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u38 Z1950 38),Z7419,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R (R Z2784 u102 102) u120 120),Z3874⟩⟩,⟨⟨⟨Z173,Z4616,Z173,Z173⟩,⟨(R (R u23 Z1174 23) u31 31),(R Z5770 u120 120),(R (R u23 Z1174 23) u31 31),(R (R u23 Z1174 23) u31 31)⟩,⟨(R u43 Z2218 43),(R Z7782 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3092⟩,⟨⟨Z356,Z4903,Z356,Z356⟩,⟨Z1411,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1411,Z1411⟩,(R (R Z2381 u78 78) u102 102),Z3399⟩,⟨⟨Z724,(R (R Z5023 u12 12) u76 76),Z724,Z724⟩,⟨(R u38 Z1742 38),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R u113 Z2613 113),Z3686⟩,⟨⟨Z1000,(R (R Z5161 u78 78) u120 120),Z1000,Z1000⟩,⟨Z2022,Z7498,Z2022,Z2022⟩,(R (R Z2838 u87 87) u120 120),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4085 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1040 u88 88),(R (R Z5189 u78 78) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u38 Z2061 38),Z7585,(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2942⟩,⟨⟨(R u65 Z233 65),(R (R Z4746 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1221,Z5816,Z1221,Z1221⟩,⟨(R u43 Z2247 43),(R (R Z7847 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z394,(R (R Z4931 u12 12) u76 76),Z394,Z394⟩,⟨(R (R (R u29 Z1487 29) u30 30) u31 31),(R Z6962 u30 30),(R (R (R u29 Z1487 29) u30 30) u31 31),(R (R (R u29 Z1487 29) u30 30) u31 31)⟩,(R Z2486 u128 128),Z3495⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5050 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1849,(R Z7327 u16 16),Z1849,Z1849⟩,Z2674,Z3764⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4115 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,(R Z5281 u120 120),Z1107,Z1107⟩,⟨(R Z2100 u120 120),(R (R (R Z7651 u64 64) u88 88) u128 128),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u90 Z2988 90)⟩,⟨⟨(R Z296 u102 102),Z4769,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u90 Z1346 90),(R Z5994 u30 30),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u45 Z2312 45),Z3211⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4954 u12 12) u76 76),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z7008 u30 30) u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u113 Z2518 113),Z3585⟩,⟨⟨(R u90 Z923 90),(R Z5071 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1884,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1884,Z1884⟩,(R u113 Z2726 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4188 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R Z5490 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2201,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2201,Z2201⟩,(R u107 Z3044 107)⟩,⟨⟨Z331,Z4863,Z331,Z331⟩,⟨Z1392,(R (R Z6697 u64 64) u128 128),Z1392,Z1392⟩,(R u45 (R u38 Z2331 38) 45),Z3328⟩,⟨⟨(R u45 Z622 45),(R (R Z4999 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1672 u88 88),Z7092,(R Z1672 u88 88),(R Z1672 u88 88)⟩,(R u113 Z2555 113),Z3654⟩,⟨⟨(R Z988 u87 87),(R Z5136 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u38 Z1959 38),(R Z7428 u88 88),(R u38 Z1959 38),(R u38 Z1959 38)⟩,Z2790,Z3878⟩⟩,⟨⟨⟨Z180,Z4684,Z180,Z180⟩,⟨(R u23 Z1205 23),(R Z5775 u120 120),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u43 Z2225 43),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3101 u128 128)⟩,⟨⟨Z363,(R (R (R Z4909 u12 12) u76 76) u78 78),Z363,Z363⟩,⟨Z1420,(R Z6851 u30 30),Z1420,Z1420⟩,(R u45 (R u43 Z2395 43) 45),Z3418⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z5027 u12 12) u76 76),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1772,(R Z7175 u16 16),Z1772,Z1772⟩,Z2628,Z3710⟩,⟨⟨Z1004,(R Z5172 u78 78),Z1004,Z1004⟩,⟨Z2043,(R Z7507 u88 88),Z2043,Z2043⟩,Z2847,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4060 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1017,(R Z5177 u78 78),Z1017,Z1017⟩,⟨Z2049,(R Z7536 u30 30),Z2049,Z2049⟩,Z2859⟩,⟨⟨(R Z192 u76 76),Z4724,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1210 23),Z5781,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2230 107),Z7818,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4916 u12 12) u76 76) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1440 90),(R (R Z6920 u16 16) u88 88),(R u90 Z1440 90),(R u90 Z1440 90)⟩,Z2435,Z3455⟩,⟨⟨Z764,(R (R Z5039 u12 12) u76 76),Z764,Z764⟩,⟨(R Z1782 u102 102),(R Z7294 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2647,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4100 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5218 u120 120),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2066,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2066,Z2066⟩,Z2958⟩,⟨⟨(R u38 Z256 38),(R Z4751 u78 78),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1283 90),(R Z5853 u120 120),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u107 Z2271 107),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z403 u88 88),(R (R Z4936 u12 12) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u29 Z1492 29) u31 31),(R (R Z6970 u64 64) u128 128),(R (R u29 Z1492 29) u31 31),(R (R u29 Z1492 29) u31 31)⟩,(R u113 Z2507 113),Z3533⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5055 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1861,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1861,Z1861⟩,(R Z2679 u120 120),Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4120 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R Z5303 u120 120),Z1127,Z1127⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7656 u30 30) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2999⟩,⟨⟨(R u23 Z308 23),Z4789,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u90 Z1352 90),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R u109 Z2317 109),Z3252⟩,⟨⟨Z512,(R (R Z4961 u12 12) u76 76),Z512,Z512⟩,⟨Z1625,(R (R Z7021 u64 64) u128 128),Z1625,Z1625⟩,(R u49 Z2526 49),Z3613⟩,⟨⟨Z936,(R Z5090 u78 78),Z936,Z936⟩,⟨Z1890,Z7401,Z1890,Z1890⟩,(R u38 Z2750 38),Z3860⟩⟩,⟨⟨⟨Z139,(R Z4354 u120 120),Z139,Z139⟩,⟨(R u23 Z1155 23),Z5667,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2206,(R (R Z7758 u64 64) u128 128),Z2206,Z2206⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z347 u87 87),Z4875,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1399,(R Z6781 u88 88),Z1399,Z1399⟩,(R u45 Z2336 45),Z3357⟩,⟨⟨(R u109 Z659 109),(R (R Z5015 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R Z7109 u30 30) u88 88),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,(R u49 Z2576 49),Z3674⟩,⟨⟨Z993,(R (R Z5153 u78 78) u120 120),Z993,Z993⟩,⟨(R u38 Z1968 38),(R Z7456 u30 30),(R u38 Z1968 38),(R u38 Z1968 38)⟩,(R u23 Z2807 23),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4074 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,(R Z5182 u78 78),Z1024,Z1024⟩,⟨(R u38 Z2053 38),Z7554,(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u1 Z200 1),(R (R Z4735 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1214,Z5786,Z1214,Z1214⟩,⟨(R u107 Z2239 107),(R (R Z7829 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z381,(R (R (R Z4920 u12 12) u76 76) u78 78),Z381,Z381⟩,⟨Z1446,Z6933,Z1446,Z1446⟩,(R (R Z2459 u16 16) u64 64),Z3462⟩,⟨⟨Z775,(R (R (R Z5043 u12 12) u76 76) u120 120),Z775,Z775⟩,⟨(R u43 Z1804 43),(R (R Z7320 u16 16) u88 88),(R u43 Z1804 43),(R u43 Z1804 43)⟩,Z2654,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4104 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5270,Z1095,Z1095⟩,⟨Z2080,Z7620,Z2080,Z2080⟩,(R u90 Z2976 90)⟩,⟨⟨(R u38 Z265 38),(R Z4758 u78 78),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u90 Z1335 90),(R Z5859 u120 120),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u45 Z2299 45),Z3204⟩,⟨⟨(R u1 Z414 1),(R (R Z4943 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1563 90),(R Z6978 u88 88),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u113 Z2511 113),Z3547⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5063 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,(R (R Z7365 u16 16) u30 30),Z1867,Z1867⟩,(R u113 Z2712 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4144 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5375,Z1138,Z1138⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7663 u31 31) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z315,(R Z4809 u120 120),Z315,Z315⟩,⟨(R u90 Z1356 90),(R Z6581 u30 30),(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u109 Z2324 109),(R Z3262 u128 128)⟩,⟨⟨(R u43 Z532 43),(R (R Z4965 u12 12) u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R Z7033 u64 64) u128 128),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,(R u49 Z2532 49),Z3617⟩,⟨⟨Z960,(R (R Z5098 u78 78) u120 120),Z960,Z960⟩,⟨(R Z1939 u102 102),(R Z7411 u88 88),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R (R Z2781 u102 102) u120 120),Z3866⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4604,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u23 Z1164 23),Z5758,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2214 43),(R Z7777 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z352 u87 87),(R Z4900 u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1408,Z6801,Z1408,Z1408⟩,(R u109 Z2356 109),Z3378⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5019 u12 12) u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7132,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2604 113),Z3682⟩,⟨⟨Z997,(R Z5158 u78 78),Z997,Z997⟩,⟨Z2018,Z7474,Z2018,Z2018⟩,(R (R Z2835 u87 87) u120 120),(R (R Z3973 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4082 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1035,(R Z5186 u78 78),Z1035,Z1035⟩,⟨Z2058,(R Z7574 u88 88),Z2058,Z2058⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4742 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1218,(R Z5803 u120 120),Z1218,Z1218⟩,⟨(R u43 Z2243 43),(R (R Z7836 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z388,(R (R Z4927 u12 12) u76 76),Z388,Z388⟩,⟨(R u90 Z1454 90),Z6942,(R u90 Z1454 90),(R u90 Z1454 90)⟩,Z2483,Z3467⟩,⟨⟨Z813,(R (R (R Z5047 u12 12) u76 76) u120 120),Z813,Z813⟩,⟨(R u107 Z1828 107),(R (R Z7324 u16 16) u31 31),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2668,Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4112 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,Z5274,Z1101,Z1101⟩,⟨(R (R Z2096 u102 102) u120 120),(R Z7646 u88 88),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,Z2984⟩,⟨⟨Z285,(R Z4765 u78 78),Z285,Z285⟩,⟨(R u90 Z1341 90),Z5868,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 Z2309 45),(R Z3208 u128 128)⟩,⟨⟨Z459,(R (R Z4949 u12 12) u76 76),Z459,Z459⟩,⟨Z1608,(R Z7002 u30 30),Z1608,Z1608⟩,(R u113 Z2515 113),Z3575⟩,⟨⟨(R Z908 u26 26),(R Z5068 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1877,(R Z7377 u16 16),Z1877,Z1877⟩,(R u113 Z2719 113),Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4170 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),Z5410,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2176,(R Z7673 u88 88),Z2176,Z2176⟩,(R u107 Z3037 107)⟩,⟨⟨(R u23 Z320 23),Z4839,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1362,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1362,Z1362⟩,(R u109 Z2328 109),Z3324⟩,⟨⟨(R u107 Z557 107),(R (R Z4996 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1654,(R Z7065 u16 16),Z1654,Z1654⟩,(R u113 Z2552 113),Z3637⟩,⟨⟨(R Z984 u87 87),(R Z5129 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u38 Z1953 38),(R Z7424 u88 88),(R u38 Z1953 38),(R u38 Z1953 38)⟩,(R Z2785 u102 102),Z3875⟩⟩,⟨⟨⟨Z174,Z4620,Z174,Z174⟩,⟨(R u23 Z1202 23),Z5771,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2222 43),(R Z7784 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3098⟩,⟨⟨Z357,(R (R (R Z4904 u12 12) u76 76) u78 78),Z357,Z357⟩,⟨Z1412,(R (R Z6847 u64 64) u128 128),Z1412,Z1412⟩,(R u45 (R u43 Z2383 43) 45),Z3405⟩,⟨⟨(R Z746 u16 16),(R (R Z5024 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u38 Z1748 38),(R Z7149 u31 31),(R u38 Z1748 38),(R u38 Z1748 38)⟩,(R u113 Z2614 113),Z3688⟩,⟨⟨Z1001,(R Z5162 u78 78),Z1001,Z1001⟩,⟨Z2025,(R Z7502 u88 88),Z2025,Z2025⟩,(R Z2839 u87 87),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4087 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),(R Z5190 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u38 Z2062 38),Z7592,(R u38 Z2062 38),(R u38 Z2062 38)⟩,Z2946⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4747 u12 12) u76 76) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1227,(R Z5839 u120 120),Z1227,Z1227⟩,⟨(R u43 Z2248 43),(R (R Z7848 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z397,(R (R Z4932 u12 12) u76 76),Z397,Z397⟩,⟨(R (R (R u29 Z1488 29) u30 30) u31 31),(R Z6963 u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31),(R (R (R u29 Z1488 29) u30 30) u31 31)⟩,(R u49 Z2490 49),Z3496⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z5051 u12 12) u76 76) u120 120),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1850,(R Z7328 u16 16),Z1850,Z1850⟩,(R Z2675 u120 120),Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4116 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨(R (R Z2101 u102 102) u120 120),(R (R (R Z7652 u30 30) u31 31) u88 88),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,Z2989⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4774,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u90 Z1347 90),(R Z6233 u16 16),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u109 Z2313 109),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4956 u12 12) u76 76),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1621 u93 93),(R Z7009 u31 31),(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2521 113),Z3589⟩,⟨⟨(R u90 Z924 90),(R Z5072 u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1885,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1885,Z1885⟩,Z2734,Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4194,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1149 23),(R Z5499 u120 120),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2202,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2202,Z2202⟩,(R u107 Z3045 107)⟩,⟨⟨Z333,(R Z4864 u120 120),Z333,Z333⟩,⟨Z1394,(R Z6739 u30 30),Z1394,Z1394⟩,(R u45 Z2332 45),Z3337⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5000 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z7099 u31 31),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,(R u113 Z2556 113),Z3656⟩,⟨⟨Z989,(R Z5148 u78 78),Z989,Z989⟩,⟨(R u38 Z1962 38),(R Z7429 u88 88),(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2793,Z3879⟩⟩,⟨⟨⟨Z183,Z4692,Z183,Z183⟩,⟨(R u23 Z1206 23),Z5776,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2226 107),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3102⟩,⟨⟨Z365,(R (R (R Z4911 u12 12) u76 76) u78 78),Z365,Z365⟩,⟨Z1422,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1422,Z1422⟩,(R u109 (R u107 Z2409 107) 109),Z3420⟩,⟨⟨Z752,(R (R Z5028 u12 12) u76 76),Z752,Z752⟩,⟨(R Z1778 u102 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2633,Z3712⟩,⟨⟨Z1005,(R Z5173 u78 78),Z1005,Z1005⟩,⟨Z2044,(R Z7509 u88 88),Z2044,Z2044⟩,Z2850,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4062 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,(R (R Z5179 u78 78) u120 120),Z1018,Z1018⟩,⟨(R u38 Z2050 38),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z193 u76 76),Z4732,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1211 23),(R Z5783 u120 120),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2232 107),Z7819,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z4917 u12 12) u76 76) u78 78) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1441 90),(R Z6925 u16 16),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R Z2456 u64 64),Z3456⟩,⟨⟨Z772,(R (R Z5040 u12 12) u76 76),Z772,Z772⟩,⟨(R u43 Z1789 43),(R (R Z7298 u16 16) u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2648,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4101 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),Z5219,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2067,(R Z7608 u31 31),Z2067,Z2067⟩,(R Z2970 u26 26)⟩,⟨⟨Z261,(R Z4752 u78 78),Z261,Z261⟩,⟨(R u90 Z1284 90),Z5855,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u107 Z2273 107),Z3189⟩,⟨⟨(R Z404 u88 88),(R (R Z4937 u12 12) u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1556 90),(R Z6972 u88 88),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u113 Z2508 113),Z3536⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5056 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R (R Z7340 u16 16) u88 88),Z1862,Z1862⟩,(R Z2680 u120 120),Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4122 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R Z5307 u120 120),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7657 u30 30) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z309,Z4794,Z309,Z309⟩,⟨(R u90 Z1353 90),Z6293,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u109 Z2320 109),(R Z3258 u128 128)⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4962 u12 12) u76 76) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),Z7023,(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,(R u49 Z2527 49),Z3614⟩,⟨⟨(R u23 Z941 23),(R Z5093 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7405,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u38 Z2754 38),Z3861⟩⟩,⟨⟨⟨Z141,Z4570,Z141,Z141⟩,⟨(R u23 Z1158 23),Z5754,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2210 43),(R (R Z7762 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z349 u87 87),Z4888,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1400,Z6788,Z1400,Z1400⟩,(R u45 (R u38 Z2337 38) 45),Z3359⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5016 u12 12) u76 76),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7115 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2579 49),Z3675⟩,⟨⟨Z994,(R Z5154 u78 78),Z994,Z994⟩,⟨(R u38 Z1969 38),(R Z7457 u30 30),(R u38 Z1969 38),(R u38 Z1969 38)⟩,Z2827,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4075 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z5183 u78 78) u120 120),Z1025,Z1025⟩,⟨Z2054,(R (R Z7556 u64 64) u128 128),Z2054,Z2054⟩,(R Z2865 u64 64)⟩,⟨⟨(R u1 Z213 1),(R (R Z4736 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1215,Z5788,Z1215,Z1215⟩,⟨(R u107 Z2240 107),(R (R Z7831 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z383,(R (R Z4921 u12 12) u76 76),Z383,Z383⟩,⟨Z1448,(R Z6934 u88 88),Z1448,Z1448⟩,(R (R Z2460 u16 16) u64 64),Z3463⟩,⟨⟨Z776,(R (R Z5044 u12 12) u76 76),Z776,Z776⟩,⟨(R u107 Z1815 107),(R Z7321 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2662,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4106 u12 12) u76 76) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,Z5271,Z1096,Z1096⟩,⟨Z2082,Z7628,Z2082,Z2082⟩,Z2978⟩,⟨⟨(R u38 Z267 38),(R Z4759 u78 78),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u90 Z1338 90),Z5862,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u45 Z2300 45),(R Z3205 u128 128)⟩,⟨⟨Z429,(R (R Z4946 u12 12) u76 76),Z429,Z429⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (R Z6981 u64 64) u88 88) u128 128),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u113 Z2512 113),Z3553⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1873,(R (R Z7366 u16 16) u30 30),Z1873,Z1873⟩,(R u113 Z2713 113),Z3827⟩⟩,⟨⟨⟨Z87,(R Z4150 u78 78),Z87,Z87⟩,⟨Z1140,Z5377,Z1140,Z1140⟩,⟨Z2155,(R (R (R (R Z7666 u31 31) u64 64) u88 88) u128 128),Z2155,Z2155⟩,(R u107 Z3031 107)⟩,⟨⟨(R u23 Z316 23),Z4810,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R u90 Z1357 90),(R Z6582 u30 30),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u109 Z2325 109),Z3263⟩,⟨⟨(R u107 Z551 107),(R (R Z4992 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z7035 u64 64) u128 128),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,(R u113 Z2549 113),Z3618⟩,⟨⟨Z970,(R Z5099 u78 78),Z970,Z970⟩,⟨(R u38 Z1946 38),(R Z7414 u30 30),(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R Z2782 u120 120),Z3868⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4608 u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u23 Z1167 23),Z5768,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2216 43),(R Z7778 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3080⟩,⟨⟨Z353,Z4901,Z353,Z353⟩,⟨Z1409,(R (R Z6820 u30 30) u88 88),Z1409,Z1409⟩,(R u109 Z2358 109),Z3392⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5020 u12 12) u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7139 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2605 113),Z3683⟩,⟨⟨Z998,(R Z5159 u78 78),Z998,Z998⟩,⟨Z2020,(R (R Z7485 u64 64) u128 128),Z2020,Z2020⟩,(R (R Z2836 u87 87) u120 120),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4083 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),(R (R Z5187 u78 78) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2059,(R Z7576 u88 88),Z2059,Z2059⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4744 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1219,(R Z5807 u120 120),Z1219,Z1219⟩,⟨(R u43 Z2244 43),(R (R Z7839 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z390,(R (R Z4928 u12 12) u76 76),Z390,Z390⟩,⟨Z1457,(R (R Z6945 u64 64) u128 128),Z1457,Z1457⟩,(R Z2484 u128 128),Z3489⟩,⟨⟨Z823,(R (R Z5048 u12 12) u76 76),Z823,Z823⟩,⟨Z1833,(R Z7325 u16 16),Z1833,Z1833⟩,Z2669,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4113 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,Z5275,Z1102,Z1102⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z7647 u88 88),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(R u90 Z2985 90)⟩,⟨⟨(R Z294 u78 78),(R Z4766 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1344 90),(R Z5869 u120 120),(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u45 Z2310 45),Z3209⟩,⟨⟨Z466,(R (R Z4950 u12 12) u76 76),Z466,Z466⟩,⟨Z1617,(R Z7004 u30 30),Z1617,Z1617⟩,(R u113 Z2516 113),Z3578⟩,⟨⟨(R u90 Z920 90),(R (R Z5069 u78 78) u120 120),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1879,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1879,Z1879⟩,(R u113 Z2720 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4176 u78 78) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z5415,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2177,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2177,Z2177⟩,(R u107 Z3041 107)⟩,⟨⟨Z328,Z4859,Z328,Z328⟩,⟨(R Z1385 u31 31),(R (R Z6669 u64 64) u128 128),(R Z1385 u31 31),(R Z1385 u31 31)⟩,Z2329,Z3325⟩,⟨⟨(R u107 Z558 107),(R (R Z4997 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1657,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1657,Z1657⟩,(R u113 Z2553 113),Z3652⟩,⟨⟨(R Z985 u87 87),(R Z5132 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u38 Z1955 38),(R (R Z7425 u30 30) u88 88),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R (R Z2786 u102 102) u120 120),Z3876⟩⟩,⟨⟨⟨Z177,Z4656,Z177,Z177⟩,⟨(R u23 Z1203 23),Z5773,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2223 43),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z359,(R (R (R Z4905 u12 12) u76 76) u78 78),Z359,Z359⟩,⟨Z1413,(R Z6849 u30 30),Z1413,Z1413⟩,(R u45 (R u43 Z2393 43) 45),Z3412⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R (R Z5025 u12 12) u76 76) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1755,Z7160,Z1755,Z1755⟩,(R u113 Z2616 113),Z3707⟩,⟨⟨Z1002,(R Z5163 u78 78),Z1002,Z1002⟩,⟨Z2032,(R (R Z7503 u30 30) u88 88),Z2032,Z2032⟩,Z2841,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4088 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R Z5191 u78 78),Z1042,Z1042⟩,⟨(R u38 Z2063 38),Z7594,(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2947⟩,⟨⟨(R u65 Z239 65),(R (R Z4748 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5842,Z1254,Z1254⟩,⟨(R u43 Z2250 43),(R (R Z7851 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4933 u12 12) u76 76) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u31 31),Z6964,(R (R (R u29 Z1489 29) u30 30) u31 31),(R (R (R u29 Z1489 29) u30 30) u31 31)⟩,(R u49 Z2496 49),Z3498⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R Z5052 u12 12) u76 76) u120 120),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1853,(R Z7329 u16 16),Z1853,Z1853⟩,(R Z2676 u120 120),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4117 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,Z5284,Z1111,Z1111⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7653 u30 30) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4775,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u90 Z1348 90),(R (R Z6264 u16 16) u31 31),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u109 Z2314 109),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u90 Z495 90),(R (R Z4957 u12 12) u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z7010 u31 31),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u49 Z2523 49),Z3591⟩,⟨⟨(R u90 Z926 90),(R Z5078 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1886,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1886,Z1886⟩,(R u38 Z2746 38),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1151 23),(R Z5503 u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2203,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2203,Z2203⟩,Z3052⟩,⟨⟨Z335,Z4871,Z335,Z335⟩,⟨Z1395,(R Z6766 u16 16),Z1395,Z1395⟩,(R u45 Z2333 45),Z3351⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5001 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1674 u128 128),Z7101,(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u113 Z2557 113),Z3658⟩,⟨⟨Z990,(R Z5150 u78 78),Z990,Z990⟩,⟨(R u38 Z1964 38),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,Z2795,Z3880⟩⟩,⟨⟨⟨Z186,(R Z4696 u120 120),Z186,Z186⟩,⟨(R u23 Z1207 23),Z5778,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u107 Z2227 107),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3103 u128 128)⟩,⟨⟨Z366,(R (R (R Z4912 u12 12) u76 76) u78 78),Z366,Z366⟩,⟨Z1431,(R (R Z6877 u64 64) u128 128),Z1431,Z1431⟩,(R u109 (R u107 Z2419 107) 109),Z3451⟩,⟨⟨Z753,(R (R Z5036 u12 12) u76 76),Z753,Z753⟩,⟨(R Z1779 u102 102),(R (R (R Z7237 u64 64) u88 88) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2639,Z3713⟩,⟨⟨Z1006,(R (R Z5174 u78 78) u120 120),Z1006,Z1006⟩,⟨Z2046,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2046,Z2046⟩,Z2852,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4064 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(R Z5180 u78 78),Z1019,Z1019⟩,⟨(R u38 Z2051 38),(R (R (R Z7545 u31 31) u64 64) u128 128),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R Z2862 u64 64)⟩,⟨⟨Z194,(R (R (R Z4733 u12 12) u76 76) u78 78),Z194,Z194⟩,⟨Z1212,(R Z5784 u120 120),Z1212,Z1212⟩,⟨(R u107 Z2233 107),(R (R Z7822 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4918 u12 12) u76 76) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1443 90),(R Z6928 u16 16),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R Z2457 u16 16),Z3458⟩,⟨⟨Z773,(R (R Z5041 u12 12) u76 76),Z773,Z773⟩,⟨(R u43 Z1801 43),(R Z7307 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2651,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4102 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1093 u93 93),Z5252,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2068,(R (R (R Z7611 u31 31) u64 64) u128 128),Z2068,Z2068⟩,(R Z2971 u26 26)⟩,⟨⟨(R u38 Z262 38),(R Z4753 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1306 u93 93),Z5856,(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u107 Z2274 107),Z3201⟩,⟨⟨(R Z405 u88 88),(R (R Z4940 u12 12) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1558 90),(R (R Z6973 u30 30) u88 88),(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R u113 Z2509 113),Z3540⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5057 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z1863,Z1863⟩,(R u49 Z2688 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4124 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1130,(R Z5308 u120 120),Z1130,Z1130⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u23 Z310 23),(R Z4795 u120 120),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u90 Z1354 90),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u109 Z2322 109),(R Z3260 u128 128)⟩,⟨⟨(R u43 Z530 43),(R (R Z4963 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R Z7026 u64 64) u128 128),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,(R u49 Z2528 49),Z3615⟩,⟨⟨Z944,(R Z5095 u78 78),Z944,Z944⟩,⟨(R u109 Z1930 109),Z7406,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2769,Z3863⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4586,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u23 Z1160 23),Z5756,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2212 43),(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z350 u87 87),(R Z4898 u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1403,(R (R Z6792 u64 64) u128 128),Z1403,Z1403⟩,(R u45 (R u38 Z2338 38) 45),Z3373⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5017 u12 12) u76 76) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2602 113),Z3677⟩,⟨⟨Z995,(R Z5155 u78 78),Z995,Z995⟩,⟨Z1996,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1996,Z1996⟩,Z2830,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4076 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1030,(R Z5184 u78 78),Z1030,Z1030⟩,⟨Z2055,(R (R Z7569 u30 30) u88 88),Z2055,Z2055⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z4739 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1216,Z5800,Z1216,Z1216⟩,⟨(R u107 Z2241 107),Z7833,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z384,(R (R Z4922 u12 12) u76 76),Z384,Z384⟩,⟨(R u90 Z1450 90),(R Z6937 u30 30),(R u90 Z1450 90),(R u90 Z1450 90)⟩,Z2476,Z3464⟩,⟨⟨Z811,(R (R Z5045 u12 12) u76 76),Z811,Z811⟩,⟨(R u107 Z1818 107),(R Z7322 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2663,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4108 u12 12) u76 76) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1098,Z5272,Z1098,Z1098⟩,⟨Z2084,(R (R Z7629 u64 64) u128 128),Z2084,Z2084⟩,(R u90 Z2979 90)⟩,⟨⟨Z268,(R Z4761 u78 78),Z268,Z268⟩,⟨(R u90 Z1339 90),(R Z5864 u120 120),(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u45 Z2301 45),(R Z3206 u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4947 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1604,Z6995,Z1604,Z1604⟩,(R u113 Z2513 113),Z3560⟩,⟨⟨(R Z904 u26 26),(R Z5066 u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1875,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1875,Z1875⟩,(R u113 Z2714 113),Z3829⟩⟩,⟨⟨⟨Z88,(R Z4152 u78 78),Z88,Z88⟩,⟨(R Z1142 u88 88),(R Z5378 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2169,(R Z7670 u88 88),Z2169,Z2169⟩,(R u107 Z3033 107)⟩,⟨⟨(R u23 Z317 23),Z4811,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u90 Z1359 90),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u109 Z2326 109),Z3317⟩,⟨⟨(R u107 Z554 107),(R (R Z4993 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7036 u64 64) u128 128),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2550 113),Z3619⟩,⟨⟨Z971,(R Z5101 u78 78),Z971,Z971⟩,⟨(R u38 Z1947 38),(R Z7415 u31 31),(R u38 Z1947 38),(R u38 Z1947 38)⟩,(R (R Z2783 u102 102) u120 120),Z3873⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4612,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R u23 Z1170 23) u31 31),Z5769,(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨(R u43 Z2217 43),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3087⟩,⟨⟨Z354,Z4902,Z354,Z354⟩,⟨Z1410,(R Z6824 u88 88),Z1410,Z1410⟩,(R u109 Z2361 109),Z3395⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5022 u12 12) u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1731,(R Z7142 u30 30),Z1731,Z1731⟩,(R u113 Z2612 113),Z3684⟩,⟨⟨Z999,(R Z5160 u78 78),Z999,Z999⟩,⟨Z2021,(R Z7489 u88 88),Z2021,Z2021⟩,(R (R Z2837 u87 87) u120 120),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4084 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),(R (R Z5188 u78 78) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u38 Z2060 38),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4745 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1220,(R Z5812 u120 120),Z1220,Z1220⟩,⟨(R u43 Z2245 43),(R (R Z7841 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3158⟩,⟨⟨Z392,(R (R Z4930 u12 12) u76 76),Z392,Z392⟩,⟨(R Z1464 u76 76),(R Z6959 u88 88),(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R Z2485 u128 128),Z3493⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z5049 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1837,(R Z7326 u16 16),Z1837,Z1837⟩,Z2670,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4114 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5278,Z1105,Z1105⟩,⟨(R (R Z2099 u102 102) u120 120),(R Z7649 u88 88),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4767 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1345 90),(R Z5871 u120 120),(R u90 Z1345 90),(R u90 Z1345 90)⟩,(R u45 Z2311 45),(R Z3210 u128 128)⟩,⟨⟨Z477,(R (R Z4951 u12 12) u76 76),Z477,Z477⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z7005 u30 30),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u113 Z2517 113),Z3581⟩,⟨⟨Z921,(R Z5070 u78 78),Z921,Z921⟩,⟨Z1882,(R Z7383 u16 16),Z1882,Z1882⟩,(R u113 Z2725 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4184 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,Z5417,Z1146,Z1146⟩,⟨Z2178,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2178,Z2178⟩,(R u107 Z3042 107)⟩,⟨⟨Z330,Z4861,Z330,Z330⟩,⟨Z1391,(R (R Z6685 u64 64) u128 128),Z1391,Z1391⟩,(R u45 Z2330 45),Z3326⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4998 u12 12) u76 76) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1663,Z7089,Z1663,Z1663⟩,(R u113 Z2554 113),Z3653⟩,⟨⟨Z986,(R Z5135 u78 78),Z986,Z986⟩,⟨(R u38 Z1956 38),(R (R Z7426 u31 31) u88 88),(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2787,Z3877⟩⟩,⟨⟨⟨Z179,(R Z4680 u120 120),Z179,Z179⟩,⟨(R u23 Z1204 23),Z5774,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u43 Z2224 43),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3100 u128 128)⟩,⟨⟨Z360,(R (R (R Z4906 u12 12) u76 76) u78 78),Z360,Z360⟩,⟨Z1418,(R Z6850 u30 30),Z1418,Z1418⟩,(R u45 (R u43 Z2394 43) 45),Z3417⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z5026 u12 12) u76 76),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1771,(R (R Z7162 u64 64) u128 128),Z1771,Z1771⟩,(R u113 Z2617 113),Z3708⟩,⟨⟨Z1003,(R Z5164 u78 78),Z1003,Z1003⟩,⟨Z2038,(R Z7506 u88 88),Z2038,Z2038⟩,Z2844,(R Z4034 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4096 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R Z5192 u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u38 Z2064 38),(R Z7600 u30 30),(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z2949⟩,⟨⟨Z244,(R (R Z4749 u12 12) u76 76),Z244,Z244⟩,⟨(R u29 Z1266 29),(R Z5847 u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u107 Z2269 107),(R (R Z7852 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z401,(R (R Z4934 u12 12) u76 76),Z401,Z401⟩,⟨(R (R (R u29 Z1490 29) u30 30) u31 31),Z6967,(R (R (R u29 Z1490 29) u30 30) u31 31),(R (R (R u29 Z1490 29) u30 30) u31 31)⟩,(R u49 Z2505 49),Z3527⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5053 u12 12) u76 76) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R Z7330 u16 16),Z1856,Z1856⟩,(R Z2677 u120 120),Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4118 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z5299 u120 120),Z1114,Z1114⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7654 u30 30) u88 88),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u90 Z2991 90)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4780 u120 120),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u90 Z1350 90),(R Z6281 u16 16),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u109 Z2315 109),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R u90 Z505 90),(R (R Z4959 u12 12) u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1623 u87 87),(R Z7012 u31 31),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u49 Z2524 49),Z3595⟩,⟨⟨(R u90 Z927 90),(R (R Z5084 u78 78) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1888,(R (R (R Z7397 u16 16) u64 64) u128 128),Z1888,Z1888⟩,(R u38 Z2748 38),Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4232,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1152 23),(R Z5505 u120 120),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2204,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2204,Z2204⟩,Z3061⟩,⟨⟨Z341,(R Z4872 u120 120),Z341,Z341⟩,⟨Z1397,(R Z6775 u16 16),Z1397,Z1397⟩,(R u45 (R u38 Z2334 38) 45),Z3352⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5012 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1675 u88 88) u128 128),Z7104,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,(R u113 Z2558 113),Z3671⟩,⟨⟨Z991,(R Z5151 u78 78),Z991,Z991⟩,⟨(R u38 Z1966 38),Z7448,(R u38 Z1966 38),(R u38 Z1966 38)⟩,(R u23 Z2796 23),Z3881⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4700,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1208 23),(R Z5779 u120 120),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2228 107),(R Z7805 u31 31),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z369,(R (R (R Z4914 u12 12) u76 76) u78 78),Z369,Z369⟩,⟨(R (R Z1434 u12 12) u26 26),Z6891,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,(R u109 (R u107 Z2420 107) 109),Z3452⟩,⟨⟨Z756,(R (R Z5037 u12 12) u76 76),Z756,Z756⟩,⟨(R Z1780 u102 102),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2645,Z3716⟩,⟨⟨Z1007,(R Z5175 u78 78),Z1007,Z1007⟩,⟨Z2047,Z7526,Z2047,Z2047⟩,Z2853,(R (R Z4054 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26887 ok26887)

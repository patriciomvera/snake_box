import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663963160) (lf 1099005865581412420) (lf 57349)) (node (lf 1044936279962452104) (lf 1008900880973791256) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 7822347334334842257472) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1153019371074240532) (lf 16846282987) (lf 16846282987))) (node (node (lf 756683911430455428) (lf 1008895937332641822) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664227982) (lf 6715398556030482104350) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858284177) (lf 122607894986800) (lf 114912858284177) (lf 114912858284177)) (node (lf 2023543) (lf 765703199339659302) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 954875282128011340) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 7600959370658021179432) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 103363220209672) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 936846584397054000) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 95667176276014) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 8264961095818015064110) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 97859890708492) (lf 1990887) (lf 1990887)) (node (lf 3408201) (lf 1044938479991849016) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 109964250185800) (lf 1099008067020619880) (lf 1335443)) (node (lf 26941055131661) (lf 1008906378532012056) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 927851482454802504) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 6789149506826970382372) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 909820593553129611) (lf 918841537910636588) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 133052920774802) (lf 9371765731446508404766) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728707) (lf 134154580066360) (lf 1728707) (lf 1728707)) (node (lf 13872496543862660726840) (lf 1062952877293404198) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 819742003734659206) (lf 1144037461594194016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 172627486720042) (lf 6715398563727063498796) (lf 172627486720042) (lf 172627486720042)) (node (lf 2056413) (lf 855787292420718600) (lf 2056413) (lf 2056413)) (node (lf 3211553) (lf 129754989428784) (lf 3211553) (lf 3211553))) (node (node (lf 88859811084653856798556166) (lf 1144019868133081152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 918829989548884014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 134152767078412) (lf 6778560549) (lf 6778560549)) (node (lf 3490133) (lf 8707908139066776682552) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 107214061027352) (lf 13221798021) (lf 13221798021)) (node (lf 129754989961386) (lf 927853678659469336) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644900102929465414) (lf 1144026463994839116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983726) (lf 1062939679261065252) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 113809185431691) (lf 107214061633582) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015777091763) (lf 8265060166213724373022) (lf 105015777091763) (lf 105015777091763)) (node (lf 729171) (lf 140753059340392) (lf 729171) (lf 729171)) (node (lf 141304358985975) (lf 134151827488810) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 14832607381) (lf 756691608480841758) (lf 14832607381) (lf 14832607381)) (node (lf 69823350956063) (lf 9371765739143089799212) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 1153049057083326472) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 1062977062656868400) (lf 3309867) (lf 3309867))) (node (node (lf 31338833174565) (lf 116557897203796) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912811079) (lf 9371810780636921724982) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 140747018207246) (lf 15638257863) (lf 15638257863)) (node (lf 3195235) (lf 134153573466180) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7305658333200028598407) (lf 8053612568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 7084306415907579953182) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092016033906830) (lf 17181597708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385142991847472) (lf 134153036398628) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7600842263877932630150) (lf 1008911876090232867) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 7527046293573482151976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 1098959682065825800) (lf 1728711) (lf 1728711)) (node (lf 141304291655872) (lf 8707718980185845383210) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 999903581552459918) (lf 1008898685172187176) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015642808479) (lf 918828890037256236) (lf 105015642808479) (lf 105015642808479)) (node (lf 141302345441489) (lf 936838887815544844) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440955) (lf 1071960077353467954) (lf 3440955) (lf 3440955))) (node (node (lf 57727649128457) (lf 819747494782369816) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485861384) (lf 954863184614424630) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108474212521) (lf 8707601874500905631764) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539321) (lf 1153029269497610302) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 86871082557470) (lf 1153052359644790852) (lf 1106053)) (node (lf 3154468875) (lf 864786790262095896) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 954868682172563520) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 1062952876085444628) (lf 15772246187) (lf 15772246187))) (node (node (lf 900812294115631238) (lf 774711505823563816) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288703017) (lf 7600842271570151194654) (lf 3288703017) (lf 3288703017)) (node (lf 123709085556881) (lf 129749620514864) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 801731996492890150) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 112163273244748) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023577) (lf 7600977385056530694184) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 1062924286098276360) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 103366441500720) (lf 3326221) (lf 3326221))) (node (node (lf 3020234789) (lf 918834389206007862) (lf 3020234789) (lf 3020234789)) (node (lf 140750441922748) (lf 7527136368864564609070) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 127550328537100) (lf 1925315) (lf 1925315)) (node (lf 3375437) (lf 8560145035292481929272) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 113262785069134) (lf 140753864818792) (lf 872488965)) (node (lf 59926403964941) (lf 918839882200645656) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 1008916275747618888) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 6567806592340562624548) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 107213927415852) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3825508373) (lf 7822284265248361283614) (lf 3825508373) (lf 3825508373)) (node (lf 12544200349672429731908) (lf 17181409375) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114816747) (lf 1153029267886997542) (lf 17114816747) (lf 17114816747))) (node (node (lf 31337759285257) (lf 92368640737304) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559213) (lf 7600842279266732589100) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 134153036169224) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 1044939574134423600) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 1008916277358231624) (lf 127005338443943) (lf 127005338443943)) (node (lf 112713432342661) (lf 927837188803641390) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 16376102924) (lf 15638241445) (lf 15638241445)) (node (lf 3490135) (lf 8781713129760258621496) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617319431) (lf 107215269134360) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994347) (lf 1144026463994478616) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644899552838074382) (lf 1008919574282502222) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976937) (lf 8707664933691781955620) (lf 7449976937) (lf 7449976937))) (node (node (lf 96217938927759) (lf 900827140072210486) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015777091751) (lf 8265069173412979130398) (lf 105015777091751) (lf 105015777091751)) (node (lf 680007) (lf 140753327775852) (lf 680007) (lf 680007)) (node (lf 141304358953151) (lf 7674647268860702900266) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14765490330) (lf 864777999537930270) (lf 14765490330) (lf 14765490330)) (node (lf 4228243487) (lf 7822284272944942678060) (lf 4228243487) (lf 4228243487)) (node (lf 1810645) (lf 738671705165299724) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 134156257165360) (lf 3244337) (lf 3244337))) (node (node (lf 26940786663433) (lf 139647641436280) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 8265042165009354391606) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 8707691943194918322190) (lf 16040911015) (lf 16040911015)) (node (lf 3408241) (lf 1071971073140834384) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40134926082057) (lf 878296495940796446) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971431) (lf 8264898036627138740254) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436465229) (lf 116009482977316) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 8781532974780047196196) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059465) (lf 105564055994432) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 774711502937882664) (lf 3825655833) (lf 3825655833)) (node (lf 2023623) (lf 846766899026231304) (lf 2023623) (lf 2023623)) (node (lf 3195139) (lf 1153029268155433002) (lf 3195139) (lf 3195139))) (node (node (lf 6509813785) (lf 819749699845537836) (lf 6509813785) (lf 6509813785)) (node (lf 864796144030826654) (lf 9371873825534146887724) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942032) (lf 134151424737292) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 1098982774628925490) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402149) (lf 927833887449874456) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 1144014369366933558) (lf 114912455598217) (lf 114912455598217)) (node (lf 1049465172316979368) (lf 765693303735009300) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391869) (lf 8781695118660283990078) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 107214061830190) (lf 1099005866386718800) (lf 1597573)) (node (lf 129204361732267) (lf 954858784151683096) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 1144019866925072448) (lf 1679437) (lf 1679437)) (node (lf 893005) (lf 1153025968144105492) (lf 893005) (lf 893005))) (node (node (lf 2885787659) (lf 92369916461096) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 9371729702649489375262) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 1062972119552196658) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783987) (lf 140748628820006) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080579607) (lf 113262784872526) (lf 2080579607) (lf 2080579607)) (node (lf 105565532897448) (lf 9371864816135868874792) (lf 105565532897448) (lf 105565532897448)) (node (lf 761931) (lf 7010564463514253410312) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 1062950674377408560) (lf 3375385) (lf 3375385))) (node (node (lf 774711505958748292) (lf 100065222787126) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 581699) (lf 9371810776238875213870) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 103366038798348) (lf 1597603) (lf 1597603)) (node (lf 3408207) (lf 8707746009480191049784) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483134469) (lf 9664659523) (lf 140753864867950) (lf 2483134469)) (node (lf 59926403915789) (lf 105561169854488) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 8265069198701746569292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 8707628904894762926116) (lf 8523735087) (lf 8523735087))) (node (node (lf 43432789794823) (lf 878301994572759086) (lf 43432789794823) (lf 43432789794823)) (node (lf 169328549068820) (lf 7527172388865490616350) (lf 169328549068820) (lf 169328549068820)) (node (lf 119311307415701) (lf 140752455188542) (lf 119311307415701) (lf 119311307415701)) (node (lf 3113052) (lf 1153051258119880742) (lf 3113052) (lf 3113052))) (node (node (lf 253979) (lf 105562780467224) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 9371729710346070769708) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 1153029265873731592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162407) (lf 140750239547440) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 954875280852942924) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 9371900848231422787630) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 140751447654412) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 1153052358839484472) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 112163272884248) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 1144027563506122776) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 9371954912317672259668) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449944113) (lf 7674674287159932289060) (lf 7449944113) (lf 7449944113))) (node (node (lf 113810124955787) (lf 900825489529700416) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802102669479) (lf 9371900839435329765406) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 74770012012552) (lf 581655) (lf 581655)) (node (lf 9445881521099733975230) (lf 7674674290458467172394) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2080595983) (lf 954849992085504030) (lf 2080595983) (lf 2080595983)) (node (lf 69823216672799) (lf 7600959372857044434988) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 134150350864396) (lf 1040479) (lf 1040479)) (node (lf 3424565) (lf 17181868080) (lf 3424565) (lf 3424565))) (node (node (lf 31339370061861) (lf 900806791724777496) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 8265060179407863906358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 140750105985038) (lf 1908841) (lf 1908841)) (node (lf 3506545) (lf 1071984267280367720) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9740205152083657170948) (lf 878307491057238046) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015105872015) (lf 7084324430306089467934) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395977) (lf 134154579902500) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846315699) (lf 1153035864822644772) (lf 16846315699) (lf 16846315699))) (node (node (lf 114358941237384) (lf 918844288233209928) (lf 114358941237384) (lf 114358941237384)) (node (lf 66524816023607) (lf 783718702192640040) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777753) (lf 1153011673687425032) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 1153049059365027882) (lf 3482023) (lf 3482023))) (node (node (lf 158336117096472) (lf 927836090902626348) (lf 158336117096472) (lf 158336117096472)) (node (lf 1144019320927797406) (lf 1008900882584829996) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 876647) (lf 93461709930508) (lf 876647) (lf 876647)) (node (lf 3473729) (lf 8781587025672157134898) (lf 3473729) (lf 3473729))) (node (node (lf 101716168319113) (lf 1144006672784883736) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013001) (lf 8265042170506912530496) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742795) (lf 801722100888240148) (lf 7315742795) (lf 7315742795)) (node (lf 3506557) (lf 1099008064202047550) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 105564056191040) (lf 1153051260938453072) (lf 1597575)) (node (lf 1053936882281627786) (lf 864791188308672536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 918844283200045128) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1153051256911921172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 7600878300367170224158) (lf 133602945163411) (lf 133602945163411)) (node (lf 680003) (lf 1044936275599712312) (lf 680003) (lf 680003)) (node (lf 1144050111280365750) (lf 8560118003799113007142) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12282159251) (lf 116561319755860) (lf 12282159251) (lf 12282159251)) (node (lf 12886417576) (lf 954855488033030184) (lf 12886417576) (lf 12886417576)) (node (lf 12765570287955020955674) (lf 7674674271766769500168) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522841) (lf 104466221613104) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 927847086018904128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 9371846805035894243374) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 140749434142732) (lf 7047258181) (lf 7047258181)) (node (lf 3375445) (lf 8707800052675719594040) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 89620801110040) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884139) (lf 954873077803057176) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062970472097464516) (lf 954875279242330188) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773452463) (lf 828752495148138532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105863866925062) (lf 954870335063883822) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93694038668630720082395158) (lf 900806794946347038) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 140751650029648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640414) (lf 103365501911082) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269899) (lf 116557896908824) (lf 1269899) (lf 1269899)) (node (lf 35738356211743) (lf 7600878308063751618604) (lf 35738356211743) (lf 35738356211743)) (node (lf 794717) (lf 1098992667415150600) (lf 794717) (lf 794717)) (node (lf 3326247) (lf 140750642249776) (lf 3326247) (lf 3326247))) (node (node (lf 8486322021408760414342) (lf 1008919575893114958) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 7379562420672666271798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 140753461166092) (lf 7047274535) (lf 7047274535)) (node (lf 3473761) (lf 134153170812990) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 123156241842200) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 123153356161048) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297862) (lf 122606552645644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315529777) (lf 1153022670682914852) (lf 7315529777) (lf 7315529777))) (node (node (lf 113811198697607) (lf 918839882200670272) (lf 113811198697607) (lf 113811198697607)) (node (lf 9076653869361651925158) (lf 6420241649148895789096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 140746615259144) (lf 1827033) (lf 1827033)) (node (lf 141304358772929) (lf 1153022671085568042) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 105014032031887) (lf 774711504548495400) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117047) (lf 9371846803936382615596) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 801730896981164044) (lf 2089183) (lf 2089183)) (node (lf 3408183) (lf 1098979476093993010) (lf 3408183) (lf 3408183))) (node (node (lf 57728185999397) (lf 1008893184392282136) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 8265069186607118663734) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032745) (lf 1153051256509267982) (lf 8121032745) (lf 8121032745)) (node (lf 3424633) (lf 134156257820780) (lf 3424633) (lf 3424633)))) (node (node (node (lf 92918464454789) (lf 918841536971112478) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780147877691534) (lf 7822194193255813709854) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858317001) (lf 134154579951658) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443654356) (lf 1099008062457217060) (lf 16443654356) (lf 16443654356))) (node (node (lf 10403094675) (lf 1008916280780783688) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 819747499211669544) (lf 4362543145) (lf 4362543145)) (node (lf 5973385241) (lf 765686706665242632) (lf 5973385241) (lf 5973385241)) (node (lf 3211529) (lf 140753864310826) (lf 3211529) (lf 3211529))) (node (node (lf 319523) (lf 819750799357165614) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 7379517380278345973806) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 855777391849848844) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 1153051258925187122) (lf 3227973) (lf 3227973))) (node (node (lf 828755251310133384) (lf 900814488306286616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560226109437932765320) (lf 7822338327135587500096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 140747420860436) (lf 16040960235) (lf 16040960235)) (node (lf 3408255) (lf 140753864474686) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90117) (lf 10939924504) (lf 8781713136357328388164) (lf 90117)) (node (lf 1400875) (lf 94566053412888) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 8265069192104676802624) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 8707691946493453205524) (lf 16040943819) (lf 16040943819))) (node (node (lf 900799099506311300) (lf 1008913529518686238) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719405) (lf 7084333437505344225310) (lf 3288719405) (lf 3288719405)) (node (lf 123709085573265) (lf 12617146416) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147507) (lf 6567806593440074252326) (lf 8121147507) (lf 8121147507))) (node (node (lf 5704425491) (lf 954875284275494988) (lf 5704425491) (lf 5704425491)) (node (lf 8120639513) (lf 8265042157312772997160) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 882780298319101960) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 1062947375842476080) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 1144009972528431150) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 819750797746552878) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 101158828245004) (lf 1892547) (lf 1892547)) (node (lf 3424585) (lf 1062952878501363768) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597587) (lf 112159850332227) (lf 1153051262549065832) (lf 1597587)) (node (lf 59926672416811) (lf 100063611633688) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947084) (lf 8265096218100487585864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833036972) (lf 8560036937906308562980) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1206988890263601156) (lf 1008900885470511148) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3825623077) (lf 7379562407478526738462) (lf 3825623077) (lf 3825623077)) (node (lf 1990867) (lf 140751649833016) (lf 1990867) (lf 1990867)) (node (lf 13872496543862660726840) (lf 134153036415014) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1677910025) (lf 1144037463741677664) (lf 1677910025) (lf 1677910025)) (node (lf 172627486720026) (lf 7084333445201925619756) (lf 172627486720026) (lf 172627486720026)) (node (lf 1810587) (lf 936852085713534984) (lf 1810587) (lf 1810587)) (node (lf 3244321) (lf 130854501072944) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120682653817520134) (lf 918844284810657864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 9371864819434403758126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 140749836845068) (lf 15906709733) (lf 15906709733)) (node (lf 3539285) (lf 8781695115361749106744) (lf 3539285) (lf 3539285)))) (node (node (node (lf 882795696851320965) (lf 100066497314840) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 129754989961380) (lf 954875276826345496) (lf 129754989961380) (lf 129754989961380)) (node (lf 100948774286038799349235726) (lf 8265096221399022469198) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1076488969238724782) (lf 134151424835620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 87420906365063) (lf 864791194952532022) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957927) (lf 918821193455861790) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 134156257165395) (lf 729159) (lf 729159)) (node (lf 141304358985967) (lf 140748897255466) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 12617728148) (lf 774706006990356510) (lf 12617728148) (lf 12617728148)) (node (lf 4228309039) (lf 7379562415175108132908) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1099008060578168840) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 1071984262045827120) (lf 3457325) (lf 3457325))) (node (node (lf 22542605918217) (lf 1144030863249358932) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528711) (lf 7527172402059630149686) (lf 4899528711) (lf 4899528711)) (node (lf 15638257831) (lf 846774596010393614) (lf 15638257831) (lf 15638257831)) (node (lf 3309923) (lf 140750643232836) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1122313) (lf 13087211544) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 7379454321087469649950) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 17181696012) (lf 1712209) (lf 1712209)) (node (lf 1657384043480219696) (lf 140750106165284) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7600842271574581174410) (lf 1008911880586788928) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1515577) (lf 7600833269868454576168) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 1153002877594271752) (lf 2023635) (lf 2023635)) (node (lf 141304291655872) (lf 1098982774092054570) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 999903581552427150) (lf 92368641392680) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551833775) (lf 9371864818334892130348) (lf 140200551833775) (lf 140200551833775)) (node (lf 9445746397716005191888) (lf 1044925280483049484) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473723) (lf 134153036513330) (lf 3473723) (lf 3473723))) (node (node (lf 57728185999369) (lf 864783491727163416) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 9371900852629469298742) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 1098968478964285460) (lf 128108541542600) (lf 128108541542600)) (node (lf 3187075) (lf 8707800055974254477374) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 89620802043934) (lf 140753864523844) (lf 1138821)) (node (lf 7181033515) (lf 900815587817930776) (lf 7181033515) (lf 7181033515)) (node (lf 15772278987) (lf 9371900858127027437632) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 134153036267540) (lf 1941613) (lf 1941613))) (node (node (lf 900812294115631236) (lf 878307491728326696) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362477613) (lf 7822203200455068467230) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 16376291376) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986896951) (lf 828753594659766310) (lf 7986896951) (lf 7986896951))) (node (node (lf 14295408773) (lf 1144026468625399884) (lf 14295408773) (lf 14295408773)) (node (lf 66524279021593) (lf 7822338313941447966760) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 140746615554056) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 855785088431358000) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 927841588460765238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922744) (lf 7822284274044454305838) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 129749620228108) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 8707718987882426777656) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 123156242235488) (lf 1099009166800699500) (lf 2483101701)) (node (lf 26941055082509) (lf 927847081589604376) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 9371954905720602493000) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960527) (lf 6789167521225479897124) (lf 7449960527) (lf 7449960527))) (node (node (lf 1207006484530044932) (lf 1144008874291871788) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 169328549183524) (lf 8265006123018195828766) (lf 169328549183524) (lf 169328549183524)) (node (lf 102762089264516544363790356) (lf 17181696188) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139654823035114) (lf 8707908129171172032550) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 3825410057) (lf 94567664025624) (lf 3825410057) (lf 3825410057)) (node (lf 12886450348) (lf 7822203208151649861676) (lf 12886450348) (lf 12886450348)) (node (lf 2056395) (lf 140750105935880) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 1062953972912341040) (lf 3227941) (lf 3227941))) (node (node (lf 100616656707719) (lf 109960827437128) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377215173) (lf 9371873826633658515502) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 17181409292) (lf 16443613413) (lf 16443613413)) (node (lf 3359067) (lf 1099008063799394360) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617368583) (lf 109962102112280) (lf 2617368583) (lf 2617368583)) (node (lf 26941189349391) (lf 954876376337989656) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967755) (lf 9371954909019137376334) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449976913) (lf 1098976176619536420) (lf 7449976913) (lf 7449976913))) (node (node (lf 113810124972175) (lf 927848737836482614) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015777091735) (lf 927828392710619166) (lf 105015777091735) (lf 105015777091735)) (node (lf 974931) (lf 17181868115) (lf 974931) (lf 974931)) (node (lf 141304358887615) (lf 8707664936990316838954) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120958896783508) (lf 900806796556959774) (lf 120958896783508) (lf 120958896783508)) (node (lf 8523341871) (lf 8265006130714777223212) (lf 8523341871) (lf 8523341871)) (node (lf 1810637) (lf 765693303332175884) (lf 1810637) (lf 1810637)) (node (lf 3309873) (lf 140753326932016) (lf 3309873) (lf 3309873))) (node (node (lf 57727649128487) (lf 774706000279355416) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 9371846809433940754486) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 1153022669206519822) (lf 16577781927) (lf 16577781927)) (node (lf 3441009) (lf 134154378772560) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740061028098481635332) (lf 878297595452440606) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015105904783) (lf 756691606870229022) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412361) (lf 122606552743972) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 1153029267752779812) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731948680) (lf 107215269593152) (lf 9731948680) (lf 9731948680)) (node (lf 8120639543) (lf 9371720700947792756776) (lf 8120639543) (lf 8120639543)) (node (lf 1630359) (lf 7231862342004387381256) (lf 1630359) (lf 1630359)) (node (lf 3219847) (lf 1153035865225297962) (lf 3219847) (lf 3219847))) (node (node (lf 6510092319) (lf 864785696119324716) (lf 6510092319) (lf 6510092319)) (node (lf 1144019871287656622) (lf 8265096202707324796972) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1153045214564909264) (lf 140748494503948) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375425) (lf 1153025970157371442) (lf 3375425) (lf 3375425))) (node (node (lf 101716168335497) (lf 954855485616750616) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 7527172407557188288576) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108541313192) (lf 8707628896098669903892) (lf 128108541313192) (lf 128108541313192)) (node (lf 3416479) (lf 1099005865178759230) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 100066498052150) (lf 1153049061915164752) (lf 1138823)) (node (lf 783720904639398026) (lf 1008901980485435416) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 7600977402648716738632) (lf 44535388921925) (lf 44535388921925)) (node (lf 892973) (lf 1153035863748902932) (lf 892973) (lf 892973))) (node (node (lf 2885804043) (lf 107213658980392) (lf 2885804043) (lf 2885804043)) (node (lf 450611) (lf 7084369466302363254814) (lf 450611) (lf 450611)) (node (lf 1008921229322158224) (lf 134154580017202) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783975) (lf 7010564480006927826982) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691192343) (lf 1144027568137027662) (lf 3691192343) (lf 3691192343)) (node (lf 12886417590) (lf 927833890268758056) (lf 12886417590) (lf 12886417590)) (node (lf 761883) (lf 7674647250169005228040) (lf 761883) (lf 761883)) (node (lf 3408153) (lf 1071957873766367280) (lf 3408153) (lf 3408153))) (node (node (lf 1026915284316102818) (lf 1144014370574942262) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 614467) (lf 7527172397661583638574) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 936846584397053964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440975) (lf 1098986073566511160) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630618117) (lf 13087408248) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 1144019866924613656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990906280989769924) (lf 927853681478058060) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7449731119) (lf 1098971778572959780) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863667727) (lf 878307492130979886) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 7600959365160463040542) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 134154580164676) (lf 134704738771093) (lf 134704738771093)) (node (lf 25502253148) (lf 140753864278054) (lf 25502253148) (lf 25502253148))) (node (node (lf 221195) (lf 109960827043864) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 7084369473998944649260) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 8560226073697495678984) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 936856480001851440) (lf 3211559) (lf 3211559))) (node (node (lf 6715398561535624495238) (lf 1008918476381487180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172896167502018) (lf 1008901982096457774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 140753058463756) (lf 16443547813) (lf 16443547813)) (node (lf 3375457) (lf 140753864425528) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 113262784528408) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 1008922871206674456) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 1144030862041350228) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449747505) (lf 8560118002699601379364) (lf 7449747505) (lf 7449747505))) (node (node (lf 113811198697611) (lf 900827140743299136) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015642742935) (lf 1008893186003435550) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 103363219914760) (lf 974871) (lf 974871)) (node (lf 9445881521099197104318) (lf 8560118005998136262698) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 4228112411) (lf 1008893187614048286) (lf 4228112411) (lf 4228112411)) (node (lf 69823216607263) (lf 7822320301741961707564) (lf 69823216607263) (lf 69823216607263)) (node (lf 778271) (lf 140747420631052) (lf 778271) (lf 778271)) (node (lf 3506485) (lf 846777896961245234) (lf 3506485) (lf 3506485))) (node (node (lf 26940786647049) (lf 918821190502694936) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 918834387595395126) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032807) (lf 8781695092272004923406) (lf 8121032807) (lf 8121032807)) (node (lf 3252619) (lf 134155989385320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92918464454791) (lf 900809546275553310) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458746023) (lf 7379472335485979164702) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448841) (lf 140752454975524) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 8707908128071660404772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13959831688) (lf 927851487487967304) (lf 13959831688) (lf 13959831688)) (node (lf 31339772715033) (lf 7084369471799921393704) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 747672308155727880) (lf 6510288981) (lf 6510288981)) (node (lf 3514795) (lf 1099008062859870250) (lf 3514795) (lf 3514795))) (node (node (lf 158336117375006) (lf 1008900884195442732) (lf 158336117375006) (lf 158336117375006)) (node (lf 1581121) (lf 9371954890327439704108) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 801734195516096524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 1153035865762168882) (lf 3522881) (lf 3522881))) (node (node (lf 128105521160357) (lf 783720896249823256) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 900825486644019264) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 828743699055116308) (lf 7315742763) (lf 7315742763)) (node (lf 3539325) (lf 1153051259730493502) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 105562780491840) (lf 1153052360450097232) (lf 1204363)) (node (lf 1053937981793255562) (lf 900819985864507416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535388872717) (lf 9371864833728054919240) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 1153052356423565332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 878307491996762156) (lf 13624270987) (lf 13624270987)) (node (lf 100067571941522) (lf 7822239229252087496734) (lf 100067571941522) (lf 100067571941522)) (node (lf 942163) (lf 1062950674377629752) (lf 942163) (lf 942163)) (node (lf 1693419988264484952) (lf 1153022670817132582) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10671546503) (lf 1144030866671910996) (lf 10671546503) (lf 10671546503)) (node (lf 4228276267) (lf 9371900844932887904296) (lf 4228276267) (lf 4228276267)) (node (lf 1827037) (lf 8707691939896383438856) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 107764756545584) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 954868683783176256) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 7600977388355065577518) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 103366441500684) (lf 7047258149) (lf 7047258149)) (node (lf 3391829) (lf 8781587028970692018232) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 107212987154456) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 1008916274136809496) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472298815684) (lf 9371900864724097204300) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131407143362735) (lf 103365099257892) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 9961593105864873598982) (lf 1008901984982138926) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93696104730989123407855654) (lf 9371846796239801221150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 140752455336016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1720444884563509310) (lf 855777391849898026) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10671579283) (lf 123154966773784) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 7822239236948668891180) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 1153035862943596552) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 1044949469739221040) (lf 3162411) (lf 3162411))) (node (node (lf 8486322024707295297670) (lf 113259362320462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 7527136373262611120182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 17181868044) (lf 7449927719) (lf 7449927719)) (node (lf 3490145) (lf 140750240579646) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 123158389325848) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743847) (lf 1144037459110920216) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 122606955347980) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7047094321) (lf 855787294299766820) (lf 7047094321) (lf 7047094321))) (node (node (lf 113811198828687) (lf 918841539252813888) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651925142) (lf 6715389554328785485864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 7674485120582419595272) (lf 1777863) (lf 1777863)) (node (lf 17249059040) (lf 936852087995236394) (lf 17249059040) (lf 17249059040))) (node (node (lf 105014031999119) (lf 819747500822282280) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691307167) (lf 7600977387255553949740) (lf 106115691307167) (lf 106115691307167)) (node (lf 1826975) (lf 828752495148040204) (lf 1826975) (lf 1826975)) (node (lf 3424567) (lf 1153022671622438962) (lf 3424567) (lf 3424567))) (node (node (lf 57727112224777) (lf 86869471903768) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 927841586850152502) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047028777) (lf 140753864081422) (lf 7047028777) (lf 7047028777)) (node (lf 3449251) (lf 140753327587436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110510650499205) (lf 927848736225869854) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 8264916051025648255006) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085573325) (lf 140752455024682) (lf 123709085573325) (lf 123709085573325)) (node (lf 134706416615636) (lf 1153051257985663012) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12013707411) (lf 109964249989192) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 8265006128515753967656) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 7674611221371986198536) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 828760191729549360) (lf 3227913) (lf 3227913))) (node (node (lf 352291) (lf 864786795630952494) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 7527091332868290822190) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876163) (lf 1062942977795899404) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 1153052358436831282) (lf 3342661) (lf 3342661))) (node (node (lf 1044936279962468516) (lf 918828887084204056) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262138234951729288) (lf 8265060184905422045248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 7010564470111323176980) (lf 16846266603) (lf 16846266603)) (node (lf 3441023) (lf 8707800059272789360708) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 90119) (lf 9664225304) (lf 1099008064604700740) (lf 90119)) (node (lf 3154485291) (lf 1144008871808172056) (lf 3154485291) (lf 3154485291)) (node (lf 7181279307) (lf 927847084408291392) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 1098979474080727060) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454313395251101828) (lf 107212987891742) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288719401) (lf 7379481342685233922078) (lf 3288719401) (lf 3288719401)) (node (lf 123709085556937) (lf 14161510448) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523817079) (lf 8707628905994274553894) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704458261) (lf 1008918477656555596) (lf 5704458261) (lf 5704458261)) (node (lf 35737953443865) (lf 900812292504485928) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 936823494652854280) (lf 8120901657) (lf 8120901657)) (node (lf 3260685) (lf 134152364376112) (lf 3260685) (lf 3260685))) (node (node (lf 1466531) (lf 864791193677463606) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 9371765740242601426990) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 12616859660) (lf 1892515) (lf 1892515)) (node (lf 3457353) (lf 134153036562488) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7158066364012550996100) (lf 112163273441356) (lf 1099009166532264040) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1144014369366392856) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 954873080219074632) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 1153012775078117412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1207006482449645572) (lf 1008913530458210348) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3825623061) (lf 7527136360068471586846) (lf 3825623061) (lf 3825623061)) (node (lf 1728659) (lf 140752455139384) (lf 1728659) (lf 1728659)) (node (lf 1693419987324829752) (lf 140750106181670) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 1677893641) (lf 139651063988344) (lf 1677893641) (lf 1677893641)) (node (lf 172627486654490) (lf 7379481350381815316524) (lf 172627486654490) (lf 172627486654490)) (node (lf 1826971) (lf 1044938476770623496) (lf 1826971) (lf 1826971)) (node (lf 3277089) (lf 16376102960) (lf 3277089) (lf 3277089))) (node (node (lf 100617059377319) (lf 927851484065415240) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 7822347324439237607470) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 114361826410508) (lf 16443580645) (lf 16443580645)) (node (lf 3359063) (lf 1099005864776106040) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 107214597963800) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1008918473160097816) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 954876378753957966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696787118) (lf 140748494602276) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 96216999387271) (lf 878307492667850806) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107957911) (lf 9371864810638310735902) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 134156258009196) (lf 974937) (lf 974937)) (node (lf 141304358985919) (lf 846774597889441834) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14765211796) (lf 783713206245113886) (lf 14765211796) (lf 14765211796)) (node (lf 4228309023) (lf 7527136367765052981292) (lf 4228309023) (lf 4228309023)) (node (lf 1843421) (lf 1153051256106614792) (lf 1843421) (lf 1843421)) (node (lf 3178801) (lf 134155988697136) (lf 3178801) (lf 3178801))) (node (node (lf 57727112241189) (lf 123154966970464) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 7600959378354602573878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 1153019370671587342) (lf 16577847527) (lf 16577847527)) (node (lf 3285391) (lf 1044949475376562256) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209159) (lf 139648916504600) (lf 40133852209159) (lf 40133852209159)) (node (lf 105015105904807) (lf 7527028273677414498334) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523156041) (lf 140752454844436) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 1153025969217847332) (lf 1990771) (lf 1990771))) (node (node (lf 7600842271574581174406) (lf 1008911876090257472) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4362543159) (lf 7822194198753371848744) (lf 4362543159) (lf 4362543159)) (node (lf 1728663) (lf 6125057697579801018376) (lf 1728663) (lf 1728663)) (node (lf 17248813248) (lf 1153025969620500522) (lf 17248813248) (lf 17248813248))) (node (node (lf 8191210140077751713934) (lf 1144006673993547816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833759) (lf 8265069181109560524844) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764496) (lf 1062939679260966924) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506491) (lf 140750106279986) (lf 3506491) (lf 3506491))) (node (node (lf 101716168335525) (lf 900812289282998296) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 1008906380142968886) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542568) (lf 1153011674492731412) (lf 128108541542568) (lf 128108541542568)) (node (lf 3219847) (lf 1098992671039029310) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 86871082819614) (lf 8707908152260916215888) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 918829986595848216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197963) (lf 1008911877701107776) (lf 13893197963) (lf 13893197963)) (node (lf 893035) (lf 140750106034196) (lf 893035) (lf 893035))) (node (node (lf 1138699) (lf 900827139132686376) (lf 1138699) (lf 1138699)) (node (lf 4362477609) (lf 8264925058224903012382) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322191048) (lf 17181597744) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800631) (lf 1044926379994775590) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558232961156) (lf 954876383787122766) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288719529) (lf 8265060171711282511912) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866671304) (lf 6789203534629336137736) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211535) (lf 936849882931986480) (lf 3211535) (lf 3211535))) (node (node (lf 95119098552453) (lf 954863186225037366) (lf 95119098552453) (lf 95119098552453)) (node (lf 140750441906360) (lf 8265006131814288850990) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990851) (lf 16374956044) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 1098982775031578680) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 123154966773827) (lf 1153052362329145452) (lf 4630585349)) (node (lf 59926672416805) (lf 954868679756480536) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 1144024264971583560) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927759) (lf 846770199440212004) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 1144021519279570988) (lf 1171471) (lf 1171471)) (node (lf 169328549183508) (lf 864777997927317534) (lf 169328549183508) (lf 169328549183508)) (node (lf 12544200349672429731860) (lf 1062953972912513086) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 25502253148) (lf 8781695105466144456742) (lf 25502253148) (lf 25502253148))) (node (node (lf 84628054252196339615170568) (lf 95667175669784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 8264925065921484406828) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 7674701293364533772296) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 1071961172301299760) (lf 3309861) (lf 3309861))) (node (node (lf 127005875314855) (lf 1144024266179592264) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 8265096203806836424750) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 140750239547404) (lf 15906676933) (lf 15906676933)) (node (lf 3391835) (lf 1153051259327840312) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764852231) (lf 109964249595928) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060971) (lf 1008919572671741976) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858300559) (lf 1144027563506466894) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449976881) (lf 1153019372147982372) (lf 7449976881) (lf 7449976881))) (node (node (lf 113811198713999) (lf 1008906383028650038) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802505339063) (lf 8265096195010743402526) (lf 135802505339063) (lf 135802505339063)) (node (lf 679959) (lf 17181868243) (lf 679959) (lf 679959)) (node (lf 140204578824383) (lf 1098976177022189610) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14765490324) (lf 918821195066474526) (lf 14765490324) (lf 14765490324)) (node (lf 8523341855) (lf 864785694508711980) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 81367081844748) (lf 794719) (lf 794719)) (node (lf 3375413) (lf 134156391399472) (lf 3375413) (lf 3375413))) (node (node (lf 57728185999399) (lf 819741997224149016) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486430125394151096454) (lf 7600977392753112088630) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 1044938477173276686) (lf 15503777959) (lf 15503777959)) (node (lf 3457393) (lf 140751448539216) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205152082650513412) (lf 878301993499017246) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458746027) (lf 9371702681051725103134) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436465225) (lf 1062965521542905892) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 8560226089090658467876) (lf 16846348531) (lf 16846348531))) (node (node (lf 114358941237384) (lf 1144019869408149568) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558569) (lf 7379481348182792060968) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023575) (lf 7674584199774221926408) (lf 2023575) (lf 2023575)) (node (lf 3252619) (lf 8707908131370195288106) (lf 3252619) (lf 3252619))) (node (node (lf 6510092313) (lf 900814493138354220) (lf 6510092313) (lf 6510092313)) (node (lf 1144019871287656606) (lf 954857687056285740) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 765703198936973324) (lf 843877) (lf 843877)) (node (lf 3408193) (lf 1098986073163857970) (lf 3408193) (lf 3408193))) (node (node (lf 128105521160359) (lf 1008898681950502936) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 7600959383852160712768) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108407095464) (lf 1098971777499217940) (lf 128108407095464) (lf 128108407095464)) (node (lf 3441021) (lf 1153049060707205182) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 100065222352950) (lf 8781713142954398154832) (lf 1204359)) (node (lf 1053937981860438178) (lf 95665565057048) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 59928551710789) (lf 7822338331533634011208) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315497005) (lf 1153049057888632852) (lf 7315497005) (lf 7315497005))) (node (node (lf 5033287691) (lf 783720904101576748) (lf 5033287691) (lf 5033287691)) (node (lf 417811) (lf 7379517371482252951582) (lf 417811) (lf 417811)) (node (lf 1008921229187940496) (lf 140752455090226) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783927) (lf 1153019372282200102) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691241495) (lf 1008922877850550356) (lf 3691241495) (lf 3691241495)) (node (lf 12416630952) (lf 9371873823335123632168) (lf 12416630952) (lf 12416630952)) (node (lf 680011) (lf 1098976174740488200) (lf 680011) (lf 680011)) (node (lf 3473689) (lf 134152767078448) (lf 3473689) (lf 3473689))) (node (node (lf 8412490009117514285188) (lf 900825488254632000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 7600959373956556062766) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1062947375842476044) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 1153029269094957112) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630814725) (lf 139647641436227) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059301) (lf 918844280247222296) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062963875027697860) (lf 9371873843126332932172) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438094895) (lf 1153014974101405732) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961448981879698046982) (lf 900827139535339566) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 34638441930791) (lf 7822320294045380313118) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206549) (lf 140752455237700) (lf 134705007206549) (lf 134705007206549)) (node (lf 25502253148) (lf 801734195516145706) (lf 25502253148) (lf 25502253148))) (node (node (lf 1302683) (lf 112159850332184) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 7379517379178834346028) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 8707800026287440527368) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 1044942872669356080) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707362447522) (lf 112159850692684) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7822338331541218279556) (lf 9371954891426951331886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 134156257165324) (lf 15369543845) (lf 15369543845)) (node (lf 3408225) (lf 1044939579771912254) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 116559171977240) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994319) (lf 116556286296088) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717199) (lf 140752454746120) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315726417) (lf 8707691955289546227748) (lf 7315726417) (lf 7315726417))) (node (node (lf 96217938911367) (lf 918839882200645667) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 9371954882630858309662) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 882780298318807048) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445881518900173848766) (lf 8707691958588081111082) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4228112399) (lf 86871083253790) (lf 4228112399) (lf 4228112399)) (node (lf 106115691372719) (lf 8265042159511796252716) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843423) (lf 765702099425329164) (lf 1843423) (lf 1843423)) (node (lf 3522869) (lf 7010591508201761865778) (lf 3522869) (lf 3522869))) (node (node (lf 57727649128485) (lf 927828389891653656) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166948361) (lf 9371864823832450269238) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032805) (lf 8781713106670514438158) (lf 8121032805) (lf 8121032805)) (node (lf 3375481) (lf 140753059151976) (lf 3375481) (lf 3375481)))) (node (node (node (lf 110510650499207) (lf 900827138461597726) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384938639) (lf 7527046288075924013086) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 140752454991910) (lf 6510223437) (lf 6510223437)) (node (lf 134706416615636) (lf 1153049058962374692) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3422724115) (lf 954873085252239432) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 7600878305864728363048) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 7674593206973476683784) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 1153051258388316202) (lf 3547567) (lf 3547567))) (node (node (lf 158336117375000) (lf 94567664648236) (lf 158336117375000) (lf 158336117375000)) (node (lf 4362592313) (lf 1144008871808794668) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 828755793682972684) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1153049059901898802) (lf 3547567) (lf 3547567))) (node (node (lf 128104447385737) (lf 819749693805658136) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 9371846814931498893376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449960491) (lf 1062930883168043028) (lf 7449960491) (lf 7449960491)) (node (lf 3359103) (lf 1099009163713691710) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335435) (lf 107215269789760) (lf 140753864622160) (lf 1335435)) (node (lf 1417261) (lf 918834384642424856) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7822347338732888768584) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 140753864130580) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11476885643) (lf 918828887084204067) (lf 11476885643) (lf 11476885643)) (node (lf 133053122240674) (lf 8264961087021922041886) (lf 133053122240674) (lf 133053122240674)) (node (lf 679955) (lf 1062965522885083192) (lf 679955) (lf 679955)) (node (lf 1693419988264484920) (lf 855787294433984550) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12282224791) (lf 123156242038880) (lf 12282224791) (lf 12282224791)) (node (lf 4228276251) (lf 1008898683561574440) (lf 4228276251) (lf 4228276251)) (node (lf 1810643) (lf 1098979473275420680) (lf 1810643) (lf 1810643)) (node (lf 3473695) (lf 114361826410544) (lf 3473695) (lf 3473695))) (node (node (lf 88858040197222780681601030) (lf 1008911879311720512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 7822338317239982850094) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 936849882931986444) (lf 7315693637) (lf 7315693637)) (node (lf 3424597) (lf 1098992670636376120) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 94568939094040) (lf 11074183301) (lf 11074183301)) (node (lf 103365704237220) (lf 109959216431128) (lf 103365704237220) (lf 103365704237220)) (node (lf 1695823) (lf 1008918474770874444) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 936838887815643172) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 87420906365067) (lf 1008913530592428078) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 7600977379558972555294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 1062977062656868435) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884026638398) (lf 882798990016774186) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10671579275) (lf 9664659480) (lf 10671579275) (lf 10671579275)) (node (lf 35738356146207) (lf 8264961094718503436332) (lf 35738356146207) (lf 35738356146207)) (node (lf 761941) (lf 8707908112678497615880) (lf 761941) (lf 761941)) (node (lf 3195179) (lf 134154377887792) (lf 3195179) (lf 3195179))) (node (node (lf 1384489) (lf 1144027564714475598) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1153002877996924942) (lf 16040927463) (lf 16040927463)) (node (lf 3514795) (lf 936856487249707076) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 8053350424) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 139646433427480) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 116010825220108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657385143260479568) (lf 1044938478649671716) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 6420178585566483398790) (lf 927848738507571264) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076626847213796245654) (lf 7084324435803647606824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 7674512142180183867400) (lf 2023641) (lf 2023641)) (node (lf 17249059008) (lf 1062952877561839658) (lf 17249059008) (lf 17249059008))) (node (node (lf 999886538786652302) (lf 864783497096069160) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117039) (lf 7822338316140471222316) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 103365099159564) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 855787295239290930) (lf 3359035) (lf 3359035))) (node (node (lf 31339370061833) (lf 1144001175226662936) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 9371873831031705026614) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 6272631656766815633428) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473785) (lf 140753461805166) (lf 3473785) (lf 3473785)))) (node (node (node (lf 110512261111941) (lf 954852741804097566) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071952929991475342) (lf 774706005379743774) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858316945) (lf 122607492284464) (lf 114912858316945) (lf 114912858316945)) (node (lf 134706416615636) (lf 1153052357497307172) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12013723795) (lf 1144024269602144328) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 864783495485456424) (lf 8120705081) (lf 8120705081)) (node (lf 8120967257) (lf 8707628889501600137224) (lf 8120967257) (lf 8120967257)) (node (lf 3293449) (lf 103366038798384) (lf 3293449) (lf 3293449))) (node (node (lf 417827) (lf 900815592649981998) (lf 417827) (lf 417827)) (node (lf 106115691421881) (lf 7600878309163263246382) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876131) (lf 134151827439628) (lf 1876131) (lf 1876131)) (node (lf 3342663) (lf 140753864376370) (lf 3342663) (lf 3342663))) (node (node (lf 1044928033423917192) (lf 927836086473162776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769480) (lf 918839885153534016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 8707664924895688933396) (lf 15906726091) (lf 15906726091)) (node (lf 3473791) (lf 1153035866970128452) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087408152) (lf 1153051260133146692) (lf 77978150488493595035746308)) (node (lf 25841543503883) (lf 819750793317302296) (lf 25841543503883) (lf 25841543503883)) (node (lf 13893214411) (lf 8265096213702441074752) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 1153022669609173012) (lf 16846250155) (lf 16846250155))) (node (node (lf 900812293645844612) (lf 1144021518340046878) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362477615) (lf 7527055295275178770462) (lf 4362477615) (lf 4362477615)) (node (lf 114912724066449) (lf 12617244720) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 1153014974235623462) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704425477) (lf 1008918479804039244) (lf 5704425477) (lf 5704425477)) (node (lf 66524816023593) (lf 9371846801737359360040) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272277) (lf 1044909887320358920) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 140749434142768) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 900819990696493110) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 7379562416274619760686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 107756703318028) (lf 1990891) (lf 1990891)) (node (lf 3490121) (lf 140750106329144) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1089541) (lf 113259361976387) (lf 1153052362060709992) (lf 1089541)) (node (lf 59926403964965) (lf 900825483422728216) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 9371900862525073948744) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307430383788) (lf 765702099828031524) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1207006484530044938) (lf 94568939716652) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 3422855189) (lf 7600923336363444011038) (lf 3422855189) (lf 3422855189)) (node (lf 1744981) (lf 17181409363) (lf 1744981) (lf 1744981)) (node (lf 17114816755) (lf 1153025969352065062) (lf 17114816755) (lf 17114816755))) (node (node (lf 3825410069) (lf 86871082516504) (lf 3825410069) (lf 3825410069)) (node (lf 172626681348122) (lf 7527055302971760164908) (lf 172626681348122) (lf 172626681348122)) (node (lf 1728715) (lf 1062952875280138248) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 17181409328) (lf 3178789) (lf 3178789))) (node (node (lf 96218610196615) (lf 954873081829687368) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840344261) (lf 8265069182209072152622) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 129754989428748) (lf 15638241477) (lf 15638241477)) (node (lf 3424599) (lf 1153049060304551992) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006706695) (lf 105564055535640) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 112158239719448) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 9371900865823608832078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712428351662) (lf 846774597486788644) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 113809185431687) (lf 900819991971561526) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802102669491) (lf 7822347315643144585246) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 140753326932051) (lf 729111) (lf 729111)) (node (lf 141304358953199) (lf 7010564482205951082538) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 120958896783508) (lf 819742003264143390) (lf 120958896783508) (lf 120958896783508)) (node (lf 8523341879) (lf 7600923344060025405484) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 140753864032264) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 140753058463792) (lf 3211569) (lf 3211569))) (node (node (lf 31339370061863) (lf 1144037460319125600) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893181639) (lf 7822320307239519846454) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 8560117990604973473806) (lf 16040911047) (lf 16040911047)) (node (lf 3375473) (lf 1062963873886077008) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40133852209157) (lf 774708756708950046) (lf 40133852209157) (lf 40133852209157)) (node (lf 96218744414351) (lf 7822176178857304195102) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 1004396186398179364) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 8560172045895129923620) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842271574514024582) (lf 1008913531800387648) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825655849) (lf 8264916056523206393896) (lf 3825655849) (lf 3825655849)) (node (lf 1826967) (lf 738665108900970504) (lf 1826967) (lf 1826967)) (node (lf 3187075) (lf 8707746001783609655338) (lf 3187075) (lf 3187075))) (node (node (lf 4362330137) (lf 783720902826508332) (lf 4362330137) (lf 4362330137)) (node (lf 140200551768223) (lf 927836089292013612) (lf 140200551768223) (lf 140200551768223)) (node (lf 1153045214564942040) (lf 1071946878649925644) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 8707718984583891894322) (lf 3522875) (lf 3522875))) (node (node (lf 92919941079177) (lf 918826688060915736) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 9371954895824997842998) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 1153012774004375572) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375485) (lf 8707908142365311565886) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 107212988088350) (lf 8781695128555888640080) (lf 1335429)) (node (lf 96218878664843) (lf 927837185984806936) (lf 96218878664843) (lf 96218878664843)) (node (lf 8634004080183119200394) (lf 9371954901322555981888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 893029) (lf 1098982772615659540) (lf 893029) (lf 893029))) (node (node (lf 1006739467) (lf 927848736896958504) (lf 1006739467) (lf 1006739467)) (node (lf 11215908654132681343016) (lf 783713204634501150) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 941365585509941392) (lf 17181696048) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798647) (lf 1062940778772693030) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 1237015) (lf 1237015)) (node (lf 105565532897448) (lf 918826691014000680) (lf 105565532897448) (lf 105565532897448)) (node (lf 761939) (lf 846774595607740424) (lf 761939) (lf 761939)) (node (lf 3293455) (lf 1044936275599491120) (lf 3293455) (lf 3293455))) (node (node (lf 125905692598437) (lf 1008906381753581622) (lf 125905692598437) (lf 125905692598437)) (node (lf 565315) (lf 864786794020339758) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 17180262412) (lf 1990819) (lf 1990819)) (node (lf 3359055) (lf 1153025970560024632) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409392645) (lf 123158389719136) (lf 140753864851564) (lf 1409392645)) (node (lf 59926672416781) (lf 1008911876090232856) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 7822347340931912024140) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 7010528450110397169700) (lf 8523735119) (lf 8523735119))) (node (node (lf 43432789794827) (lf 819750800632234030) (lf 43432789794827) (lf 43432789794827)) (node (lf 1387139474911428628) (lf 9371810767442782191646) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 134704738771141) (lf 140750239719486) (lf 134704738771141) (lf 134704738771141)) (node (lf 3113068) (lf 1153049059096592422) (lf 3113068) (lf 3113068))) (node (node (lf 1269787) (lf 100065222246424) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 783720901215895596) (lf 4362592311) (lf 4362592311)) (node (lf 2056347) (lf 7674728314962298044424) (lf 2056347) (lf 2056347)) (node (lf 3326245) (lf 134153169780784) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 927853683088670796) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 954858786567913518) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 140750642249740) (lf 15906676901) (lf 15906676901)) (node (lf 3490139) (lf 1099009163311038520) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 112161125400600) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994343) (lf 113257751363608) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 1008922872817385556) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449944145) (lf 7010591500505180471332) (lf 7449944145) (lf 7449944145))) (node (node (lf 96217938911371) (lf 1008913531129298998) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 954849990474891294) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 17181868255) (lf 974919) (lf 974919)) (node (lf 9445881521099734106334) (lf 1153019372550635562) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302559) (lf 927828394321231902) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 7527172396562072010796) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 1062930883167813644) (lf 778319) (lf 778319)) (node (lf 3391797) (lf 140753461166128) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241161) (lf 864777994168942616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 7822338321638029361206) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1062952875682791438) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 1062977068025610344) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152083657170950) (lf 864780749256523806) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384971407) (lf 6715389548831227346974) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223439) (lf 1062972118612672548) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 1098992669294198820) (lf 16577880243) (lf 16577880243))) (node (node (lf 13959831694) (lf 1144021520621748288) (lf 13959831694) (lf 13959831694)) (node (lf 35737953558553) (lf 8264925063722461151272) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002143725928598) (lf 8560027915313891016712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293443) (lf 8781695107665167712298) (lf 3293443) (lf 3293443))) (node (node (lf 158333969612824) (lf 918828891647868972) (lf 158333969612824) (lf 158333969612824)) (node (lf 1144019871287591070) (lf 9371900847131911159852) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 876645) (lf 91262686642188) (lf 876645) (lf 876645)) (node (lf 3440961) (lf 8560226096787239862322) (lf 3440961) (lf 3440961))) (node (node (lf 128104447402121) (lf 92367030124568) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668971721) (lf 7822320312737077985344) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 1153014973027663892) (lf 1925227) (lf 1925227)) (node (lf 3473789) (lf 8781713133058793504830) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 107214598701110) (lf 1099008065410007120) (lf 1335431)) (node (lf 8633859947400709554314) (lf 1144009971319816216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 8265060189303468556360) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 1099008061383475220) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 819749701120606252) (lf 10403045515) (lf 10403045515)) (node (lf 942131) (lf 7527091324072197799966) (lf 942131) (lf 942131)) (node (lf 696403) (lf 103366441721912) (lf 696403) (lf 696403)) (node (lf 16577781943) (lf 7010591501604692099110) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 116559172272212) (lf 10671546515) (lf 10671546515)) (node (lf 105565532897448) (lf 8265096200508301541416) (lf 105565532897448) (lf 105565532897448)) (node (lf 614427) (lf 1153019370268934152) (lf 614427) (lf 614427)) (node (lf 3490073) (lf 140749836845104) (lf 3490073) (lf 3490073))) (node (node (lf 1026913085091496068) (lf 918839886764146752) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630403) (lf 900815591039369262) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 134152364376076) (lf 7315726437) (lf 7315726437)) (node (lf 3490127) (lf 8560226100085774745656) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000343173) (lf 139651064135806) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 927851479636181016) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815690) (lf 8265096220299510841420) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773485231) (lf 801730896981262372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593097067773902854) (lf 918841538044854318) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34638307680295) (lf 8265042151815214858270) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 1062965524495695952) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 828755793683021866) (lf 2089087) (lf 2089087))) (node (node (lf 1269907) (lf 113259361976344) (lf 1269907) (lf 1269907)) (node (lf 35738356211759) (lf 7527091331768779194412) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 8781587002582412951560) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 1062957271447273520) (lf 3309863) (lf 3309863))) (node (node (lf 8486285992611741450374) (lf 1144026465202847820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 1144009971320422446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 140753326931980) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 1062953978281427006) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134610055) (lf 116561319460888) (lf 10134610055) (lf 10134610055)) (node (lf 61027123601455) (lf 1144030862041055256) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 116009482878988) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315726385) (lf 1098979475154468900) (lf 7315726385) (lf 7315726385))) (node (node (lf 113810124955783) (lf 918839888039215168) (lf 113810124955783) (lf 113810124955783)) (node (lf 7010591510958326464662) (lf 1144001175227400222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 936823494652559368) (lf 1777875) (lf 1777875)) (node (lf 9408965512754617893054) (lf 1098979475557122090) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572064459407374) (lf 1144001176435408926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691372703) (lf 900814491527741484) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 90163174998028) (lf 1827023) (lf 1827023)) (node (lf 3359031) (lf 8707691962986127622194) (lf 3359031) (lf 3359031))) (node (node (lf 31338833158153) (lf 954849988058529816) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 7822347328837284118582) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 1099008060980822030) (lf 8121032777) (lf 8121032777)) (node (lf 3408249) (lf 1071986466303623276) (lf 3408249) (lf 3408249)))) (node (node (node (lf 110512261111943) (lf 918823944785068062) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458745999) (lf 7600833264370896437278) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 122606955397162) (lf 6510223433) (lf 6510223433)) (node (lf 16443654372) (lf 8781713118765142343716) (lf 16443654372) (lf 16443654372))) (node (node (lf 10134659219) (lf 1008916278633300040) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 8264961092519480180776) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901717) (lf 8560036922513145774088) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 1099009162371514410) (lf 3178761) (lf 3178761))) (node (node (lf 303139) (lf 1144008873016803372) (lf 303139) (lf 303139)) (node (lf 4362592305) (lf 7084369475098456277038) (lf 4362592305) (lf 4362592305)) (node (lf 1925349) (lf 103365501861900) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 1099008063396741170) (lf 3195205) (lf 3195205))) (node (node (lf 128105521160329) (lf 864785690750451736) (lf 128105521160329) (lf 128105521160329)) (node (lf 7969930299079227113608) (lf 7600977398250670227520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7181262891) (lf 134150351093780) (lf 7181262891) (lf 7181262891)) (node (lf 3383707) (lf 1153052359242137662) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597579) (lf 109960827043907) (lf 8781713156148537688168) (lf 1597579)) (node (lf 26941055131685) (lf 954863182198259736) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 8265069196502723313736) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233580) (lf 747687701318516772) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13624500363) (lf 918828892922937388) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177395601554) (lf 819742001653530654) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745107) (lf 1062972119954849848) (lf 1745107) (lf 1745107)) (node (lf 1693419988264353848) (lf 936852087726800934) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12282159239) (lf 123158389522528) (lf 12282159239) (lf 12282159239)) (node (lf 4228210715) (lf 1144006672785539112) (lf 4228210715) (lf 4228210715)) (node (lf 1810635) (lf 1153022668803866632) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 127555966140464) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952419553314) (lf 105562780926016) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 8265060175009817395246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1062950674377408524) (lf 7315693605) (lf 7315693605)) (node (lf 3473749) (lf 1153035866164822072) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221666949) (lf 107213926793240) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303844) (lf 1144024264971190296) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028331806735) (lf 9371954907919625748556) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983758) (lf 1044925280483147812) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 96216999387275) (lf 95668451344430) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 7822338308443889827870) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1071984262045827155) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884494345342271550) (lf 1062942977795948586) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12684845205) (lf 139647641436184) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956079) (lf 819749698234925100) (lf 69823350956079) (lf 69823350956079)) (node (lf 761933) (lf 8781695088973470040072) (lf 761933) (lf 761933)) (node (lf 3244331) (lf 140751447654448) (lf 3244331) (lf 3244331))) (node (node (lf 26940786663461) (lf 1008922874427998292) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 864791192066850870) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1153011674090078222) (lf 16577798375) (lf 16577798375)) (node (lf 3162467) (lf 1062957276816310340) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 10939727896) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 6346436652957855711262) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 16376291340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657385143260282928) (lf 1062952877159186468) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7600770206283894702214) (lf 954870336271843392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653869361651826838) (lf 7379472340983537303592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 8707529810309797806088) (lf 1777815) (lf 1777815)) (node (lf 141304291655872) (lf 140750106214442) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 999903581552459926) (lf 954855489643642920) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117023) (lf 8265060173910305767468) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 882795691481792524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 1062952878098710578) (lf 3391803) (lf 3391803))) (node (node (lf 57728186064937) (lf 774711497837576216) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877768) (lf 8265096208204882935862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 738671705970737172) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506553) (lf 17181868220) (lf 3506553) (lf 3506553)))) (node (node (node (lf 110512261177481) (lf 954870333990141982) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664260750) (lf 9371720695450234617886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709085573321) (lf 116010825220144) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443539668) (lf 140753864261668) (lf 16443539668) (lf 16443539668))) (node (node (lf 12013756563) (lf 927853686511222860) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 7527172394363048755240) (lf 3825541145) (lf 3825541145)) (node (lf 6510288921) (lf 1153014972222357512) (lf 6510288921) (lf 6510288921)) (node (lf 3178765) (lf 855781789896425520) (lf 3178765) (lf 3178765))) (node (node (lf 1351843) (lf 1008901983707070510) (lf 1351843) (lf 1351843)) (node (lf 141300197744829) (lf 7822239238048180518958) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925351) (lf 140748897206284) (lf 1925351) (lf 1925351)) (node (lf 3375433) (lf 855787295641944120) (lf 3375433) (lf 3375433))) (node (node (lf 1044936279962468488) (lf 954857684640038936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262142083443753096) (lf 9371864829330008408128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1098976175545794580) (lf 15906726059) (lf 15906726059)) (node (lf 3506559) (lf 8707908145663846449220) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p31881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c19150fb8fb61e7287cc5510d621aec87bc7e921eb1fac3fc5055a0aa1fa238fc7bd0e3d43ce3dd87bd0fbd189e2aa8626a1e304f40af418b806a062a877c5090a9212ea398c547074a12ea37bc06d0b9b1cc43f186f68b9717342e584eea1971a54368405f8302173402f508f8b0e162c8474d138fbe1c5e3de871699db16c486547358b4617920ccc7351a2606641518ceca1db16ac30f50eb8b4a1792874c5e521cf160433b50e58b0e19da66ec5c319b934e604e85309a33161c30f4cdd80b206ea39ac7351a32066467682a919ba34e485dc1852175438e36586dca1c3037486fc05709dd437607d90db830a0a6a86cc09304ba083286bc5410979435608690d38a920522868c38f083e0e8a85ac1850cd60a7a83dc5a30c3934de28f814899eb16ac33b4cdb8b4a19da66bc3c900491cee04880a88e6b34140cc8ced0e6a06fc67a81bd05860c5239ac7350586434a39acd05030a33d439d824504a241ec1298cdb0e6a34da39dcd05033233b40bb873b0fc61c9c86a90b5031600c466b473b99ea341439d90d299f7023c051473b8e761cc40c2819919da05dc15990d1033a15c42dd8005009634dc66d90d5041a33ec302826f0132086a86ac19919da08ac66b50d3830a0a743358d38a1a30664676817705660b0c67a81bf033d433e2d290b2a19b142427750b58b2a42d2865c4b70cfd017e02f81b8a0c700fc83147018fca1c02864c7f70fa91cfe39f86ed212943162c386409a4716f469150bf8e621f8c3a2828e8dd31ba400350b78b5e187a6afc6070a611c660bf8d5e885f10bc21485308deb1bd438c419782fe16a40cb4d358b5e34ce0bf81969a5f016c27743bb872a0eea696c05f09dd348e36586408f8b01640db473d8e021f943a347358132191a375c5b3032705fc0c946e78dfe028a0ccc1990dce34e439e87348dcf06640bf81930b5e34ca0ccc6eb033234643e28d13113a34e20ccc6eb02fe34e42d98199001a227c6898d230dce33ec18d8d2d06fa0caa373c17f0b660664006889f1a2600f466e8cd70082002c68282190bfe34d411786e68e7b08ec69146eb9a721bac689818f21651bae69c90b7043a34bc1498cfb1a46335c048823b1a6a0c6c696818f1a0a42fc67d85f3037a33d483d820d0e7a1bac3998677033e06742c085870b76012c69b90c519b5431e3f18730a16f05ec67d8d2f216d42ee07d889ea16f05f4689817b216e33ea81ac17f008216d40cb4d339a6a34140bf81930b5242ea697c2351a451cd62d98d351a0a195c81a8d330b7a1792373cd2f19ae34d421a841f0dcd1bb637687348f8b05fc1528cdd218e34e2392c7c50e49431e01e85b30331115e1cb805b08ae171c1e650c584ee19043658d3aa1871874860c5fb0bfa14c285fc1e9217542f60a08530a177195c69950b9823e0b7a85bc17f216e15dc2bc82a10036086285bc17f0332002c00682a10b0e086285acd39216719ac33b489d82fe2272858c733215f1f9439e50ad82fe002c0cc50ab82fe0662854c43b0dfd429e1ca80410b6a0eda852c395008216d41dc50a382fe16a40c9443b8fc61cea21ac43b0a3e10d2850d05d02951c1e3d88706a13f142484ec5490979426638187798fa61de244fc66b054106460bf81908e571f4c39546e7913e0a941538d1919da06640c98d0503e607943738d32a12f182404f8218913b16cc33582a1001a0662373d09919ea072c2dc8245113a227c006802719ae425c3738cfb04de194469b509b8bfe1892373c09121361b9c398819f05660a4c14d8d12a1371bfc054509999ea227c593907b04a2094c66d8d370132181410b509781da25ba313c5410a0e1592311c6230aee189a84ac17b009609740d0471b8fee1c6a849c5bd0bc5422e2d385e281cb14b421940e381c6004c07249e18cd619ea4d2c9a508e6422a4d2d08b08d22692183c30705e20c244f05091830a423e09b82a0a10b4214814508d88e6175c806508b935e11b44d15089809216e40d0508795d2176c5ab5085a05e19248185083830a417401280fb028942065f982fb1479298e0ff81f90b52178a3c2c139013e14c2379c0990bfe086a378c9f3020a2caa2f6c5ed14c6176455c44d18fba1f7c37886f30f0a1c5c1ef84d1025941fe3ee907d8f9e1e1283dccf51a0a091c67d50798aaa142c2458564a0ef27442eb89daa0eb030c83745ed8bb6175c53545eb8bda15d42f550738aaa127c28384ee99df072c0df8ceea0e3155423d840708b541be09a815ca0db155c827506b84d241a63028642a0cf419c32d86591f41419e78786551e214196301863e87ff04f401243f987fe136c1fc5063872a12dc2d883baa0c305fc2da81988c07180c3008530a0bf199c33b505d826e04e4012505b8f6a41663f5879aa0af04f405050558fd61ed2829c4410f2f1bcc3cb50518aae0f1c203847908b5413e1e3845ea09b0f1c2aa847f08b5412e2aa84850a86158a323c60504351916323857f0c89412634a836ea08f027410c50458b4a178a821c2e5065e410614982bca07f0a4c156503d8a0a0bdc34f5037a06e2ab46068169146140de81b8ad302ce296281dc13502bd40e681c82fb05d22efa81cca3105ca288a81bc16d02d6276a81acd371a6a193468250338b1615dc6afc03d033133ae0bb818a99ab33ac018802b19a933ae6af802919d5) (ReplayFast.packedGroup 6 0x1efc2b947ad8f8615ca3d5c7c10ae514663d785188f531eac28c47a78f5a146226ac7a709a91df63d484d4878b1df41e241a382f2068a89ec54d2279467610a85870426466e00d82a0897314242a384b88d7f154435f503d8d1240f2897c555225d43be24f90ee99bb060466e47c583021f1283ac55b20e941be2ad906e8de7060c379489f830a227a835c5c920d5191e0c1864687670e541d943b9872a0ee2823c183208d06560bf8194837306040dc41bb830206ea109c183042515a62aa85688acb15542b245638aaa158a0dbc181036d06d60c081b4836706040d944bf893e12fa25dc49f0975103e1cc840e876b0e541da43b7872a0eda22dc55708b515ae2aa856a879b0e5c1e6421b8306086a10ac183042908660c18218842f060c10b445d8aae117222cc55708b1117e2ab845e88c3155c23046d78ab21b5a367c5590d9d1b4e2ac86d285430614150429f830a0a7a14ec1850539058e2ad816282bb156c0ae415f8ab6057a368c5590da11b562ac86d4a2df142c8b746738d2219ca84bc183212d412e285904aa33315142b3c5550a16159a072c0e522bd465e01d8432a32b04040a25193826a04741b081658ab6059281dc55b207546462908146a2bf152c0a246ef88de457c377518f802a04328c6c407086d462e0b48a70a313443401241618ab605828c3d14b0d3d460e2ac9182a30b16042f25183823a0d9481d51818a721a148b6517f8a92042c0a2517d89a604b28bdc6111f0545e62ab83c709dd44362ad910ca2ef182c21a516f8aaa45ba3c6c7bd0f1945d63d087f0a2e716a42f35171a1fe0f6a3cdc79b09a61fac389812c818702f40618024a2df150c2428564a2db13f43f4516b85b21ac28b4c54322cf11ec21847e98fd21ac28b2c7d70d351e0e3ed8782a1eb1a8c3ea87f58fee15443fa86ba8ebf43d43af51238ab60f1c2409122a2c70bd48b0c6890d45457e0658b46a197156c1b290caa09f156c06d904e8957125c255515d8aaa159a8acc4d30d45450e2ec8f46a26b0efc1ef50538fb21f6c3e546ef88ea11dc2378b45168641445a34007800e1ec437741e383c633c238ad07d0e291e863de87a08f1f1fdc3c747c7a2161f1a25cc49f09711cc624f87308f9b1f3c3e647e98d3e0b6616c87e895d71ac4574d1030ed92b9e8ae869e95cb175c1ef4ae389d613a416d4ae1880e14c256fc5d707b5297e29e8a5e95bb344c34f42d98fd61f5a16bc2d709da0b6252fc685092e13dc8af49dfa26a1a6a256c4970959256605680ea85372ba414d8a5f13be05a42828ae715c2141c57284970a7a25643f5879b020a12b24accae90536297c4ef816915ce45644ac907915be059c56e85d70aaa14143eb87810d361a94267868502562bac1ef86d908c615a2570c29b14be277c0b48ae722b2256483c8adf0aaa059c56e85530ace159436c84630912120c5758ae115c6450c20183bf0c5e414c3e8515f895a1e6c3d087eb0f7a1f5c3fc87f10d361ae432486aca2bb41643eb515ba0ba05128acc29b14be1514573816913bd0a6e14d8ae90ab604d489f811d02be2b74196836515d6154434286bb0fea1fdc3ea89df22ab1414184869ea28b0bf434f50c98d0a43e284fc49f213d2b6e15e875986461d64444c7eb0ebd0a6e4448ae70a8a155414d8a5f228a2ba456d868913be14144ac907915be40f43ea87d70fee1fac3fa879b220e2bac36c85690ace12242838ae115ca14fc56cc497073a12a2444cadb0536297c08a8ae90d1213f41758293068a1a7c86482bc8eaf1fdc3ab429b95b62ba48a2915515d6449c4ef82f70ab604d41af8161022e22244ac80c915b20c5414d834322af0a4c7aa515593be2ba456d91538d1240f48a8c7d50fee1fd4899514f86fe05228a6c7f50fee1f9c35846378c6e1a4a864d0c90ead452e88587d48f4b1fdc3d284d48d271a443498592a28f1564893835f09da1b4284ec49f21391dce3ba8772a28b2b748a28a5f02ce277a8a2cadb15d22b74178914715ce45144ac51498ffa1e563e78794a28b151409a855b15d22b6c344907915be14048a286270aca2b9426f849720de277c065811315c6153c1df84d50f4a1fdc3ea903ca28b2ba4280855b08c6120c2448ae315c2175c2a783bf08061a8c3ea87f70f1e110c22080ad0c6618bc0b0914515b1451e56e816d13bd45161b38aeaa0831a241759040a2872ba423184890916120c5708adf15c618442eb862f0cb9450628085d70d4544562a88353222944fe09a9110a27b13ec23b855ea277170c2f35139a0ba052289bc0cf004944d626783dea267154434683470d7543c62ad835721e2013c0b150f18ab60d5c88890f102760092898c62904fd435e24f90d6a25f150c2448564a25b0af43adc7db0eb544ae308902ea25315641af86d10a5e057a893c55906be40ea892c6a90d4e164a339c4a30d4e19ca891c0cb08b512f624f84bc89730e9425c51218a9611f42038432a23f168c30f511d893e12e23ddc7bd0f75022e1e484ee81130224004808aa23716f488cc5a30bcd445e31b86390b25445631886bca2270ba415e51118ab60d5c08e815ea21f04d40a45075823641d2886c13d017a0572885c7f70fe944262a8868d06761aea883c5510d1a0d4435d5105878e0ff2881c7eb0fd11e763ce86b10fb61fb2880c3e121ff1e6c3f58780a1fb)) (q (ReplayFast.packedGroup 6 0x4a6e27b850514a5170629d84ac87c70fbc1f184ee8b7f17042df84eea53314d4256529794aa13fc62752958b6619ea949ca9f252305a4511528f82d2280a946c47908654a2e1498be2a47b48f42af52898ba207f2943c55b0ab20dc2942c53515cd4a0e0899040a50303ec086527f8a762b9a93ec39d095549ee29e853f187149e652a8c4f02d22b3a93bcad1230f461c35d5275943e05a454d52738d0a1a245f152718f76157a879d0f30abd49be3428689144949b6342868917cd49ae49e895502d22712934c4f70a7a12b43d190fb0eaa1fb4158822d0d6949162a58148a25b0b8c86e9245225a1e7629e84f90f39491633c9244a4cf44b4932c53d0f3b1e748e5526387064572930c4f724bf14f4573525da07e44cc885874ca4b7495c52b8be324b340f481f87550fc1495e27b92558a7a494e3ce84aca4a340fc256924f8f421d4a926c347208146462979190a49745741be84df02bd49268968a54a48f14bc0a2512d97c2314c899834702260a4c346912d0ff5491652e8a23068e0a4c921cf6906fa3d8a857d0af0e8d49062978521028948fe8c39132875b0eb408590eea45f48bc1fa523d8fea1eca91dc5c30375467e056919ea473002c041478b89ea1e2a91bc4170ed148d604c8024a16f17fc85b52338e3a111a918c2a5064548be01d83baa45b0e64298522b873610ca914c4ed02c9489e1a591aca44b1a1434f5223834a07ea910c35d0da1487e13a8642a43b42641cf521b86161764352521983a63c5a397c77b0e5d485e2d683b68d431a2417586a0a42b04f4068815ca4271a1420183bf0c5e4522908c3cd09dd483e2a2915ca41b1f9c356477d8efa1f7a905c115220e4826346920789aa1fea902c5a521ce41123b3c3230ece1fca901c409087148063348676a3ff0bac34f51fd878e11628fdc5d906021a928fcc7a90f0643c28fbc26f20d147d62018768a3e714b421b51f1877e43428f7c0c7004947b62a59121080e47ae1dc85ad086d47a60b291e7819e035401251e58bba458a8f1c68d0d7522663c187a9113147862da83baa3bf14740a351dd8f2a1ee28edd10b0f1e18bc35c84cf088d476602981fa89d313a423051d786ca057a8eac3030d3d1afe3ca87fd0d7d44061ce853b220212aa573cae70959474e08982e9025947468ba86ac92d71544089868d0efa1ffc35c46ef8dde25aa8a4c44122921ae28e7c54502914736276815e8be317c48d151cb8a7a041425651c98a5610e28e3c69506ca1b5a8e2c04f0105458634291608e3b1e5438e408b80ae022a8e1c4ff020a416a8dcc4510dad46b631886bca317134c34f51618c5e1ae28adc6850d7143fe883914b20792d2e01b8082969343fc25444558c0611542074b4785ee45825a2c3c708b52d0e204843296470efc22149f780760ed244cc5d713bd1bbe377889913ee2d142398b4314e3151483c47cf823e1f3a4fbc6ef113227dc89784630c4e2d242a1856909e2136c26b916f168615542368b47080e41c422c80ad019603345388b2302221b743618531025e2d2c3cc871b0692055a5a5c53d095a12a408091b88ddf27dc5a588990dde462a5a6c54b22b522668d6889909162d0c5a68489168a27dc18185030a7e18442eb86a523631f5c8c4d1030d592cce2b986fe8f170e7425584210f161e7a44cc9f7169605a453891b111322d3244dc7572081226609a84ff1132226c29c905b0abe2d243db917f23561ea40849189207a2cca8e0c0ad088946fe22391490d7945c629d839d22e212aa8dec13502891e5e220865d0f2e1f428ddc117004946d634286baa31341d408e9188a35f16c41db51ad93ee46b41818b4ca35b27dc8d68b4d236a46b44fb8627235d46e61cd839d01ca2d128dbc40708b146d63138b4909f214f425690590fae151483c90d9168519fe31984468cf319fc2bc8678a36715142b251ad93ee226444d8b4b236246b4538813520ea46cc5a491ab22fe042401280bd01dd46ce27f905aa36327dc5a5810102d229c48d591af820a2d2282dc5350abe416c25651ad82d227da8d5c135235315240a251a78c06190a8d2c6110d65468e00387aca3431a54368519f8c52069414050b9835642e2878d0f10d3545b62eb83e0a287181410c506180824182878c4cf07b543662eb86a4a1a3100c2205089807e0eda677c40708b51fde0d282d68fd7109c29847e58c5e11023f1c72d0e0e02aa3edc037007612ea3ecc11f0fa7015427747cf823200923c4c4690c221084220878f0f111f0e29c916c8f83047487844d18a0613423dfc28d22851ef6172903e831716840c547b182f243623d7c59d21a11dd60e48cee841b073c844419d82f206720d0c1790341067e0bc819e82f705ec106439f871e0e7a1d0c38f07410e8e1c783a28887153c22144a9892e12a22afc54d0abd1aee2a886ba82af154c0ab46bd8aa21af235cc5510d7111262a78448888f153c22344418a9e1102222c54f08891d9e3ba87668eab1dd43aa45198f7a14623bec7bd0ef91e1e3de87868df71f4c37d47ab8fca1eaa374c7e50dd11dde3f287768e531f94394478b8f9e1e2a3a1c7cf0e8513563ed84d48f531f6c3ec47518fb61d423d3c7eb0f4d1d3e3f5874e8ed31fdc3d4475d8fee1d721e2c76907891dee3b4877a8e1f1ec438746fd8f621bf22b9c7e30ae51c2e3f1870a8ae7) (ReplayFast.packedGroup 6 0x436c1a186791ed14b3e510875982621d62966c13502c24b2e09a82e306fa051c29987e8a59340ec7b4811721b54b1e09a8142a58b46c434f52c18526288295ec451092111162018444a53b14ac36951bb823646ea3f2c47308060efc3f25041819205825f1c54317c51d6614983450eb2410293bc4830ad1499e27b8501147144a636c9128988f311c3198bb0a4970d6c0648162a25347348ae84dd09be44a23bec77d0d45491e12186f304794736291852106be47341af86d0a47f142c245856a97c712242b4468b81b605822f8cbe30be248fc3455041822a410291fc68905c648ce27b853d0fd13aee29d886189ee1fa2345cbe30bc20c3434586790a8a05342a28555070615a48ae84890906135c95e829d21b6161c338801b0d4304dc20785308d1717c45f185e12496151418682e30d420a4c430915d09ba3aec568867924660df43455233828e3d8c7b3c13721b53aee2f0924b0d42275c5f191530be1383e94f924c90c3275c28286890db249dc56846a197c617842a2830d0d420e041c18147026e436c3b2c293068a3d72350c5450ace269c5f185f1068a045434482e305260af43ab87d50a8a457427885d70d4117c62f889c10be20b8c2f0854524962f8c4308c53061a1d948ae84dd0ace30942b48463159e0d14149929d0912120c61c8c45077e383c1be83290da2188c3538611053a3d9a707c131028e0e24297835d0d9e2ebc31480b30d1d2186567834502620a4c94e868d15b5217644483228ecb1b6492445f1861a17842f88be28d1f48cc0ab45f1a4960b8c33c809509f217c4171924b012a041470e468ba48e1b422f8c6d924cd040e09b8146812b125c94e886110ba276c1498131068a154c29e83230ec21d943ae87510eb61c7c28c87e7207e0aac15c82bd02ae1ad408381030d161a3c04a804b0b3e17c25f1c5e1061a2f8c5118be1020a383c1be86791c15383e1868be317c2288c27c85e124962a7c707834d17d21b6475d90d98a7a47448e54e0f861a2f8c5f08a23020a178433c8e0e97c71784925830d21b22a6c91f838107061b645f18679069a3ee291fc30d0bc243642a2814d0a8a457426e924b15360df433c923f17c64afc29786d0a57f15140a2524b8a8a04d40a38383249548fe1a68ff8a1b3178433c853d09ee1aec1868545029a151417183830ace286c35887ed1b531ea486c46bb820a382c1c18e1c8bc31aec18685e11b5248fc921929b0cf2040417192bf144214f48e587a321f61d543f682b10d6a061c30592c1167a4b0e1948242a58349a41188d8ca57f14d425690fb0fda494629a86b0a48749d45ef523f8bc24a6c6d48679061a437408082e30d12494495f8753247e490a95fc2e324c141061a29040a4a31a2494d926119972b343a9c5390fd11aee6d485e10d7619e418690dd0202151436c85690ace457423184f10ea6122424192bd24a2154c0989255179e2f5c29f84030d62332c951c5190fe1494654c8a9515364a8c54b47538d761b642a2915d09e236a4186810124a2251c171903f0ea61e844a891cb124d49462a286bb0db219e418690dd24a24afc1499243868a490a95fc98d22ba13c493252518d761b642a2915d09e20404186925124aa287a928c6bb0db215148ae84f102020b8c49c853d24a14af61498f7ca547175c95152bb82ae25660318958a573039c24180dca4c31a249305147a28e148488752b784260864137925d8d521b5a927c4ad249e0ab2896cd8d044a3b02723c26f042536a635d835f026a058489384ed022e043401e8e47007e009c33c830d21ba06f4896854b0282188c7b18da91f8239847ec817d0462107c055818b24b71cac381512d8d760d7c09a8161224e13b408b810d007a391c33c92a7221e0e0c8a386a9043244b291fc29317bd44b61c1835f061a43747be8ff906363be22f0c30d0bc2288c3ce8be09d77288c54f816917ca26442a28569091218445e945e185261782717c6170d6535e61028e2f1d7608ac6bc45e18d7619e418690dd02020b8c2f0929d225a29545678131068a05a41918c4f0ec21d9436c875b057a132c2a28acf0aa615a44e08489090649ec61c8c4508061462896c2e30a7a40fc7b1875306fa1e847b484ad068a13e44ed45e18d760d7c09a912702c213b408b810d007a1784723c329047a090c0a486f30a4209bc36b45e182020b8c2f08a031c8e2db22f0c6bb224e045c086803d007e00dc008800f06be4a9c18690dd02020b8c2f08213225a2ebc50a8e4789f24ad26c8d24f207d17862f08d911dfa08ac72345e1826a0d7c0b080c901b6449c27684df070605048ae91470daa14ac31c8275224a07f42d185e1087226942498f72a25b0d0c1028ec68d770c34896923f02020c34171925b0d0a498435d850524ba287a35dc2e30202496c34292610a8a1a7c92e87d522161aec196834d153604d4887815f0706497e26f915ca47f0c34080929b05c6496c8c08685247e497c5ef52b5a07e493c8e55277868e49da959d2b3256e4ad475c52b7843e08ac6bb52b5844a3612959ce3b1c5a08846ae52b1843e08ac6be52af81ee04828c7c009231d4ab601e92ab8b6642aa954c34706960d3454052a78016006c08652a5a066086294dc4fd25354a8e1df9170a54300fc1dd40f1819a03c2949d29317c94a7e3ad87fb22654a7608a811313b5))) (q (q (ReplayFast.packedGroup 6 0x4c8430e85fb0d9d4e1e279855ea70b14f48e884aca707150425d5381896e0ee2300c5bd0c02164a723c0991c8d4dfe0b4892aa2a314148a88b46a6fb05a4515537b868a264a106c0090016039a0bcc17904194de60b389eca6ef060c10c858900494dd60b3816b14014dce640822f193d4dc616485c303694dbe0ea822b053531ee6478c63044231ea9b6c5a903ea00e40ca535b83de4d6a9b5c6fd0e594da62ac85550dc14d9e13c85c90c7d4d961f98084a6c70d541c2536195520e74551535f8666255a9aec345155d4d6e2e1935980a606e29abc5f302f54d569a8834b0ab2156c1a48aaea6a701640d95351866215642ad8333066a2a420dbc053036d1ad6023806a8bef17dc95186b4a69f496c051534d8ab2156c1b6534b8e0e028a9a4c5590ab62a0c1a68b90a68701249a142b5856a067a9a3c5f502f5098e025826326854d16095806aa68716ec0d053418bea3d3299fc6190b254cf602c82dea6770264323533992824cde4b08169125142be0498ff584963d36857828e9def17243e2426180b2039a12bc2571e5e3b041308f4c8577395c7d281d51e29095e12b8ff5049a3b8a12bc24904ae3bda15cc2bb09a60ae299ac09904ce085a999c033073e42640525331805633aa90fc5f90b92114490f532f806233aa996c3e9214d42be857817aa6570244123817a92070d6c820490192062404012532989da1b3c36885c904e60b4c0dd52d98b024112910c58925b2488431f415b82b60e2a993c2a9054a38da992d32505520a9472453259caa0a9c7ab4c1388ea304a991c46908da305a609c46f08ee304a990c5f90c394c7e22c8461263b03a424a446b89f611ac2af531b81f2025c012531989f64c5e29c855ea3f304741ab8162a3bb14042eb91f8898711bc31784c30d721314267855f23ba1102261c7fd0ffe1e543dd84410986157a98ac62f0fca1a3435f53139b0a38ec1188f2087db00ec2d383ed076d4c467cc8f0d0cae3e5a97cc5ff0b5e08dc310514b8bb2175c5814ec7846e4bca744ce8914b20ba45f24e8985d60c0c5104e838d0a452a3dcc7cd0f7133ce0c18181030a3a247638e83049e3ad2673c3cf0bc5339667381d5039607846724ce799ce076c0e28cf299cf4be4673508785361764843530f806e021a716d30f1c5a35dc1138d5c9c5b08a4716530f9b4e397c1128edca61b247c2eb88f8911b174400c8011072a224c04083fb0bae223244bc293112d4c2e2eb8fd49c5b08c47165309812a0c5297dc26925f54c1e7838f17054a0a8c7a88df9255a3912982ce331cf2088c72153039ad239e41178e42a60339146b5822f1cf54bfe84b860525fb411c2984dad9dca3cc41108daca1e743cc35152fb8c0a085297cc1cf1c3d3bfe1498a9e9d270a4c5f24e299c523a4c781821f1c913a4e11182271c6d38a67658eb5045a38a2744ce930492096c7444e939dfe091c7494e4b85d60c0c5034dff9eb2392c1548dfea5ef4bdc6ac821f1b014bde11282211c6d4bd66b98eb5045638a2979c5af03254bc692d8ceaa5df1504283915ca5db11d449a52eb8a6e157a974c57d0b1e19da973c57b0b1a19da972c35f01854b8e29b92e188ea157a96fc18102fe07f296ec03d097d4b6e01e804109754b662c185890c854b5e03c80f2a5ab152488e52d388c603ca968c53f0c224b2e8b09189a3121fe2964c66b19e944de09d91ab207604d40b0810b023644da963c6770b6212ea95ac5af0c3e188c2c390330a8e10ac33b84bea2971a7c8a586b8a51713ac08d845b081a0092398c5090e6105362a4810b029949e62a4910e818704ec0614cf999f204946f452758b4607f2869d05d21a5030e06183ff8276058c0b0811b07fd49ce34986d4a4df02fc0628024a49304e409b924380f201cc01241438286148c0a651cd890e03ca369d1250c6f1b4431b86d29ed315e414e4d11819603ba665c54b028d1d4e0f880ea8d77137c27583fa8be301fc24383f88bc30f2c063845a812b1d4c04a85e10cf21aea04acf690ea602542f8929b05c6332c1c185350cf21ac479287f10fda1eec3d4855f0cb61a92665c30d1ed202542f8929b0ea6332c2f08d110d0249bc6fdd2410da1344629a82e30fd1332e1be83810eab19e47ef47538be202547b4830d0eaa4a6c171875306be332a3a9c2e324e61d4a3aacf69012a17c42f0830d05c61d549638ccba4ea1a2429c929b199605a46888a1e8eab3da429c80950be24a6c18682e30eaa490c688c6890fd11d562f08679012a3da41c182e323020c3409a813b21b63df48e6928a812b025418685e117c2295448b891905c61d5409a8293138241d4924835f0276058486d80c9017a2ebc012834300f237ec0928d108eab02542f89278827704ec08b815e812b3da429a84f30bc20c3433c8095020a472c3d190fb0eaa1fb4171903f1c160ac435a83291bee08b459f409585c6288c04a92b506fa0e047ef52b5826a288c149816125920d0c50a80c912793da62f8830d05c63da45f28a59189e13e408292b49ed317c42f0830d25363da49658bdf0d120b8c09a915f186e4b3629f87e8a39b47340a252cb8be20c347b492c197be1d6456652698e5e0e7a7b4c30d0bc217c47b48679020a382c1718df724c20ca49348b3c9ed317c494d85e1061a288434492c112764b3c4ec92cb259a40ec06481171426) (ReplayFast.packedGroup 6 0x47be94d84ad14a541b6066906c818303048f7542b819a03baa14c53f2805509e2d98d32a84b004c86954238606044428286b10fe21fb438b87510f5204b4158869d131e076c1868960a8430d341a48bb4a30f1a148c352cd85ee141434492cca83f15249ffd09f27fd50762d58674a837152429854198aae0f1c866527f860649fa963c549213b4b1c84e541781320a02a0ac0d9004947668ec8200a8270ca40a152258f524892a01d4030d6137ee34a8dfaa8231a8401245c1820a17028ecd1d90105503e0b4892ea81b032c837540b86be032c0b052a18b5a4a829c5c3c7271547fe34491fea813014c04254078b6619daa02c45d08c20f1c24a525da642497430e5403a2ce1f9a30bc617205d41160d69044a80304040a153ffa14e12fa938c46324e14ff61028324a7f74d549fcc2d90d391dc614383310c660dec33087cd0ee14fde1bd8ae90d5d11163198444a20b142c23f9104a7eb0a8417053f38212042c01251b1a3621a6a9f8c1a50f9e083c13c53ef84f209fc0d381a920ba41929f6c13902914fae7db8edd06363d7a9f4c2190aee42aa9f3c397094213ba350c01b094a1a8289cc1850542163489c52df8afa16142f192dea7cb0f2c246530583e60f9c0214f37a60a3cdc116821f1de53cde7a482271d813af675e822f04423b9a75ecf3704523af29f1c139081a02829f0cd4f1a9208b46a644e389c6128c15082dca7bf3e1c7bfc3791e4d0dd67bf837506f23c627bfcf7f06ee3c229ddc33327754f7627b869e969311d423489b890bb21743fc406f8a0214fc1ce8b4907b50006037800100e11a7634e84c50d49440623985d722014f6e342853f21f14f6634f87d522164eda9ebc759178d4f560988768a7a713dc9c253cf866a4f3a92fc16102c6148c92f43e188e60f825a2c685068243e2255c0cd09022d121f0c53b073a14148a085d70fae1f7482c907d095604941f0428b85160dea898c61122621aba9e8c6110bae11cc20183bf0f2d4f3e342853b21f14f36285847f0ac949fe282810524fd44c628084730fda1fbc3d487cd0c22175c35283790cc513362a984030a3213342648157088202b489853cb8a7e4f261ce86b1278f45d425453c389064f0c9e2c4db0ac94f0e066863d08bd41fe9c1839b0d4a41fc1ed53c1823a0d8481d53bf8906159426d84df08b614b40ae527d8a7649f29dec5d90bae27929ddc32f066a2a829dcc92702d624ea988c0c500e603aa833d06726214d5629f91a4a56f026495b521b8a0a486a880c4f5220145c627a9170a6934d549a4532b84424caa991c46f26454a5e94d9296968f14145a343c587220f1293bc54524ed4e1e29a9386a70316c49c05355848a4d52994c05d2651499e02892aea3af14149334b438a962d0a8e5c11d23ad062e27c91ca82ef05dc0c547af80661eba52fc55114bd4e0e2839382a76f0cd48da53b58c5e1af29d9c7cd0cc5433624f90cc88ab14c404d84548f13100c29f8788a74f0e542c6857b0a924e9a820c13520814ea609a89029af30d246bc539d865209029c6c329071945a60a485450db540ae2c4857b0c3e23fa48dd2710fe1240629a84f324a522863088613114123fe2a5939c905316342bd867c824716342bd86771202048c67285890b06151448d88ff0c22159c36c863f105240ac41b5001a2de209248dc545024633941ca839908722092480cce50b0615ec48585e32002240448d5001921623fa65fc395073245a2480c395203e0044011801f0032151465f890111e213dc2eb902920021b649c6939b8d0a1a6c3ea9167a216400e1a691b4997f0e541cc916692370e541cc9169121123fe1ca901f19ca184447f88fb12320e74802490b8a1611fc8d948ff8af6160c2f186110246339481088fd8bae2082091cce527521b642c18589124a18fc9d8857b2756178c2a988fd121223c448588ff0bae1a14280846d0c5e0efc8b08cbf0ff61e0c26a91350246214247ec5830b1218fc2bd85e3072a184447e92e7203e246447a891b121a175c801501f8a0e150488e50038c5e407a47ec58d0af6129c33a88fc924b0e642c483970b06120c9cd845a91fb18442bd85830bc60e542c4863f11fa0e747ff90030bae2494317891091fb23f4479902b8c5e40aa9d8c3950732150c2448430a75f0e549d6c58d0af6141c2a093a6a7570e541cb85830af6142c24583f507ee01fc2f253a98b1a160c2bd92ef17c648fc33a85e32256242447885d720514e9e33b911ca74b122421952078d5614c2672c57b0b12187c30e83950732160c194854b029210cc29793a5091245bc23d92070db2457426e8ce4a40f201c2c185890c7e15ec2f18553022220dc4198821105218bc28286850bae45841df8cbf240d4e961ca85890af618742a583990c3e10cc19493a502d233dc24385830af6178c986858d0af619dc7e953a5872a16242bd861d0a960e64219846319ee121c426885b0a724e8e98c93a18f6a4e7e88186b0a73b0e541cc8438a73703343208458a733121c2194de39bfe38141518de2a44319042304cf7905e05a44034ce5a4421b3a3bac8630bae21320e1cce503861dd471181d319ed4e5e9ca8ed5045a3ada9cac21f044e3c429c9cd831b3e088c6ba41c399ca341c71f81c31d194e462a484baa71f05a4431538d921623f41ce891aa7170304206845aa713)) (q (ReplayFast.packedGroup 6 0x405e7ef8af51fb5404603886110a7e10441c483290c4636dc8178cc728a2418c20b9006998717dc17180710c2214fc661933702024232661d01700e21b6c2fb838107060b8c084810b19860c5434a85590a92127c308841123723fc482281550a12375c9d3911d011640d486991390486162c80851b98d2a188c7cc925d27da0a842bb857b0afa16bc0a487cf047a14bc170821b04d21b5a661c5f7061a405c1c0838300e2042408585490c22104486d8cc30a124e9c88e83ab1fb21874990858b0bfe095c86993110eb22e0280bc0710bee0b8c30881010a7e405c99b908d861a1d64a118a20a02f01c425993a721ca104457a85f707020e0c0858611202e509c121810b217640469f5818320214116308853f2296512a80bc07109664e9c872841115ea17dc1c083830212042c2a48611061a42d4661807f202e090c9ce93ed029203ac0bf821b018a417280bc75927d62334808d4250431330e1c083830a7e1d94a2145f78c2210442fb8cc31d1340bc9c68622998701c42088af50c2217dc6618ae29a870d348c44cc3a71a4ab485d8e7b05463de2571cfad15ea3eca2fbc0710db61524308841128b63a241ac85f715c6330c284911d07560e1419487190c4636d47a48e79045625ca661c411092a51942eb8473202e517c8084ae38bee01c4a2d86db1d120d64308841119860e1425993a721ca418c6a186db1d121a541ac810b06521abc85d92ad0fce2b8c16b82db0e3606040d2810f0f9e085482281ef07ea12449f180ad0262055c1a483031425411610083f70b4a124490091b927c5330e2088af5092a5194902908c8bef01c4a2d8d43037a1b6c744869506b2184429f83730aa610441c28329208a188c6da8ff119863d240a981551bae4adc77982210bee09240488f4ca08b1b6c74483591a860e1409f86950ab2042c2a4849f0822418c25993a721760b5c16d81810f9e411403f86bb01d6336c04d86a70a6141166a18e8928ca18441c283290d5e4ab43f887ed208a1e1c3d4806313bd51961818a3a93bf14042eb847313bd516e03886110822516c7d5862306523e12a31c23d28c317fc30e50e98b4a43a2a2fc5a30bc651762bf861ca8b7104457a8c9b0822418c7c8853f28b3367c20b9450a8af090c11e83890bfe0d7410d46178bd640a420886230c2e421aa2ac32914e20edc85385ad048550fe26e84df05b541160fc9045040150f633486aaa1cb15dc87250058b0e086a57acf9919e927a633486ab0aee4802038c9e900e22bd4802537b869a4deaa1dc04f010140160a186110a8a10441948623200a0e0c81750058c22401436c902ea00b18447d586af1986385c3f38fa9055239e480293cd287540163088411214e4014a148a57073a28fa87fc6d906b246827d4ce171c53049c7d54cdf824e04ac66f4dc99f1605546e44e0383fe06ac0d383709a870c0c18089ec962b0b5c16f8119054105d67888fa10ca23ea2038c41113d2184433c94130c4640bca1e841113d218440388af5162a24ec0ba8faa962b504c3114af593d219e20bac12727a626fa083cf99283901c630889e90822504c31180710cf240ba038c41113d20dcc30886792826188ca1f8fab1c2e0f3c093817514a61c8c08383010df627b4038807f1a8527a62a48e290a0e27a4931814293d3050c30883290a0e152486b93830b62051433b86670cd6163c9778411093e4e9ca2a839b0c4e118c36c853f0d5e1fc43c684210806380c2aa905d076e42ac9e683c907d20f9c2778201023e01740e18b1515ea43fc4f44e038a924b6c6fed3251c0637841518dfca8ab16c47cc8676a8a71a5436a5451a7aa4832a27cf171f6219447d35189a31246d2a26c4d90a614cde99b85d928974fe435654458cd6501a8eec5ab0b5a12fa7ccc5790b0e1872714ce290285346e70181251a3538a63088e2908220ca43118f991c3251147d6837d1fe64d541a287ed131e1ea4186869d0bb24cda7ccc3291c521b6c1c185591276104431186110a923e6484f90ef075a0eac1ca867721561abc2c78667028a1fb482e87a9079240f490d90cd023e017402881f915ed3e66208849506063e6423989a89c5314fc2088e290a0e4bbc31390d7270629c42318483073616c48538677076e4b640a6803b0706080430886af0fe21fb43c687a923ba10842019447946e486c5804e298822504c31186111c5238640a18611288a3eb41be8f4b1fe605546ec94471a8a049450082890eb251264f6830d1441511e20880e91b6e406420d865b200e0fb48115445854a0aa48178f79113a39ea714ce29287b0e0c0a14e299c52050a97fc3031f0538a6a22909f21de0eac33b86670cd648041d6941321561b6c2ac86110822188c2a4849f06fe1b5c97f943d14024c947148e0305463782a22c6110822504c311853f287e0e0ca228759288551162f5914b1f9d510e171830d1792510635885d727f150fe36d86110822504c311853f288228ec35885d708e61fbc3ac87cd144219741ac8629287d51060a1861106fe50f6181943ca87f1a5492086d6a87b10447018f8b024a055468d8dc901d2367c8338f9907da106c7c853d58aa64f52a1dc53f0aa604c4a01876908062942a1cc4f70a02308aa1bc04f017e4fcaa1ac68905d61fa2a19c5ff04294e869d0855ea8630c0c3f4542f88ce4baaa16c5af2155) (ReplayFast.packedGroup 6 0x40c26fdce891bf532be3a9810100e251ac29f8caf28ea51e40d28111251132be3a98071195d37ee8f78167180d1d4e038946b0a7e2b8c94d86791bf60cb487781310d621fa43f384d30e361d740ab8323015a1b9470e8fb3054e1d4c73f4dfb80e237ec5a24fe18666301a6fdc6e51bf532be372853f08223fe465786b120c62bd43f38fe11fe610549ea52898a0a1ac43f887ed0e2e1d443d4812d05621a740318187251151fe9008ff8a8fb16cc9005479866628ba571c07115c62d1420881430dca0c642a48695065637ec160836321de49040a286cf0272191ca3c941f28f739fc70e82a71ef951e657a90e521ce08fc32181f128ef03cc22880eaa8eb0ccca39c349171951c600a81ab023e227c1704ae380e251ac20886e50c222b8a9bcd0910289439e2ba90e6a1df26740a781672771427e9bc8afa87571424877909f07564e9c33b858f0cce0eb48d4813920ba51b63e78e78968b51b429f8b4528df059c52d546da852303aa35c2fd060628ba3b3c7670d6151762ba945c8d33160c2c6869927cd481e2c685890732481aa34c57b0b06178a2dfc5bf0bc5519e3088ff099bb07e466e8200a443160c1cb858907324882a32d0fb0fda4d52a31c1891c9d1616066848c83f715f42c2818102fe178c0fd4ae789ee2b9a632cc7318ca0a9c64a545b812a0e328f0c04123c151662ec944aa8af0ed401f8142a8ab17fc10d5101824e04ac880544b8d0a0d3487a5443807a34caa12c3cb0049508e1f985ea81e3120407853ef80fe07fa379c26b0de54ece01e942ca6df15dc2bc86aaa66f03ec15052ff8456369a56ec50515ba4112952d0a7203d498e33386770aea1a6292ec155088542d628390d7235e4e0a843cfab1e2a195c7d250458a0a04440965011813e086a73cc3c92199380e84b85309baf17fc10c4d4380e606ac0fc4d1b82fe060c11e4cc3861a080258dc3290c45277e66f8d1a8c2f4ecc3f745f7871a0e141ac86da835f06bc170407180e217dc66186791cf21514308841113be1b648ae8567205e137430b938906524fb42d7945693bf14fc3088d4313be0b8c73c86110202375c8c78611020229c498780f327a6118c58d8a57184e176490d806909a1277e33c86110202277c208853f0c2219e47018e790202188c9c686d90c2214fc1c2832d231240449e98b1b0616295a808c6111bae29c42f58fa527a6176458d49dfa05e3eac36c86110a7e350c3088dd714e2277a73cc4110a7e184404a86791c060e341c286d90a7e18441969189020214fc7c286b10fe21e84744830314ad380e08083290d5e4a9c31187f11f5636d43d08f491d12380c11582211cf24a947794e8989ee12b2701c30313fd375e9e989c293bf184429f93d30d5a309c52b87f10fda04ac3c387a913bd330e2fb80710c22040429f8cc327a61ab45298b171b931fb43d4921a8e6b168ca2e8734998717dc0388611020214fc20880951b92375c66186231f561abc3f887a1060647ba661c6db012a0ca41c283590d96330c78a8faf0ca2512a6ebc0951d1137262fb86789987330c9e98bde99870bdc9e98a528bef01c430885490bee141c9778cc324c60e046e48e031fb2042c2a49427048642ec87286111bad380e6618dc90a92141c93186111c063f62226c44d0a61380e661830d1b924bbc1c085490a0e498c36c86111c0618449bd8fb69c0743942a4850724c64e9c084810b2022042418690b525de0e042a4850724c643946ebc149027208649f54dc9a5de0e042a4850724c61b642aa849f0c2214fc208862315ea407c2d68f91264218742ff85fb04ae14c4847823d206a0c340f2827b1a861d945c24cc3a5de1b642aa8549093e18446618dc91bae3f646eb849f0a92042c2aa92ef0db2330c7018dc90c22509c121853f1a8641126ebc49f0a92042c2aa92ef0db2330c7018dc90822188c57a8d35203e16b4a314dc98c221044194813f06fe1abc31187ed0f5237244f48dd69b93104431186110a7e37227c8c5ad0bfa1872701d08725de1b6428393a70c4e042408585490c22053c2088f91203e3f642d693ed0c3a0edc1c2858b07ce0fa470180249f231b64308853f0822418c57a90e5070a0cb48c4904527da3e44120821b06aa46e618182eb14493e46308853f193651647c851398a0236a2846c7a90d4941168729044a10f330c97786d90c221044194837f0c46421c6ebcfab1fe20d346eb50878c221abc3f687a90822188c09f85550a92127c29f89e91b9337246a18dd7860624fa6e4cdc90d3a11542e8817499871044308849f0a92042c2aa92ef0db229c431384831bae330c2f5908d1fb229c42f590e5284e090c0a48139043238b414d908706023e82846c329027e06448468f49204236d49b78e78a11b43944f48531081e004c04d930f01d5330e208810b1bae4bbc36c8507274e04242a486110a7e330c1c2832d23123f648729011208b4ab40a4813904324acc97f8a04a023090c9ce93ed02fe086c98880249baf188c57a9455203d330e53892ef0db2189c085861108220ca409f837f0d5e188c3f387f10fda442c3c387a91986407c7f883b7214e05542d38dd701d20802661c4110c46189c2418a710a0e4e9c2aa8549093e184487289e90a62425c207801d0136372407593ef00c6277c1818a3f244e282a2fbccc30bee1844208901106fa)))) (q (q (q (ReplayFast.packedGroup 6 0x51fc3fc8501220628ec35783a5090e45da944d48925125042a45c16714895226a44818f29160dcc8f7916f23ae51fc0b3893ea91752249448167126952261b9818f29121b745f1547f85fa51faa44c373031e47bc17e928914e2475c0b38a4928ff0d048c350438eae410a3b6c3a50a121ce403a83f6831f1db40c7947ea90f0e941fc547f82ce05ac967547985b21aba3b6c18f05fa059c944837306261db433c8fb30ee651e43ac892ea8f312247ce8f1506ee194c7c686cb1f5d1db60b392890eda1dce3ac8a1c8edb189c17e81670aa645bc244847b125e24cc49b8689022a14042eb83bf22721df42f8c7ed0a1e1ac2145c3a50e622d0ca28418f8eda059c0b583730dca063c33c837328f23fe41b18f51050e284a0c7d2890eda50441b986e505fa059c0b5893b031e46c434e89ed0ba2175c51d83a50be1063e0b3816b02620dcca3c86950faa1f5c3f0875d22061dcc19286af290e0dec14582030c16284c1469375047e0d8c4f6818f28fe37eaa08c16702d629129dec7ed23831ea48d84fe5a86a110a3b6d411238245bc17e81671fca521c3b6876f22061ea434e85d714723fae29e86b09fcb504433c91c122de0bf40b38373277a3fac1b18fe5127252144994feb942252145054fe5a25e137c2448695034a0b7c1998fe51e5e196c7f581f701e54ef618c93bd0bd63e92a08d1c122de189c231848908f65042a14c5eb1f69504617e8167126624dc89c8333077e1dbc3c987ed06f650d4a1486aea38347040b392892822059c17e8a43146a521629e9440a82329c449a53c58bb2175c57f51c185fa059c944862725de150423193c5290a1dbc3c987ed286a1abc309948706660dec146864d141a24d4427885113f6279c1b193c3282247045205487867a0a1c1bd5485a27228d29e2c627091624d28dbc54308f64f148db546d88f61592a35c48b0c4d51461d6946d27e550d628886b0a7971a540d753c98a7e1aca95dc6af0cba1f343f744cd898e1332944c16b000d48be2eb939aa3630c0420751a5873a4692222c53b0889469627b853b095111161ce85d70889462e3ac898ea26315641d551058b5a0eca222c501088943c63eb890ba2064d52400cae906f51eb634492c48e47000437d87228f3f3dac70882a71cc918b628093ca8ac71fec038c7a90d35001e0388007082913063768702893b06940fe449b8a1611fc2b1444589521e7c82c907d0fae43c2207c5d90d3902c6304840e800f11145388b8b121624dc5388805100211a430884030a7e154c09886b128a21f9c3f887ed09821324265849b093a1e3c3a9878d0f521a6c221862d0c56108421185d5015e02c43d68033000d242e485844494970d048da49598f060f6a266c7a92315111629f8b8b0c22111488284cd12b228e451b849728d525668eb85d70a7e46949e58959149544168eb853f12724f2449944cd888a44145c5854524ee1b749e191d70c220ccc2668a0b050e0bf49fb44cd8a7e46943f787cd0c22175c23993cb0cc60a1c5084445a20a2e2c8f791b10c4e118c605853f0aa604c419991a50fce1fc438d875d0f1e0c941019131146e100c2228769141613042668363286a286a8d8d131126544165c58931171614fc2a28a71144e140430885d7220a46c450493c314561ac44acc3bf080611cc3f387f10f1e1e1c2218959226946c65c58a71144e11cc2eb86110a7e0d2409885010d621f9c8d892890e36134c95d510594e2289c2808a330d0a46c286bc5d7168d335e28390d68e730e5c66b43c583420f1439c43c788fe0f1c285922f22092e2e0b38b8aa9071a541b186d6a903175c9fd5411a62206942a28555195e03ac140820f042201e43619410a2f31a542a2855522f20f1c23f811f0f9e158c82e840d0a621b0c22c54298c9a1102944c6ad23621fc4267878707bd2e2e29f85050a8a2e2c18186b10fd21f9c3f684cb27aa1ea420192890d492e2e3088b8a9817120c3134b8b981652041818b8a9b531ab49e987ed1b522fba5c5ca71022214142a294290d5e120c9e187e70fe203cc077871b0e2e1e8403180ad208a04040a2812f02ae062c1a48b8aa90314141818a710c4e120ca14c53f258a1abc26587ed0f521a94a14946b88065142a14c5d717d9302e3088c0aa51326649e685d71329302e8f78c0b020a4f4a8f7c6dd25dd302ea148c0aa1df1ea484fc68905e21a7a829c5a30bc53f8629f8e2e8def05e402486f6968b2d140124dfb8dca1b42657c1a504f1111623480b308892d163e781ab00e6031c1e580608e3b11a405981570e3a1112571c647202204e429847f38d3a414c32e475388061e3c3b484c921a11156199834d181d105603884150eb22ef40b38a20882b01c4a35853f082a0c6484f84550d621fc43f687f30e2e1d443d487730d3a1d4c5718101056207540ed837b208a28ba3a9d46b0cf21b947d94455a6aa01c4a3c81110a0a51ac20a909f0fe21fb438b87a10ea21ea40c5869d1fc22b8c080812d03b60ac220ac07128d62d142ac853f08221d4c0808caf065a43bc09886b10fce1fc43f6875d0f421d443d4832505621a740c38dfb093e152408581090dca1054944845523dd105629f8411194e3f7c9ea906315ea3f0c20a8fda88ab04fc298845501d603bc03f844b09194a260c3852f0d9a43548f7c203065608fc57a8f510ca2) (ReplayFast.packedGroup 6 0xd4c5c3484b82d228a23f0c57f0c3d1dce1538e7e8cc714e435887f10f7644f22fbc7f10d6110563dd87a10abe12a4231922a875711d42378bf6874f0c0452542db8c2640ba14bc5ff208d03c61d380f1082a29142a592cf052e0b6c231847d090e293451d83bf0a02175c9cd8a5b06b21a541d581010bee0ca4500861327a6294c08581090cc517de34a8359029217dc29782e3061a1b5c34e85eb0c521f547da878f02aa111a331c5d70a02216442d86130d5e1fc43f687ef0f0e1ea43e683df23f61a74331806313da0b8c14180eb2172524450943aba826490450086d70c2618a495d42db874e03c420a8a4510b2216c14b80f301de013c34f924522be040416d929b24aa294a16dc3291402013c42c885b286e4fcc5098b4301320d241028ced1df20dfc77140f1874e0a5c20a80f1075614e427e87590d62500c3f887ed0f761e843d4855f08c603cc077804f0ee6040401b8e89021a287c52b80fb01ee0d6434a91fb05b602544f54773a82640ac8af93c710aa1a7e2a5852d232e4172330c61328f10eae14b83a7082a03c41d5854b0a7213f43ac86b128061fc43dd855f08c603cc077804f0cc20ca40a4852d293e10dc9878ce50ee64922330c0ef01e60424085902b0cc212e41d2869f21ca10d42be861e8cc319843b9d13d109519860278109021650dc0128b4301320ebc855913d0cc11a7e24383a5239a01d45a180248cc328fc50d89f914160d646bc43aba82640ac398915f0a7213f435887f10f76157c89e846310960eaa28cc52d02910eae28c80f3009e03ba078c53909fa1ac4a0187730fe21fb452487bb0f421ea41ac855f08c644f451a83ab0cf2290c7448101282627ec31191fb08de184c7f889e714820d2403f80f114190eae34a83590ab2214442783ab075a514400990d3065227ec1d68851109e03cc077807f286e4adc0c88d7914190e9e330829702d2105428287e1074e463c95381010a960c0c088814f13be1a7c1948149026e043401f803d006e448411e91cd01d6039c1358afb26120e1234fd25516d50e9ea09915f205614b42a5869f090e473403a807b086e10cc82e83a70b16187a34fc54b0606141434f861313be1abc08287ed2272308a470c5d70d391f869328c368cc30a5c0b484150cc2238408085490606241419481490a5a527c5818063208a1bd43f0869d261a175c8a588f724912c0e20a829702d219842a488e1120a0ca40a4852d293e04bc0858303022203ac07980ad08c611f457d8b0325be2f64062905d0eb2233a5ecc1110eb22f645e48b81077e305e1a486330d1d2c0e8a585eb062a3e0257dc0f308c603ac0568329029214bc296812f0bee0c348a5869d0faa1c6c0ab832d07121b6c34a86d70c521fcc3058243206a10e2482c10113be40ac48249df8606141430986af0fe21fb438b87510f524114158869d207a47ec03181870ba2175c8e68bc919862c0a482c101060614143ac867f167a2dcc4828063208a1bd43f0869d23f6175c14d807f16a9241634a83591146042c2a491cd01d61a7c295852d08121b4492293f30f9e0e0c99e48e58c164e4c114822f1d6d238620a829702d219842a483030a0a504c8af8731205614b43ac869f0c261abc3f687a90d3a17442eb914b179223dc924830d13be080495a80f28d3f2d542eb869d0fae1f74881907d0d5e182c21b843908c611f41cd947f16c9198618185050eb22f44330867f187e156434a81010606141434f8b5f0c261abc3f887ed0e2e1d443d4904505621a748fd8063030e17446618b0c8d3f040448389050a920c0c19493ed0bee51441868c17161a46c403487df0e2e411233fc34d230d19863ac8bd128262d7c30986af0fda1ea434e869f0bae1a1460b9131187d15ce1df867e8a33152c296905d076210ca14bc415031e0a5c5178a2909fa146451694972932289a28cc4fd0a72063c35887f10f76157c2a5913d08de289c5158407293d0a5e0c7850502d20a5c9328c06852f063c20a8169060604c45fd85050222154c28c85110dca198408085730d5e0a5c18c8afb1f66176487390eb1f4d15ce3f887ed0e2e1ea4822869d00c617442eb8bf1090e521a14bc1bd0202063c18188e111ca184c306860f28ea528434e87d50fae1f7c3c7874f0e2e0ab41589045052e00ac67580630e4e03ac07991cd0ae602b423e8bf10782110c60154a18bae195c5f884871e7d51d630584630cb210d46768f508cc3063c3ac8bbd0a9604c48af92410e6214b45f885d727361a7460787d50fae1f7434a8dfb0d9e1c6c3ae91030f9a2e34a3a86290d5e055c192860b049610dc23186608a33152c3f486b109961fc43f685190f52100434e949f0bae2fc2a4fc487293b0e942194415882a526e27e92e18a7e1ac43f887bb25c1437e02d90dea93314e427e89010d6204043f893c70f76118c98c5497945e28a45168539090e4f1c0808900a78f152c9e3915ea92b1e6430593d5080210da9e3c52d08661ac41cd93c6a3cb14048f254938c5246daa48c0bf004947ae8f58432a91f1224313548d8af600926fdc69506c637eaa44c40708fa10daa3fc3bf07b551be30986aea3e311948f85411a22e520a944c1a50d2a0d8c16f517782023a2629e8e889497177434e418f831e5224525929b28fe05aca374a4ba51252240c7814f02d6059c9dc8a5b1496)) (q (ReplayFast.packedGroup 6 0xefc3f291f108862c7c31980ad15e20d9c90848919c5e2c744f7815315fa29c40b38a6b20ea04d42a288931122051498781010f4e2c3c582879120b249f458c80bda7e602f407547a793de054c57e816714d604d48af81011c5e2c74a478b1914e22c14281925482a727bc7178b1d14e22c1428187a706520a6c30981531c5e2c744f7948f21b22c623d3ce2f163a15143d393158912305c92281430a5a00fc21947a79c5e2c740a9cb0f02a62be498a87a714d54c565388b05277e44a49d48b13163e2bc41a793148f4f38bc58e861102a62be45388b05297a2c6460594b316262c7c1a8931482a738bc58e8a71160a11cc89f8a6b0c2252f458c8c0b29662c4c58f862f0fca1e9c3ca81530ffa1af2a5ec9ef0a06436260bd48f182d38be29c89ef12c605a4535816d15fa4ea4578913f15f2224c44894bd06520a6c1498343040a0c843b0875d21f61f9c0c58e2f1632415c58754bd93de05b457e816914d644fc57c896320ea13fc449889121a62c64082818b0f46416437a87b523a64e1c03192d28bef52f42fb54d98a72453489954d782620a4c56d54d581b6464a3d3c62f077e154420187e522921e44265853f0f4d4efe24193bea9a70df418954d18582436aa67c92b02ce250a703ce0705520a9c7ad4e079c0e0a8c70053b9a77224c2a66ce631c1a0a9c7b254cb9a560f5c7e1440b88161182a64c6510cae40b235fc4690d7d531e5878b0b14be2c42a62c403092e4a8aa61c46f08ea2af217ac68905ea1f0a9b5d36b02ed43ce27e90f2a983026410d54bf92161e4200ec01f003a004c86954bd8f764e1aa46c17f291a34caa5dc039032d52e604c82128c9f52e47a3864f1e7d52e63298651202552de335829ca0af152424f855b026a41d488793a922be4fcc19480bd0812415ca548530a873011c3bbc02900d905e62cc8179073e1ddc3994e5f9cbe090c379823c9cbf00f469a8d33048215dc04c826b0435357672f8d5ca82f0854a0b82188de31bc4a1c8966856b071c15a54b59ec639841518f84a45b156c09a922ca9671b6497754b188b211741e580dca95f07549975313809609440d052ff80a6079c0434e539c72394c0e58e20a42304d40b04e5f9cbe4bfc9894e5f846208b46c24d5d9cbe357498945cb8b964842a56c37305fa40e2a55c68d057d52a63038214a94f153c29b91f4a94b38747d982a91cfd528e24f84a30cf952861b98064a93f1a5436b5499899e1ae2a4bc6950436181c36753bf81964efc28f8523292b116c945c4eb02b94236006800b046a08642c382a096530f5c1cf4b27846e50b21f0c545211a2cc43428b2720f22c944f9928b1652120c31383e1165542365938611292a2cac31392ef09161b6459286ef0a02175c4f98309211a1fb43575495964e18b45388b24a92318447db46098c12085a905c2eb24150e1e36c8386a90f14e427e8685236a48f48c487fb0caa01c2a1cc627291e120c59392d116511bc659586f114bd50468929410a6a314e48e65309a6120c4a8f6c4f323d93e4627e9438885310a47c8527d89ea49f29a4d351269140463049010a51711a4909488d872e223244cc4f51131434e0a690d2a50b045c945520b89ee4a1236ac551241513a627486d4962b069458a547f8112351aa12c397284951d61208d35047935761178d5ca86f008c008810ca82b16a438c53cb896e4f2aa01c63d24554f665a193f2a0ff11dc83f53cba1da10e29e3c019003e0e5c06e845aa53313f494c4a1986060bac50c538b9f2a0f5c7d3538189024e2a8b6c39d22d94cf626f82e0a5bf14e4358522d894248b2967c5390d654aee23b8994a56f175c32e52b59c6a39ec1148d6aa457033423e91fd880e11728fdd0550d6547b629a84a8a39b184c35951af8a120fd2570c55715c1465e1d884baa2c71cc485d84b8a263034ca0a51018a96186c12185b5087143d631e90f1880e11e48fe50b9a4de03aa6bccd790ff141fe2378beca05714b40a246bf8c5e1afc8684ee38bb2458a1f0d10107c136a60d281f89af322241924cef86060c044f14c1794e2305a661c39d14a5308e23180ee982f1224922852d23d52f6601f938080c306ac0304b91800e27ea25ec4bb235e12f2586c00716192e1e34290f4960700f40c84afb88fa47b252dc0eb01e612040734a4b81d603cc05684630885277e0038a3491b31a149ec48d583924d0a307c11f279503c601e942680cb019427b853d0c1e03c424488d50202494a46ac53d278d01963078065031e28b4a4780f08e2b43c48d846a5a0fa44d2307c065031e28a4078860d8aba001a268c469180510d62d685ab22390ab6096871522690a5623683bf0166305a057d0530b461f82032c065015e03c48978507091245bc2a18505031e0c0c29e8497278e040425694951b5102be0328303031e03c4897850722de2fbc2eb84890a86141435287d70fba440c83e86af0c1610d421b839b080e3004236947e80cb063c0b480f114e2001c5f585d700ca277c28280670fae0c0c3524067a0b2062a032c0f10c4e120c2458463031e05a40038beb17ee0c0c1df85d711aa236428281110aa644e483f87930fda040435886a50d5e143c28887d709a2183c306877d08861d3c03380650d0e1a0c05782ad052a468a505c50505ee1a243be49df800e2fe2482c47d19dd21561a48b90909f) (ReplayFast.packedGroup 6 0xafc0d982e706860c5474b42bf85360b9c1af832d0536066c4538a05022643bc5ba82bf0a0a1d5c3ea91d4914f0cb414d819b22661fec3ad829305710bce14d883d02260bcc4538689299e22540cd8e4f065a0d7c15f929f1155393ea678895053620f4179817f03024b2c1a194f30706393aa67c183030203241ad8278a597066c1a18e9b1d4e0df475252a383a23a42597c06705ea2cba91dc1f924760802906c5830376298a905c34716a31a345a851138bae2e1a877c68d0d122dd2769c5d70ee12d663ec87db01012d5e0e08f0e96a7125c5054b51a2661fec3ad8b4f82260a4c8894b378d12482a59ac4690c2248324b6d2a326a91f26769896d1da62cdc37787c9169e44bc5ab806514e6523c5a984f117c61b748c18feb166a43bc3f647c99da62cdc377855d0c224b2ca678a73277e2d442348b5900ce18cc143865f12161f225acced3299e29cc9658b370dde4a7459a93550fce442c8848b5929af0d9c82054cf9da627e459b94d6a59725b4769ced325951eb627b87aca59729c44954ed3966e142c2a2856508c64f34538916f12de18444b8853f1da625dc906c62f137f26fc9064ed38dde533c29f8611230625d44b483091b8f14143d64b39831e272a59bcdc71da644a48b7913f16722d8459b89fb22a62d8a59cced30a8a29c49e689750a7e44fc8948b39140a2d04282868905ee1fa259cc53f227e1a1496889fd167214143f44ed38a1645bc7698a750a8a483c29f93cd14fa184436c8a77259629fa769d16f1da629c44b74ed38aba29c474cc00712e9371e4fc855d16ae14144b68dc714e6001c5a78be3291e1b645a98b5914be0d3409391869b8f2d5c894913f16b2454c59a4b3996720bdc4fe4d2d94fa175c539425d9d32371c12e8ed28b9734b42e544ad8a7a12b29bfd37f12854f9e0b68a02965300b459441218032008c09093e69b2304140c582e91b213a2e74c81d51d1512b627a84aca9e7066c1a18e9ca9e320f40b48866a9df04dca76c03702190ed601f83b4a6a705b437741b586b644da0d9c1b526a606cc2c1800907fd17a62c085e88deb1bd409654d782ce1bba19cc68d022a0ce4a6b54eb8a8a15a2a74ca0502d229faa73c167140552c697780948c2b059c53e40e38e1e1cda04bc159012e52c4071417987ae00b430a8178834701242dc81cf034553962a392dca6f34cdc9bc52bf8076485a312d0e50c49268e20d89a2a3df04d495f5195831e2b1409a8a4902da30fc2a2919523de495c61d51ef86e653948f78c3ea9cb05b452454e38b420e84397c72f02ed2d2e5a581448f331e6493e52dd80824b728e3d1cb0a5e471a94ec0c9232546fe8dd84ee8c6b18d48df47998f3247c63c791f089d34a7427454e18a824f32a6fc54308f610caa6ec22f1a4d494e29e84f524a5536e878827720a11e9e2a587a69c9f393c74b81bf1e1552f62288644a12b152c28c843885af06140c082d69653166459448938b7617d412f88928f63431c21d90950ae21ec2a53c36701b61b5c295852f08c213ac0b254998a7a4322573c30315cd4bf684b85ff25f951fe24884b9092551b61518f76a6d7140492a50a9815242a40bd4a9b8fce04043b4812f0289111654d844515294c6e1a290d8a1f714fc27a839d095243ec3f693c8a2ab45544cf52838c9a1aba7f2c10124a92b6e3bf87810f1e440c7f2489b831e251a266c32f05fa0a4c34484cd0a261ac43f487e7098e226a266c68906462b6c2668760a2ab252400389969e5b026c0704a8186660cbc1988a809e533ca479686491e55389e84c80a896ef0a9c72b4b2d98120e745f94b25a78a054c2ed8c189387107c99949678452389a3f0c5750fc11bc61f2805507991136541834516ed0f860ac844c80cf2cb41f0806717c6259a033cb2f07c21bc436c86ef00ce2caca47896680cf27cc18483e122de2c942eb869d00ce1f5a378c6f116610f8659783e112cd26fe3c7910b293243424cdc54328d926368b7862292a343dc9aa49398ff222249fe4621a0aa4baa15ec98d12a20af43108169127118864e089bf12720c0c28286210cfe270a310c9c112720c0c4d3899b0db243fc33c85211f6602542b3862128fd263615e89a7227e266a15ec2bd12a226343ac89c0857b263449c811305d20a4c8aa89c3068e1a3494f82bca2ab263449c89a713360ba4894931b137d2176149885d226545068a0915506fa3c5a8aacf3122830e0c1bf8f0a9363432c29791ca934f269c4a8818f1381269e4d389c1026a472c4e18685276e1fec3d491551271269e4c689c1065e269c4d8935522821f9a4d3c9a71382263419787d522831d5c9418938934f26344e0868905e24dac8a0916f134d49368f187fb0eb6044c926536b931a26fc172931b938248a634487c2a1b30a4c3b34e61823a40ea717d2290dad12f63ed84bc9c1715043ed90b4963b119c97594a70f651cfe39f87b092bf099c2e187c48c4324e44af8069134d06e610e862080bf137c167805d80be06e402e84ee963308dc9b64b139cc2382c1538f6287df0fbc2f54af1805a4dac0364893834200140bd48918a5e059203ac0f301de05240a1807b00ea4c6a3b6c487075a1cc41d28b4302121db49f9415382a6258a3d3c329221d1a2e1ad868a82a738bc58e89ef02a62bf40b38a6b14e24efc5828b130f4e2c3c44884650806))) (q (q (ReplayFast.packedGroup 6 0x234c44593ab119645bc40b88250d120bc49d78ebb134d222e44188c90ab604d44459183099a233a465d3ab1196203a469c00711924eac80048c9905e244c48348578416215c403c16d100d215e331820b00de214c489885708de13f4975816d10a1215e4648b7d10ad23263da910324a1222e49184a10d6e4f3c90385491229213628492d48cc7082c33188339116247a331c06f14e220ca037c20b00de1b94464885b0cc62132464d46925ce40a40b6930c918b044c50548798a9e100c4b6406f8aaa12842a2806f10f221fe09a920690f3082c43c888502ce218a43cc5890b0601bc31f946910a621fc43a888708da175c3179213201e21e4244880e90ff082c0328167100d01be105806f109a23ec28293af11ea059c7f588750fda460c3d4909f119101be1058853077e231446993af08da23bc9d88b5100ca175c43f806f10f12d462a788851232242429f935502625312477c545072a0e642c4857b274a187246ece7b1b6e089477a48d3a75e151491680110046043492048c590a60efc2a2854f003e006446288cb245a4ebc46980e106ce40ec087880710660af440b85d716a5234e837921109be1b1490748c5900e059c407488b82da218a42bc16d10ad212676f8f2704463f6a105c81d041623ac47788e711ba2d4444588eb10a64eac5c285d911a62314280846d23ca1f7483e913500d2212246ec8eb11de239c46e8b5091df23ac4298b8308de2d44477853711b604d447948ef91d623bc34284fd247a0d1c1a58b78970723ac27e820b1116214c2378b830a72157c3db87a91dc623145c2c5890b064a7432191c697072d444754b7d8a124e9a5bcc8c5253a22ca105c20b1091237e27e86e38a724e82105c8eb0416231417b81130d12237c282881d10a6153c371946911a60efc3be831319311b8e47588532756239c237853921e5082e46f881d037a23ac4298589003e160c37183cf08da51a45a8929d1166086c32186331dde403c102820b04123d0c7fa8249048e374c7f48ead01d20b2469f812b1f452dde9c192ad203d0a5609882948dc723ac282881d11a61b8c8c18b508dc7214c9d588e708de1624475858311de18fc371862f22b6406c3ff84870f764bac46d48df903a23ac4298395072e17442eb88d3275601fc47383fb08de14248e188de96a301944384b2f8d62440c8b2489186ca432c08e889092270e541cc854b273123ce2ad84a111e5244667288fe921f04fc85e490d8c5e1e22479c54b240d23762c4858d0d56151491648cb823a007c00c93c101c241ba447c113241244ca218c3950732152c218487b85260cbc7aa4853922223cc489888f11ba214c43d9183099a232a429c853111e059c46e48f390a6223c46e88f3121a2cbc3f687a9121e2442597c8f31fd62432479c395275a214c44788f311b9243e184868527b923ce0b6890e911f2cbc486858d0af62d44465867712220e5480f890f09fa4b7c29c87f10fda1eec3d4855f08c6223c479830310a523ce488869d0cb63c52447c911072a0e5c171830d0d3a223c2e885dd235e23ca5a8d2e712220bac3448395203e1f0c4874b319bfe378c1528b76965f244427b926510a5283e0fa94ba941b17fc99a49f186622ed24c1c301060627c23c4c3bf073a1e22455c41f1b55229e0f894268bef17cc99545758c4617e430f85750b5a448432145638a7217da0d9c35f06b6158c0d983571155158e2b188a68367158c0d988a692fb440c7f541b386be06cc1ad8983065a521a2b3c4f723fd158e2b1897d0ace0d5c1ad835f065a2cbc5068a17170a4b345d14a0d8c4e11fc506924d16f64b445be4a0d941a4b445074b2f92fa159c1ab835b06be2cbc5c28bb1174614f430886ad0fda1ea481e8a16965f159c2b1897d06b60cb48da87f922063fac5ce854525a24f345d2456392fa159c2b1835b06be0cb45cc93db172525f62b1835b22de06cc4be45678ac60d6c09a8545172e453c2b34b218a7a4532576c4f51163175c34d456383660d6c1af8983065a158c1ab835b17061a3489987fb0eb628541ad835717060cb45a74563a36a140434285d70ac522be6c18d5b043e35d21dac3b5028922ae5db94d91705229e1ab835b06be2e045da8bb322a6284a0d9c35b036622ac5d9835f06b606cc4558bb5114e0d5c5c0832d249922ae9df88a706ae0d6c1af832d0c8a22bc5c28b7d0c5e1af43fd87fd0f521e545c188ab06fe04d4968924516f522be9df88a706b60d7c1968a71115e2d445db48af914e0cb428282f7230e1a2445382f70a0a044c1ad835f17562e642a783bf0bae282c28787e8915748fc5f188af11562dec86b8b92915f2df486b8b949157141431787e516f20bdc7718fb129622bb2453c35f06b6285c1ab8a07065a44cc42e82f38ff2144c9cf41b386b60d7c19681b30a720bcc50b914d23c50bce1af835b0366229c17482f2914f06cc1968b5083670d5c1ad8a0709fe22c4457853924ca2dfc09a907521a645fc82b832916f62c840d990551fc106ce45888af0abe50bc23181b316f90bce9148bb6857f3da4699419b826a491202ec19b00ba0cb41af835b057d06cea0680cb250901760cd829b05662cbc2ad80c91206492c0d98529027a137c276805d0afe172410c827e857f27cc5a88b30836703244818279050204f48a1419b85e60a6c15982450336) (ReplayFast.packedGroup 6 0xb820cbc03d032d3ab62d792749b87370ca608ec49d3b1d743b54165823a03240b24e5b9d3a3c640df81cb0392396c7da8d210072382a30bc6110c2e4d5274bc2931ea53a3613594b89d17149c24f851d23c242941f384369ca709a40db4de38396378a260c1cb0982378a15ac24f0569393e1bf90e28377172413981ba9c7f079c0db4e318ae24caa717ce1f1c474d2c3a04e21849a4d0270fc24d268d17d612685f521511dee251849f25291c263bd87090155382e0f981969bff170c2d485e49bc716e49894dd58a52477a6e9c06d000a028a46ac25311a919ee2d8867a9aeb127c25294ec98f3127c33c8c789acb17e43214d55808e01b26a5c5a5294534fe294851d0291345625184a5054133be26b944c99cb1c040524ce18e6e1c3c05c4cc7843a088c38c8d4a997f3c846c282291d712396472939304423b52656c8e51e2131b6636822b045e08847184c6d982e359410f8d7a982f088c1168d5497ff08ac1178c6c9763429c078911c916f22dc5ff4bab89f24e1204bc459012e114a56cc5ab2945268e24f941a81bb006400f80dc918313d456c48bd8a9647aa20cc4191b5e3ff420e900691730f4c4d144538aae138422985308833106480c841b1b6d106620c841f1b6122de8ca8c40916b41241b448af8bea097c45748b38bea097c04888afa68642c40bd486b850e25fa420c8af108238e41108e2a908308ac1128eb69023210443588b702462042435c84100de23042a293af279a22e431688b4908322f443588b302da2102435cbab10d622f40b488409757204403780cb036648425d1c81d050e20424d3c61112dd017e276805e889b2a0422648f388e6269a01ac03511e51ad601486b4919309dc4644b97846a21d219cc2e506712e5601a94e29727141c7054b8585d648a2489c22b295d1db6489876c9707150c60b44e3894a138a47ac5a111e9232e11188ca96fb08dc85b4b798bf2447a5abc2c105392d4e01c92fe96a307b49b8491187322442307c3630c1d2c76910806e924b249403748a78072229a14bc239052d02c604f80b08c13027c3044ae3997e01ba20ac4f30829282e2859178855b140c15646058c0a2b8a4d3c4f722d91d4e2a78752934b07dc982496d8a0a4752271c4e509c51e2e29d878a92234f1c03748fb85fa33ba47ac035074506c60d882de8777152c2a483ba91e71684934817691bf09d477b48d38b3e33aa465c24b01264d5a464c6cb297903fe07f889e9143151c8cb41cd9caa08bc6ad41c59142071472981c7039a38fa450c8a11d1607440ec8e8c9143388470f81df1c4507160df81c516ad22360c1813b10fe4ddc109801901aa0ffa445c55b0a6213940af4887a5da24ea43fc1830016007c04c83fe90eb064c0c8857700160862438d4b9042604f40b048579a3a33841528d1490a7167c998483b837e0a3c3a4872b0dda15b6675856d262520de38586fe905309bc99d47a78af246123d2c33f23591b0631e94a689d30d9c31e80db09d2529c3608e2e8eeb01940c7881c8e3b151c9e54699800e241a331c7fb22c1132634481130f4910c62188870894302cc3198dd4886305b441d420b8bb644d2091c395073212242a18432810305a4442406f8102048c48f885300de242443184ff285e242c3da406f810201bc48888850d3223fa091c06f0102082c040806f0a8a16242c686ab245a048a105d1290247048c44240818862082c040806f10a6198c25084c909fa16242bd86db0c3a05a40988851108a0d1408a86110e3a2c74420835d1959132625088530cc611bc27e843104160204098806f19ca05a436d885106b2184420192e3163a1ecc2648cad0f1e4972250c081122201ba218c4310416020433184fd19ee214c23781310b1215ec3ba89130c3a05a4250477580de51a480989110919198e105808100de001c48889068863082c04084310cc6001c464466390a601bc040813109fa33940b488ff094321443088cc7163910c6040820b261a05a43ba420b8102048c037415b83e6510a040c06f094202042aa854502b644a443f415b80de02049d788530b1216342c1857b0cea056c43a94690bae40a436c863f110e18bc812415ba756203a040c8530102220c23788de810301bc89f866302b60d7c9d38081012a0e142c6857b0cea008c14f8011065242aca1b8b30810301bc0ad835f227e020418a838a810315ec2c185e500de056c34c91270cc60e5400880190416020435d8493086226943d3900d11420ca47e247a78bb22232105c06f02b61a6433193a706be008c2c6913f053e162400f93a90436082a34cc5890af618743d3861e841715ec2c6867500de004447f939d114206549f58383286e3ea479b883e82b7160c0ad857b0ab6198c2c4863f0b1a04d42509207274e19d42a5820a82b7198c9d3806f227e156c33186990b12160c31f858d026a0044250857b0032025433d86db240e152c30e882927524e340dd815b215642140fc80ef07e6178a414c0952536214c1c5832d105e11bc41b8685247a14d415e466380de44fc0088589003e160c2bd801909be449c837903b0c7e0d6c0dd80e10cc6205c286809500fe07e436d938d2155205e26f9127026a156c25088168cc704d42ad84a10cc6205e2a492068cc720a409a88f3041715ec2c185e50b121b6c30e908480df082c037866310ae)) (q (ReplayFast.packedGroup 6 0x51aca4785410d1e1984313848308c652cc2ed8bd5179628945ee84030bae0efc89c850f1fce1e4c92e8aa08bb70b8c250946b291e52cc34485db149228fc29f85010fd1176e250947920791286a35948f29664bbc620861109422fa42ed90a71e6e407c335871107060e0452e850f0eca2b5a388c627090652cc2a0946b291e176c79b85810b0e18fc330868f188218442508be902ea0ba452e45dba8d61504977948f2966189c330868f09063134620861109422fa42ed8c2d163e08040318b930202297428182e9022604b40ba87110c5247c258fd4b328d6523c2a0868f16d2198449292ef07064b0c00e90d316ea01cc71681fd034e084a2edcc410c2230b458f85db05ce1e5e7d083831f9d1286a59862709063134a478c41080651ac61683bf0a821a3c33084630a0e127c2aa84a1163e2ec42ed87971ce618a47a081bf03a23aac0ba8b0f85a20b3c2e544a1a8d6523c2a0868f16d21984a5989250c4e120c283830d0942429c79b8b770b0e0ca49ce93ed26c6086a250c30d0942080456b87db0f811a3e2a08507240a169c57944a1989a3bbc1008645176e03a425046358c4e118ca47946b17b62ea44df8c19148e0efc3478ac3253a47e45d080ad069618d2347c3bf0c5e04441a68131052a3a9c3478ba10ff21fec056835511121e0c192820b040632bc587435386a602cc31a4ba997b6523c3138483186631b49aa87e722161af4913834d17524a745654c6d8c4e120ca478c330c222f6c2a0946b0cc218c45d4929d06aa2b2c1a6813126aa3cac7db87e70ca21d741948fe716ce48146364bdba91e51ac313848308c63adc527920b17b53ade31789bf17a63064523868d077e140c8a4851512d526fe317853f0c2226fa753c34d2769082e281806904152ec696d8bb1284e4ffa5b4c57d25d22bca330c50715ea10d4579450fa77e29c42a293a9026a052489f832916d214142878bcb0f9219848ff4b6997d22edc5ba82e906860a0c8a0450f865244fc18185d70a1e1a743308b688a1f0efc2a785d706061a743eb91030d6251bc28788c5168123d631993d088a7016c270853108a63cb2397c72f11e92c4e0c2817f162527be6958e6303b63f5217cc8fb05f60be44f74e558a5a4a2a724cf511cfe074c6a34e459c8a38dc116946c9c8b0a8c981433f867e3df271bcd591c6e08bc72445e98af217a219fc33f1f6538e697b92f49c57210467282a3193d092676f82211b55071e0e38ea704923a1a0e3c247049e3b920e0c1c71c564d6c0e08f17037e3a6a0e0c1c12545071e72c8e4503ba071c678935b1c4938ae7158d1f03a2342a715c1d72431366e1cb839908b201ba460cf091b3608bc7c1453b8a7623026bbcdab1cc608ac7934a8da8422a341a58ad4997f32fc6bb8e2b0442369a715cedd1aef08bc1118d769be3160434b93f498fb31f46f843ffa3ce0ffa6f8ceb71c711d7e098834d0ebd06260c482891c711d7e636875f236931b66f8832492cf31b44b34e07869a29e2701c2211bed064601c81e7032137d61178eb49bdb3b5c6f682a51d9935f67608d7d045e3bca6a7cd4f044208a46fa4d4f9a9a088c6a74df3842a084c2bb90ac995b453484690aa91cb23946564df19e5e088c7f8421f843e08ac6bf4d579c8a3b0c1128d8e92cf380c6ab823112cd355e6ab82271ae131f69cb8c7c993f35a41108e3298fb38ac1118e5498df31bc63e8c589923381c7a18de4990308b46ca82a31b3d31f663e822d19220a8c64f4c7d99020a8c63e4c6fa6e637c4637822f18d537c615182311921377e6ef8df11be60a9c77d4df185520a8c6f84ddf9c724c9c6ef51579ad639141108e3498ff08bc63f5153839a38e28a7c22f1ca945362bb8579233608628a1c1e9214544d601c8190a1e70a7486d85870036086275bd3951d6d1e2e201878aa1df4c04116822b1b6d2e562eb8b948daf1a9c33386d6a1c746642474a6d94da297c533413d8a8e156c09e8409215214c430c943ca18b160486250d7800e054a85ec03d266e15e469950b785d6455a068c0d12375118629586cd08c142c636e8568a153151c901509f8186427609a917e8f8f1ae43e3865ca11311ec2a185689c0731b47208ebf044a362a540c53d06122186342886090f70ccc1978a9e889b0b9443d433f854639fa183d0471c050c16540844d06860d2454942ed867e0c1c18282ed1445339678a8f050546390a5ccc66b16ad2be608e836123d12bce80f908919ad278e9dc89e302da059c4a949e3933a05a44a440e184de013c22880e901c10d062ce8033073d038604c80e0867f0cfc4f1830713dd0cfe19f8af305ee2bf219fc2ef060e2be219ec33d067e0d04542433d97320cf455d45cd80d617349a146f999ca1be237bc0290ded415e2a38ae0a0ab151c8c65049859613ba369c06f0c861b4c31f502583d2237a38cc5af04761c62807c4f1213a400694b929b09e613e452c4ff5948a1c544f64fa984ce03aa7d1c9f5170a280a64cc6a70d52445c939477d99321df27b4c34315193d86173829a9eab3eec7b2831b1dbd3d0e72c82a51c99188631093549e6f501c9524efda77a4b7a77bd1fb0abd3a5e1748e969ddf0c349114b15861a2c5276acff91f1a0e0c7dc4e05861a4a226e1c303020a3812126cf611dfa093412c8dc28b4f169c2d2911c9d8b175c1564ebb834a) (q (ReplayFast.packedGroup 6 0x426a5e5d2250fd92ede6998242916314044584ba98c7e114413c47f5898a1fd43f34ba5958a18b455d4b9f8c222ff25cec2311e952e6e3e79418970f0a1c4a24b77850e2e7a5aec1ab03f9177619785dc96b713344c74b59893e39e49f284ee966b0c6446f82de964710248f549598c4e118c2a08507223a0e6c25c912f133624cc49b85010bae0efc4ac8662963f11b41df8b23233e1102588c53f16690be61b982f885db0dcc1764b0b845e305a489c4f7230d017e272805e8683107c1a0416586c205922cdc59b12252c262a3949c882b14d420a47ad8a7a1eb21f0c55707c121761a3885c8993141426449f1866a27c2312c5ab0c492b9e0828ae6960f063c49345cb8aaa45bc4cd85ca9603169c2df4aff8c9a3fca55fd06116ed29461b386369483290456b4a438b4e178a520cac3166a2b2a50bcacb077e2ae231bcc990c6d260e14393f685bb0b4c16e496b893e2d623b3c2a50ecd180e8478602920b19cc2f848c5893e10d4861450f8c22143a3ffd0c10c3d1f1e17d89da8f8301bc93747bd873a3f0a3cbc54f23e91df601b923a8ebf036c8fe474d8e1e02d238fc61b267d1c461ce8ab88d830efc2329170816711b405946b78b5a0fe203ec07d03f90ffe1b386a5027601bc1ff46a586ce1b0406d84ed02c5197e11c94328c6b0924793456b8b0215aa2f8c63d00de445a2eec33112f1176e14987bd249e1d3426384c5208515ce14389788ad7161c321451581962412105c46d0415143e23a865e81af485406b802488af0d9408e86950ab212148e591c702c614a429784572196158427744a1a1ee489a223cc470c5e18c45d243a7a80a12421abc46d256d0d4629c8ef686170cbc149837b1d3a0c8a0e0c1c1038902ce0598572855b0d34098885c85130a2461b82ad157e05a452142ad94860ab41448c37187244fc5c28bce855b0a2461b816d17f10a26144830b18721b641ab428985122afc61d835117f244fc1568a4286a30dcc36e830b94860c2c5fc8c390a0a0c241d38c3b06a22f3c8cc833b222630521d3cc3906160d5e5fc8289157e460c2668bce8617290c1448abf225230ec185856b0ad230e42858523182a44442eb9151179d0c2e1448abf06162e740d9925f0192036c871430b85122afc8948c3b14860d5c185925e86af0a2455f9129187618c412294bd14860d2c7fb830b86ae0ab69058bce8513290c61c83a717f20af4250923f182a111c58585dd061601a408885eb1e8e0a245ae94130a8a49dc0808569185e118c15644a1888e2c2c1d38bf90db230ec61c850506165162223c3a717f20af4088809514e230e460a85d70a0a111c36c8c3b09420e1419691b5170e1ffc17b871f179e0d545ce8131052a055c61780ad090603ba250cc3906fe0ca458d86790ebe2d72223cc390cf20c0c7d94351888e0d445ce4447857a4a74223435186a2111e55f83a7831e30e21a8c2bd0c620d442238c3686a3290c9df8c2f14e230541df84a10ffa1e5428183a708c60d42250d1090d7a2f3c1968e60888f05b452143a78882111c28a80ad12d641bc08e8bce86a31adc2a28373216109c613887c485ab090c11e843528c10b4e16982d50b95030e28085dd074e01a435287dc80e3189c2418463291e51ac25086350d0a030c1a8850f0602176c29f89bf0d5a2c043f685010bae01c22edc685278a2c2431787c68a1f51ac2a0948f06a2030c25086350d1e1984313848308c64bbc28793c50f2d143e29f89bf0d5a1fb43d49139288d0d4606184a10c6a1a14a35948f0a821a3c33086270906118c97794b306a21df41c0830d0a1e14fc4df86ad0fda1ea489c896d146d143e34287110a0a25b474187d50c6218bc8858b9b179a41048838abc86a3030c25086350c4e120c231948f28d60c0c1a885d7146e4b4438843518d0a1f1c31787110a7e1ab43f687a90d36140451b40c3894218d4342946b291e150434786610c4e120c28386110be21f0406182eb1786176c5e640c3a8d6141ca4786270906150434784a10c6a184433085f10f822da4a5989250186175c3248bc31d06131c70740c38c22143c34e92db0faa442c8b091b5179a0cb41a880c315791f0618687110a0a0c0c741864d0f27192478747118d0a290451a85db8a02175c2ed45f18c221a145d893c50a1e0c045848aff0a02176e03886628a1f1844309869d0faa442c8b092c316b51286a47854128d61984a5985070942143c2f886110bb6306c2eb871117624b0a388d46b291e1a3ca59830d14920c0c1948f808be3143c250946b291e150434786610c4e120ca5985f1061a1df41818a49147e29442eb93d1204218cc50b83551dde51143fb45f1a8d6141c2a092ef0c4e523ca5986610d1e12842878b69124a120c24f8555176217c45c987db0f821c444c1877da10e05d487290e70c7d1c46080806305c60e0c98782431aba1f645028a7f0d022b722f8d46b0a0e1504a478bb12966198434784a10be2260c5889481160d17c62ec8f411a7a074c73945db8c2618445b1450f894251aca4785410d1e1984a5986270906143c2ed8a49147e289430885d705d63e822edc5050606421c87290e70c7e05d43088c3517aa306c2a786890226175c1df877c8a1f128431384832966523ca3582e30a1e184461a8bd5183629242a785d7077e44e42f888c48a1f4bbc1c082e30942) (ReplayFast.packedGroup 6 0x11867e183c5a20a053490b43c38caa3f521e0c41d08363f6c95f8fc285db187483d86b683773f740708dd083670bf43e341719546213c5fa41659606050a05dc45123ed0136064836724bd00be0178135239e013203cc6072981013601781b3009a2cb403c80bb110e058606480ee81772cb4a6b8fcd01763c9c1438b7708d22e9a071d323183e11cc61840bb89a22fea03cc02f026a0134596807902ca472c4434079809a2cb4017848d00de06cc0a78079079e0bb40de807f1a5602ec095883a81771c8c0b84079a0ea06cc47190d30286301c0808c3b27a63032026c02f026a0134a0680cb09d634dc22d802f009a032c09a8161065a3744a068117023a043c83a843d0366053c6538ca9090206ec5ed8245078a118427685d30a063dfc793828d017641d446788cd15ee434c0a180eb00f2043205dc68d22661fec3ad84d529560f041e1931301c602ea2e9d20b179113b642d885921a6515c5928fc288c3248c58643c597f6238c4738bf121a6515c3de41bb8902374427684eb087a32ac23093290d9e3a94225804b1346515c3a38fc3043a36ac019808f014620dc05b404d809a53540d98bb5133901360dd81b3078a3f344ce8bdb01b6091421e8135009a11cc4d943c5836606ec24a83cf13be174c06d94d5048a10f409a804d9ba2329c654816102ba2714196810f24da24ec28289c7131e4edc3fd87a90eb6135402683c48ba753545de8a2f2416303a1e2c11305ee2d1c77194ab0ba60f124efc1bb036604d45ed811d02ba277c4bf4bdb86d63eec4f88be706962e320ddc13509d206cc0dd8bb517f506ee0d9813509d226c40dd8bb590d63c9a0ddcbbd181a28bc34482f70a0a30ec29f92c4836706ec9d481b3228e221e3228fdd0c63221c3188bda910f312c3198bb4836706ec9d49075227e04d4065940b24222c74443848103662c364908c3f21a6515c5868fc2910f032ca0684eb08b6147c88741bb965a44fc8a381bb1f9a221c61789c68377451c09a868b227e271c0d98fbb06962fa20d9c1b30c623f742288dd102ba046c0dd8ea504a23c9a617d20b131d2fa61a38b8097cf2f9c1a18bb4965b12447e68b491365277e95e8fdd0c62271a18bc9df14790bb617683171f0d2c965228cc314752c36628839d18552c165868152948301a44d4471195861c4456749ef9452001c51849b7927a001c49a48ab9296175c4aa47bd8f7a301a41dc3131f0d1ca600389b6839717fc8088d390435041e8478530805f00bc08387290396276461a87ed0f520e2456983590a0a47fc54e4729820e00bc0e5838906b20cb4394800717ca04c49aa87e70eba43f23a3c623185e3f6a394c38906b22f443ac8c3c86e326cc003926a83974bbc8cc920f09ba072c1b88fdb28be4e24394945b0b5e20ea394d45f28b61ca22b4c4951f99041e2b489ef1482041c3a39016820f4bbc91f9457020e3f0c4e989d7073a2742083d23f25de515c7e18b05020e22ac7ed4107a5de041a582c28915622b0c7f585d706124fe2520c9ef0ad201940b38be9206d27be2b489ef164a2aaa4f7c569164a2fec0038c0c8ad3278c977856913de46644a68955057a18b44a549ef82ce269e583893c8ad3278c97785692332515c5824569932e4bbc8cc94571f86001c596402f805e15a44d392ef247e2c9461c927713de2904623cba515a1290619a853f16222904a4c8ac693df2b144f78ac329320a2261cc06502ce2fa691f92ef28ae3f0c51e8a47073a2952592d23f25de515c5928fc300ca2fa2592d23f25de515c7e18bf317fa0e746044b0597d23f0a577c611154927be45b834d066a2a924d3c02f25de269c083c1071fbd269e8cc85ef9fb617bc7ed8f270cae19347ea8fdd0b7a178c2d4824290773f5404485ed13de435a394cb251fa915a6017872903973c9c1c68071012a48fc2a2920f0ad20fbc7ea85ed164a001c0a981e103aa072c6958e6316a63a92394c02f06e23f6c79392ef28b64664a2b945f01123f5469585ed164a532c0f08007160917be30989a686e34bbca2d919928ae17ac7e18fd511562c92017c02f0e52188c1c48f27043a0dcca098dab06e2091441d92f90b5e313476f861d2886000c2f781bd1e9920ee1228dab1e4e0874731823d006209ac1328dd110763a921b8c38d07123c9c3118371061a0b2439a8e5f1d4a3f546e881cb04a22bba61ad35515811ca60178fdb0e5230ba60dd0111abd1d1e3088ac08e533c9c7ed938d2586504c01e8c38805f306c61a8c470c4608741228dab1e4e00bc9508fc30066313411e8e630bfe41ec7ea81d50b361cb439487070e8e33ec1478dd106ee09ac7dd402f9e4e36ac3118e0d005e313411e85ff0c3a16ac7ef4c4d8c46087497c85af1dbe4c840488e2f1fb9311e4f18143188e12cc7ef4c478c46346c2a48149029a0b5421a8d350c3a4c442c4905c986b3f6c6178c351fb630ec617814d1e4e090c61c93de987718445fd4c399c1630de32b8fd4986b3f6c6d5824323c23f0c20f8bfb29162b02617c6130c222d7a60dc36f151a3eea5d2cba515ad30662bc8d18982f181c3554c158d0a2cba43fc87f1bad2fe603289ce97d34d845524bdd8a0e266a27ac4f514061a142eb8b2e8fff10d43ff4bdb8c5e2e9a5e6c22b229d1a5e10e8bcc83631a5c0d84bd5a2ea46925e7c2a31b012f366ae92b3086a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a921d0c06d017200ac0178dab08563f0c0198f2708220c7c76f8b190ca23f5218fc0910be902e6036802f1aee398c6d5842b1f8600cc7938411063e02e47ea431f80da00bc6bb8dab08563f0c019802b1e4e10441f987e30a3101b67938fdb186e01b412aca0f005509261f983c4837736ac01880b98fc6166a036cfdb1e4e0f0c7ed8f271cc636ac121806d1d4a02e461b406d80623c9c116802b037e234c393872d08761c1c2fb806c817300ac1f98e631e4e08b4029935b03de0a6c0e88f8705864c3ca66406d99f619340dd8ede80573c9c01784111a5600ac12a806d043a02e47e68dab049217fc18f8fd503c20f641d08dd11c8e4cd47ee8ea504a61bda1d0c029011e1be4a1c431f9a563c9c015825500da087405c83a11f9902e610e85af02fe00bc208842b1f8636ac124802d0bfe0c7c7ee8e471ba2011c04780a50e061bfc3bc870b16523f5421f85bd1d4a094405c843d0da609b4321431f8bfe194488f8fd480db09540158d2b1e4e01b47e6831f082d0e7e0f288de863f00bc01582551e4e34ac0368dab0052104405587030dda1bfc21d831f073e3b7c3038571087e3a9402481c9048e068221fc5bd0bf216bc0bf902503d2446c8288643083b09cc369439f84aa2df4015431f9b5634ac7938fdd11aa3a9428f8fdd1f9a08dc5068dd101da47f421f897080db00bc208842b1f8636ac01680ab0e061bfc38386ed0ef21bec21d874b16523f5418f8ea50092072446a8fdd00da3b7c30382470ae2068218fcdab08563f0c20885c303d244641e7839f0ade181c7638ede84ab00ac6958f27005e10447ed8dab005208bc05587030dfe1c1c37d843b0e960c7c76f8255078719647e6431f845e17cc3038c3684ab08bc3268fdd186e01b638580290b7a02ec6e88047011e01b475281c904a201ac1478167016901b62de85a920d607a482885e6805734ac793802f0822398c015806d1b5635dc12a8fc3015610ac3818fcd0e56166c7ea8fdf063e0e863298b791fb90c7e2158fcd072a3c9c68d86531fba16f438f866b19da5332036cd2b1e4e398c0e9802b005e10447ed822d11a61cb438380ab1b5501162ce89c280771ee4971402f863e3f0c01783ed1faa00ec1f48fcd0cb63c9a017c31f1f8601141d080411e4e2c9c1248dab0076011418f8fc3074201045938edf012234ac7938029079e00bc7e683e71faa028c0368702805f01141d0831f1f86010479383c3005e105e32d8fd4878706f469a402f9a5636ac18f8fc307420104014804500760f3c01783c30e061bec3bb80491a6a07a475243c388ea02aa1d0c31f1f8601142d68fdf20c6533433590910296152433e4045863e3f0c01d8fdb008a0fa41f683c31f9901167ed831f1f8600ec79380451f9a0f9c61b40459a5636ac01d831f1f863f6c1d08f27045e105c6e885b500820eec8f0817f00520e541e7841d01561c0c37d8d3320c206f41208777013201149f990a088c308748304417863e3f0c2da80411b5600a401d83cf19f61c0c37d9439037a34ca1d0cd2b00520f3c73182311e4e074c429872d0e0e1bf46e9431f807636ac23085a100723c9c3ad8fdb0ba600ec23083cf0b4236ac793875b1fb61adc1f98fd508c600bc2ae92f91dbe1d1c2cc80910e12105c29b8033194e32a467d87030dfe1bb43bc843b1bc60e8470f8ea5270e3f740f385c9036e1ecc1398769063e3eea35bcf271b563f3435b841b00661c8c055856f0b321bfc7ea843b1632181c76f475b879e0d022d0c4611b5600cc01d83cf005e157473185a11e4e35dc3918fcd07e63f542cd872d0e0e33ec3a3c6511ba23f7407492bc8e4700cc20d921d01551c260198e27073d1ade97c863480db078437d865100da35547ee80491ba2487c75244619b5600ec79383cf1a5611841a08fdb00663132303c091265605ec75282450496170c0f487c51ba10d06019822f083e1c241a044619b563c9c0198e631aee074c0bb8af10e5a00149a543c1807a050a05bc41b266500ee6d58f27016e11847e190a700760fb47318d771faa00c42cd872d0e0e33ec1e08dd11f9a17be07491c48ba70874a164569811e378c0258ce08a3f3b7c0488e1e8a331464731446188c236ac01980b71e4e31346d580331e4e00bc2ae8e631aee1464396870719f637441e0931d1f990f061e080aa8a3305dc2cd81bd037e3f5475285a3227511862308fcd1b563f6c20f859d1e4e08bc01980b7005e157424a80e9015637440a18703011e04043bc93330f5e13ec82d43c58b7a0f12230cfdb0cb23c9a1e2c1f522e502de05b8fc3078a34ac79380b71f86429c73181d31aee0e542308dab00523f6c12188530e5a1c1c67d80a31ba202340488edf0286515c0c1803f021249bc10940b79b563c9c6958519016e3f6c7e68029005e1574246843d0a3e4be476f82490122028c37f843b0e16387c7ee84511ba2011c12580b88a3f0e6c6d58d2b00523c9c7318d7703a61684675872d0e0e1bf40518005012201b476f94cb0bfe41ec7ea42559b5600a47938e631aee074c2d092f1015502de7e68029005e1574117841f01561c0c37f87790df61c2c594864d1faa3f74246843d08a23744023808f016e02e4122825104aa3a947dd8b511f0e07740b486b48a334b4c230cd2b005e15742f785691b5622e423044ed8a3e1462268c21d0c45) (ReplayFast.packedGroup 6 0x15ce45783290ae5114e22989da8ae719e476a85730c263eac4308622915f22bc15e87270f8a24fa457c7c51279204e8b7944113291eb65e5946e8f2f440c9414789869a14048894771a7022e6a2edcaa329022a920fcc20103f20f9c2e1908a8ae729f41a68b7489830d1c5494453869a2972226c6330f11109652394a113a50c2e308861314ea063c5b040d186e61e5c06886dd026721841b9813523960c4ca5694d7277e29c42a2832b043a051408090dd08a6130429f830b026611a42398c1d1b222f12185c4250bb61132099c6110a7e0c742b98dc7175e3114612828705261dc418581328ae72f1c5f08bd71da62dfa260c3e1091f1e741444453826a15140a293bf00de41d45388892881b04d40a29075221a239a068c797026a15141b986dd239652b4068916f028a040420687c5084a113429e85da889b133452a44259446287c9b58a1a881b1e5c09a83730dba472c2a2832b01a2051486e892300de0c4c2aa862707ca407c21289a30d8a1034226892e881b1e5c1b986dd026a472c19580d10a8a248c03783e5028a4374189840c87cb189c09a8545028a45bc2aa92e917b2114c30d842707c9114e09a8545028a042c1ff8507093e1554854856d23760e84229903b0d921302206c62708c645bc09a91cb0aaa407c1cd842513461b1490880ad089a26444c3898b0a0a175c1df8adb07b5034606883730f2e1b7409a91cb295a10341f08611057a24bc3d6893c881b0af41ee831da8ca062a068c3730f2e1b7409a91cb295a0c4c2a285550a0e231406893cd075a0c748f743e1948e133450e431da1ba0f743088f5719360a4c308853f1316204c43c83ff063a15cc9fb40d18c4e4ebc09a85450aaa123c5b4814502160f8481d80d124210f8624f81350d8a268c1f0840d07410f764da84cd13110c2e1eb8d0c82670cbc1498503077e0bec185837b0a2e04cc3b5876f0eae1d743c7878305720c84220820b115e0f723cbc37309961b74430853b94e20dcc2ae87971136019418b8a4726aa1f9c3f8878f0f42221c5278c0b0a76295244dc9d30366276c83b93fa8f2f29c40b380f305f6118c24187470a7e184444d8ab9156614149aa92c508061f9c267879691370beca408a1715964d5420187e70f2f1e3c525474785f6234c5588abd0bae030c266869d0ee2299454b87d50fae2a1c1b1878f220650d458f44cb934e132c8b783730dba0bec3a3818f1156252c266869d0f3a226c3ea87d70fba0af43c7910320fa141c31394351336118c4a78771041625144a0878d86c62c7a265c55d08421cb2211cb39140510862a2837305f60cac10e8747031e1414404880d129a4d5429f86110f3a1f9c3f887ed258a0af43c7878d0f52133c26586870d06189c34e84630baa22ac9e6894f08061e5c2208421084604cc31580331666028a4b7c96f1d32250a4dbc5ed1f49248e203847b133646dc85886c319dd237e46f87f091cf23149f9817f030608fa46fc7a10a7523566108c4524fa30ca469c167158522e616690488b8314142e0489396d202f2443c403077e292a430c48901e5214e0328aa3155218b4552483b8a0a20ec4cb484f865a1dda41dc53f286120de3ce8c248fc71a148b591448fa752649ed82888f8f28fc5028a5717aa3f823e2c79d05791ef629f82888eef1a143bb91b48f7327bc4e747798a8a40ec26f85648eef1fec3d4896c8eb724f43a3c16712a91cfe0b38a8112ad1cee4d5806912791cb64db89268e4f14f4430472388ea265a385d0bf034117d62fa847108ce2fb220ec5c9030218f420e46058ab21b3430247078b5e187237cc2bd12f2364449640fd81fa436a071cc1301c51b4e01c8d328d6f004c91c46a9801a436a303d41329de49122facbf108ca300a010c00f004204322f7c667280d05de0bb8e3b1a02076c78f45e783d20fcc01c94088b430d2c60745998b7a1144834457180a21f4a2b6c521239114de29191f28a3f152ca4445198a964fb432344c1876e438223cc0910e1110fe47d82f905fe28c220bc9a30cf90f9690089a2878b11e42f14215843a08521e1d06f13c50ede2ad91be874346ec837427387ca0fc42774265934619e2112c669182d029e02084388007029c00180aa81bf026406f82251a5d0956354912524e606b40d4836884930d8ca294237826e0432112c05701bd07be21d889283774804367417782ee33a40f08e5c82ef07540e98d2481c309945a840b9879e0eda017c225005d02a6017925b02ed02162f982290e7d01b604e9244805f00c439d402b9e4e02147e6841704aa35dc7318f2700563f540178411037500ae731806d015200ac10e8b7880573c9c017802b00da02a40708ea5037e104405c8edf1b5600c405587030dfe1cac21d8ceb032b15bc99540e18b7a168c2fc818103de446c0db88df20a2107205cc0a900563c9c01784111b5600c405587030e561bb44148dd101723a940df856c817316f40f78e52815302147e68f270ca63f72042c02b017201b401c85d300da02e42d7802b007200bc6d5842b1f8600cc793841107423f742fc82491faa16640708edf012202a43848703079e1bb40428ea51bc617bc6e84085807205fc02981e70b9206dc042827308fa1b4a070c02b01720e847ee82491faa01b42d78039005e36ac2158fc300663c9c11b80e1032a37440f38cfb0982)) (q (ReplayFast.packedGroup 6 0x1c433c8a7106520e0c2ae82ff23ae0d4c309813b1636221c1818faa82770ca40cc807101560dfc3f282ff14e2475c1a986130d0a1b642a28383091203bc09d946f0fda1ea434d896d0bae28e209dc53d0276462416f80cd25510d4e34287c90bae2cbc29e851085ff02ac1bf81990fca01c453883290db20bfc3098453163649ec35987e70fe21e3c3d083528fcb4844074877886a7184c1a9818b0512309456784730fca0d3462284831fc5114e36c892500e20e0c1bf80ab091244bc07784f1009e114c52a891724161a7c5f0915f287e223e01b928088a749543ce810110be1a7c8af42ff88a6280a0ccc3290db20e0c1bf80ab03320bfc447916f1636235415e488f8a8a155445782bc8a231f249178a7885ff129c393867905fe188c181876683330dfc1c186d9065202ac4478b1b0a22235452a8199241644fc5f048d58a8a155424f85070c4e2afc0b983cf07d21f2480f90e513d20c1c4b3419996da2b3c309834d0331223e2a2855522de144444788af8a0e2afc0b9488f91622952288c79d12790bfe27b853d1fd630543f385d722161f248ad86130ca23d220ccc6791fe105ce3ed849f0112020c8ec8051160104ee29e84f71fd630543f385d7221645848018ab281a314fc8e8927c8157223c17f8a71027602ac06886dd0f8e460c2888793060642042398173090604ac0cc41738f8e460c3c98a710a220c0ca5f8172911f218417f487195462ab43168aa883f307e449845518aa2223a17fc13b0156034417f830312610bfe09d80d1133d04ee055837f0db20ca417f8a7100e2218458d813b10e215748dc8e61188e001c144879d149121c6430867914e215744388e6123ae0c0c443c685115e184c7a486af0fce1fb488587a922b6194434d48718cf229c444393bf2082392c322887104ad221e18191d7110e14f47f58c150fce459c83b413b90c229c409d883b988230b45ba8c5311be3f8209dc861027639841a9886124f6114c30986b30fce03cc0758463090602b48ed879d1889114e3ce8b6c86a719e42299467148d04ee43088d506a6151417181352082484409d8871028a043401e896719ba3d8459f435390c229c41a9861319be040407980eb08c6120c41d48d58cf2291c5118611068e3fc241dc0ad24f60d4c30986b30fce1fc48ed87a111a90d4e53e82ad167d0bfe1bf80ab06a620ec17f48e793ba001c524483b8606157441d8e610e5922be5c889ca85ff0d4c36c854505fe4f34449c9b513762c444e442ff81560b8c1948353127a0bfc3ce82bd12c62afc347820086a70ca436c837f0156224c18186d913920dfc36c832901560b8c44988af1cc2151416f87c50c4e118c55f916f05fe25544d589bb12c60efc1a98da9130122c63ce89c0915f02ac1bf86d90652224c18180ab06fe1b64194889305d22642449c8931cc224f449f89270d0a400c3fc87fb22061ea4a3788b10f911d9e8b788931cc224f48eb876713ae295c9178a3885bf15544cd91b709ae136c26e84df287e41c416f86030b9209d432047678a7a475c49f8c1520ee14f452f834d02621d9a449c83b1279221e1758a1e90770bac49747c7943240e2390cafd00ca298227aca5d0f8e29221f2c4f50f9107e6181899e82370c0c55640ab87ca29c408d80d10156141c9d3948f03f204d483a8893235107e6a47879314e2302c9aa87e70f1e05cc03285da82e72fcc4438c0481570f9453881f902361514068855d0cf220ec0a7813523060c4c68e81730e421c0445783b506563e4c10e802d1b42028c055841f01223eac11c8ed6915f10441958da1043a000a41dc0d102360f94288878d90761e32226cc0917e62e3c602844d17f920ee538806515465214554451197f228c21f2c51103f2460c08d80d1103a267c49889850d1222bc15e8313065620ec14983e519ae43747ac48af8d1214f45734813800e0a223c6c79d1811144608d80d10aba4554068811b03f224c48b78949133e26543ac85d7130a15cc34e85070c4e1f544cd881308c61e3c4cc8511018602cc4ae878d12f522369fc8fea91170d341a58a828fff4dbc35047ad84ce4ae2130c09904ce09821e6ca7109060f323cbc13f11891e4e5fe8065154906260c4935d17811d2e15d89a08b4f127c3ff4573857a1e7449844c18e960a3a15dc34d129107e608d86dc83130d34260411b86fe0e0c36c83290a8a15cc9d78abf03f2062481d811b0b4e335c085888d10821f2414d83cf0bd60aea2d3d211026a4ba44f491ab27e6026c4454189865215cc0fc8abf00e2127c2a285550312169c87289e921da0c1c63e89768b4f347478a8e5703a625920c4c3290ae601c455f81f903121a142d3850512da1e5c74187d721ca439c8758629220643b40ba92830f251e5e282868512da3c5474187898f2e1f5a2d3c3290ae601c455f81f90312127c2a285550b4e43944f490ed060e31f43e487891395169e038855d12b21cb20c4c189139107e655f86270a0e127c2a2855503f2169c100418983120d344b1946312e9062653e818914d5169e2d3901f0cee43944f4920518320c1c1e788e50f9115ce194855d0cf222bc2b993a90ef24844a5e887109122c6c472825700cd15ce4578a710cf20ca42b991d71daa262c3d68b6f11ce309a3d6c7ad1c0d262e393879d1247281451f88e78c26175c7d580af1f49) (ReplayFast.packedGroup 6 0xd8c31b40e5a6121f1c7d940b1a7760622055c7830415021e977800982a2002405580e50162021c5388a27145215743dc8a310fca4efc1968a2b077e048ca6b88f51411048e9df8a2b14661a1435f4009810e02c407280ab02a229c4897948f0912048c2788a2d1fca00220a8c08701ca02c4498408781621514072815114e2021c0ba814f00ca1e4c5cf8bf30a7e11cc0d98c0918161a3c3308c0526aa04c43f3887907c21d4a0bac08702a229c405880e502ea2ab408d85da82eb039404380ab02a207ec3138a7118162e4c0cc85450cc20cac08084630d1e141c9d380b100c615543f29183081a393c3e38313021e05d45cf861117d63b145fb41fb81ca02c40cc808702a229c42a280ab0aaa04ec09a87e5277e460c36287c7062607ec0a240878332054453880b10a8a03940558063225e523c244812309ba137c2788009020200dc9408afb16460c5c0a7806502222fcc604918f095a021c43987a30f8e1bd218bc151291e02c4072831702361e3218bc0ab02a21224a478a710246002401b918f010e0394195821d037a066433c80b1117a1f94a6b91831c9e40443e383131b423b5c78a8faf012238820a8c0b101ca15740a88317029e455218bc1510162151407280ab132e252400b93cd13322c444d083170a8a141c05587db02a202c407280630aaa04d48c180170c4e23143e38313279a47bc1f483f30202407c97490e521ce0ffc32183dd0c2205d21eec7c717fa1d9c5dd43cd8a7a1ef20a8c0b10a8a039405580630dba054418b85070fb645bc04180510d021a5434887c7258e267c0808adc862f02c407280ab00c6267c15e81f9062d05460558151016203944a443178a0a14f428842dd89063fea0a8c54522de005a058c0b107ba29c42a2855d05ba0f3444d842529420c5c29f861108e60f7c60586610d1e242c5278791077e100c220844302a221e41f0ccbd0ca232221efd0fb14a90f3607280b107ba0b7436e80ab14e2151489784890246523c00484dd09be19e49538037231e4c3c8418afb10e60c4ca5683cd147a1e6c52743cd94e201944e8879b13a90b7607286dd01560f740588a710a8a155409a87e5277e460c72786c5062652b40a284cb03f6198434781750c220f8212ec611036704140684117826a045c83740b182ce0f74538854501ca02ac03186dd016206cc12e850718164e9ca478b690c4e12f4084846301d2040419587470a7e184448587810e260b7455c8a171596114c28191d307be18cc54f85ed151e490c1b1820f195d0b76282917d25890976058816704ba1e74567425d87ba29c412e80ab231e4c3c07286dd0162059c0d9867910e200dc940810d01ee018c08084a50aaa1d9c20d84630ac2120c1e68f1506ee1d1c7c684450d920b721e6c4830ac212942a28555062607ac34a82e109de1b141e6857f0d41106e05583dd0162059c0d9867910e229c44fb84591b423e747c9841b091d11661ee91b309ba136c538825d0156463c98780e50dba02c40b381b310e200dc940810d01ee018c19592a70a8a0c4c0f881eb10e60b849e1832d1c9e1164808823f0c161abc9fb87f1050e1e1c5458a8511e62a1a12ec0ab07ba29c443880b102ce06cc072832b04ba2ae45618acf0c2243ea12ec545028a29c433c825d10ee120c037924928460c644db48778a8a051453889f70cf221dc6d08f9d1f26106c6e1828890ef03bc18c81f1249223bc6cd8829047d21c605881670cf206cc07286dd07ba29c40558063225e1224091800909ba137c0808037231e4a049538afb261e21cc18988711f3a1d9c55c846d159521ce07780e706c63aea438c31315322a543cdc46d1f39097643b88730c5a21f2058c0e50dba0f7453885450156018c2aa81350fca4efca6b91831c9e1b1418994ad0656051408084cb03f61984313868f134603a40ba80b10c2208fc5a9825d18662e8431982871e2509763b38b7b1786175c12e41fba0ea4c3c0fd803700de04d4953810d0742129435080e90aee15fc86085e320cd1d9e08985050ecd132ea56948f091219e42658f148ecf04b435bcd1323fd132e7ce86531f5d114e5658a17158652fc8684009a2be114c296800911790f761ee84ca85ff155417f44d38fb61cc4028808287bb06648c183dd127a133449743dd833202ac2a280170a1645bc0729183295a0c4c09a80630aaa0f7430884d31322364414982bd23de231486e8f5689a745bc8c183dd0c2214fca5693550a0a1fc4962871709a604b408091ee8d3720047f54511820a062c3cd8ae689eb295c5688b8b18a512a67858f8b0cae3e22229d15f0a5a1a7c00788bc8737083c9f14353a6ce09fa17fc4850515066607286dc80a3014402a9072822f051408b94ec802f04d400b80191695005e09a8b4b0d6e002400b804f074105ce2368898827721c455240e582760ca436c8383033205cc538807123ae19e416f86130d5e1fc43f687a10f520bfc74480e5163638a427a40e58a8a122407242ff94ae309c18188e081cb14f474484a902020e6c07242df940a1e745b741738652151436c8383015615540b9819902760ca436c838306fe157433c89770c260b7c58d8fab23721f1489f872c85bf1f148b786790ece248a0ccc13b0652151436c83830156155452e879d18a601c40b9c507157e23544c68172827702ac1bf81990fca))) (q (q (ReplayFast.packedGroup 6 0x44c186832905b252cc97783810aba24a4396893f0bb245bc1a6942885b3044c18682e3057a198449442b1862a044c158830d05b2254c18682d9061a0ca417185050a9233dc99c837127da20ac2ec921b248a4e6c3ef81430a4a271c38b81010d2a4114a288a4085b34b7c6e4933885630c542a48113061a0acc19482e305b251242078ff50fae1d3c881814302921abc080860b0562425429b81870b310b661718113061a4b7c16c9338862b044c3e2830d062a131e15982e3289218cc52943158a721ac43f691c12671044e19493090226131ca09814d003a01c468d810102124374949831505261a441c087651eba22141a1924321722a3a263c1131322044c98484c709a652cc350920b15ad1a8697783810a920ca4081876489a752cc4ed82ad14b9131e9358113a6120ca41718113282600740388d1b0202042418a84c709ea14143508a9d10da14e496f924309a51a860898329261200740388d1b2826042418a82e30202131c27a81690a7a233c3b690d324862f24015931101d6175c1c086a1248e07cc7da44f5908a288496f924309fa14e4269c7f124e203ca263d259170a1aa2089d30905c6044c26394b309a6141427a8aa10d0a1fa4741853f0c5218bc54b91b7153113d6171850526f6461c4c944d38aba27345128007200628743fd916f2272286a263c113128e13d4089d3090a920ca439a84c70eb2040c08994b30a0e1a24171896d0fae1d3c88182931c1e40fc3588f630202049429f92631a1e134c56244c7a61252cc1718759098e277239ac20d05c648a203ac54b090e01d2394c86308de308c0608a4e8207437408190da8e271a243ac923315991bde4c886f58a722554098931a8d532764510875914b10afe35482be8d431a8454e834917011afe1c18fec8d430d147b446919eca437470646819f320a72330c93d0c67176444644c7868e383c26391868c0b3c948748f1e85b30b64207420da316254a03dc07b01d603cc240820c8c070a144bf45db91ce29722ccc42b048515ce52c89d9000e291229ecbe5000e2f4229dcb0514d114460b4894689d713ac33c899112f2262428886110e6a3d2228ac68512d914462ec82851e8913d6a07898e89d70a144bc44cb8e52255a06ec0dd163912f6a6e8d00836306c4a0844ad88e24c62247c95b170a258a22cce5f01d5115e24f905688a7063491d444d88de11dc51b42bb866a0aea223c1e91bfd11161368604887f06f421f431f84420c7a1f2c22f07c9110ea5687c6884b09bc2cc4061823e0182210c0090dc90e1e004838688370924a4b405f89ce017a206c00917050ffe004814287e71504330413d893e04f2126c2450499025e04b845c87cb331c58543e186aa2c521efcd150c05073e0e786f687bb4ac464f43b581b601bc8f34317839608f216fcc170a610b6e0b38ac084bb5354601421fa1de4c045ce8d8e8367355c10f915683330cd444541899afe08c471a4127865e0cc450341238262049a043c123010e01ba0bac54b15c2469a0b9d40d09d6145209dc53926a211bc48d41338012278a093c34927f9039629f8878815f17e4a4f404d84423bd2004c127015e00240268329296619e431180e5205e1844144879d13f503960268329015e049c00494b30c4619e416d40878c7a0922026c0af010e04ec53880e5009a30245fe8a3117e62e7c0d9404d815e021c09d804d01ca29c40998425147a18441ef4133810e04ec02680e5015e29c446981670c222ae40d98ace81cb0134043813b14e202bc429804d0012021c09d94eb08c649dc5388679024e02bc0c782fd1f660c4c7a883771ff20d8c29d889b0e8e4d5414380630fda2a245458173150901360048087027649dc5388127015e0134072844d010e04ec00494eb241e137c83780e90266049a072c009010e0394093413b8276267c0ba875b027705d4057855d031206644cb800702750666057818f0842226a0c4c009233105d60048127015e26c41898199207204d48cc8545076a062412e8175106d09765e98d9105110666093800901cb26c4189867901ca19e400482fd1f6505d60ba839d057905d633c8f9282a334c466c841f1a89049e00480af024e0544a75846325de49dc5388175065220ec0cc8289137e31120ccc79d148e293c4868a3c82eb05d445b8a5d18a60974616417582ea1e741448b11188905d65238b11149d0546004812702ea24f2093c15100124bbc33c8329015e2c6c0cc812705b60b7a0ccd12b0511049e9778679079a1c9c92b902f024e184c1f2415180124bbc0a880af0aba066445b84f5000e255c5388ba483330544057855d033229c442991d703f70bf446c41998e5a0af439f857282a304d42a28009241e137c0ae8151028a040406492770a1602bc28383b50cf2066445b8645201640c46dd8447083e4f4a0ccc1350012483c26f815f065a141c05787d282a3002490784df026a057c196850b015e151428383b5057a19e48058151073a526445b4189948e151490781350a0e142c1da867914aa28f41ce900a815f00245f180092096066419492ef0cf2062449e89331256175c3099029015e40ba0ccc199010e15ca0ccc189127a2c1c0c4893d0012412c49994eb241e04d426f850702be0af419685d72932223449f82f108ae24ba0c4c00902eb483c28387c482a326aca4c89ac8247) (ReplayFast.packedGroup 6 0x1b6c364835d06b21564a09807b00ea463c95380aa80f70144029838506ba01ec1c686c906b2156468d9413093e007404540759a7e463c9578074822b045407cc05300a2504c2a2814901f229c40388385021a00f401b92c310c21164a2f8200822b01440298385071a1b6c36486cb06ba0d642ac94131a3634fc0eb8549029a00740848149011601540ab81c3022a4fcc92180eb01e6015c02d846309de13c425986e304ce27620abc15701d603cc24680c7241a03020abc52d24920e5c98f806e822b0144a098053070a0e3436d835d0d96075c0a6801d1a3615641ac86c91a7e022c02a8549029204bc08481c327e6490c075805700b2016c0ff84ef240a13c40288d1b0386490c079846301d602b4029838506b20cb408a82670d5104560b493170f661c6c0ab811509e9070e1ca912100dd01560e18e5f08b251d4077930f0436123402a840a811704242848739274e43349f99267011603aa0ebc1d700a234fc0298385071a1b6c364835d06b21564a09929b231e4a9c96092af00ea02ac139850d051213bc23a83bd25c61edc3c180e700c62b949eb8ab481cf03ac079844f01cd09cea09918f286e346c02992450c0e114c82e41d7a82603760809256815701fc52d40759cbe11640778273261d01a629a8ae680a30374028805300d201d40558329227e0e1419689550eee255a06ec05100d244fc49340ab86b20e1a028c2cf00d20ca4029807526c6157489f838506b2014415680ab13020ac44da40ab860602aa028c54527da070c9228d1b028614b4880916f022201444c089ab0f3a0a5415e8bdd13750146080916f01ba34fc2aa850503ae141c9f9810b13360b4c08f85bf23b207fc02885ef04cd0b3e194807500d2014c1c28359059e24f449f89330a0248ba167c55d227e45bc39642b192a244520e1c54b248a050c0e185290a4a14bc01f803d062e4252133c3031f09075e92a82bc80eb0ca402981d7065201a40298359070901a6034899100ea01a4133805305620ca44c9884f0709099e497806980ea1514194910f00d106be0bf92e9166101a6029832900d206bc167868d070a0cb48f187fb0f5225b413341af865206bc03a406980ea0ac403442cf93921d644ab42b1865206be36c81ae855b132c4e44285820a2eaa140d3550fea4b820d7c053071901d619481af0a92443c03a4267a416272203ad26b035e1524194910f00ea2e14288820d970a24ba0d7c1af0652014c0ebc6db071906be1948053070a0d741af81af03ae49140a18137231e04340c6877c83af40040eb857304ce083414241d783ae1bda0d7c32900a60e141c686c506ba156469f81af0a96070c0a1803d062e090a133c53d15390836175871283af13f45c292e1131106be33c838506be075c29d81af0c063c520ebc38506be123c27582f50de9070e2a5924527da51d4296821b0bfe44045db41af86020b9c5f241779836086a0a9c0f709dd044e73a8fa703ae3502055c50509961a148c387e9069a14fc4a64075841a2712034c927055a24fa029c32900a644fc93c930880a701a4089830d02a6014c0348113061a0ca403a83290a8a4fb4a09807114e2346c0a49437231e17ac82e930f007a03ac079823d0f5a070a03ac93d116234fc2a2895525de0e04a5985070aaa0c344e4834d1cb60b3c16885cb12d6224c69094e10e75014e0348113061a054c0348113061a0ca493594131a7e099c03a8549029a00740a49475056204bc292852f040606bc2f592c302ee182c0e5930f00a60d54062802b050203bc36d86c70c7a118c30787d9052213c419383510ec230a40558c4880eb400403a82858f3a313c970828884cf044c034941302020ca468d830d14b2240452a814d003a0424a3a82b10e5206bc51e92c309f60226305835080d30224034941302020ca468d8113061a1574038854514e24a9ca1b918f029217ac82e930f0a5e218401e80eb01e643fc11e92b904ce070ca63800714d90226044806928260ca468d8113061a0a143ce8315029a0074a3a82b10bd60b642f6816922950c5658b816914cd0a1604480692826040419481131a7e0c3417182850a92053400e814928ea149429781af2586176418a41af82120c3481a94272886523485e92d50aee047c26e821b06aa06ba18ac5050c16072c1aa83890db6527c314882901d603bc03184630cba1f443e587170f52456409642d99fa63f5497390e521761b6c869860f04350ac62a48d1b0eda142416a9035284e2132142c08900d2504c1948d1b02260c3433c9437050901d6a09918f286e0ca468d8d3f061a491430380750a4a4174079850d0bd600f423e8b0f03850a162ec879d0e2a3f4c14480750bd50226034941302260c3419482e301121574038854514e2475c8c78149261e14bc43090ff079a1fa434285da811301a4a0981010652346c089830d011227b427e853925be1fc448092e10f7627ac4f3913d0eda2792044c06928260ca468d8113061a02240a69475050a3bf44ec4285840615240a4812f021217640a686051dfa46c47fa828510b61f543b68a130eba17ac937832502aa3732044cefd098d01a616c85050562044c186832905c60c54a598069128219fc4b240698a0a01a44ab85d923623a0c3c4860480d31764282855d2896132c8b780890bd626b40348d24862b1f1416cc9270562)) (q (ReplayFast.packedGroup 6 0x44aa0a3c91f00de0e640e18147120e448c31688f881f314e427e855f0f6a440c9a8401f803a007c00885890af6187c011801926ee03e20abc14702ae01942184157a71e22120a3c91f0d32220a096cf2106f23e0a087c06f072a0e642a5928c820b496c01740f9803a018c008857b2156259a073ccbf04820172055c06f072a0e64a6f407186660cc4548405d80c60174073406380e244fc02e806312d22e144ba407181f20176055807100c6041402e86951f450176082810f13fa280c02e80ab020a09cc031853909fa4b7c3f887bb285e11ac0da410f80ba02ac082883f04e6018c087812d0516526c501412da2be11f489084070762051a087c05d015601c4082883f04e6042408580c1021e27ec23e851f23fa500c2ba410f80ba042c0828a0300ba02ac082883f04e6018c5c292df13ea1fc43b887bb095a27e2082c0ab00c605a443484ff00e21564139805d0a721ac43f887ed0f761ea498b8463020a1a5408783030d3a34b41e783ad03ae1dc4a178a76820b018c0b4818b14dd01c603894e900c502ae02e807100c6427405586ef227e04145a08b8516e90416082913f026a240c1af92e5112e33cc44a4105826a01c4037940b115902ae02e8373065649e202ec06300ba02ac195940112010176055807100c601745028b7502d2041453f8b3704bd017633c80ab025a4c240ab805d030a00840d74157815620fca1b8dc3115104b603184970a72153489f879d13964b7c2b181310fce1fc43b487a1080247b4209829b13f50176055812d00c60174972818a80bb018c0ab938708c601740c5cb85021d017696b805c82af1ed43db90590f52062c0ab429b8a961052145c06313f605a453a4273a9e2018a12fd13f1681093602880ea83af219c4348a75051629ca0dac9fb0eda27e205ec1350d1601bc0da4071817a075c377824d026a44440388063040202f2126c063017a05a453e82018d0a0c0c3e140bd817a0d341008062817b20f441f81d70dde02f40558063139604d488881b513ea27cc1a78201a90e280a0ebc06306e605b40b580bd015620fc41e89cb12560cac08a40bd817a1bbc19a806329324f9a073c6ef00c605b449540bd817a039c031868502620d3480187f90ff6222482c87a9253248c49ee40bd817a039a0a3c5e120b9039e0a3913f01cd055e2b38a02828f055c096c79d13e9043e05e8a7c81f34dfc03140e78f3a272a05ed28f00c501c69058b3e80c701c403187c90a02140c501407181ce018c3e480bd01fa01c407c80070bae4e6c5b140e780c61f2405e808b12ee25d434280e715da1f543d4910b0cc6456ca49897081f3018c3e48a7d14ea18b4073407180c603e437787c9079e02f40048b7512ea022c0388b610c46515c05584730c222c441ce82dd16cd03e608780f929cd043e07c8a7d01fa018a07cc10f01f2018c07380bd0a8a00240b38feb14fe1fc409a87a122ee051a087c0f900c62a0407340f9817a018c502833501f102f603180bd0dde03f421186150f92039c0c7862d14ea022c4a140c38012473a05ec063015f52cc36c80090ea9019e14982e90eae1d743c78b4f05720c84267825f0892145c191406396e2018c53d93750dde25cc0038b5f0a96280428288a3060602f459e879d01561db45aa867f16e60d6434a80af0692019ca018b6508da030c14d830d1c0a0f843fb84df0b0230643358a43210d02be5b880bd167a2804282806314f64dd43778973000e2d7c181867f16e60d64451879d01561db45aa8ed521ca02bc90290ed0bae1afc25440af828613b405740bd80c61d6453d406383ae28041818201017a018c0808505021e047409686b7167902f60eb811d167a28041818201020202f493080aa817b228c4528973040241d405e4201826a28048af8b5f03ae047459e91a90d1249fc05541d7a0760cb4500877716e6460c8938b3d099a1bba0abcb21226504861a68d79236903e6a4c80e78156039c07c4115a0ea434a07cc0ab0a0e1f24977862701f212244cd8943125625c40c783030dde44e436c866312ed03e63e483cf001215744b780710c461a3c37785d706163f3a073c54101cd02be872871c815702ac07c80af16d603f62a280e78012443a055c0af16d6039c5b786ef0f922db428080ab14f244fc4ff8b3b068e0bdc88940ab815e02aa073c0af16d6039c377912914f202ae05582bc81cf039c53c918316da133459d40f994f2039e0c78b6c815f02bc53c82bd01ce460ca6b8b3b16560d0c07c86ef224e0d7c02e80fd012a42dc5b640f982da27fa073c9ff26a62dbc4ff80af14f244fc9058b3a815f05a44ff40ab96d6022c4098b6c811715140049314811351cc555407b84523b0a03ac54708ae0f7c32140558ab2169c21a852f015e187a029c5a9212500761948053003a0e141af838d026a45a2028c0cd0f81007607c811500a2014c1c294131a360e3436d855906b20d7436586c900f601d424f8549029a0074084814900aa43740ab81c327e6490c07580f300ae016c02c846309de298c27884b10afe4254044808a80eb01440298385071a1b6c1ac85590d9201ec286812106ba045419694131a3634fc8c792a721ba01d4957827309de515c0739249029214cc0eb80ab14b21e7462741d78cf23bfc3888f6c815704c486c929081173a4c1268bb280f701440298385071a) (q (ReplayFast.packedGroup 6 0x152c0838c1900c606cc14b82ad0289041e00e8c19009a2df42d7861f0bf617f400e806318f6152c083930704be08846dd42b998f232341108c6085630cfc99b94a4855b4cdc19f429b8a8e33d425f4299844231aa0e1ce391bbe210415182a503850a2e7018d5084e7450c13d41078a963454083425f98f214c448790911bd9090676b82a31d9905c619e817083af155c24880831975073e62d8c67045631da0e1cddd044235220c1c2291b1901360c1804c836b06d40e182a507ca37a20e1cdf51ae506d66a7822304520a946c041199d7a08847958e8f1a123d0412d811883233afc7738ee11d0a33f477681b51af504661eb81ce809b007408c90611636064480381d71f5a0df47a58ff3009a07cc0f881c28323007408c8b1b00c60e0c0c892ad2556227400590e5043206c64728225054a06c20c8c38302322c6c00e8191048232b411fc23f1f55090600e8b1b0462018a11fce17054a3dda0c8cb1b003a018c0c882319e9236d41108ef2844b3c0c6ca82211d95064608c801d282a40cc58d8009212e37cc10c809903220894a0283a70106405479e86512019089600486db0012156431e86c30922020c65b890e8323007408c9033043202646f9941516060dfc1c18009032203bca0b93ef044a12320c8c1911f51089631e86da83af40bc956889d039b38641528f78809b007403188750099070e0f28db71a8a408c75881b587ae093c0e7404d809a36da0d8cd4f1bd5055e71b8f030456365208cc01d02ae06d487981b102322c6c00e914d216600740a38062836300741aa919c8303146c2928144823300440ab801d036a45348798b1b001e00240c083830db6070c00d8119053206c410941c3803a018c44f9302836b2c6c0c5c01d12ce018a0c2d1a90cf1055e00e80631636055c4b34183803a184c031415782ae0e0c0c0c01d1636087c03141579636007403181850302055c00e90971636018c0c58141027e31bc0c1838b0a6219a460b8cdb0d8606d43098e40836b2c6c00e8063036a08bc6b386491ac506d673b86511ce5062e00e80631bbe062c992822f1ab20a946ad418b803a018c6f0822f27c106160c2818b04622f3c6c1418b9e060a8c7884185845632020c0c37d02ae007484b8b1b00c606040c2818b18de09920c5c13f1bbe08ac116932527c106160ab8181003a0df41bf8b1b00c631bc71b8185028237946ef82a50399061600e80631636060c872830683030074a54835d0449055e00e8b1b00c6043c0ab8180830731a45ff8c5683032c6c00e806307064c020abc01d00c62c6c0a3c147045608c47a441479b6a08b46c6410f99ca39145e68da0815738ac71c40839692020c23789b281072d244d7406f9d0208bc6b6403b87ba44b47214021802241d488693f2803f08fc02e400f803e0084474801f0042211c181800f02d221bc01d918111d900ee8c18b851185008e29c84fd0fc50086010800f02da00ec0378843099a14e4011808305ca22fc1438aeb06f5020ea6b880280770084007816d00462194a43885e80470cbc19a886500de210a010c03b001e05b441c400f8046003c0108083110201bc46684cd1239020e0c7891c80df1a540c0818506ca0474170402180460024007801f02fe06149748021296a0c4c037803b82ce00ea037c57d2306202ca35948f15e5003e00f8819003e238c00780fd10dd003e00f88e3001e103403788d68043163c2be867d00422c4a01dc18f10bd008e00f80230076060c0bf80ab00ba08fc305892111c60cd417193f7050e22ec04188cd24162162055c01f0046060c0bf86df0365020e9e0885902ce2202040c7731c3901be00388e8807700ec011c009004500ee00f88e30076233436f885905f60b5c0c181811db23a6c78b82471176059c1b088808077007c0c280230012238c17282930dbe3d6a011c18302fe346c959805c803f162c2be801d0c3e0074031818302fe259a00cc011030648d2008c01100324ebc4178011100e004400f881c8023004400f801900de4e9c9d784df281a055a008c019274e0e54037912109be4ebc00f83c3072a01bc890801f103a020400c93a70a120e540379121275e007c01d8011004616440418ba3076a1dd440740838af6160c2f18f47100e4c32040c019275e007c372403b80324ebc48f8863007623ac0408019102e4e9a01dc019275e20ca00cc06f007602ac93b80110032151424d80830af6160c2f1858d0cea0e548148d4720160f5c41040ab821e00ec2bd858901561872087c03b00de1624571814728d24eac23f810f1222366c6918778828f00ec57180090b1a15ec33a81470c223f620a3c57b007601bc1e380090b1a19d448488f10bae3f4a087c57b0b12187401d800900de0e6423f904d1b3609bc073403b803e00ec087818b11b500ee00f86e50af6043c2c4861d007620442c6867500de0e647a8902f0cae18448148825095651a201dc1c30c52043c0a381b509fa0a1c0b688510076143a0e1cd9b003e1b942bd810f0b1218742c6867500de160c0e184810bc642120e1c1470a7206d415e84fd1b36118c2af897d0f6906d60878147123224240d7c4f325c1043e47f860b028e01bc1ca83992242152c08781af123210543f886ae835f16342bd86750b06178c00f86e511fa40a20a3c915028e20ba0c5c58d0af619d42c4861d0dca) (ReplayFast.packedGroup 6 0x5cc5558455038905ce0b9899c8543101c15080db026a5252150c4ab0c52182c0048ad5066a071635e87f922061aba06ac0b708c611d423984110c524c8429f85ab0b5a182c004801d038a2fc44ce86b3109a05843f88a2f181a0a843d085c0819f03549674035816e00d406741c58c1612ac0e281cf80122b540b089c6838b4f2406ac7e722160cd435e40cf8bf2517431f4035816e17e431f85810d5602dc2fc863f001200743708463047600d413b80ef0b0207141b0829d21ce534c19f4035816e17e431f85810012007411c800f06a600d417281c50ab603540678135039e0cf424f82f7085e0a6a0e7c46f1376008c4de41c580120b9425584eb08de253a01ac239016e17e41a9863f0b92171c2de85c500120074370841108c608ec06481c121ce12e40e780f309be0f3c00e807f07d62cd418c8443038a00d20e7c0c5001e0fd41fe83a900a212940e7830b085d02de00e8421016d0cf600482bd0f3a24ea176c00918861e7452642e5933a11bc4cc42b1a986038a076c3ab01c713c423484f4816f18f42fc84630476002400e80b70af20d7c2d582ed01c6020c03f8319056102de31e800f0012007419e832704ee02dc076846305ca03bc27542e588de4df2076caab08de2a9a05bc01d0c7a003c19e81c1064e09dc0438463001212ac20e8a9d05ca13ac05b80ed00fe0c3a20ec46f02da27520e0c009051612ac00481c109ea11b455b41c188ee11bc55940b78c7a17e411c823b001e00246d18ed9012207042ca835f0b5a038c7ca83cf016d070672c8031010e0c9c20e81c104ee3a6c6e587b10dfe33ea176c35f05da038a27ac009159212ac60144f180122b042558bfa89d700244a984ab1339134e4ec847713a1132e4258bfa898f0e540a244b785ca0bf454f44ad834a09f2255c18f029e0dcc004903689530b2413e42fba7c60bea250c6791f6506261ca81888937118421c448fa1ca08621a3c3890871016e085849f05ee0d0c02d8346822f045c075446b821622821cdd02b0871060e6be81831e91089675a82250452360210ec21d195901761cd805c80ab087402a44598b32017200ec01d00b9114e10e8c18889f087455f433386660172224c21d226910c610e914c88470874a0a4417843a37ca20ac21d228504f609e805c8827087497d440f843a43ca183c21d060d103610e92fc8817087474643e5843a375a1f0c21d16050f7e10e90a287bb087431243cd843a1baa1e3c21d29510f0e10e8608877b087438e43b7843a4aaa1d3c21d21d90e8e10e93b285eb0bd402e43a1843a4fa21cec21d26d90e6610e8e46872f08749794395843a4ab21c6c21d23390e2610e90968703186402e423b847601720c6c18d00b90dfe10e90aa86e3087482342398472017211ac23500b90846108805c841f083c02e4193843a064a109c21d0425086610e8218842f087410b4243848601721afc61b00b908f611e805c8657087419542d58d2e0b5402e435b86c646821acc1f303e2079410e809520c20d641c08143255a4ecc7e98d291e4a3a8c7dc8fc11fb2093c0bc4359828608749d9803d0a9221249f4809d0291064611081908483090471941ef803a21fc1ad865e8263431c0f74121826204821a5c3590696489c289893886b312848e640118022427a08ac01102290d3e008913085ff004417f4255802209521a3c011076d0d0e00883a0867b0044528433380221c7a06bc01101ad0ca60088af8864f004431b43238022490a060c01101810c5e0088b4c862b0044924430b80221a7a180c01128a10bee0088b4485f3004450542f780224fca17ac01127e10bae00887ce85cf004430042dd8022434a16cc011226d0b5e008869285a7004489242d180224172113c0110b250096008802483c700440078679096e4f620c4c8dd256a089c0c441db803a418438c92f3001a306414d809482cb00740b241d9803a188a089c11303c607640ed8d1e83c7078c72c4147828e4c0a150cacd000e313a031c01d00c60a84a1992b2854300746ae806285330024370419983322154557428ba0fe2fc42368c0284e71b8464842578b5627820e7c0090ab21b8433c8cce838723ec17c8afc820f4aec4ce40359cb200d47ca40ab8dc20cfa052cca118e20a8c649403b994a31cc1518c94801b007460c8107009a152c9bc800d223e17fc2fe8cdb16f20dfc031800901564184a168719141e09cc21992dd1bda118c42b82570516049450985631421003600e8c19009a018c052854b26f200344208e390156070c15185ab21da04fc2fd85fd082e073c14c8c58801b003400e8c19009a152c004860b20c216bc38c861f0bfa10cc23186af0fe21eec8079316801b007460c804d0076418438c829b001900ee00e8063014a3064026854b26f233d4055400d803a3064a0e80a500c600ec008801d1832507403180a5020e002436d804d0a960dfc3f0800f285a16bc38c800d0072187c8928145054217e409a949f1bda0a2c42b81250d51029600e85ff0c3e16b42ca90ed052e2df4083804d0822018c00486db0ab2375c84b914d011a0b4c25389a30d863394168822b05ae00cc052909907450b5e73386511cd10b4e00e804d1bae0a5c2a592a702890b466b482cf9b420a8c6cb4107803a306467a8106855b14c457085590c7d097e6398c630456323a083c04d003a))))) (q (q (q (ReplayFast.packedGroup 6 0x3dbc082c1050b3503de14c901d1ce23e7c85d82a31ee502ae04080c9070200d411d801d084e02ac14c80f702c20cfa07bc29915b242ec07b40ab8102109c064838106be08ec00e8421027e003c043832721ba0cfc2ac81bb0d9a0992052c0c9010204fc1c0835f047600740528ad921761084055842701ee1564900815881ef00ec07b40ab803a029421080c9217600d411d8f731ce20a8c7cf40a5810203241af8411006a08e411d800f001200740b0824119ca02ac4828673066605cc0528e6f059e00c418f8f9b05463dc2052c00901561564052813f02b21b1419f4161827e345499b90dd0ce2058414c8ccf02b240720b0c0091bf5032600e84210191056621687ea819302041c0835f047208ec007801d04aa10b4213815905ae42cca5280c90b02128c33881611ece0ab20b0c2c3010e0b045d440c981020954216842b06be007411d82390702056416b90b3097e5294007800906662d5c2e285c90b7a18ec2e3827902c2156c0648493053a0b1418c830b00fa13bc25283b482c30a74004831902c21272185c009063214341f8849c85af10b4215800f00123244a3d86770b02199c33c84bb09be0c641898087034a18fc170847d03530d844f1415981020954213842d06be08e411d801d03523244a3d8c6515b219dc3348531001219e439892d906320c4c0d281cf093a09ec0ac8160835308e411d801d035219aca5281d7062506a6040835f047208ec007801d066619dca5281d716ae06a413d425581020d7c01a823b1ce2384c153901d21663dca0ebc2c3058209ea0d4c1a9062106ee00782d70375073e254827e81b703a413f827d095a036c1b641c5893a0c620b0c0e913c5036e16b82550d9d020600e803501022bd4210901c817f00240e740b185324072040c0bf0102058406d82390476002400e8421067a0c2c076813f0216042405885090626071425640b18a92002400788c50ab2075c0588051095902c61b680b10a921e7c6588796867b007411d803501b605842108f99283a0ac6004801d28f604040e7c277039e0ac44eb856313b10c3e0e782b113ae24044ec42b182da0a820e7c2b1139d02fe0408161047208ec00e80bf04fe09f40e7842106172bd419f41cf85920c3a05fc1610476002400e80bf0dca03b657a947a817f00240e281610476003c00e81cf017e031417b8f99283a108407642e5854205b4158c79d15510a86004879d159909de00484ab04ea05a460384f924a909d60048a2d120228ba0e7c13f1f3200242488557019e507437280ed86320cfa040d45d02c208e411d8009003a17e4990907b0b5a16ac040921f04ee071422892bd01d218fc07686bb02a600243728311067d054e34a82e081034c842d5945d02c2036c11c823b0012007404081530c7a123424881cf0d9609e4075807f26b1073e189833e82a7007414c81ce81034c842d581610476007413a8153084202020a9d3210b5617e4a2e8f9902a60a6431f86ab0aae112c666890e84eb4c842d5827482a704fca2e80090ab21a5431e848d0922033c07586f1006e0fc408684a502a509d62108f7c839f02c41b68ff8838b161424a41738b7a170c13d41618d0200d411c823b003a3e64a2e9337212246a4920816104ae10841ad94a5058609e413d85f90c7e114480e416186c60b0414c8af5294903b613d8ead2641036e06d8f9927820a7206dc01d084203b401a80da820f156c9e083130886328c07bcc91067e50f448740db81b60324004849115ea4072076c01d0476156c8c9813520de48441b384e500120a6418980ab192216ac0a090c281b339c470982a71ee5033e2a48509118902de0048a2f177a3644603403581b2033c05b803508c6002400e89b309d61d7c004801d09d6118c4dc846d13520cf4007850908d60e943988b430212038e1da8342819f038c06780b708de03b2071c03508c6038c06d845d1caa117a071c0d9019e12ac05b8035038a43c44a640d9819e12ac05b803508c6036407180f7209e05b449340f781c6119c06780b701db05b449b40e381b2104405b803508c6002400e84eb209e020a06cc0b7019e002406c84ab006a118c11c801d09d626a42328135137213a406d81cf04fe0d84617893a81b311c406ac16d1265033e00e8009006a02dc066c0cf019a041a067c4751339033606682e521e21c8a066cbfb21e20b9205bc0350012007405b80cd019e2fec915828b003a0024007876d180e1e7451740cf816e033401a8463001e002400e84ab02c22b0491581c10eda2b343ce89d8819b02dc01a8463003a104406684ab08e60584231800901c641b455b40cd88c6002400e80cd285617d2066c0b7006a118c004801d08d241b460140b7801e118c0b0801d08de03bc06681c1016e12ac076876d18021e7451540b788de003c2318161003a0ac43b68ac70f3a275201ac0b7006a00740b980d5053218ec231823b001e033c20383330a9610cca1580d9257612ac07b8145026a071623b894a81ef152c203803f23d604241a7805d284a116a06cc4a30a96101c007905129b62c241d4827501b20d3c1688ae10cda19c4334833f028a03dc1709308819f18a423180cf28561c8a067c60b095607140678ac4838b118c688816d25d905ce06a801d006a118c004817309e234444d94173803a118c01a8009016e18a430582a1181e) (ReplayFast.packedGroup 6 0x5e46c34075827e04749e0815d202201e44874067887e070a02dc6470835010e02186530cb240b2021d0190c9a406a01acf6b1c220a947c74021896619e200bc01d084208ec021801701da152c8de801d047600d400b804300b603b43cf947b0b5600240108cf5240219e406c86670da21cc4546847702e1016e11d8043002e51ec56c8c6500ea00d4007801d00422bd467a867901b2152c333873100b614b409a843306d2070425783b1059613bc1e582d080b7005c11d8043030a51ea021c01700ea00d400e8d150156010c964805b05822d5c1b592870b0219bc3388f9902ea1b3a02dc0431ff2016c18982c502bd016e0218305058e016c0a240438a5e04dc09a8f6701fe534416386d10085016e29085490da2095c021cf511ff20ddc0cc402fa69e33aa010c07500862bd200bc021002e0504080807505c600d4305801d005e016c033879d00ea0b8c01a860b0012240450981271305019e004806714a62844198828706f62ba49674067895600240b682a117be2eb408b8337050e02b4065837b05da019c3b5405b816e09d427f805b02d20d44554846308de3444600405b850a09d2017c035003a1be401785dd00ea0b8c3058982805f0af43ce8274804300742108075003a08ec00b80810cf2008411c80091df23d4473f8dbb012200c44f180a3023a40ec38186ff05921cac21d8eb3032a4cba010c017028204fc0808075006a002400e86e50cf2008407d8319005e03cc0fb807f014a460c68886450c9e40c2017c4a50476007400486e50cf2333c860807508c6010c15890c32306045c06587fe8043005c33c801d00121b940808075047653b407980eb08c6010c667810d063202fc08e80cb2076123416682c900fa33341f1401780ea08e40078009003a042c08486e506260c6402d8021002e00bc041876d00860324079807303c64072041c5590212042c09f800915ea033c24680c9203900be06082fa802f003c00e80750626016c010831900121b94084810b006a0dbc041802f15ea3e6499b800f004204240858141027e002466780cf118a032426e80b1002e123406080ea805f06f400e80090dca01d411c823b001e10443b68043019203cc7388f3f1b623bac0f581c7005d020e007801d00ea0c4c02d802100121b94084810b028204fc26f84e7023e23143b6804303c603240584021823a008202dc075003a0c4c00486e50212042c01a800f01de460c08e903b20de035c166864500b651fc05880cd010612e4043886b0c623d3a02dc00f15ea12cc676813d00b503be00e813281b7156c2ac934906de32c2064c00f08c6070406080ee814b002413b80bf05ca134a043c16d089901d601a823b0012007437280870a9201d405280a9067e199c67a40a98cde4cda043c01d00121b9411c823b0cf2529419f8f51199e04fc68a93370ce23e642178fb31df239fc8058dbb08220744054407580121b942a48087014a04fc064833f1ea2333c99b8671134616047cc807508ae109c829901d289e0de414540c980121b942a480a5027e127c00785ab15ea480467a90b30966115c01d856b13460564367840901ee016c0e040a5a94a32448ee90b2810f00243728087294a1cc457a40878a92142421a80090dca021c33b9379067d021e2a48509086a127c00486e5001e3e6425c91630eda480401d890f0812016c4f1402f806200ba021c42b082208e411d80430cf2021c8058ef91cfe02a46dd40878cf23d4433c81bd1cfe39240ea94232051010e216842b082200d411d84a7008613646478c7302f644740e981bf037a439c62a81b718e9010e00e8043010306f418c4043803a0c6400e8427085a10ac1af823b010212fc14d84bb0e62480467792d90626003c004813513c60c5402181fd03560c5a040c109093e129c00e8427085a10ac1af8411047208ec007890f0626480488e84db09ba137c04382d3035a37c436685cf03ee02043978e351ad639f471288b319e1021e215842d06be480488e84df09ba12e400e8313094e0e042088035047208ec00786ab218a19c400b8e7f0e5e020666a8f391dd2402418f8dae802f07ac170836f0042005a01ac2390476003c004801d010210441af8381019202940b0842b085a109c08280371aea04fc01a810d094e108418983190652021c0de817b121e1aac2c089e32242419406d4035803a108406480a501020584213838106be00d411d801d020e05cc1248312820f03ec00e81070212040400e80be820b029400e8313020a029411d801d038905ee639872f196905ce213800f0ab217c431c82d30946243a017c091005e1c0c37f872b087633ac2b7817a820b020400e835f070203240528421020a058411c8173035206ec0eb90dc8353439c90290eb090e07b413d800903520c4a0ddc08106be0e040b0801d01920294210810502e6002401a82390476003c1898319039e07b413d836105620424085805113c505ce2de83c50c7d0416007810482c30294064808107020d7c01a82390476003c00e854b027e10840828421082202c47388db11dd63cfc65c943d00620c7c57090e70c7e406a082c087062502ae00e8420814b03240408411006a091411c823b003a0294055810521760582082c1731ca23c346ce8ed1020a3e5a0b9c1731ac238f4736837903be000c39e828e82e70a8c7808d931d92)) (q (ReplayFast.packedGroup 6 0x4044f1824d01e6042423180be82d30bac17040b1a1ca0b8c0588169003a0e0c013821e82d3439405886790012003c37283130632042c08493c102d2087c00f820f05ee4c444f14169801e229c12689e282c3132c552415f865a527c182415d847a072c05340138012004a064c0c90a6105664c2815901fa267c3ac894881db05642ae815d01da45520aec0fd02b103b64d0916f132a267c342850101da175c3d481f90d4503b62a189a10cc603b44cc4159933e052e4ce81f9170a46044c281331341004ea47854120f2053400782dd00260fcc00a90b50a0e435416a80e717623cdc18a824d200904f60048272827704d4194412785764d7c3a5412387120b7a08cc1191341047e08c895681f321ec5568345177d03be03180ef02ce03f4266895481df018c077816701fa251a077c063278202f407c811f12aa0c241b9879d057a03bc00483771e4903be28386952782202c2a2800921ce03bc09182ff148622ac7c04123929a2bd48bd40ef893e4f044aa869500c61414404880b048a002408b8319037a0694a3880ef129a2bd429f93550c223a843f487e70fda133c34386830f1e1ea40cf869d0e66175445587ab075a101417c894f08d218ac22040ef8a0e202c004846b01dd047e34a880b0a8a00243ce8fb9057a439c283811f05fe290c4558fb4823f253457a949081f30dcc0048957066a1b747dd40bd82ce018e05e8931127a047c49f80631006269c8c18367125e0b64178868924660af205ec01d023e24fc031880301f2249c89480bd0d4a24ec15e893709e604ea07cc11f127e018c1ae80f91276002436c838729d6483c8cc94b1127a0fbc985893281f315740a7801d023e24fc031893d09fa04ec970893701f224d487a84771265047e08f8931003a184c08f89310232018c40186af0fce442c899892f06aa0e14171893d20061c9c49380bd0579047e08f892f024e269a08fc11f12760ce407e892681db11ec858406380c624fc08c80ed1262047c49d892d0f4a1ff43ca87f9220615149aa8935216249148b7847b026a24cc49b80b3124d03b6031893f125a0d2c00e406380c624f40768931225224ec89f820c81db24f40318135099a472c497406380c600744d3893080c724b414189270ab224b410281230ec61d743a187e700c624c4195816b1d72321449d854501d9018e49682050c264d44119893b030e00240314133a306278a093c13502324f0449692270ff2491488193551269047e011893c823b14a42b882d08233047408f892f023208044c8411fa2660bcc42e411d823a046408f8201023205b44cf411f823a046449e80231261047689f8119023a0d340b494871279047608c89270402255208cc00912760464195920b131e44fc4a9834d0eee271208cc009003a267419a89c50eee24ea08bc805022e047440d41179062045c08c411d82da0466418882d023203f440641198232063c40d4119905a20c408c8815227e20340038823023a20d4a5987c510090476418916f103e140489f880d0aa612641c88685100a044426a87fb0cc61ae4a498826823320b41c78499072220c408c82bd09ee047441a91290db22034402919929d6154c264881f08c61dfc56f411d905a20c408c82bd09ee12641c880fd0daa203208cc83109320e44a598835100a14142a841178a7212641c992df170a1f9c40a93d5227e203203cc079022e118400b8e8b003a00243728cc11992195c646411780f2127c8f085292489043612588cb008e1d343a0407980f200e408683b70ba6331408e8c5e821b0f3c086877b002e08d463c8cb318be33142ce841f08f102860508024821b04346ea407989ae13841fd85a907ee043408b85290a3a052c08c837f07be10544d2804d023e01e42718442823f013497c8421057104761178c8a82331474294810d0296135c27083fb0b520f3c251849f002e08d433e8c79196633142ce8c5f0122270a086c49f094a00f408641178232045c242852709c2147426b84390ba60e8c1cb803907f626946ea800d16fa1b9415c41198a52149c28e8439002e332c01e85291996127c252810c822f149c28e8432820f062c082c383001903e607c926a81f7050c92280f7806e0b42077c54b015503b61e183c71a72084a06fc34f01bd03661d1814281af0d6400e40d388ca1e2a067c2510ad103361958016819700749a640c98ce2305a060c21d04690176069805c816f259c00f40b1874e005a056d2b3047902ae1688148814f357412140a581ce0e8c9594083831a090a040c461072a19e49c884d90a9216cc90090e5288a528c040808305c60c1c0d883dd06560b8c0ed81b0810302043058083072a16cca2281b4810f36641528d528107009c195406f89ba4cf2013c3cd00de009c1ca91a9012901be03788e501030edc005848e80f3317463f8c9c80df16cc037854b21ca06e2037c4c7004f009c2299406804f0cac1db85230a5a029c07f803908c20f341ca90e506e223940f28383061a07cc1be8dad00f2009c1128ebd00de046475f406f845201bc20f8cf9056e287203cc0791b6e088c6bf4079845e0642013c3b7007233441ca8d4d004e002c1e684611b0e0e3c6c5859d280e161c332866b1b0205f415280f51b0607cc0f28d891ade01e402485b9048a085c6b885f3040e468a03ec1f1089101e6453846119a2) (ReplayFast.packedGroup 6 0x4e8c5f9407f88c611d42378bfd20aa3012008c0510a720224026801b003a003c00484fd25be1fc43f687bb0f5244f42af91b108c6052c008872100ca03cc03f8aa28113006c11a8017013619e403ad02f1cfe167c6dd8f510cae193432c9029206240744148ddb011e00bc0de94231c91014600d801d001228bc01d8bbd04063034181850500a2303c0908e830eee2aac317825d0151014600d801d00123034517817b00762ef40268017001e026c34a94530da220a44488aab000e13c42b683af064e48040448ff88077006c00e800900a200ec517405180a200ee17482b3003608d400b801d01360c4c01d810a80df195c7d34051803600745c28a30809b006c11a801d009a19e4028806f0202026c6668ccf00ea03e2037c09b294a0b04a3d4051809a19e400d8235261206c2026c01b046a007404d804d04da01441248313088600ec09e40518036007402680b704d608d401d8051023207dc18c405186c2534a026c549093e006c11a801d20220234037836b06de04d403a89a3009a0142037c549093e1114037801b002e026c04ec1b7204e408c3268f46811b156c2ac836e80df006c00e809b01b6006c11a803b2022127c00e831906260b04037836f026a01d44d1805193d20142037c01b046a00ec00e81f70626152424f809b088a106c04c80eb018100c601987af2132028a017c031005d015604e80be809b404406481770a621a9c8cd401b8656006c0ec82970a960f940a292a7009a006c14b81d90a960f940058b270136127c12f84530245013600d83e5009a0a5c0ec854b028a197c058837d0136003c19384310b5a01542d1859503de002c5938099011a10447a8806f020a39d47328d6b1cd636fc0aa8eff0bae4cca082c09b045636ea037cd990456393202ac37d0136514c953841300de4b52026c00d0037006c0a3837d02760d54207810f00aa1184082804c82770e3420b810e80370e2433c90e5093e15241b88219042a006c44f81810356268c353813b009906060408c6f016206020a3c147028206140dc804c830b026c10f414781360e2c0a38461172e0614a0f809483730e2424d41b181360cfc86e94a4827b005c04d810b9e2e3e9c32b8fac816f003c04d823504da09ac107813d0212042c17b834306da06e40078009063202dc4f1413d802e09b411a813d06da06ec160809b036206dc7ba82a71ce906ee04d81b9a446019ca27413d81360d84a69813d296e52920dbd4c91e96192432b8f4e836b00f470541b19c32386c3248e14835b0024053844f035106ae10c943d071234e20d4c0090a8a0f040cac143046e05220c3c0a525de19e405280091fbd060e0ab8f2682eb36dc32b8db2806b026c01a41658b4a0b9a09dc52b0ada49041de867a81af1b7c052c0d7013602940b280a681af035c04d80a5027607c4053413b81360e1409d818304da035c0ba801d073a029404d801d0c2604ca0c1c01d0276105c0bac09b014a029a06bc09b014a029c06b801d07c2026c0a140d78136035c09d809b003a0e140ba840b01d505d604d801d014a018c460812b097a334a09dc09b014a039a099cf211f9e19447eb40a58136076400e8143248a152c29485250a5e103405241078caa196c7904105803a05041a3409b8266108400e8141020a11840408719007a026c1d0920300990416082804d08410416210801d020e0e2409d813302820e0c082843919da043a082c105084104ee09984210706007485d800d028d04ce2108383001a013400e813308420e0c00e81070276007421880ff028d04ce2308184813f3ca404f86570c9a3fa204fc09f1fcd03fe4f080ff2351032668a80c881f3002413b830e81c7005c25584b701f23bfc35887e70fda1d743a883210556080c0c3801e817f423c10d40b786462d7204dc09b046102a64f885a11719026e04d822f0305027e3288fee807702a40998017016e00ec19f85a520be528c9008679121e12cc00f8109021600740079011013e038c17b8571017d02a60998141002e007405b800f0012437485d80a9266e34543388ccf032a007c0ba807505ee0c044f18d430bd1065609993370ce2345485d90dd028204fc05b8ccf0a620644808888f1b521e9a0c8c017003d04ce05b94a5219e02dc64840c1801204cc18940b78842030400e8383020a064405b810f18de04ec1c485a51a9648044874191820a064400e40c1a19e108400e8105032a03040a341958842041400e80b70323108c230818b809a06162a5839a82f700243ce8c0682f30b440a241758f0a007a06fc0290145015611f8055045e037c78a413b8276377a02ac0551aa105ce2a5843882af43bc0ab8dab010236ea0abc22f1fb60204817401380261b9209dc13b1bfa454c71b822f054a4f8209dc22b045a367c151815681bf37dc1528f04813708c46c682231af901566cb82a51b41014600486e128f50086058800f0ab20c6433c8313093e12d4085869506c606940108279217651c40b982d1013602b4a3e85308043003c0108319062619e4085810906c612d405880df00a2015206fc00f00420c641898679093e042c084813b06c61a5425a85590162037c02ac175072a01540534175834a0d8c34a82f521760b820b9c2eb02a5047e7fb8aff1e61010e0218f4b1e9e192c79f411981d60464255811e82e3079407840bf8012))) (q (q (ReplayFast.packedGroup 6 0xe540c5800d000100160028001003a004404d80351df1002600d804d00f60e5a002c005013636ea002c0510002020400e40018022026c00b80cd000236ec0c48017013600046dd80111afe007c66c8ced1b5e00b4028802f01e200140de8d8f0012368c095837900d61bf410484c0805f000400b809b1b7603346db80111afe17cc6308c63003e33640a0813f00a203c40de8d8f0012368c873812b06f2018c7108f4d01d603cc6dc824508a2469a004c09b002e000406681b502e900060288001019a005c080801f0022026c0048cff1a8e01d40488ced1a6205442ce870924a600c2004c0010012005c04d819701e240a432b8f50801306f41958001002e0404008809b005e33b40048ec31e72024401e804480130cac00b8001037a00bc67680290022026c0048049011a3ba420f834107ae000c7788703036a1bec9a28ed880130cac00b8001037a00bc6768011013600240488e871dd207a41a083d700dd00261958017000206f40178ced019a040400f8011013600247438093068200f601883d524a90026014832b0146005c00081bd005e33b404d817103d200249c580451f2900263828725001204ac1bc806302de01940a79036805f004404d8ef91ea201f404880b11f661c0c37f812b06f21bec21d86b51c4217dc6ed865720623acc81290288003033400f809b1a8a3d2c00b80110136014401e8719009a3bd48178ced016203c480387030dfe06f437686fb087600bc758817103d23eb4811812b07ae0002017c049048e021a00bc01f0022026c195801700fe02140178d451dea3d2c75880b1048e072402487030dfe1bb421d80879c620682017c32b00a201fc042802f063207cc00f809b010e342c32b8d40810f01f40f981bd0022026c01480871d863a4404880a30136004476180170e061bfc376843b012a02a41498b991e0d021e0f98088810b0cac0288017005e026c6c7808503e605d2042c319005d01fe017805103ca0c6203ec017003e004404d8ef91a8e36ec7a8902f012202c437f843b119617dc70f8ddb1d660e7c818406f8022026c77880911b6500be195802e806b08847a8402f80a2005c0178011013601bc060808700fe02fc042807d006a0a94767809101621bfc21d85f71c3e3a548128f7a806b021400b8011013637bc70080b703d2170c18d8271006901f60ee801700fe004404d80c9054a37bc03e8dbc8193004404d8ecf1b8a01f62f9807d095642ba060c02f00de03042d480fe8183005c00f80110136387477c8d471ea236ec8178129012202c40ee87030dfe1bec21d86b50bee387c6ed8eb3204a40c2037c017013601bc7a890290cae40ba037d445002e01bc03f8657017d021600f809b010a338a05fc09b1bf20a94783407f81360732037c09b00fe3852017c01f0022026c7d98d1f1db20cac00b8fad1b4602440178f1701621bfc21d85f71196387c74d806f1b9500be04d80171f5a39642cf8c9100223b646d18091003e03fc2d28113005d02de6fc8e19011a379a037cfb1204a01ba058c09101bd02a66c78f4b1e62024412d9356812b01240ce81a3048e3d1a044c0290022026c32b8ef101123aba049cd311d5236bc803808d805202262fb80911c45021600f809b1a3e0a9468b407f81363e9c1528f7480fb024c086407b83b2539404a4075803e004404d8cff0452351200fc01f013601d401c8a0f1b1e013400b817480eb007c03a809b1b4635ac15482a31b76354c85d8d9880a3004404d805080eb004404d80750632007403e81b280eb004404d81f100a306cc0c8401f8022007c0c8801f0022026c0d9401f8072007ca13804d002e026c817801f0072509c04d8f51141e00e400f94270136195c814401f8072013400b8a0f0022026c00f8ef11dea195c761401f8072007c026c5d30035007e0f3809b003e3a445078f470b7202440de8009002e3d2c04e8597010a19546e08f3f01d2114495e849308220f3c1f487091e71007e0f8801f037a283c04d8221003a005c026824706f2014432b85b90cb6406414787490e8a1bb43d8819f1bb20acc074815880a3091c11080170122026c81185f31e990136110801703ce283c04d8eaf0cae3ac200fc01101363c5c76c8221002e007c7d68a0f00dd00ee0f886d28037004404d81571e9601ec6c74011809a004401d801b003a026c044403b809a398403a803b00a20044255804d0036005c04d807f0d2a1b4490085b10ada05b44ed949b13a501fe008803b02da013429c84ab0036005c04d89dd0d620cd487c87f11e623fcc26287bb0cb2157a01dc0510022013403a84ab00122b4c03f8ad5066a00ec864407f8cf2129c255800915a60bf400d8235002e0074007809b28a61a5431486d10d4e059490087bf0b6215b427884190c22118c73d87f3172a401a03ac01b046a005c04d807480a30044255804d013600240288a9d065e0a4c7b594b700fd0226a5683131e2e0ddc7c7407f81363fe2028c539002212ac25b80510d6213f400d801701361fc43f687bb0f521a7498b86550cb63d2a028c53900360074071403b8a26006c00b820301360cd47988ff3064a193444487f90d79004604480510076006c00e8011177e01fc5fe92e109fe28c203fc5390036005c00e809b00fe15b40b984012022101c1ad8c050986304203fc01b003a005c03f8539074a) (ReplayFast.packedGroup 6 0xac474412380562fda090c02b154904660158bba822f00ac5fd41158056235a089c02b133d043e0158984821b00ac4cb410b80562522083c02b180904160158aa6820700ac4cc40ff8056302207dc02b145103e60158a3081eb00ac18c40e7805640da071c02b17110386015897a81bf00ac5c740db80562ab206ac02b1555034e0158aa8819f00ac4e740b180560da2051c02b181901e624f80792149025e06987990c921b0203ac3f9002500c601586e5014600745be803080cb1b2c36280968047007c383803a8027038c009806505e2036a009c0e70046033c8f780e3002602a486e829300e902a601583128047019401180d4812b02a404a402381c202c401180648163003c03280b101fa037a058c0b101fa033a058c0b1004e28d40d78a3881c703840098a95118e038c06780f5004e02c45e181af178d03d6009898681c7004c07080fd15290386071806480270384009806500d228fc0b380fd157501a601586e10071004e0328069031e0194009806881d31844001406980d2460c55c40e181c2039e032802301c7063c034c0691479038607e8065019e05ac0b689d1066a0a040138a3480d3059c032c02b17e601a45518065132901a601588d100d22fbc058899480d300ac5f980e317ea1a1407080cf00d2289a071c02b01c2033c5f99183170a2ee2070c02b01c22fac07e8aa30c1a2fca070c02b0116265206fc16d019d036e1778a3c819f00ac06780db156d033e0158bf1019e2f242668c28819f033c8c18c2a81bb4d541438800819f30a401588f717e226a406e8ab70162033a06ec02b01b726a45f894a11851033e7c881fa80472ae4009c02300262adc0b689d08047004c06780231856036c196833b1cc22f2206dc7771475008e067802302da28fa067c013099a460c06740d980561b9401c40cf979205b450d40138026033c07e879d1569033e51c89d101ba47ba009c02b01fa4bbc009894a819b1484297806a819300ac4f1400180020652060c001029902fe000815c8157000405540bb800203ea041c001010502de00080d8816b00049f640b180020452057c00109d902b600082668153000408140a780021162052c0010a31028e0008634813700047aa409580023a5a049c0011a7d023e0008374811b000416e408980024352043c0011e3502160008fbc810300047e4407f80023c8a03ec0011fa101ee0008f1880eb00047a9406f8002325a036c001190501ae000814880bf00047e2405380023c7a028c0011e39013e0008e9e809b00046d2404b80023612024c0011db5011e0008c86808b00047c3403d800200f2015c001014a00aa01ec06d07c900ee00080ac807300040154031800235da00ec0010305000e000801d00063f5c7ed86cb005f029436e402d81fa255200ec001003a000401c802d006200bc03180af1f6e267c4bd86af0fda1ea481e89851cc20d244a44039800200b4018802f00c602bc2ae80031fae18f401c8819133e26647ed86c700761abc3f687ef0f521f3481e8357130a26549e0915505fe19e201dc0011fb100e6000801d803a3eda017c00100623edc016801d030e03b200ec00106ee3c82001c001000600747e3401f8002039a00ec6531e41000e00e801f005a00bc001895d12c200a60b680628007000400180290002349c0168038805f00040018d27005a00bc01ccf830256018a017c01d003e00b4017895d00c6059c07e8940805f0004014c0350c5207cc099401d800202947ed4003800200d43148003003a0e7409940038002039c000803500523a840018001007207c4a138fd88053000401a8629005a179c0994003800200a46d3802f0e661c0401d8dcf011e000a01dc001006a00e4314802d009e04cc0fa9364805f000479082530b763e0c00f802d056a098c7db8dcf04d604b44bd4029800200d4790839d0ca23f3a001c001006a028c001803308224cb47df401f80023c8401a801f1a4e00a47c181df005d00a60008035003e349c01d8001006a18a42d48132803f000400f8dcf1e42369c0738259037a00d402381dd03c207240148f831f9e3a842d485c301c2056c0c980011c123edc0de805f003e373c6d3808f006a05fc314802d003a00f41088227008a0b0c15f404580023edc01681171ebe05f407a86e90e1a02d40a781270dae19ca01ec0012322058c0af8126803f00040de803d1a4e3c8400f80e6807b00d401681bd007250ea016c001005a029a017ca0f1f9d00b60008f21005a3f5c32981331f8e00f4a11802e807b07d4017402d800200d40168ea101ce1724134906b1c7e51da01ac001014d00b600080a7005a03ac507800101ce00047e780011e4200b46e78de30e6e1c3c128804b1b4e023c06780b5087a05547db826d0c8a1b2c7ed402f81d600b60008f21005e03a469380e7005a00d405d842511920e64228906b0b6e3f3c7db8ea103c20ddc024824f0e1500d6000802f01d2349c6d38029014e3c847eb81330b52111c7508035025604947c1815b1c1100d60e4804904a61732017c02f0063005c016402f80023f1c0838fcf1e42194c7eb8a7100a6029a016c0011fb5009e000819a803f00040e481e11d42257c7e7401b80023f2a00bc0a50dc9004600093de801b0004a5a400980020f02002c14300030144000801d000a0b8c0138008800b000400e8461000a)) (q (ReplayFast.packedGroup 6 0x9c0188039019a0014095800f002e00bc04980a90a8a06a40618561017e00dc00681512905009e01c8029002d008601c8017004e00c4283801d203e151401040278aba00e4054802f230602743ce806501fe001c0694023804e407a010c0190ac9007600e85a521ce17940f9802a803b19e40108627004201e400b802b114e007400980628043003c33c80a90a924394873807901ea014c0108017005617bca2281e5003a020c00f80230c8218fc02e826d02d1008e2ac80228043439487381030c8618fc010800480a701e402940238b66528c90090e50152008c1ad878500b5018e031807d00ea196c32c807080fb01f403a402b805602f2016c02b005901ee015807a804700ac011409d805604fa04dc02b0279026601588c4811700aca2e408980563e6203cc02b15e901de015932080e700ac30e406b8056048a032c02b05110186015812080b300ac52340578056046202ac02b0229010e01580fa808300ac4e9403f8056038a014c00f00020014061802901e203da01dc0d5006b00ac08b8007014500ae015810b01b100ae0078001005203c405d40278c4e006600c80dd01c2004c0348027021a00ea013c01901d6038400981fd0001006600980a7006a16b405c80c101dd005634a80a8802716d402080270172004c07583ed0051004e0158019004e4be40bf80410b6a0eec8f08015017240d403c8f99085200fc0098055015601dc030829f00d202c4021405585a20282009c03f1f32023405b80ab00ee015c009806b26f2149409a8b590266010e00b809a807f005402183b5007e022a021d32104fa09fc0d381a505a2032c861402b804e47842da8041017203ca00cc5b50082009c05c91e101e640d400f806502fe01042da83bb004e478400a80b9016e01e40398019018a031c055805700b200ac06480eb002e41a4021402b803e026403481ff005601ac04f855900aa22e40a9407380ca0032015c0d70055005600a810902f1019601391e10b6a010405c903502fe00fe03b808c804f009c002402b8c8a0272013c065002a16d402083bb206a01e48c784b10112009c06680af0a4a043c215803f00e603b400f800d014a437c0158133002e047a087c065206a03c60398028806f00dc078409f816204ec323809e821b0984006407f8a8a01fa079c03d0c4d002e0058083031a00ec6d4945481db03140064025806e01cc012403f8216189c2b284370866044c1af803f01d900a6079802881bb0374014410b891200a2081c483005101ce0398028818b031401440c7818e00a2078c525023903be1e783b281db0f3c1dc401387fa004a075c3e7002503861f4801281bb120400940c98bbe004a05bc509002502ae1e4801280fb01f469d407f802641e4014403d807a004a031c3f9002601fc05580631a0902ae1e883d91a0501fe1fc80131e76341c1e98f3480fb404c1eb8ffc80cf11fc009402b8056019a034c069230602a409a806b0a9201a48c180c3002e050c2504069826a030c03440719a7a0f4c7ff4067828e0cd4038405380a6000a032c17f0a96002405540639e660f5c79d403d891600a2016c06500c600b2018c031035a00f405b803a807b00f4268405380a601fc32b807c8003000400b80f500ce011205ec0350b5601ea032c065148902ce01a86f30075022e007824d019100360758028800300040068029011601ea006c001006a00142bc93370b5603d40064001800a00240788d33001215142da901f0001019616d811680c715740b6814c80a719343248052805b274c0b580fa805300b4031816700c600b4014816d00ca254a03dc03528c200ea03bc0770025019601680bd00f60192016c02d00c603b401480b30f8900b60a4802c80530374159814b01c200a406e80ef0676018c3bb802c81df03f44e340dd81ba460c0768029230603bc07640dd821e037403140ef81de00b2070c0e1005903be077818f12a6460c4e393b70ff61ea428a806281df018c0b380ef005e4bbc03240e181de040c8c1802901c1040e077802916b503be07e80b3031e0192070c18f12a503760b680fd131d02ce07787d50fae1f743c7874f220641f406e862708c6141c253802d00c614142a2855d000e063c086812908d6121423d83ff0026040c08080ab0bae082c1df80b3028a0f6c070814b28de1cbc3078291055d03be313855d005a0374003818f021a121400985d7028a1a7206ec07b0215019607e82bd00c600b4085830900ca255c093891280cb00b440582bd00ca018c085830901de2514198815480f702f42a28507001e03f406e806501de25145c3833100f50376017915c80cb019401680fd00c60c2419681410d2a0d8c06e82bd02ce05565c3869a81bb00b4031830902ce25145c380dd06f625343b782ff0f5222ac34e414180c6059c26689468227142c009406580ca0d940a54065822615740a0916f00c6042c08880e10a8a004c14a810308f6101c032908882270d8c0a5402d82aa00b40318167022505564e2802902250546137803a805700ac0af4021805600820a6c02b02c1049e015812681db00ac076414b805605620a4c02b0295019e0158066828f00ac0cc411b8056046a0a2c02b03f1050e0158442828300ac8aa413f80561ee209ec02b15dd04ee0158304826700ac45a412d80562e2a095c02b26d104a60158818824b) (q (ReplayFast.packedGroup 4 0x30c06c400b8016022c06c8ce70079002e00180730bfe00c4008828d00f6004c223800a802300042e88616801702040248085009a013c048803302621b9a001c0d9000615740a7809d002e040c313800b00021574001814f063a0272001c001002203f4067809b01b6008405680790005005e00080d900d2005c012855d003a007c04d802701a600a40678021023601bc07240298a8a155409780990005009e000853f0806153c2a2849727a62a6c356401f8002007c00bc0d900d2036c083812501f2044403f801701fe008c14a808d01da037a012c00101b2044c2838069004a18b406940258002007e30680d8803b00040038104802f0004002807f0202025a005c00101fe04b40694001803a002c032879d0001002e01886270032003c046901f0a8a02d401180ed00f2439410d801e800301a40008041031e0162000c00100ae0084021801d0a8a0252000c0430062009400e801700d201840888055018600a4081806b052a00fc076800105a200840054025803a0154011c0c3000a000409c813700490076034802c802f01a403f802c8023007400880690075004600a8011002e0bf40224011802a0074008806915a5004600b80110069007623a801d09fa188200ec06901cd005600e8039002a009c0188023002d005600a802e804f) (ReplayFast.packedGroup 3 0x100060014143853f001200449aa812f000e1f9a004c00300120014143803100320142004c00100120362002c00101b20014004c47300fd0016000800501d1001e000808700da011c91b804a800b000c00280d9001e008c00880ed001a0054168808f001202ca002c0010006022c06c8069000a01dc6b285ab0b5a407c003801b00ce18b454781671429001e00080d90aba01a45458007175d001606c800b0b5616b480f8001000603640348611000a01fc08080d10025002e000808901b21844005800500fe04040688677002e017c31385d7175d005e00180d900d200c400c901f002728440b38a8a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31881 : (runProg 6 (evenMask 217) (s31881,get4 s31881 0) p31881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h58 h62 h64 h70 h76 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u30 := (R u62 (R u29 (R u26 Z1526 26) 29) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3973 u8 8) u76 76),(R Z7825 u58 58),(R u1 Z3 1)⟩,⟨(R Z1041 u88 88),(R Z4961 u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1890,Z5768,Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7247 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4234,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1199 u88 88),Z5223,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2082,(R Z6456 u88 88),Z2082,Z2082⟩,⟨Z2999,(R Z7489 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z459,Z4626,Z459,Z459⟩,⟨(R u26 Z1428 26),Z5383,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2250 43),(R (R Z6820 u30 30) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3373,(R Z7637 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4823 u8 8) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1658,Z5527,Z1658,Z1658⟩,⟨(R u113 Z2512 113),(R (R Z6971 u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3653,(R Z7736 u30 30),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4016 u8 8),(R Z7844 u58 58),(R u65 Z31 65)⟩,⟨Z1098,(R Z4997 u76 76),Z1098,Z1098⟩,⟨Z1964,(R Z5799 u124 124),Z1964,Z1964⟩,⟨(R Z2783 u120 120),Z7401,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z244 u70 70),Z4340,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5257,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6562 u58 58),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3076 u58 58),(R Z7535 u30 30),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R Z559 u76 76),Z4706,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R u29 Z1488 29) u30 30) u61 61),Z5419,(R (R (R u29 Z1488 29) u30 30) u61 61),(R (R (R u29 Z1488 29) u30 30) u61 61)⟩,⟨(R u109 Z2316 109),(R Z6848 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3470,(R (R Z7656 u30 30) u88 88),Z3470,Z3470⟩⟩,⟨⟨Z959,(R Z4867 u8 8),Z959,Z959⟩,⟨Z1755,(R Z5563 u124 124),Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z6999 u58 58) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3713,Z7759,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4068 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5029 u76 76),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2017,(R Z5836 u124 124),Z2017,Z2017⟩,⟨(R Z2835 u120 120),(R Z7430 u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z330,(R Z4412 u124 124),Z330,Z330⟩,⟨Z1387,Z5287,Z1387,Z1387⟩,⟨(R u43 Z2210 43),(R Z6686 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3238,(R (R Z7576 u58 58) u88 88),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z716 78),(R Z4768 u8 8),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1582,Z5453,Z1582,Z1582⟩,⟨(R u109 Z2356 109),(R Z6877 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3524,(R Z7678 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z991,(R (R Z4891 u8 8) u124 124),Z991,Z991⟩,⟨(R u43 Z1792 43),Z5671,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2604 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3767,(R (R Z7780 u30 30) u58 58),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4111 u76 76) u124 124),Z139,Z139⟩,⟨Z1163,Z5198,Z1163,Z1163⟩,⟨Z2048,(R (R Z6098 u64 64) u70 70),Z2048,Z2048⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7459 u30 30) u58 58),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z349,Z4569,Z349,Z349⟩,⟨Z1412,Z5319,Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R Z6762 u58 58),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7608,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4794 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1615,(R Z5485 u124 124),Z1615,Z1615⟩,⟨Z2478,(R Z6940 u70 70),Z2478,Z2478⟩,⟨Z3593,(R Z7702 u30 30),Z3593,Z3593⟩⟩,⟨⟨Z1008,(R Z4940 u76 76),Z1008,Z1008⟩,⟨Z1863,(R Z5695 u124 124),Z1863,Z1863⟩,⟨Z2670,Z7198,Z2670,Z2670⟩,⟨Z3864,(R Z7802 u64 64),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3981 u8 8),(R Z7831 u64 64),(R u65 Z19 65)⟩,⟨(R u29 Z1056 29),(R Z4969 u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1925 109),(R Z5776 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),(R Z7261 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z192 u76 76),Z4254,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u56 Z1214 56),Z5228,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2090,(R Z6477 u88 88),Z2090,Z2090⟩,⟨(R u43 Z3009 43),(R Z7501 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4640 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1432,Z5390,Z1432,Z1432⟩,⟨(R u107 Z2270 107),(R Z6825 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3380,(R (R Z7643 u30 30) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u26 Z894 26),(R Z4841 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5543,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),(R (R Z6977 u70 70) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3671,Z7743,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4024 u8 8),(R (R Z7848 u58 58) u64 64),(R u1 Z36 1)⟩,⟨Z1105,(R Z5013 u76 76),Z1105,Z1105⟩,⟨Z1975,(R Z5808 u124 124),Z1975,Z1975⟩,⟨Z2787,Z7412,Z2787,Z2787⟩⟩,⟨⟨(R Z272 u14 14),(R Z4360 u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1321 26),Z5271,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2176 u58 58),(R (R Z6599 u30 30) u64 64),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R u109 Z3145 109),(R Z7551 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z579,(R (R Z4735 u8 8) u76 76),Z579,Z579⟩,⟨(R u78 Z1559 78),Z5424,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2324 109),(R (R Z6854 u30 30) u58 58),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R Z7662 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z969,(R Z4871 u8 8),Z969,Z969⟩,⟨Z1770,(R Z5569 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R (R (R Z7007 u30 30) u58 58) u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3722,Z7763,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4084 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1150,(R Z5035 u76 76),Z1150,Z1150⟩,⟨Z2022,(R Z5844 u124 124),Z2022,Z2022⟩,⟨(R u56 Z2841 56),Z7440,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z334,Z4480,Z334,Z334⟩,⟨Z1391,Z5293,Z1391,Z1391⟩,⟨(R u43 Z2216 43),(R Z6698 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3244,Z7582,Z3244,Z3244⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4774 u8 8),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u29 Z1586 29),Z5467,(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6902 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3547,(R (R Z7683 u58 58) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z995,(R (R Z4902 u8 8) u124 124),Z995,Z995⟩,⟨(R u107 Z1819 107),Z5675,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z7133,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3827,(R Z7784 u30 30),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z161,Z4196,Z161,Z161⟩,⟨Z1187,Z5203,Z1187,Z1187⟩,⟨(R u56 Z2052 56),(R Z6302 u88 88),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2924 113),Z7471,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z386,(R Z4578 u124 124),Z386,Z386⟩,⟨(R u26 Z1416 26),(R Z5324 u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2238 107),(R Z6784 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3319,(R Z7617 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z784 16),(R Z4801 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1619 u93 93),Z5493,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R Z2485 u80 80),(R (R Z6944 u58 58) u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3613,(R Z7710 u58 58),Z3613,Z3613⟩⟩,⟨⟨Z1019,(R Z4945 u76 76),Z1019,Z1019⟩,⟨Z1876,(R Z5706 u124 124),Z1876,Z1876⟩,⟨(R Z2678 u124 124),(R Z7215 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3874,Z7809,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u8 8),(R Z7835 u58 58),(R u65 Z23 65)⟩,⟨Z1072,(R Z4973 u76 76),Z1072,Z1072⟩,⟨Z1943,(R Z5787 u124 124),Z1943,Z1943⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7271 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4302 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1254,Z5234,Z1254,Z1254⟩,⟨(R Z2099 u120 120),Z6520,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u107 Z3037 107),(R (R Z7511 u64 64) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4664 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5396,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2299 45),Z6831,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,(R Z7648 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4846 u8 8) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5550,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z6983 u30 30) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3682,Z7750,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4039 u8 8) u124 124),(R (R Z7852 u58 58) u64 64),(R u1 Z41 1)⟩,⟨Z1114,(R (R Z5018 u76 76) u124 124),Z1114,Z1114⟩,⟨Z1990,Z5818,Z1990,Z1990⟩,⟨(R u56 Z2796 56),Z7419,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z318,Z4376,Z318,Z318⟩,⟨(R (R (R u26 Z1333 26) u30 30) u58 58),Z5277,(R (R (R u26 Z1333 26) u30 30) u58 58),(R (R (R u26 Z1333 26) u30 30) u58 58)⟩,⟨Z2196,(R Z6628 u64 64),Z2196,Z2196⟩,⟨(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R Z7563 u64 64),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4741 u8 8) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1574 29),Z5430,(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u109 Z2328 109),(R Z6868 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3498,(R (R Z7666 u64 64) u88 88),Z3498,Z3498⟩⟩,⟨⟨Z980,(R Z4877 u8 8),Z980,Z980⟩,⟨Z1775,Z5576,Z1775,Z1775⟩,⟨(R u113 Z2556 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3756,(R Z7767 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4092 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R Z5041 u76 76),Z1154,Z1154⟩,⟨Z2032,Z5856,Z2032,Z2032⟩,⟨(R u56 Z2847 56),Z7447,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z341,Z4554,Z341,Z341⟩,⟨Z1395,Z5302,Z1395,Z1395⟩,⟨(R u43 Z2223 43),(R (R Z6719 u70 70) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3260,Z7591,Z3260,Z3260⟩⟩,⟨⟨(R u16 Z726 16),(R Z4778 u8 8),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1591,Z5474,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6915 u58 58) u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3566,(R (R (R Z7687 u58 58) u64 64) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z1000,(R Z4928 u76 76),Z1000,Z1000⟩,⟨Z1849,Z5682,Z1849,Z1849⟩,⟨Z2628,(R (R Z7144 u30 30) u64 64),Z2628,Z2628⟩,⟨Z3831,(R Z7788 u30 30),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4216,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1191,Z5212,Z1191,Z1191⟩,⟨Z2060,(R Z6342 u58 58),Z2060,Z2060⟩,⟨(R u113 Z2937 113),(R Z7478 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4592,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1420,(R Z5337 u124 124),Z1420,Z1420⟩,⟨Z2242,(R Z6792 u64 64),Z2242,Z2242⟩,⟨Z3335,(R Z7626 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4806 u8 8),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R Z1624 u93 93),(R Z5500 u124 124),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2495 49),(R (R Z6959 u70 70) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3617,Z7720,Z3617,Z3617⟩⟩,⟨⟨Z1029,(R Z4951 u76 76),Z1029,Z1029⟩,⟨Z1881,Z5756,Z1881,Z1881⟩,⟨(R u49 Z2687 49),(R Z7227 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3878,(R Z7813 u58 58),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4010 u8 8),(R Z7839 u64 64),(R u65 Z27 65)⟩,⟨(R Z1093 u93 93),(R Z4992 u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1955,(R Z5793 u124 124),Z1955,Z1955⟩,⟨Z2770,(R Z7289 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z232 65),Z4330,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1296,Z5251,Z1296,Z1296⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6549,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z3047 u124 124),Z7526,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4684 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R Z5405 u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6842,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3439,(R (R Z7652 u30 30) u88 88),Z3439,Z3439⟩⟩,⟨⟨(R Z934 u90 90),(R Z4861 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5558,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6991 u64 64) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3707,Z7755,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4054 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1130,(R Z5023 u76 76),Z1130,Z1130⟩,⟨(R Z1994 u70 70),(R Z5825 u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2831,(R Z7424 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R Z323 u8 8),Z4400,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1381,(R Z5282 u124 124),Z1381,Z1381⟩,⟨Z2202,(R Z6670 u64 64),Z2202,Z2202⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7569 u30 30) u88 88),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4745 u8 8) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1578,Z5447,Z1578,Z1578⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6872 u58 58),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3506,(R (R Z7672 u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z986,(R Z4884 u8 8),Z986,Z986⟩,⟨Z1781,Z5663,Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R (R Z7035 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3761,(R (R Z7774 u30 30) u58 58),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4102 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,(R (R Z5048 u76 76) u124 124),Z1158,Z1158⟩,⟨Z2043,(R Z6044 u70 70),Z2043,Z2043⟩,⟨(R u56 Z2856 56),(R Z7452 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z345,Z4559,Z345,Z345⟩,⟨Z1408,Z5313,Z1408,Z1408⟩,⟨(R u107 Z2227 107),(R (R Z6730 u64 64) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3300,(R Z7596 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z764,(R Z4784 u8 8),Z764,Z764⟩,⟨Z1605,Z5480,Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6935 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3574,(R Z7695 u58 58),Z3574,Z3574⟩⟩,⟨⟨Z1004,(R Z4932 u76 76),Z1004,Z1004⟩,⟨Z1856,Z5688,Z1856,Z1856⟩,⟨(R u56 Z2646 56),(R Z7169 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3860,(R (R Z7792 u30 30) u58 58),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z179,Z4224,Z179,Z179⟩,⟨(R Z1195 u88 88),Z5216,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2076,(R Z6442 u58 58),Z2076,Z2076⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7484 u58 58),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4604,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1424 26),(R Z5360 u124 124),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2246 43),(R Z6806 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3352,(R (R Z7632 u58 58) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4814 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1642 16),Z5523,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2508 113),(R Z6963 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,(R Z7729 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4957 u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1886,Z5762,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3882,(R (R Z7817 u58 58) u64 64),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3974 u8 8) u76 76),Z7827,(R u1 Z4 1)⟩,⟨Z1042,(R (R Z4963 u76 76) u124 124),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z5769,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z7253,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4236,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u56 Z1205 56),Z5225,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2084,(R (R Z6457 u30 30) u88 88),Z2084,Z2084⟩,⟨(R u43 Z3002 43),Z7490,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u26 Z469 26),Z4628,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1429 26),Z5385,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2251 43),(R Z6822 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3375,(R Z7639 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4825 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1664,(R Z5529 u124 124),Z1664,Z1664⟩,⟨(R u113 Z2513 113),(R (R Z6972 u70 70) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3654,(R Z7737 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4019 u8 8),(R Z7845 u64 64),(R u65 Z32 65)⟩,⟨Z1099,(R (R Z4999 u76 76) u124 124),Z1099,Z1099⟩,⟨Z1967,Z5802,Z1967,Z1967⟩,⟨(R (R Z2784 u120 120) u126 126),Z7406,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4350,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1309 26),Z5268,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3077 u64 64),(R (R Z7537 u30 30) u58 58),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z570 16),Z4708,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),Z5421,(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨(R u109 Z2317 109),(R Z6850 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3471,(R (R Z7657 u30 30) u88 88),Z3471,Z3471⟩⟩,⟨⟨Z960,(R Z4868 u8 8),Z960,Z960⟩,⟨Z1756,Z5565,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3715,Z7760,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4074 u76 76),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5030 u76 76),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2018,Z5838,Z2018,Z2018⟩,⟨(R Z2836 u120 120),(R (R Z7432 u58 58) u88 88),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z331,Z4474,Z331,Z331⟩,⟨Z1388,(R Z5289 u124 124),Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R Z6693 u58 58),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3239,(R (R Z7577 u64 64) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4769 u8 8),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u29 Z1583 29),Z5464,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u109 Z2357 109),(R Z6879 u58 58),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3531,(R Z7679 u88 88),Z3531,Z3531⟩⟩,⟨⟨Z992,(R Z4893 u8 8),Z992,Z992⟩,⟨(R u43 Z1793 43),Z5672,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2605 113),(R Z7119 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3773,(R (R Z7781 u30 30) u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4112 u76 76) u124 124),Z141,Z141⟩,⟨Z1167,Z5199,Z1167,Z1167⟩,⟨Z2049,(R (R Z6100 u64 64) u70 70),Z2049,Z2049⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7460 u30 30) u64 64),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z350,Z4570,Z350,Z350⟩,⟨Z1413,Z5320,Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z6763 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7610 u58 58),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4796 u8 8) u124 124),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1616,Z5487,Z1616,Z1616⟩,⟨Z2482,(R Z6941 u70 70),Z2482,Z2482⟩,⟨Z3594,(R (R Z7703 u30 30) u58 58),Z3594,Z3594⟩⟩,⟨⟨Z1009,(R Z4942 u76 76),Z1009,Z1009⟩,⟨Z1869,Z5697,Z1869,Z1869⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7200 u58 58),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,⟨Z3866,Z7804,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3982 u8 8),(R (R Z7832 u58 58) u64 64),(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),(R Z4970 u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1930 109),Z5778,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R (R Z7263 u30 30) u58 58),Z2734,Z2734⟩⟩,⟨⟨(R Z193 u76 76),Z4276,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u56 Z1216 56),Z5229,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2093,(R (R Z6486 u58 58) u88 88),Z2093,Z2093⟩,⟨(R u43 Z3015 43),(R Z7502 u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 Z503 78),Z4648,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1433,Z5391,Z1433,Z1433⟩,⟨(R u107 Z2273 107),(R (R Z6828 u64 64) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3382,(R Z7644 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z906,(R Z4842 u8 8),Z906,Z906⟩,⟨(R (R Z1676 u80 80) u88 88),Z5545,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z6978 u70 70) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,Z7744,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4030 u8 8),(R Z7849 u58 58),(R u1 Z38 1)⟩,⟨Z1107,(R Z5014 u76 76),Z1107,Z1107⟩,⟨Z1981,Z5810,Z1981,Z1981⟩,⟨(R u56 Z2790 56),Z7413,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4366,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R (R u26 Z1329 26) u30 30) u58 58),Z5272,(R (R (R u26 Z1329 26) u30 30) u58 58),(R (R (R u26 Z1329 26) u30 30) u58 58)⟩,⟨Z2177,(R (R Z6600 u30 30) u64 64),Z2177,Z2177⟩,⟨(R (R Z3153 u93 93) u126 126),Z7557,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4736 u8 8) u76 76),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5425,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 Z2325 109),(R (R Z6855 u30 30) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R Z7663 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z970,(R (R Z4873 u8 8) u124 124),Z970,Z970⟩,⟨Z1771,Z5571,Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3733,(R Z7764 u58 58),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4086 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1151,(R Z5036 u76 76),Z1151,Z1151⟩,⟨Z2025,Z5846,Z2025,Z2025⟩,⟨(R u56 Z2843 56),(R Z7442 u58 58),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z335,Z4488,Z335,Z335⟩,⟨Z1392,(R Z5295 u124 124),Z1392,Z1392⟩,⟨(R u43 Z2217 43),(R (R Z6709 u58 58) u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3246,Z7584,Z3246,Z3246⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4775 u8 8),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u29 Z1587 29),Z5468,(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6904 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3550,(R (R Z7684 u64 64) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z996,(R Z4922 u76 76),Z996,Z996⟩,⟨(R u107 Z1828 107),Z5679,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R Z7136 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3828,(R (R Z7785 u30 30) u58 58),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4200,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1188,(R Z5205 u124 124),Z1188,Z1188⟩,⟨Z2054,(R Z6304 u88 88),Z2054,Z2054⟩,⟨(R u113 Z2928 113),(R Z7473 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4580 u124 124),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1417 26),Z5326,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2239 107),Z6786,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3320,(R Z7622 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z787 16),(R Z4803 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1620 u93 93),Z5494,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R Z2486 u80 80),(R (R Z6945 u64 64) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3614,(R Z7711 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1023,(R Z4946 u76 76),Z1023,Z1023⟩,⟨Z1878,Z5753,Z1878,Z1878⟩,⟨(R (R Z2679 u120 120) u124 124),Z7223,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,⟨Z3875,(R Z7810 u58 58),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4002 u8 8),(R Z7836 u64 64),(R u65 Z24 65)⟩,⟨(R Z1089 u93 93),(R Z4974 u76 76),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1944,Z5789,Z1944,Z1944⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7282 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4304 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5248,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R Z2100 u120 120),(R Z6526 u58 58),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3042 107),Z7514,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4672,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5400 u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2301 45),Z6833,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3433,(R Z7649 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z931 u90 90),(R Z4848 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5551,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6986 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3683,(R Z7752 u58 58),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4040 u8 8) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1117 u30 30),(R Z5020 u76 76),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R Z1991 u70 70),(R Z5820 u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u56 Z2797 56),(R Z7421 u58 58),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z320,Z4384,Z320,Z320⟩,⟨Z1360,Z5278,Z1360,Z1360⟩,⟨Z2197,(R Z6646 u58 58),Z2197,Z2197⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R Z7566 u58 58) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4742 u8 8) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1575 29),Z5444,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2329,Z6869,Z2329,Z2329⟩,⟨Z3500,(R Z7667 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z983,(R Z4878 u8 8),Z983,Z983⟩,⟨Z1778,(R Z5578 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3758,(R (R Z7768 u58 58) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4096 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R Z5042 u76 76),Z1155,Z1155⟩,⟨Z2035,(R Z5861 u124 124),Z2035,Z2035⟩,⟨(R u56 Z2850 56),Z7448,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z342,Z4556,Z342,Z342⟩,⟨Z1403,(R Z5304 u124 124),Z1403,Z1403⟩,⟨(R u43 Z2224 43),(R (R Z6722 u30 30) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3261,Z7592,Z3261,Z3261⟩⟩,⟨⟨(R u16 Z727 16),(R Z4779 u8 8),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1592,Z5475,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6916 u64 64) u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3569,(R Z7688 u30 30),Z3569,Z3569⟩⟩,⟨⟨Z1001,(R Z4929 u76 76),Z1001,Z1001⟩,⟨Z1850,(R Z5684 u124 124),Z1850,Z1850⟩,⟨(R u56 Z2633 56),Z7164,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3854,(R (R Z7789 u30 30) u58 58),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z173,Z4218,Z173,Z173⟩,⟨Z1192,Z5213,Z1192,Z1192⟩,⟨(R u56 Z2061 56),(R Z6348 u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2942,Z7479,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4596,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1421,Z5353,Z1421,Z1421⟩,⟨(R u43 Z2243 43),(R Z6794 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3337,(R Z7628 u58 58),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4808 u8 8),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1625,Z5502,Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R Z6960 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R Z7722 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z1030,(R Z4952 u76 76),Z1030,Z1030⟩,⟨Z1882,(R Z5758 u124 124),Z1882,Z1882⟩,⟨(R u49 Z2688 49),(R Z7228 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3879,(R Z7814 u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4011 u8 8),(R Z7841 u64 64),(R u65 Z28 65)⟩,⟨(R Z1094 u93 93),(R Z4993 u76 76),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1956,Z5795,Z1956,Z1956⟩,⟨Z2779,(R Z7291 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),Z4332,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5252,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6553,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7530 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4692,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1477 29),Z5407,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z6844,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,(R (R Z7653 u30 30) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z941,(R Z4862 u8 8),Z941,Z941⟩,⟨Z1731,Z5559,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z6992 u30 30) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3708,Z7756,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4056 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R Z5024 u76 76),Z1139,Z1139⟩,⟨(R Z1995 u70 70),Z5827,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2832,(R (R Z7425 u30 30) u88 88),Z2832,Z2832⟩⟩,⟨⟨(R Z325 u8 8),Z4402,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1382,Z5284,Z1382,Z1382⟩,⟨Z2203,(R Z6672 u64 64),Z2203,Z2203⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7570 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4746 u8 8) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,Z5448,Z1579,Z1579⟩,⟨(R u45 Z2334 45),(R Z6873 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3517,(R Z7673 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z988,(R (R Z4886 u8 8) u124 124),Z988,Z988⟩,⟨Z1782,Z5664,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R (R (R Z7036 u58 58) u64 64) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3762,(R (R Z7775 u30 30) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4104 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1159,(R Z5050 u76 76),Z1159,Z1159⟩,⟨Z2044,(R Z6052 u70 70),Z2044,Z2044⟩,⟨(R u56 Z2859 56),(R Z7453 u30 30),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z346,Z4560,Z346,Z346⟩,⟨Z1409,Z5315,Z1409,Z1409⟩,⟨(R u107 Z2228 107),Z6742,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7599 u30 30),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z767,(R Z4787 u8 8),Z767,Z767⟩,⟨Z1606,Z5481,Z1606,Z1606⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6936 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3575,(R Z7696 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z1005,(R (R Z4934 u76 76) u124 124),Z1005,Z1005⟩,⟨Z1858,(R Z5690 u124 124),Z1858,Z1858⟩,⟨(R u56 Z2647 56),(R (R Z7172 u58 58) u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3861,(R (R Z7793 u30 30) u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z180,Z4228,Z180,Z180⟩,⟨(R Z1196 u88 88),Z5217,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2077,(R Z6448 u64 64),Z2077,Z2077⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7485 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4612 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1425 26),Z5377,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2247 43),Z6812,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3353,(R Z7633 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4816 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5524,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6967 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R Z7731 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4958 u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1887,Z5763,Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z7240,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3883,Z7819,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3975 u8 8) u76 76),(R Z7828 u58 58),(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),(R Z4965 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1898 45),(R Z5771 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R Z7255 u58 58),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z190,(R Z4244 u124 124),Z190,Z190⟩,⟨(R u56 Z1208 56),Z5226,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2086,(R (R Z6458 u30 30) u88 88),Z2086,Z2086⟩,⟨(R u43 Z3005 43),Z7497,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u26 Z475 26),Z4630,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1430,(R Z5387 u124 124),Z1430,Z1430⟩,⟨(R u43 Z2252 43),(R Z6823 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3376,(R (R Z7641 u58 58) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4839 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1672 u80 80) u88 88),Z5531,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R (R Z6973 u30 30) u70 70) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3656,(R (R Z7739 u30 30) u58 58),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4020 u8 8),(R Z7846 u58 58),(R u65 Z34 65)⟩,⟨Z1101,(R Z5001 u76 76),Z1101,Z1101⟩,⟨Z1970,(R Z5804 u124 124),Z1970,Z1970⟩,⟨(R Z2785 u126 126),(R Z7410 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4352,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1310 26),Z5269,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7538 u30 30) u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4728 u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),Z5422,(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨(R u109 Z2321 109),(R Z6851 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3472,(R (R (R Z7658 u30 30) u58 58) u88 88),Z3472,Z3472⟩⟩,⟨⟨Z967,(R Z4869 u8 8),Z967,Z967⟩,⟨Z1768,Z5566,Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R (R Z7003 u30 30) u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3716,(R Z7761 u58 58),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R Z4076 u76 76),Z88,Z88⟩,⟨Z1148,(R Z5031 u76 76),Z1148,Z1148⟩,⟨Z2020,(R Z5840 u124 124),Z2020,Z2020⟩,⟨(R Z2837 u120 120),(R (R Z7433 u64 64) u88 88),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z332,Z4476,Z332,Z332⟩,⟨Z1389,Z5291,Z1389,Z1389⟩,⟨(R u43 Z2213 43),(R Z6694 u58 58),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3241,(R Z7579 u30 30),Z3241,Z3241⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4770 u8 8),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u29 Z1584 29),Z5465,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6880 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3545,(R (R Z7680 u58 58) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z993,(R (R Z4895 u8 8) u124 124),Z993,Z993⟩,⟨Z1807,Z5673,Z1807,Z1807⟩,⟨(R u113 Z2612 113),(R Z7127 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3823,(R Z7782 u30 30),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z150,(R Z4118 u76 76),Z150,Z150⟩,⟨Z1185,Z5200,Z1185,Z1185⟩,⟨Z2050,(R Z6232 u64 64),Z2050,Z2050⟩,⟨Z2893,(R Z7467 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z351,Z4571,Z351,Z351⟩,⟨(R u26 Z1414 26),Z5321,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2234 107),Z6779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7611 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R Z4798 u8 8),Z776,Z776⟩,⟨Z1617,Z5489,Z1617,Z1617⟩,⟨(R Z2483 u80 80),(R Z6942 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3595,(R (R Z7704 u30 30) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z1017,(R Z4943 u76 76),Z1017,Z1017⟩,⟨Z1870,(R Z5699 u124 124),Z1870,Z1870⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7201 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3868,(R Z7806 u58 58),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3983 u8 8),Z7833,(R u65 Z21 65)⟩,⟨Z1065,(R Z4971 u76 76),Z1065,Z1065⟩,⟨(R u109 Z1931 109),(R Z5780 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7264 u30 30) u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z194,Z4280,Z194,Z194⟩,⟨(R u56 Z1219 56),Z5230,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2096 u120 120),(R (R Z6490 u64 64) u88 88),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u43 Z3018 43),(R Z7507 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4652,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1444,Z5392,Z1444,Z1444⟩,⟨(R (R Z2294 u76 76) u124 124),Z6829,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3384,(R Z7646 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z921,(R Z4843 u8 8),Z921,Z921⟩,⟨(R (R Z1677 u80 80) u88 88),Z5546,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R (R (R Z6980 u58 58) u70 70) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,(R Z7746 u58 58),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4031 u8 8),(R Z7850 u64 64),(R u1 Z39 1)⟩,⟨Z1108,(R Z5015 u76 76),Z1108,Z1108⟩,⟨Z1983,(R Z5815 u124 124),Z1983,Z1983⟩,⟨(R u56 Z2793 56),(R Z7414 u30 30),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z300,Z4368,Z300,Z300⟩,⟨(R (R (R u26 Z1330 26) u30 30) u58 58),(R Z5274 u124 124),(R (R (R u26 Z1330 26) u30 30) u58 58),(R (R (R u26 Z1330 26) u30 30) u58 58)⟩,⟨(R Z2178 u58 58),Z6613,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z7558,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z589,(R (R Z4737 u8 8) u76 76),Z589,Z589⟩,⟨Z1572,Z5426,Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z6857,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,(R Z7664 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z971,(R Z4875 u8 8),Z971,Z971⟩,⟨Z1772,Z5572,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3735,(R Z7765 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4088 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1152,(R Z5037 u76 76),Z1152,Z1152⟩,⟨Z2026,(R Z5851 u124 124),Z2026,Z2026⟩,⟨(R u56 Z2844 56),(R Z7443 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z336,Z4494,Z336,Z336⟩,⟨Z1393,Z5298,Z1393,Z1393⟩,⟨(R u43 Z2218 43),(R (R Z6710 u58 58) u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3252,(R Z7586 u58 58),Z3252,Z3252⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4776 u8 8),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u29 Z1588 29),(R Z5470 u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6905 u70 70) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3563,(R (R Z7685 u58 58) u88 88),Z3563,Z3563⟩⟩,⟨⟨Z998,(R Z4925 u76 76),Z998,Z998⟩,⟨Z1833,Z5680,Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z7140 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3829,(R (R Z7786 u30 30) u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4208,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1189,Z5207,Z1189,Z1189⟩,⟨(R u56 Z2055 56),Z6334,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2930 113),Z7474,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4586,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1418,Z5331,Z1418,Z1418⟩,⟨(R u107 Z2240 107),Z6787,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3322,Z7623,Z3322,Z3322⟩⟩,⟨⟨(R u16 Z796 16),(R Z4804 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1621 u93 93),(R Z5496 u124 124),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2490 49),(R Z6946 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3615,(R Z7716 u58 58),Z3615,Z3615⟩⟩,⟨⟨Z1024,(R Z4947 u76 76),Z1024,Z1024⟩,⟨Z1879,Z5754,Z1879,Z1879⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7225 u58 58),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,⟨Z3876,(R Z7811 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4003 u8 8),Z7837,(R u65 Z25 65)⟩,⟨(R Z1090 u93 93),(R (R Z4976 u76 76) u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1949,Z5790,Z1949,Z1949⟩,⟨(R u56 Z2750 56),(R Z7286 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z207 1),Z4314,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5249,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R Z2101 u120 120),(R Z6532 u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3044 107),(R Z7521 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4676,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),Z5402,(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u45 Z2306 45),(R Z6837 u58 58),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3436,(R (R Z7650 u58 58) u88 88),Z3436,Z3436⟩⟩,⟨⟨Z932,(R Z4859 u8 8),Z932,Z932⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5552,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,(R Z6988 u70 70),Z2522,Z2522⟩,⟨Z3684,(R Z7753 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4047 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1126,(R Z5021 u76 76),Z1126,Z1126⟩,⟨(R Z1992 u70 70),Z5822,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2807,(R Z7422 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R Z321 u8 8),Z4388,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1365,Z5279,Z1365,Z1365⟩,⟨Z2200,(R Z6652 u64 64),Z2200,Z2200⟩,⟨(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R Z7567 u88 88),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4743 u8 8) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1576 29),Z5445,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2330 45),Z6870,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3501,(R Z7668 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z984,(R (R Z4880 u8 8) u124 124),Z984,Z984⟩,⟨Z1779,Z5580,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R (R Z7032 u58 58) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3759,(R Z7771 u30 30),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4098 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1156,(R (R Z5044 u76 76) u124 124),Z1156,Z1156⟩,⟨Z2038,(R Z6028 u64 64),Z2038,Z2038⟩,⟨(R u56 Z2852 56),Z7449,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z343,Z4557,Z343,Z343⟩,⟨Z1404,Z5306,Z1404,Z1404⟩,⟨(R u43 Z2225 43),(R Z6724 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3262,Z7593,Z3262,Z3262⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4781 u8 8) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1603,Z5476,Z1603,Z1603⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6933 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3570,Z7689,Z3570,Z3570⟩⟩,⟨⟨Z1002,(R Z4930 u76 76),Z1002,Z1002⟩,⟨Z1852,Z5686,Z1852,Z1852⟩,⟨(R u56 Z2639 56),Z7167,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3858,(R (R Z7790 u30 30) u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z174,Z4220,Z174,Z174⟩,⟨Z1193,Z5214,Z1193,Z1193⟩,⟨(R u56 Z2063 56),(R Z6400 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7482 u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1422,Z5356,Z1422,Z1422⟩,⟨(R u43 Z2244 43),Z6800,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3339,(R Z7629 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z4810 u8 8) u124 124),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u16 Z1631 16),(R Z5507 u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2506 113),(R Z6961 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R Z7726 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z1031,(R Z4954 u76 76),Z1031,Z1031⟩,⟨Z1884,Z5760,Z1884,Z1884⟩,⟨(R u49 Z2694 49),(R Z7234 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3880,(R Z7815 u58 58),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4012 u8 8),(R (R Z7842 u58 58) u64 64),(R u65 Z29 65)⟩,⟨Z1095,(R Z4994 u76 76),Z1095,Z1095⟩,⟨Z1959,Z5796,Z1959,Z1959⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7292 u58 58) u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z4337,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5253,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6554,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7531 u30 30),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4698 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1478 29),(R Z5409 u124 124),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),(R Z6846 u58 58),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3464,(R (R Z7654 u30 30) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z957,(R Z4863 u8 8),Z957,Z957⟩,⟨Z1742,Z5560,Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R Z6995 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3710,(R Z7757 u58 58),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4062 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5026 u76 76) u124 124),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1996,(R Z5829 u124 124),Z1996,Z1996⟩,⟨Z2833,(R Z7428 u88 88),Z2833,Z2833⟩⟩,⟨⟨Z328,Z4404,Z328,Z328⟩,⟨Z1383,Z5285,Z1383,Z1383⟩,⟨Z2204,Z6673,Z2204,Z2204⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7571 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4748 u8 8) u76 76) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1580,Z5449,Z1580,Z1580⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6874,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3519,(R (R Z7676 u58 58) u88 88),Z3519,Z3519⟩⟩,⟨⟨Z989,(R Z4888 u8 8),Z989,Z989⟩,⟨Z1784,Z5667,Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R Z7052 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3763,(R Z7776 u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4109 u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R (R Z5055 u76 76) u124 124),Z1160,Z1160⟩,⟨Z2046,(R Z6062 u70 70),Z2046,Z2046⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7456 u30 30),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z347,Z4564,Z347,Z347⟩,⟨Z1410,Z5317,Z1410,Z1410⟩,⟨(R u107 Z2229 107),Z6758,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7601 u30 30),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4789 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1607,Z5482,Z1607,Z1607⟩,⟨Z2435,(R (R Z6937 u30 30) u70 70),Z2435,Z2435⟩,⟨Z3589,(R Z7697 u30 30),Z3589,Z3589⟩⟩,⟨⟨Z1006,(R Z4936 u76 76),Z1006,Z1006⟩,⟨Z1859,Z5692,Z1859,Z1859⟩,⟨Z2648,Z7189,Z2648,Z2648⟩,⟨Z3862,(R (R Z7795 u30 30) u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z183,Z4230,Z183,Z183⟩,⟨(R Z1197 u88 88),(R Z5219 u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2079,(R Z6452 u88 88),Z2079,Z2079⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7487 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4620,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1426 26),(R Z5379 u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2248 43),Z6814,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3357,(R (R Z7634 u30 30) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4817 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1652,Z5525,Z1652,Z1652⟩,⟨(R u113 Z2510 113),(R (R Z6969 u58 58) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3651,(R (R Z7732 u58 58) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4959 u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1888,(R Z5765 u124 124),Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z7244,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3884,(R Z7822 u64 64),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3976 u8 8) u76 76),(R Z7829 u64 64),(R u1 Z18 1)⟩,⟨Z1045,(R Z4967 u76 76),Z1045,Z1045⟩,⟨(R u109 Z1918 109),Z5774,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R Z7256 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4252,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u56 Z1210 56),Z5227,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2088,(R (R Z6459 u30 30) u88 88),Z2088,Z2088⟩,⟨(R u43 Z3007 43),(R Z7500 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u26 Z479 26),Z4632,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1431,Z5389,Z1431,Z1431⟩,⟨(R u107 Z2269 107),(R Z6824 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3378,(R (R Z7642 u64 64) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z883,(R Z4840 u8 8),Z883,Z883⟩,⟨(R Z1674 u80 80),Z5542,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2515 113),(R (R Z6975 u70 70) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3658,(R (R Z7740 u30 30) u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z35,(R Z4023 u8 8),(R Z7847 u64 64),Z35⟩,⟨Z1102,(R Z5012 u76 76),Z1102,Z1102⟩,⟨Z1972,Z5806,Z1972,Z1972⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7411 u88 88),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4358 u124 124),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u26 Z1315 26),Z5270,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2155,(R (R Z6597 u30 30) u64 64),Z2155,Z2155⟩,⟨(R u109 Z3143 109),(R Z7545 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4734 u8 8) u76 76),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R (R u29 Z1491 29) u30 30) u61 61),Z5423,(R (R (R u29 Z1491 29) u30 30) u61 61),(R (R (R u29 Z1491 29) u30 30) u61 61)⟩,⟨(R u109 Z2322 109),(R Z6852 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R (R (R Z7659 u30 30) u64 64) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z968,(R Z4870 u8 8),Z968,Z968⟩,⟨Z1769,Z5567,Z1769,Z1769⟩,⟨(R u113 Z2551 113),(R (R Z7005 u30 30) u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3719,(R Z7762 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4082 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,(R (R Z5033 u76 76) u124 124),Z1149,Z1149⟩,⟨Z2021,Z5842,Z2021,Z2021⟩,⟨(R Z2838 u120 120),(R Z7435 u30 30),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z333,Z4478,Z333,Z333⟩,⟨Z1390,Z5292,Z1390,Z1390⟩,⟨(R u43 Z2214 43),(R Z6697 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3242,Z7580,Z3242,Z3242⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4772 u8 8),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u29 Z1585 29),Z5466,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2360 109),(R (R Z6883 u58 58) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3546,(R (R Z7681 u64 64) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z994,(R Z4897 u8 8),Z994,Z994⟩,⟨(R u107 Z1815 107),Z5674,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),Z7132,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3826,(R Z7783 u30 30),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z156,Z4194,Z156,Z156⟩,⟨Z1186,Z5202,Z1186,Z1186⟩,⟨Z2051,Z6300,Z2051,Z2051⟩,⟨(R u113 Z2921 113),Z7469,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z352,Z4572,Z352,Z352⟩,⟨(R u26 Z1415 26),Z5322,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2237 107),(R Z6781 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3318,Z7614,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z783 16),(R Z4799 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1618,(R Z5491 u124 124),Z1618,Z1618⟩,⟨(R Z2484 u80 80),(R Z6943 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3596,Z7708,Z3596,Z3596⟩⟩,⟨⟨Z1018,(R Z4944 u76 76),Z1018,Z1018⟩,⟨Z1875,Z5701,Z1875,Z1875⟩,⟨(R Z2677 u120 120),(R Z7214 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3873,Z7808,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3984 u8 8),Z7834,(R u65 Z22 65)⟩,⟨Z1071,(R Z4972 u76 76),Z1071,Z1071⟩,⟨Z1939,Z5782,Z1939,Z1939⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7270 u58 58),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4288,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1222 u8 8),(R Z5232 u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2098 u120 120),(R (R Z6492 u64 64) u88 88),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u43 Z3019 43),(R Z7508 u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z512,Z4656,Z512,Z512⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5394 u124 124),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2298 45),(R Z6830 u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3388,(R Z7647 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z922,(R Z4844 u8 8),Z922,Z922⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5548 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3680,(R Z7747 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4032 u8 8),(R (R Z7851 u58 58) u64 64),(R u1 Z40 1)⟩,⟨Z1111,(R Z5016 u76 76),Z1111,Z1111⟩,⟨Z1986,Z5817,Z1986,Z1986⟩,⟨(R u56 Z2795 56),Z7415,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z315,Z4374,Z315,Z315⟩,⟨(R (R u26 Z1331 26) u58 58),Z5276,(R (R u26 Z1331 26) u58 58),(R (R u26 Z1331 26) u58 58)⟩,⟨Z2195,(R Z6625 u64 64),Z2195,Z2195⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R Z7560 u64 64),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4739 u8 8) u76 76),Z618,Z618⟩,⟨(R u29 Z1573 29),(R Z5428 u124 124),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2327 109),Z6863,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3496,(R (R Z7665 u58 58) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z979,(R Z4876 u8 8),Z979,Z979⟩,⟨Z1774,(R Z5574 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3739,(R Z7766 u58 58),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4090 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,(R (R Z5039 u76 76) u124 124),Z1153,Z1153⟩,⟨Z2029,(R Z5854 u124 124),Z2029,Z2029⟩,⟨(R u56 Z2846 56),Z7445,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z340,Z4496,Z340,Z340⟩,⟨Z1394,(R Z5300 u124 124),Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R (R Z6712 u58 58) u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3258,(R Z7587 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z724,(R Z4777 u8 8),Z724,Z724⟩,⟨Z1590,Z5473,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6913 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3564,(R (R Z7686 u64 64) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z999,(R Z4927 u76 76),Z999,Z999⟩,⟨Z1837,Z5681,Z1837,Z1837⟩,⟨Z2626,(R Z7141 u30 30),Z2626,Z2626⟩,⟨Z3830,(R Z7787 u30 30),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4214,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1190,Z5210,Z1190,Z1190⟩,⟨(R u56 Z2057 56),Z6336,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2934 113),(R Z7477 u58 58),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4588,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1419,Z5335,Z1419,Z1419⟩,⟨(R u107 Z2241 107),Z6788,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3325,Z7624,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4805 u8 8),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1622 u93 93),Z5498,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u49 Z2491 49),(R (R Z6947 u70 70) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3616,Z7718,Z3616,Z3616⟩⟩,⟨⟨Z1025,(R (R Z4949 u76 76) u124 124),Z1025,Z1025⟩,⟨Z1880,Z5755,Z1880,Z1880⟩,⟨Z2681,(R Z7226 u64 64),Z2681,Z2681⟩,⟨Z3877,Z7812,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4004 u8 8),(R Z7838 u58 58),(R u65 Z26 65)⟩,⟨Z1091,(R Z4978 u76 76),Z1091,Z1091⟩,⟨Z1950,Z5791,Z1950,Z1950⟩,⟨(R u62 Z2754 62),(R Z7288 u58 58),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z231 65),Z4322,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u29 (R u26 Z1261 26) 29),Z5250,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6533 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3045 107),Z7523,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4682 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5403,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2310 45),(R Z6838 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3437,(R (R Z7651 u64 64) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z933 u90 90),(R Z4860 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5556 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z6990 u58 58) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3686,Z7754,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4048 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R Z5022 u76 76),Z1128,Z1128⟩,⟨(R Z1993 u70 70),Z5823,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2828,(R Z7423 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z322 u8 8),Z4392,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1371,Z5280,Z1371,Z1371⟩,⟨Z2201,Z6658,Z2201,Z2201⟩,⟨Z3211,(R Z7568 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4744 u8 8) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1577,Z5446,Z1577,Z1577⟩,⟨(R u45 Z2331 45),Z6871,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3505,(R Z7669 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z985,(R Z4882 u8 8),Z985,Z985⟩,⟨Z1780,(R Z5585 u124 124),Z1780,Z1780⟩,⟨Z2575,(R (R Z7033 u64 64) u70 70),Z2575,Z2575⟩,⟨Z3760,(R Z7772 u30 30),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4100 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1157,(R Z5046 u76 76),Z1157,Z1157⟩,⟨Z2041,(R Z6042 u70 70),Z2041,Z2041⟩,⟨(R u56 Z2853 56),(R Z7451 u58 58),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z344,Z4558,Z344,Z344⟩,⟨Z1407,(R Z5311 u124 124),Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R Z6725 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3263,(R Z7595 u58 58),Z3263,Z3263⟩⟩,⟨⟨Z750,(R Z4783 u8 8),Z750,Z750⟩,⟨Z1604,(R Z5478 u124 124),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6934 u70 70) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3572,Z7693,Z3572,Z3572⟩⟩,⟨⟨Z1003,(R Z4931 u76 76),Z1003,Z1003⟩,⟨Z1853,Z5687,Z1853,Z1853⟩,⟨(R u56 Z2645 56),(R Z7168 u58 58),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3859,(R Z7791 u30 30),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z177,Z4222,Z177,Z177⟩,⟨Z1194,Z5215,Z1194,Z1194⟩,⟨(R u56 Z2066 56),(R Z6404 u88 88),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7483,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4602,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,Z5358,Z1423,Z1423⟩,⟨(R u43 Z2245 43),Z6801,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3351,(R Z7630 u58 58),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4812 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1633 16),Z5522,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2507 113),(R (R Z6962 u30 30) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,(R Z7728 u58 58),Z3633,Z3633⟩⟩,⟨⟨Z1035,(R Z4956 u76 76),Z1035,Z1035⟩,⟨Z1885,Z5761,Z1885,Z1885⟩,⟨(R u49 Z2700 49),(R (R Z7236 u58 58) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3881,(R Z7816 u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4015 u8 8),Z7843,(R u65 Z30 65)⟩,⟨Z1096,(R Z4996 u76 76),Z1096,Z1096⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7399 u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z4338,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),(R Z5255 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6556,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7533 u30 30),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4700 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1480 29),(R Z5416 u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2315 109),(R Z6847 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,(R (R Z7655 u30 30) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z958,(R (R Z4865 u8 8) u124 124),Z958,Z958⟩,⟨Z1754,Z5561,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6997 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3712,(R Z7758 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4064 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5028 u76 76),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2006,Z5831,Z2006,Z2006⟩,⟨(R Z2834 u120 120),(R Z7429 u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z329,(R Z4410 u124 124),Z329,Z329⟩,⟨Z1385,Z5286,Z1385,Z1385⟩,⟨Z2206,Z6677,Z2206,Z2206⟩,⟨(R Z3236 u64 64),(R Z7574 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4750 u8 8) u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1581,(R Z5451 u124 124),Z1581,Z1581⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6875,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3521,(R (R Z7677 u64 64) u88 88),Z3521,Z3521⟩⟩,⟨⟨Z990,(R Z4889 u8 8),Z990,Z990⟩,⟨(R u43 Z1789 43),(R Z5669 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z7081 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3765,(R Z7778 u30 30),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4110 u76 76) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z5193,Z1161,Z1161⟩,⟨Z2047,(R (R Z6094 u58 58) u70 70),Z2047,Z2047⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7457 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z348,Z4568,Z348,Z348⟩,⟨Z1411,Z5318,Z1411,Z1411⟩,⟨(R u107 Z2230 107),Z6760,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7604 u30 30) u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4793 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,Z5483,Z1608,Z1608⟩,⟨(R Z2456 u64 64),(R Z6939 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3591,(R Z7701 u30 30),Z3591,Z3591⟩⟩,⟨⟨Z1007,(R Z4937 u76 76),Z1007,Z1007⟩,⟨Z1862,Z5693,Z1862,Z1862⟩,⟨Z2664,(R Z7190 u88 88),Z2664,Z2664⟩,⟨Z3863,(R (R (R Z7796 u30 30) u58 58) u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z186,Z4232,Z186,Z186⟩,⟨(R Z1198 u88 88),Z5221,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2080,(R Z6454 u88 88),Z2080,Z2080⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7488 u58 58) u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4624,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1427 26),Z5382,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2249 43),(R Z6817 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3372,(R Z7635 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4821 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1655,Z5526,Z1655,Z1655⟩,⟨(R u113 Z2511 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3652,(R Z7733 u30 30),Z3652,Z3652⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4960 u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1889,Z5767,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z7246 u58 58),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3885,Z7823,Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31881 ok31881)

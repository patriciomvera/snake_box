import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s16169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8707502788712033533960) (lf 57349) (lf 57349)) (lf 1044936279962468488) (lf 6241755165) (lf 3260741)) (node (node (lf 1006739467) (lf 101158828245004) (lf 1006739467) (lf 1006739467)) (lf 64324987412517) (lf 128108608430249) (lf 13087801408)) (node (node (lf 1243022085866012676) (lf 12751994942) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 139650863194270) (lf 8389566565) (lf 475164)) (node (node (lf 303139) (lf 9003074055346641010738) (lf 303139) (lf 303139)) (lf 130306960629957) (lf 3227913) (lf 138551351017536))) (node (node (node (lf 1409359877) (lf 8560036922513145774088) (lf 1409359877) (lf 1409359877)) (lf 59926672416805) (lf 1892581) (lf 3342691)) (node (node (lf 81000834017453136398098442) (lf 13959299084) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 1098979476296319140) (lf 16846250155) (lf 7084306408210998558736)) (node (node (lf 88520954929301) (lf 101166076067876) (lf 88520954929301) (lf 88520954929301)) (lf 1614019) (lf 17114783987) (lf 116558836219934)) (node (node (lf 99517413499013) (lf 134153170223166) (lf 99517413499013) (lf 99517413499013)) (lf 1513254010252525584) (lf 3375389) (lf 1728524))) (node (node (node (lf 2617319431) (lf 134149546344456) (lf 2617319431) (lf 2617319431)) (lf 16040583335) (lf 7047258181) (lf 3252619)) (node (node (lf 13892837519) (lf 101164599672846) (lf 13892837519) (lf 13892837519)) (lf 532537) (lf 139104127393965) (lf 14228258832)) (node (node (lf 3959676955) (lf 8707800042780114944038) (lf 3959676955) (lf 3959676955)) (lf 13490512007) (lf 1711436586065756252) (lf 954868685393625128)) (node (lf 31338833174565) (lf 1098999269653364932) (lf 3309863) (lf 950363985986175012))) (node (node (node (lf 110510650499207) (lf 101165807632396) (lf 110510650499207) (lf 110510650499207)) (lf 11215908654132547092496) (lf 7449944167) (lf 3539327)) (node (node (lf 114909770817679) (lf 129752305074196) (lf 114909770817679) (lf 114909770817679)) (lf 11585104751532957843482) (lf 1958097) (lf 12886147136)) (node (node (lf 105014166282383) (lf 1098979471933243440) (lf 105014166282383) (lf 105014166282383)) (lf 5302231115) (lf 9408965512754617893054) (lf 139650057355316)) (node (lf 57728186064937) (lf 1007643) (lf 3359031) (lf 14966833214)))) (node (node (node (node (lf 1106053) (lf 10738532360) (lf 1106053) (lf 1106053)) (lf 90068884532266470469812234) (lf 16980353229) (lf 3178833)) (node (node (lf 11476787339) (lf 129749620228108) (lf 11476787339) (lf 11476787339)) (lf 64325255864341) (lf 15638012073) (lf 1736899)) (node (node (lf 99516071190661) (lf 15839002732) (lf 99516071190661) (lf 99516071190661)) (lf 1441187619047669808) (lf 139104664576181) (lf 1135012667535654940)) (node (node (lf 1351843) (lf 129754720993336) (lf 1351843) (lf 1351843)) (lf 1062970472298815690) (lf 3244301) (lf 14228750412))) (node (node (node (lf 2483134469) (lf 9127198728) (lf 2483134469) (lf 2483134469)) (lf 11611226276) (lf 1925351) (lf 3342697)) (node (node (lf 43432789811215) (lf 16375513100) (lf 43432789811215) (lf 43432789811215)) (lf 1098979476296204436) (lf 68726792233005) (lf 94567664025616)) (node (node (lf 88520954912905) (lf 129753378816036) (lf 88520954912905) (lf 88520954912905)) (lf 1459221259480481796) (lf 206715971502136) (lf 9371810767442782191646)) (node (node (lf 8412490009117514285188) (lf 130857722298476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027448465) (lf 3359007) (lf 14161133582))) (node (node (node (lf 13355786375) (lf 828740400519954444) (lf 13355786375) (lf 13355786375)) (lf 130854635782310) (lf 7315693605) (lf 3187075)) (node (node (lf 26939175854093) (lf 114358739402766) (lf 26939175854093) (lf 26939175854093)) (lf 106115288703145) (lf 1648378493627318350) (lf 14228324380)) (node (node (lf 51129237020685) (lf 114360618450986) (lf 51129237020685) (lf 51129237020685)) (lf 114912455614661) (lf 16980549869) (lf 98967589650476)) (node (lf 26940786663433) (lf 9003002017000365523092) (lf 3244331) (lf 14161330214))) (node (node (node (lf 84122371432581) (lf 765702099425329164) (lf 84122371432581) (lf 84122371432581)) (lf 92487031319405306755432466) (lf 16577798375) (lf 1245219)) (node (node (lf 114359947894926) (lf 11007164452) (lf 114359947894926) (lf 114359947894926)) (lf 69823350956091) (lf 1908945) (lf 1736856)) (node (node (lf 8191210140627843104910) (lf 15570108464) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 13758980235) (lf 2072769) (lf 1638458)) (node (lf 92919941079177) (lf 2056413) (lf 3359035) (lf 15839420524)))) (node (node (node (node (lf 1204359) (lf 6125057697579801018376) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 843877) (lf 3342673)) (node (node (lf 15944059559947) (lf 12348489740) (lf 15944059559947) (lf 15944059559947)) (lf 99517816152213) (lf 7315742763) (lf 10201726992)) (node (node (lf 810731505810817156) (lf 91270471270436) (lf 810731505810817156) (lf 810731505810817156)) (lf 175926222979120) (lf 139104664330421) (lf 13690830876)) (node (node (lf 1351717) (lf 8707718987882426777656) (lf 1351717) (lf 1351717)) (lf 61028197556239) (lf 3244303) (lf 16913170556))) (node (node (node (lf 11074084997) (lf 101164197019656) (lf 11074084997) (lf 11074084997)) (lf 15839109284) (lf 1990891) (lf 3342701)) (node (node (lf 87420906365067) (lf 10738581518) (lf 87420906365067) (lf 87420906365067)) (lf 4228276263) (lf 15906726093) (lf 1143993478645497872)) (node (node (lf 720660063086346376) (lf 1044926379994775590) (lf 720660063086346376) (lf 720660063086346376)) (lf 117111478853765) (lf 8523833403) (lf 138549069316126)) (node (lf 6912548903) (lf 14027399313) (lf 3178789) (lf 950363984912433172))) (node (node (node (lf 7305658333200028598407) (lf 1062927584632881164) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605737) (lf 15638241445) (lf 3416479)) (node (node (lf 44533509398543) (lf 90169885884436) (lf 44533509398543) (lf 44533509398543)) (lf 105565532881064) (lf 1958123) (lf 864783497632940072)) (node (node (lf 157232243359758) (lf 134151828045866) (lf 157232243359758) (lf 157232243359758)) (lf 114912455598217) (lf 2089087) (lf 14228488236)) (node (lf 57727112241161) (lf 1827015) (lf 3178801) (lf 14966669354))) (node (node (node (lf 110511187435657) (lf 91262686642188) (lf 110511187435657) (lf 110511187435657)) (lf 1089970077883973778) (lf 16040911015) (lf 13087522846)) (node (node (lf 10134659219) (lf 101165807632432) (lf 10134659219) (lf 10134659219)) (lf 4228341791) (lf 16846332147) (lf 1144001175226662940)) (node (node (lf 106113677910169) (lf 1062957271447273520) (lf 106113677910169) (lf 106113677910169)) (lf 59928820162629) (lf 3227907) (lf 138552693194810)) (node (lf 128104447402121) (lf 1728715) (lf 3375425) (lf 87970057125896)))) (node (node (node (node (lf 1597587) (lf 8560027915313891016712) (lf 1597587) (lf 1597587)) (lf 24741897609229) (lf 876647) (lf 3318163)) (node (node (lf 42334217805837) (lf 1062950674377408524) (lf 42334217805837) (lf 42334217805837)) (lf 134702591025317) (lf 16846266603) (lf 711647909854298128)) (node (node (lf 10671562903) (lf 828752495148138532) (lf 10671562903) (lf 10671562903)) (lf 12953526433) (lf 1135041812513849524) (lf 92369580261406)) (node (node (lf 88255274414894044026257412) (lf 9003074058645175894072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8781650092566125265038) (lf 3227925) (lf 14161084424))) (node (node (node (lf 13221798021) (lf 114358336749576) (lf 13221798021) (lf 13221798021)) (lf 12819193999) (lf 8929278100447367282850) (lf 3309935)) (node (node (lf 10671497359) (lf 9529851918) (lf 10671497359) (lf 10671497359)) (lf 4362543157) (lf 15906676909) (lf 918844284810657808)) (node (node (lf 828750302635262088) (lf 8560118003799113007142) (lf 828750302635262088) (lf 828750302635262088)) (lf 8412670170696942895236) (lf 17114816755) (lf 864783491727310888)) (node (lf 15503515783) (lf 1990867) (lf 3326245) (lf 1004393987374891044))) (node (node (node (lf 1188972292932182022) (lf 9932275724) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 11215908654132547092496) (lf 16443547845) (lf 3383707)) (node (node (lf 44533509398537) (lf 8707664924895688933396) (lf 44533509398537) (lf 44533509398537)) (lf 34638576115755) (lf 17114718415) (lf 864790094702706740)) (node (node (lf 88521357615255) (lf 12348489776) (lf 88521357615255) (lf 88521357615255)) (lf 936859236700815496) (lf 17114816703) (lf 105565196386356)) (node (lf 31338833158153) (lf 2023575) (lf 3326257) (lf 14161428530))) (node (node (node (lf 7379382255801213173892) (lf 93461709930508) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339638579237) (lf 1908841) (lf 12080930868)) (node (node (lf 12013756563) (lf 127554087092272) (lf 12013756563) (lf 12013756563)) (lf 12953575583) (lf 16846315699) (lf 116559775629340)) (node (node (lf 88521290481808) (lf 8707691962986127622194) (lf 88521290481808) (lf 88521290481808)) (lf 114912724082885) (lf 3318163) (lf 13423345728)) (node (lf 128105521160329) (lf 1663131) (lf 3547567) (lf 1062924286097981448))))) (node (node (node (node (node (lf 90117) (lf 738678308946083848) (lf 90117) (lf 90117)) (lf 1400875) (lf 8389369885) (lf 3293509)) (node (node (lf 2885787659) (lf 393228) (lf 2885787659) (lf 2885787659)) (lf 64324987412501) (lf 15638241481) (lf 1638595)) (node (node (lf 99516071190675) (lf 13154648132) (lf 99516071190675) (lf 99516071190675)) (lf 1581121) (lf 8389566517) (lf 139646432919580)) (node (node (lf 319523) (lf 104465953177656) (lf 319523) (lf 319523)) (lf 8707854109071898132676) (lf 3293449) (lf 139650862661696))) (node (node (node (lf 2483101701) (lf 8707610875103090622472) (lf 2483101701) (lf 2483101701)) (lf 59926672416781) (lf 1925349) (lf 3178857)) (node (node (lf 81000834017453136196747268) (lf 15570108428) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 1098979476296319124) (lf 15772246187) (lf 900812294114836496)) (node (node (lf 88520954929289) (lf 8560118002699601379364) (lf 88520954929289) (lf 88520954929289)) (lf 1630403) (lf 17114783975) (lf 10603675678)) (node (node (lf 125906229502117) (lf 129755526299716) (lf 125906229502117) (lf 125906229502117)) (lf 1513254010252525584) (lf 3391773) (lf 1826828))) (node (node (node (lf 2617368583) (lf 8707745983091911983112) (lf 2617368583) (lf 2617368583)) (lf 16040386703) (lf 7047258149) (lf 3408249)) (node (node (lf 7600770206283894702214) (lf 7010591488410552565774) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 466985) (lf 9298226494919463764140) (lf 138548129792016)) (node (node (lf 10671579283) (lf 11408900138) (lf 10671579283) (lf 10671579283)) (lf 13893165191) (lf 1711436586065690716) (lf 105564391079976)) (node (lf 22542605918217) (lf 990909030104334484) (lf 3326247) (lf 1044951123033391140))) (node (node (node (lf 92919001325703) (lf 1310732) (lf 92919001325703) (lf 92919001325703)) (lf 1466419) (lf 7047274535) (lf 10939924496)) (node (node (lf 114909770817673) (lf 134150351650836) (lf 114909770817673) (lf 114909770817673)) (lf 1564735) (lf 1941737) (lf 1135012669415194688)) (node (node (lf 105014032031895) (lf 12751192112) (lf 105014032031895) (lf 105014032031895)) (lf 99740291179273090748661770) (lf 2089213) (lf 12885426234)) (node (lf 57727649128457) (lf 1558312547454107674) (lf 3408183) (lf 14161576004)))) (node (node (node (node (lf 1138821) (lf 855771899257929736) (lf 1138821) (lf 1138821)) (lf 11611234443) (lf 1827023) (lf 3211601)) (node (node (lf 11476885643) (lf 828760191729549324) (lf 11476885643) (lf 11476885643)) (lf 64324987297813) (lf 1049465172316979368) (lf 16913031292)) (node (node (lf 117108257235077) (lf 15973220462) (lf 117108257235077) (lf 117108257235077)) (lf 175926223028280) (lf 134706483601589) (lf 1144019866924613660)) (node (node (lf 1368227) (lf 134152767569976) (lf 1368227) (lf 1368227)) (lf 1062970472097464516) (lf 3293453) (lf 138552156323916))) (node (node (node (lf 4630618117) (lf 855758700152225800) (lf 4630618117) (lf 4630618117)) (lf 129753983303844) (lf 1990887) (lf 3178861)) (node (node (lf 9961376916589078724614) (lf 1062963868517138444) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 4228325427) (lf 13429788191944845590604) (lf 98965710602256)) (node (node (lf 101715631349909) (lf 134151425392676) (lf 101715631349909) (lf 101715631349909)) (lf 11953940561512599404548) (lf 2056315) (lf 112160789856286)) (node (node (lf 8412526037914533249156) (lf 134156257230956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14027432137) (lf 3408159) (lf 950349691261059092))) (node (node (node (lf 11208351879) (lf 9529573388) (lf 11208351879) (lf 11208351879)) (lf 130853293572238) (lf 7852564549) (lf 3219847)) (node (node (lf 44531361898509) (lf 129751902421006) (lf 44531361898509) (lf 44531361898509)) (lf 106115288703129) (lf 1648386740300103758) (lf 1245212)) (node (node (lf 1279072873654468628) (lf 127554758180906) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 110514274869385) (lf 16980549853) (lf 11543199788)) (node (lf 57727649128487) (lf 1728711) (lf 3260715) (lf 1044951123167608870))) (node (node (node (lf 110510650499205) (lf 90163174998028) (lf 110510650499205) (lf 110510650499205)) (lf 133602810945683) (lf 15638257863) (lf 1245251)) (node (node (lf 936836693155233928) (lf 1044925284241702948) (lf 936836693155233928) (lf 936836693155233928)) (lf 4362592287) (lf 130857723298000) (lf 16912679036)) (node (node (lf 8191210140627843072142) (lf 15838576688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13893197963) (lf 17047716032) (lf 13690830906)) (node (lf 128104447402149) (lf 1810587) (lf 3391803) (lf 15839518828)))) (node (node (node (node (lf 1597575) (lf 738665108900970504) (lf 1597575) (lf 1597575)) (lf 26941055131685) (lf 876645) (lf 3359067)) (node (node (lf 24740957921293) (lf 855785088431357964) (lf 24740957921293) (lf 24740957921293)) (lf 134702322573477) (lf 7449960491) (lf 756683904920027152)) (node (node (lf 954846693886673028) (lf 8560036937906308562980) (lf 954846693886673028) (lf 954846693886673028)) (lf 106115691389089) (lf 134705544077493) (lf 1736732)) (node (node (lf 88253503491431971867082756) (lf 7674728341350577111096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1504246261309063182) (lf 3293455) (lf 17047388286))) (node (node (node (lf 13221568645) (lf 8560117987306438590472) (lf 13221568645) (lf 13221568645)) (lf 12819194023) (lf 1925315) (lf 3162479)) (node (node (lf 9731956875) (lf 936836692953399310) (lf 9731956875) (lf 9731956875)) (lf 170428463513650) (lf 15906726061) (lf 7527136352371890192400)) (node (node (lf 828750302635278484) (lf 1062940778772693030) (lf 828750302635278484) (lf 828750302635278484)) (lf 125908377247941) (lf 17114833147) (lf 139648580960286)) (node (lf 10847144904496058220550) (lf 941365585509941392) (lf 3195173) (lf 1728672))) (node (node (node (lf 1122313) (lf 81367081844748) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 16443613413) (lf 3506557)) (node (node (lf 26939175837705) (lf 801722100888240148) (lf 26939175837705) (lf 26939175837705)) (lf 105565532881048) (lf 1958119) (lf 11275534376)) (node (node (lf 157234323775514) (lf 828760191729549360) (lf 157234323775514) (lf 157234323775514)) (lf 128106595131529) (lf 210015244730430) (lf 138550008840236)) (node (lf 31339370061861) (lf 1826967) (lf 3211569) (lf 1728560))) (node (node (node (lf 110512261177481) (lf 11140382732) (lf 110512261177481) (lf 110512261177481)) (lf 1089970077883973778) (lf 16577781927) (lf 116559507382312)) (node (node (lf 10403094675) (lf 1310768) (lf 10403094675) (lf 10403094675)) (lf 8523341883) (lf 16443662515) (lf 92362869375004)) (node (node (lf 106113677910161) (lf 1062963868517138480) (lf 106113677910161) (lf 106113677910161)) (lf 44535388872717) (lf 3252619) (lf 139652204838970)) (node (lf 101716168319113) (lf 2056403) (lf 3408193) (lf 74770012012552)))) (node (node (node (node (lf 7158066364012550996100) (lf 747672308155727880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 59926403964965) (lf 942187) (lf 3514795)) (node (node (lf 80999653353768227677749252) (lf 1098979471933243404) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 134702591025301) (lf 15906726091) (lf 7084261372214724771856)) (node (node (lf 10268893319) (lf 11006246948) (lf 10268893319) (lf 10268893319)) (lf 106115624272032) (lf 1103514964915290292) (lf 94568603549726)) (node (node (lf 99517413531813) (lf 127556100358206) (lf 99517413531813) (lf 99517413531813)) (lf 8781650092016033906830) (lf 3277077) (lf 116009617113100))) (node (node (node (lf 882795696851320965) (lf 127552476479496) (lf 882795696851320965) (lf 882795696851320965)) (lf 16040583339) (lf 1876069) (lf 3342703)) (node (node (lf 13892722831) (lf 855761998687109134) (lf 13892722831) (lf 13892722831)) (lf 3825639465) (lf 16980484301) (lf 13422952464)) (node (node (lf 1269787) (lf 127554489745446) (lf 1269787) (lf 1269787)) (lf 8412670172895966150788) (lf 17114816747) (lf 11274764328)) (node (lf 1035920284480454790) (lf 1728659) (lf 3162407) (lf 122606552743972))) (node (node (node (lf 1188972292932182020) (lf 1098959680723648524) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 1369129474381414440) (lf 16443547813) (lf 3408255)) (node (node (lf 10035389090457605750796) (lf 101165002326036) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 32439015923739) (lf 1958125) (lf 12080840756)) (node (node (lf 88521357615247) (lf 855785088431358000) (lf 88521357615247) (lf 88521357615247)) (lf 1044945627757707400) (lf 17114783983) (lf 9298023803242437673012)) (node (lf 57728185999397) (lf 1108007568218308758) (lf 3162419) (lf 14161477688))) (node (node (node (lf 7379454313395251101828) (lf 11408850956) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339638579221) (lf 1621353597059760168) (lf 1335354)) (node (node (lf 7748434236364146507923) (lf 11946688562) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114341567) (lf 9224480056519836713138) (lf 11543085084)) (node (node (lf 105563922088088) (lf 104465550524466) (lf 105563922088088) (lf 105563922088088)) (lf 130305886871749) (lf 3350935) (lf 112163071557696)) (node (lf 828755251310133384) (lf 2056347) (lf 3178821) (lf 720654014831771656))))) (node (node (node (node (node (lf 90119) (lf 87970057420808) (lf 90119) (lf 90119)) (lf 10994520700901422022666) (lf 14832804045) (lf 3162443)) (node (node (lf 2885804043) (lf 104457765781516) (lf 2885804043) (lf 2885804043)) (lf 31339638464533) (lf 15638241449) (lf 13691805772)) (node (node (lf 117108257235091) (lf 13959954512) (lf 117108257235091) (lf 117108257235091)) (lf 35738356228145) (lf 13724936101522781798452) (lf 918839882200645660)) (node (node (lf 352291) (lf 107764488110136) (lf 352291) (lf 352291)) (lf 990906280989769924) (lf 3326217) (lf 16913072252))) (node (node (node (lf 4630585349) (lf 93467615510536) (lf 4630585349) (lf 4630585349)) (lf 59926403915789) (lf 1990885) (lf 3211625)) (node (node (lf 81000834017453136398098436) (lf 15838576652) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 9002839869819446395028) (lf 9224444023324234301610) (lf 7527028265980833103888)) (node (node (lf 101715631349911) (lf 104464611000356) (lf 101715631349911) (lf 101715631349911)) (lf 1663171) (lf 139654554599654) (lf 1144001175226892318)) (node (node (lf 6641602578041397330052) (lf 129756331606096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14027448525) (lf 3490077) (lf 950349690858405902))) (node (node (node (lf 9597689991) (lf 8781713103371979554824) (lf 9597689991) (lf 9597689991)) (lf 16040583311) (lf 7852630117) (lf 3424633)) (node (node (lf 1187857) (lf 7674674275065304383502) (lf 1187857) (lf 1187857)) (lf 4362543157) (lf 1957999) (lf 139647641436176)) (node (node (lf 10671579275) (lf 104465013653546) (lf 10671579275) (lf 10671579275)) (lf 15503777927) (lf 16980599029) (lf 14228455464)) (node (lf 57727112241189) (lf 1098999269653364884) (lf 3162411) (lf 1044957720103157796))) (node (node (node (lf 110511187370119) (lf 104464342564876) (lf 110511187370119) (lf 110511187370119)) (lf 3959857203) (lf 7449927719) (lf 9664225296)) (node (node (lf 87970662170760) (lf 9003074038853966594068) (lf 87970662170760) (lf 87970662170760)) (lf 4362592315) (lf 15906709713) (lf 13691453516)) (node (node (lf 8191075032088930599054) (lf 13153894448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 13893214411) (lf 17114833089) (lf 1135012667535654970)) (node (lf 57728185999369) (lf 1810643) (lf 3424567) (lf 14161674320)))) (node (node (node (node (lf 1204357) (lf 936836692550746120) (lf 1204357) (lf 1204357)) (lf 15772000427) (lf 2089183) (lf 3244369)) (node (node (lf 13624500363) (lf 11945787404) (lf 13624500363) (lf 13624500363)) (lf 101716973740197) (lf 1925227) (lf 17046986878)) (node (node (lf 117110136316053) (lf 747687701318516772) (lf 117110136316053) (lf 117110136316053)) (lf 175926223028272) (lf 139104664461525) (lf 1638428)) (node (node (lf 1400995) (lf 7231979461982978293816) (lf 1400995) (lf 1400995)) (lf 1062970472298815684) (lf 3162383) (lf 139651667968076))) (node (node (node (lf 4630683653) (lf 1044909887320358920) (lf 4630683653) (lf 4630683653)) (lf 129753983303844) (lf 1892547) (lf 3195245)) (node (node (lf 9961593089371192508422) (lf 1071986461069115404) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3825623079) (lf 13429788191944845590572) (lf 864770297587777552)) (node (node (lf 101715094446217) (lf 828753594659766310) (lf 101715094446217) (lf 101715094446217)) (lf 117111747322053) (lf 8523849851) (lf 113260301500446)) (node (node (lf 8412526040113556504708) (lf 8781713136357328388164) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912724066449) (lf 3440927) (lf 950350790772703252))) (node (node (node (lf 11208417415) (lf 855761998686830604) (lf 11208417415) (lf 11208417415)) (lf 130854635782286) (lf 15906709733) (lf 3375485)) (node (node (lf 26939175854089) (lf 8707745986390446866446) (lf 26939175854089) (lf 26939175854089)) (lf 101716973658265) (lf 1648386740300070990) (lf 139648178307100)) (node (node (lf 1279072873654468620) (lf 129753781469226) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 128106595147913) (lf 16980484317) (lf 105564659515436)) (node (lf 31338833174537) (lf 2023635) (lf 3309867) (lf 1044957720237375526))) (node (node (node (lf 110511187370117) (lf 11006148620) (lf 110511187370117) (lf 110511187370117)) (lf 98968060313746) (lf 15638257831) (lf 1597592)) (node (node (lf 114359947894920) (lf 11141382182) (lf 114359947894920) (lf 114359947894920)) (lf 8523358271) (lf 7852679219) (lf 17046896766)) (node (node (lf 8191210140077751713934) (lf 15972810800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8634004080183119200394) (lf 3162371) (lf 13825065018)) (node (lf 101716168335497) (lf 2056415) (lf 3506491) (lf 15973638254)))) (node (node (node (node (lf 1204363) (lf 6789140484234552836104) (lf 1204363) (lf 1204363)) (lf 26941055131661) (lf 942181) (lf 3490139)) (node (node (lf 42333143965709) (lf 882806686598234124) (lf 42333143965709) (lf 42333143965709)) (lf 134702322573461) (lf 7181262891) (lf 864770297587531792)) (node (node (lf 954862087049461892) (lf 93469494558756) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953575609) (lf 1135041812513980628) (lf 16912449564)) (node (node (lf 88255274414894044227608610) (lf 8707746009480191049784) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 8781650092566125297862) (lf 3326223) (lf 1144052858045317244))) (node (node (node (lf 11074183301) (lf 104462731952136) (lf 11074183301) (lf 11074183301)) (lf 11476983951) (lf 1990851) (lf 3244399)) (node (node (lf 87420906365063) (lf 8707610878401625505806) (lf 87420906365063) (lf 87420906365063)) (lf 170428463513638) (lf 130307900154029) (lf 105562780467216)) (node (node (lf 828746454143238280) (lf 101166210285606) (lf 828746454143238280) (lf 828746454143238280)) (lf 8412670172896167502018) (lf 16980599027) (lf 94569274638376)) (node (lf 11342766215) (lf 1745107) (lf 3227941) (lf 1826976))) (node (node (node (lf 9740061023700435124228) (lf 801722100888010764) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416605713) (lf 15906676933) (lf 3539325)) (node (node (lf 44531361882121) (lf 828743699055116308) (lf 44531361882121) (lf 44531361882121)) (lf 101716906541208) (lf 2089199) (lf 116559776514092)) (node (node (lf 1288063580369010702) (lf 11945787440) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 128107132035209) (lf 1720444884832075838) (lf 139649520484396)) (node (lf 26940786647049) (lf 2023623) (lf 3244337) (lf 1826864))) (node (node (node (lf 110512261243017) (lf 882796790993436684) (lf 110512261243017) (lf 110512261243017)) (lf 133052920774802) (lf 15503777959) (lf 13087604776)) (node (node (lf 12013707411) (lf 104464342564912) (lf 12013707411) (lf 12013707411)) (lf 69823216705567) (lf 16846348531) (lf 864783491727163420)) (node (node (lf 106113677861009) (lf 1071986461069115440) (lf 106113677861009) (lf 106113677861009)) (lf 59928820162573) (lf 3285391) (lf 16912449594)) (node (lf 128105521160357) (lf 1728667) (lf 3473729) (lf 9126903816)))) (node (node (node (node (lf 1089541) (lf 6789149491433807593480) (lf 1089541) (lf 1089541)) (lf 59926403964941) (lf 942147) (lf 3228003)) (node (node (lf 81000833945388945089052676) (lf 12751192076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 134702322458773) (lf 15906726059) (lf 86871082516496)) (node (node (lf 10671546515) (lf 1044925280483147812) (lf 10671546515) (lf 10671546515)) (lf 565315) (lf 9298262528114529304756) (lf 98966650126366)) (node (node (lf 99517145063557) (lf 129755123646526) (lf 99517145063557) (lf 99517145063557)) (lf 1712209) (lf 3293461) (lf 116010422517772))) (node (node (node (lf 1105927) (lf 129751499767816) (lf 1105927) (lf 1105927)) (lf 16040419471) (lf 7315726437) (lf 3482023)) (node (node (lf 10671480971) (lf 936826793187737614) (lf 10671480971) (lf 10671480971)) (lf 466997) (lf 16980484269) (lf 7600977371862391160848)) (node (node (lf 2080612379) (lf 129753513033766) (lf 2080612379) (lf 2080612379)) (lf 13893181639) (lf 1144052860663513322) (lf 1144006672785031208)) (node (lf 1384489) (lf 134705007206549) (lf 3211559) (lf 14161313828))) (node (node (node (lf 84122371432583) (lf 93469226123276) (lf 84122371432583) (lf 84122371432583)) (lf 1369121227708629008) (lf 15369543845) (lf 3441023)) (node (node (lf 88520417992841) (lf 8707691946493453205524) (lf 88520417992841) (lf 88520417992841)) (lf 67623924949035) (lf 16040960209) (lf 1245242)) (node (node (lf 105014166282395) (lf 936849882931986480) (lf 105014166282395) (lf 105014166282395)) (lf 1044949476249747592) (lf 17114718399) (lf 14228553780)) (node (lf 57727112224777) (lf 1007709) (lf 3227955) (lf 950363987328352312))) (node (node (node (lf 7379454317793297612932) (lf 1062942977795899404) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 64325255864371) (lf 15638257865) (lf 1597498)) (node (node (lf 1220629) (lf 12349341752) (lf 1220629) (lf 1220629)) (lf 140200686117023) (lf 2007157) (lf 12080021532)) (node (node (lf 105563922088080) (lf 129754318340146) (lf 105563922088080) (lf 105563922088080)) (lf 121510062301381) (lf 3178761) (lf 14228652096)) (node (lf 1044936279962468516) (lf 9224371956932425629850) (lf 3195205) (lf 78074452492296))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 828750301493657608) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 10994736873683535806474) (lf 16980353237) (lf 3408207)) (node (node (lf 10403045515) (lf 107756703318028) (lf 10403045515) (lf 10403045515)) (lf 64325255864357) (lf 128108474212521) (lf 13826023502)) (node (node (lf 117110136283283) (lf 15570567272) (lf 117110136283283) (lf 117110136283283)) (lf 1441187619047669808) (lf 139104664576213) (lf 12885426204)) (node (node (lf 417827) (lf 127555697705016) (lf 417827) (lf 417827)) (lf 1062963875027697860) (lf 3195149) (lf 17047289982))) (node (node (node (lf 1409392645) (lf 828737101985349640) (lf 1409392645) (lf 1409392645)) (lf 130303739125925) (lf 1876163) (lf 3309929)) (node (node (lf 1171471) (lf 15972810764) (lf 1171471) (lf 1171471)) (lf 1098977826827436180) (lf 1941613) (lf 7600815242275805528080)) (node (node (lf 101715094462601) (lf 127554355527716) (lf 101715094462601) (lf 101715094462601)) (lf 1613893) (lf 7852597305) (lf 105563719991326)) (node (node (lf 8412526040113757855906) (lf 129757942218856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14027448521) (lf 3522845) (lf 950360685974847502))) (node (node (node (lf 11208302727) (lf 87970459795468) (lf 11208302727) (lf 11208302727)) (lf 104465014505614) (lf 7315693637) (lf 3449251)) (node (node (lf 9346855575561) (lf 104463134605326) (lf 9346855575561) (lf 9346855575561)) (lf 4362543145) (lf 1648386740300103782) (lf 105563317338140)) (node (node (lf 86871821664394) (lf 107763548586026) (lf 86871821664394) (lf 86871821664394)) (lf 8486430125394151096454) (lf 16980599021) (lf 138549740404776)) (node (lf 31339370061863) (lf 1098995421161226388) (lf 3195179) (lf 122606686961702))) (node (node (node (lf 110512261111943) (lf 114359947362316) (lf 110512261111943) (lf 110512261111943)) (lf 3557187603) (lf 16040927463) (lf 13087408144)) (node (node (lf 114358941237384) (lf 90170691289124) (lf 114358941237384) (lf 114358941237384)) (lf 35738356244511) (lf 1941713) (lf 13825671246)) (node (node (lf 8191210140627843104918) (lf 13959299120) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15772262603) (lf 2089153) (lf 1144019866924613690)) (node (lf 101716168335525) (lf 1810635) (lf 3522871) (lf 15570985064)))) (node (node (node (node (lf 1138823) (lf 1044923083607834632) (lf 1138823) (lf 1138823)) (lf 1053936882281627786) (lf 1826975) (lf 3293521)) (node (node (lf 909820593553129611) (lf 1098976173398310924) (lf 909820593553129611) (lf 909820593553129611)) (lf 134702591025331) (lf 7449976939) (lf 17047249022)) (node (node (lf 117110136283269) (lf 6789149506826970382372) (lf 117110136283269) (lf 117110136283269)) (lf 1441187619047669808) (lf 139104664461493) (lf 116561923375132)) (node (node (lf 1466531) (lf 8560145035292481929272) (lf 1466531) (lf 1466531)) (lf 61028331806735) (lf 3211535) (lf 14228766798))) (node (node (node (lf 10000343173) (lf 1062924286098276360) (lf 10000343173) (lf 10000343173)) (lf 15839109290) (lf 1892515) (lf 3244397)) (node (node (lf 9961593097067841052682) (lf 87970460073998) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 4228325415) (lf 13429720636300764741676) (lf 9664151568)) (node (node (lf 101715631349897) (lf 11140464678) (lf 101715631349897) (lf 101715631349897)) (lf 125908377215173) (lf 8389615675) (lf 14228373534)) (node (node (lf 1368103) (lf 8781713142954398154832) (lf 1368103) (lf 1368103)) (lf 14027432081) (lf 3490079) (lf 14161182740))) (node (node (node (lf 13356032135) (lf 936826793187459084) (lf 13356032135) (lf 13356032135)) (lf 130854635749518) (lf 15638241477) (lf 3391869)) (node (node (lf 44531361898505) (lf 8781713106670514438158) (lf 44531361898505) (lf 44531361898505)) (lf 106115288604825) (lf 17114718443) (lf 10604445726)) (node (node (lf 1302559) (lf 130853293113386) (lf 1302559) (lf 1302559)) (lf 128107132035269) (lf 1139548161054703836) (lf 112161729380396)) (node (lf 57728185999399) (lf 1728663) (lf 3326251) (lf 14161362986))) (node (node (node (lf 92919001391241) (lf 1062939679260966924) (lf 92919001391241) (lf 92919001391241)) (lf 133052988022946) (lf 16577847527) (lf 1597468)) (node (node (lf 3422724115) (lf 11409817642) (lf 3422724115) (lf 3422724115)) (lf 69823350956063) (lf 16577896691) (lf 10603446300)) (node (node (lf 88521357598865) (lf 16375513136) (lf 88521357598865) (lf 88521357598865)) (lf 1679437) (lf 3195139) (lf 1736762)) (node (lf 128105521160359) (lf 1826971) (lf 3350935) (lf 16376291444)))) (node (node (node (node (lf 1597579) (lf 90169080578056) (lf 1597579) (lf 1597579)) (lf 59926672416811) (lf 827459) (lf 3539291)) (node (node (lf 42334217707533) (lf 936849882931986444) (lf 42334217707533) (lf 42334217707533)) (lf 101716973625493) (lf 16040960235) (lf 9663905808)) (node (node (lf 10268893331) (lf 8707628904894762926116) (lf 10268893331) (lf 10268893331)) (lf 12953575585) (lf 1135041812513980596) (lf 17046683676)) (node (node (lf 88255274378863047984037892) (lf 8707800052675719594040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8781650092566125297806) (lf 3457297) (lf 139654889193596))) (node (node (node (lf 13221666949) (lf 107761266884616) (lf 13221666949) (lf 13221666949)) (lf 16040419495) (lf 1597603) (lf 3285391)) (node (node (lf 9731956871) (lf 828740400520232974) (lf 9731956871) (lf 9731956871)) (lf 1515577) (lf 15906676941) (lf 9371810759746200797200)) (node (node (lf 828750302635278472) (lf 7010591501604692099110) (lf 828750302635278472) (lf 828750302635278472)) (lf 8412634141899923931268) (lf 16980599019) (lf 98967321215016)) (node (lf 15503532199) (lf 1728707) (lf 3309861) (lf 950350791846445092))) (node (node (node (lf 9740061023700435124228) (lf 828743699054886924) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416572945) (lf 15906676901) (lf 3359103)) (node (node (lf 44533509398541) (lf 1098959680723877908) (lf 44533509398541) (lf 44533509398541)) (lf 105565532782744) (lf 1958095) (lf 11543969836)) (node (node (lf 1288063580369010702) (lf 1098976173398310960) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1044949476249747652) (lf 17114816759) (lf 12080070708)) (node (lf 57727649128485) (lf 1630359) (lf 3309873) (lf 127558314950704))) (node (node (node (lf 6198790635083801870468) (lf 1062940778772611084) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1482805) (lf 9076870068535266164902) (lf 1144008871808360492)) (node (node (lf 12013723795) (lf 114359947362352) (lf 12013723795) (lf 12013723795)) (lf 8523341855) (lf 16577880243) (lf 11274616860)) (node (node (lf 864779649745617040) (lf 101167015591986) (lf 864779649745617040) (lf 864779649745617040)) (lf 59928551661581) (lf 3293443) (lf 17046683706)) (node (lf 128104447385737) (lf 2056395) (lf 3522881) (lf 855758700151930888)))) (node (node (node (node (lf 872488965) (lf 91268592222216) (lf 872488965) (lf 872488965)) (lf 26941055082509) (lf 106994141370981130044981282) (lf 3309923)) (node (node (lf 81000834017446539126980612) (lf 13153894412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 828761849185206420) (lf 16040943787) (lf 9371657637358869921808)) (node (node (lf 10671546503) (lf 97867541135396) (lf 10671546503) (lf 10671546503)) (lf 614467) (lf 1135041811574325428) (lf 864777994169171998)) (node (node (lf 125906229469349) (lf 130854635290686) (lf 125906229469349) (lf 125906229469349)) (lf 44535523155985) (lf 3326229) (lf 116010825220108))) (node (node (node (lf 1006706695) (lf 130851011411976) (lf 1006706695) (lf 1006706695)) (lf 12819161231) (lf 7852597349) (lf 3309941)) (node (node (lf 10671480967) (lf 1062927584633159694) (lf 10671480967) (lf 10671480967)) (lf 4362543145) (lf 15906480301) (lf 112159850332176)) (node (node (lf 3959660571) (lf 8707745999584586399782) (lf 3959660571) (lf 3959660571)) (lf 15503794375) (lf 2072701) (lf 900825489865179176)) (node (lf 26940786663461) (lf 134704470204565) (lf 3227943) (lf 14966620196))) (node (node (node (lf 92918464454791) (lf 10737811468) (lf 92918464454791) (lf 92918464454791)) (lf 1369129474381381648) (lf 1892455) (lf 3506559)) (node (node (lf 114908697059465) (lf 104463537258516) (lf 114908697059465) (lf 114908697059465)) (lf 11585104751532957909018) (lf 1958121) (lf 116561118691392)) (node (node (lf 88521357582479) (lf 1044936275599491120) (lf 88521357582479) (lf 88521357582479)) (lf 1044949476249731208) (lf 140204578889919) (lf 138550545711156)) (node (lf 31339370061833) (lf 761883) (lf 3277107) (lf 14161526846))) (node (node (node (lf 1138699) (lf 97859890708492) (lf 1138699) (lf 1138699)) (lf 29140480991253) (lf 15638257833) (lf 12886237248)) (node (node (lf 10182836931262867980292) (lf 1098979474886524984) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 17114325151) (lf 8389566579) (lf 105557411708956)) (node (node (lf 105563922038928) (lf 134152364916786) (lf 105563922038928) (lf 105563922038928)) (lf 130306155323589) (lf 3211529) (lf 1135023667215827008)) (node (lf 1044928033423917192) (lf 8389369933) (lf 3227973) (lf 7010402333927667777544))))))
set_option maxRecDepth 524288 in
private def p16169 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x100c0a64a7d908e1fec06988ae874f0cf41d3835c8c57124422284af0c56081a505c52d05ea282c3224a7b875e039a53cc6450c9e16aa03cc00b00f129de044801a94eb03041cd4a73864a0ff2243c481090e10e2538c497087129be23689d5801206ea0a9c13d02a516860a280bd02c905462d089d502a115c61b0857094db0fe41c44a6b82da29a605e80bf0035273e1d28365139d299e037813894cb0f5c09a4a6388ba0cea507c2f1141d2986053816c94bf18643124a5d8856145252dc5310aa5293e27e8a4e93fb0da41c249fb85fe05b24fac0bb072d274e2048388939f135c1cb49cd8bc226e232cc6050cbd192e08e801a8c9314b42a9451f87f20e6a28cc51f084a1462323c11d01f519162018a248c83127c107463d807211740d6463b805e00cc1e14637894e150a1c6c18b071918ce20789cc82ab0bd40aa462d887a27d2314c18313f9187e22389fa8c3707244e7432b83a2274a134c18704d106ce0c181b2840f06141034205830a0812104c18504110ca618e8328832b0c741954181830206520ccc1810331064e0c081928c0b186c30245a58c361692003c641000d166632085988b0319042c0456f8c9615ba2fec64b0bf916ce32585b28c33192c31645978c7a165a30bc6470c8915c632c85708bd319642f445ef8bde18ea30ac5ef0c5118462f786108c1f186430745938c32164a2c1c6190b05166e31b859a86c719241b1456d8c9215b2309c6490c651636324858c883f187c20f43e38c2e0f8a302c61507c515c630983e286c718141b140078ae2001a285c5310282142a52cc01504e126f608c81668783101c1e041ad831206b20d5c18903550cd6190833486730c8419c44fb877213ea205c18d137903ee1dd80fa834f06240d341a9831206a20d2c189034906ee0c581ba87930ed41e443c3876a0f0a1e3c3b5078d0db6192836c866f0c8419b434786460d1a107c18d041d0e5e2058396872b102c1ca439988160e621cdc40b07351586206856084e3063c138426d831e09b2137c18f04dd05ae207816a82cb103c0b24167881e059a0b4c40f02d128be2908a2e8947063425149bb881e26ea52bc117026105b6207816c87830ed428683c0891711a4245428b85120a2c4904a558bd616aa529c133026e041402e4a21881e2882513c403144d294609e8a1a816b14b42018540816302c405a801a946f062451b4a4f81fa28aa526c5370a6a10e22fcc3eb07f6153a2d3c5f90b4d177632085dc947314c451c4a1f8a620bcc50f4a4b8b4617ca2bbc0070c3215da1e2c511078929261f083dd0295036e04a839f01b5281e1da8a0687830cbc1e043c5876a101c1e249c3926207944e14a4784ae0c42522c4bb0812153a4e0c3b50789142e17a89c0821f041c151850b0a2610e2083c10f020e006a521c4070a9d290629786518a06150202ec06900ba006a2f1c2b305be178c2f5c6510bd5178632c85e09423148429184388b530bac2d48a108bef17e42fb4a3f89fa0a8a50dc2f7143526e615e89b8947b0b044d94a3b85ca0c2a1e2c10d078928e61798552946f11440d34a1b8a5a27064e081528caf196432b8a1a943302e40bf45e58c8e17924e0c9c1143128d62988a3385da285e50b8a1a946314ec29c8438945f0ee429c84fa945b0ed420283c494570ed41e24a29876a0f02513c13f029528962978540944709944bd4a21828a02c40b24a1f84ca26fa2f3c5f90bcd287632c865694370bb42a94a1985ee154a50bc6570cb217c41854a15828214bc509c26505e20b7c2f586510b56054a327c6510c9d28461738a0f8282054a506c64f0ca2196a505c64f0ca2196c2a94a0987c215022d7c61b0b5d168e32885a293670bac4d985a9861616a432c85f0940f101419683c28b77015c2dd86490af9281623a847307b5013e0c58475009d280e26382ed04b5280610684388bb7176c2d849ff81160ff2139c18f04e50a5622c851684e703d414a827293fb021410349fb863a0ddc19546038c32180a4fcc33f06b927de1a0801a93eb123c25649f38102032404d44b3896610e2027c04f0375272601b89c88b0f192c2c3456d8ada001a4f8c0c904b115be2b7800684bf27a412f49ef87020dec1fe45db8c92176a31fc3f7071115e62bc863e86770c8419d46318b0e192c2e9457b8af618c24f6c6490b7516fe0c4803908ba06aa2b9c5730b7d18862e7849b883e15ec31044998932126c1fe49eb860a096a4f4c5bb0c9217424f3c5d104b9279627985168bbf16f42e3c64b0b8d15d62ba85de93c70c8401c845d066d1676190803908ba0ce22bcc5790b39171632485c4871b00f40dd4387871a0f9c1c349e186d20e222c5c6190b15277e2c485ff8c8217fa139c4f304e527760c4803908ba06a24edc62f0b6b19042da44a38946023410749d9847a13aa30ec5730c3a107a315c5c50c9218aa4ebc185008606ca4eac6590b51274e02084630365274604683fc939f072c0df8818938b102c4e24275831e09d24e6c9bb02da272e0a2801a93930c841df84590675157e20683db0abe0ff24e3c2cd021a04d24e2c33d0731270e40d8827039e20b20aac1410a6205542a989c18b5e186c32f49bf827e0b7a4dec08b041d26ee08e814302d926ce09e89b29373099415949b787aa26d603a835a93670bac0a949b1859a04d20cbc181032d) (q (ReplayFast.packedGroup 6 0x11440d54a91823205c45484aeb82162baa436c1191501055e0a082f102ad01de0978076844b08944364af595ea083a5b2c4a1041d2d8e4bf892b04f2262a5b0c98916bf0ab44be4459880a11645164b5d853227d2561c9191246072c4874225844a2b0c10f88a4844b0894110888290db24a44368ac296b700340048271085606ea5acc22715f12d5e2fb8a3a956f050c55b40138316004a55fc0f5157d12961b384a496ab28745794b5389d2138c1c34b5187560e2228ec45b0a3921b6111886c969f06dc10048bd8a5a150a427c84f01a622f25a6caa101cd2d2e22784ea8db30af436c4b43859a2d0a5a4c46f0a492d1e241847d087129ce1db8a72825304a4100438389760eac1c1451b8772146a300c06502690d961b283968b37166c3004b4587760ee413a4b4380ea04d25a0c3ab09d517f62fe8624967b2cf432d4b27964e2a742898778967f045c0818130967b17ac1704b3b88aa0cea59aca17166a0c2a59cc03502292cde2f785c2966b17cc2d18a48966707245704b3185a623f2597c4071455290e2888a42965b03f45134b2b897e08c237ac2c30de9012e02581ba9653295c00d4b278a261b8252acaa101c9292e52a82e0829b0c34525814c8a2728f42894b21875e0e1a289cb210e010cce2898333079118161d780e88bdb18142f64b2584d210540cc403b866218ec554803a964715cc56c4b21858216a214ac3c3052a28aa0a8c0a902a20532187c2c704ae0c3a39fc2c30e7d0e4e1b08392950f1e4c1e287608a1f2a1c3c845098a1e142421c4b1f858a28d258ec20305c10e4e1cf83929637066c16b49f7864627da546c48909d50ffe1ff8a8c96330cac02085ba962f13542b04b1580e60d72589c92112ee09fc46d4b11940a06ea216c42d086a14945734a9d80e22a72531c03914c52c3e14b803503552c3601a8af8961712741074b09831206341144b0785e20bdc3bb4b05833608a2581c45703552c06278853c95ff011403b4afd89e62bb257dca150e752be622b81ac95ef129c11749f588b606aa1d4c3a909ae27d257ac089049d2a362978a8c95e70bd452d4af185920c6a577c04700f52bb622d851695d718ec0984ae988fe12145184ae786460edc1ed4a57820a295a572c1f5069e00ea07dc11701f5014608d805080b70d04028405980b2000402d4ad185520a7c2798274959f046c03281308303075c0c04197844a065a564c1cb1591284e0a08a12959b076c5664449893a112255bc11d15a12a261448ace86c7084c544431f863e0d8a542c119156d187e015861e87330a74542436b8a620ba42a9434387320e5c1a1836a95c70ed41ed434787ae1224270835c809301241a5834693d305bc08c813714420172408c321086a109c1e18a29021a145a30dc3b113d1134e40884d30c36244c0ea8820936b0c841918489136927a6190832300e20d62269c811105a24740e1893089a3134c26884388e3f103420783010e3d1f8625284388faf010c4f4432b83060caa2edc5db04d11f360c6820f0866006a3e3c4ed04d11efe3d187c70f7d1c7e38f87e08f8f087c3ea47c58b0217223b3c45103ee1ca601881a88e4b13ac0f8c1f10f89171e037817a837308542e34013841a082c0dc801303751ac6105801a837310b40dc801a8d3f11b40dd42e78d3e0b9c358471f881a103c392871f0ece1ca23e2c46d0f77011c0dd47b98f761f143dc81d70f991f160e581bf0f891eee3dd87d7038a1f1a02ac0c7007e015255fc18f036a2afc21a801a8e4b0bb4206840f05ca0bac3924013802610e238fc2f705e61c7a570c04115b11d9e17887668b73124c1034181888611842dc818095bf118423d4add80862b6256dc04303652b6623281b295af010c23181b295ab103c0be4ad38052064a568c9bb062e0592567c28512552b360eb81dd104d276e015819513be0272224c457044e15a426141978892065c4ed84ae8b8f020c2e341978052065a565c35113c5171e249825d0b8e081a564c043159118c612e8631013d2b2623189e984ba27a40d94a9785f205cc54b4ac786a6113c0198338958b01a408581309587220c48d822512d52ac6019844f06a60cda40dc40708120cea408c81b03ae072c0f1881090372ac40ee81c510352ac655888129583249c451821f12d12afe07a8274957b002c00a81129577258c492822113392ae6018845703512ade0b88166956b116c0d34ab388160ff2558c1d112192abe22b81a6955b024c35743a789120e9a555c03507912aa601a803907852a9e2298516806f28a401b8a2a88b3145c22c83c2806f00dc0884aa5876212241ae4aa3836e11da4e5c7610a161d5a1b5c36b0035017e02f80b701c902c654f80b1023f2a7c0b58169023e272a550c0b3016e006a54ac42504dd16e623d86150b712a060b98a948bcf28e42f38a80953f050c08e8166953b0ec407646478286191a54dc2cf0dd12a6623d80570c4f160c313464b823e192a54bc0b902d1287e50f85eb0cb628e254ac2f9152702e40b54a9185f205aa547c09508020532546c4a90a852a1e281875c84332a1c546821912852a36109821f10f5086610c8882950f246c54389149517084c110894c9513086c4b54a87842a21b2542c0351507116c0d6446b897a08aa234c46b08d20f6a2f3c5e70cc12a0617989b88b8f171c2e94a7f827e) (ReplayFast.packedGroup 6 0x84410e805500fe22244ba8973117e0204065838f013a25c4112876713ba20bc0de81eb007e1a94499409d89be138c274821d00aa01fc108832716a602743b38224813b22244b98373117e25d41c780cb01ce1af44e286b880ff0154274896700aa138c10e88b900aa137c271896d042201fc04e8871046621e410d886b08a21d9c0f589dd03521fcc443801d019e0dc204ec38f05c60dd4065809d0b2a18441d1409d819602041ba838f015a02bc000809d0c72183c1d1409d86ea123c264841908220e8c304860b063e161c30c809d0956100c09e86490a5a196203fc38f091e11941cb84c90c6a17fc03f80cb0b3501fe0de8211044a11444ee81a9110e0074344405589be138c274821d0422084c119805500fe089427488a11096137c45380d10ece1144247848d037a27740d4801d074207243fa43a190ea0dc61b883a0891b0e3c439839788ca2b7459b84c880ff084445588ad10ee2144068838f008611941cb87670ff201fc599439788ca010c108886f037e2b7403fc5c10b86164c2f780ad099201fc246820e80ab084c271821d0422088c112876708a208cc27484e309be0e5c0d481bd1002007c069881d007e01544d789410b762b7240ec8b5119e204e02085bb166501564d4803f0102034c1c780ad0b22160402a480190722114411880101a20204408c043071e1a963528adc872f13a43b380e70466138c26f803916a6204441c8845108620040688373071e1af42518396902320440e4893c902300e44d280d3044226b449f88cd16660104040838f0d4b17042c980ac84430dcc35284890d71084e26f84e3043a0844125821308da11440f589d50351087611c8217843a0884452821710f5088610e8223042a253210ec96b110608744a142138426087c1118215122d084e110886f042621f2110c217044221a2306c8970c1a2262145c28b1512234414388e28c1b0dc444a45df89262b842ef82068b37010c2cd43a18d1217fc30683a08b3702042cd462d887a11843168a5f08f51f1e1788b6a80ab007c02a4689888e2de2343c2830f8d1a0e0188b9e8ceb07e4572466d80e62a92333c1fd025e07fa30dca79141d02c608c8ac5016115960fa8b5c8a3f00d414b81a4839b073428f89c303c2077c410451f839a207449681e3127107360e6851f0392072c419451f839a209c0e8895e839b071c0e781cd1059070628f81c11586071c0e7891c8a3f147c57581d303b624c228fc90f121a078448941c1837e07140e041a7834e0694211800b041d136642b885b04fa21521cdc4d9073510b626c811905fe03041cd816d07aa147a1c1c4bf075e2da42758ac701cd0c1e27e8b970d81005e00b867c82a30a4414983c8803307840ed8812802f19b400b861b0d05005e183801702e2159c17c8a8507d6006421b8a730d11005e0a886850cce1a1c33880a9002e05543474017802e2d8c34441518d0e0e0c33781510ccd0e0e1838671081e10b41f5838310221a22216cba105fb0bf45424383860e103c08c856508590c860fa8b0e860f1a0c340866f027e0c84192866d0d120b0417289b50c3619d43338257060e17cc2d18a8f0d0a10141c18b62952705bc08c8a9297470b940a64a9385fe2a4a5d0c119085928362018a0d11792dd617f80b904992da61d78b7496c7101440840178a6610342048016923f247c5b14a6185f22a12266c1f716d1132e1f983ed07b504ee09d8a608833132c20c84cc8973101c51444b3897212ca2cdc48f0b352e7e0f98b5c8fe303243f84a9585962a525cec2c311f92a56086813295032a540d54911902e0724488464185f2103c05c8a97150219041fa814507b22dcc2148471041e0932320c0b9152e091c12781450c812e6e0c6818b01720be41234b99847a0e520e0c1c112bd2e5e08683c682cb046405c816496ff14c45bf4b9595522a0a5c9c52104dd2bae49c81d7125929ce207811915222bac2168a68802f005c00c814714e50546200815094470b9451149d78086275c05585930b81166e232838f015a13242f785948a0b111c07785050952166a555c40515551f1e07787c68e1f1c3c04b86c0972323cc431821511dd2e3e5348632971b27741e34aab80722aaa5c5c64b07b52e260038591015518ee05c80b10c760392559c40707f9054609e809502a10e6e17f80c10ac20fdc1fd839b07ae05b2545ca6904722a7a4e6c4a3093a2aca1efc52f058a09942f183df0ca22734326485f90be031c40240a393be028a48ac18b031a092a1b1c91515160d8c4a14915923624a410b8914970f05140b2428b8516236a48fcb8704fa0a1c48f4b8792420a044bb428b8516262a5c2c1ef0d3d2e0e09283da9703026425488a4937f14bc4df4b7f858228ca152c64501fa098c27e82a496fb0b0451d422d840608b24d8c3cf1361286625b84388bb7059c50c816c8827104c20d85db03311f861db83b907e20fcc3f04b7b889e0ce25bcc37103290cd61a7833487430e3c1d04b7792020b644774b258b9216d42ee8b2496b72d6c0d54b75897e0e1a5b9c04f037601341ed4b7191d223cc0df88ec96df032c42f4b6d89de13dc153410181de04025b5c1410a6209942f1457982860592282c0ef09da04042bc85048b3704042cd819481ff03bc07f40f381e6051a0fdc18903160b3c0fd4a9d82ea2a725b4c03116cf))) (q (q (ReplayFast.packedGroup 6 0x25dc0c380fd077e00bc18e898482bf0ae43b78205041214e413782e30a660c0c1fd83e902be099c0d7825b052a04ac2ed426785721dbc102820902be0b8c29983030a720fec1f4840d0aae2b9c0af82950bb604ac082810b126a062c534420985c60fec0b381190411096e4bb82b1126908261818b30840b0bac39141978a06262a0c9c4030a560fa42d1864f0296293c2a0403d807a060e0c185330a56284c3ba41918ab224020c1c5330e61027e2ac8982807b0bfc29c826f144614cc3ba402f857223044bb88db04ce044400e802f112220c404080c7007e2e22014c52f027e17b41704007830600f413b8007005206440c985b30ba6027c273826904b9027e0c18191013e08243f48205032e092e1bb87e2840b0ed40cb836f06ea08143f24197832e123c3f64209807a064404f82770fda06043f34205889e0cd20c8c0070f7900f601e8007800e1f3c12582050422064416c42058496060c00387cf0e6a089c3f481830496081404f827704120a3414c87af0fde1fb43ec87e709da061c2478445004e0ed423086730936167c08042098306092c39a81a3040a096c1da83b90411096e0c1853f013e08143f6862d0fcd082628a82088497096c04f83f1076a0f9418f824a85b703243eb42d984461fa212dc19f040a027c00387cf07720ed41e583cd040e11dc0f3825b0a92145212dc20504131f9c3ed85270fdd064622b8190840b0814104809f0495090e223824284971fa43f687e30446111c121862f0bfe187a102c451000e1f3c103822708fe06460d4800b1615060e00387cf037a08140e481830322089c1254191830608142718190830708140df87bd040a072c0e38183013e1f6c3f487ed0fce0a3414c848f08ca08243ec87ef0fc613b4222831d083e180c30f424b95721e62102c2050f91090e2478377095d0816102824308da1ef40eb87e6848708140de81bb008e1ef40ea8798840b06f410287bb0f32001c3e78205040e1ebc0ef81e3004e1fa43ed87e7051a08d410487d90f521f8c0c380ef010200fc18e856d0bf6187a104c3f1076a0f94531859d069e0e22103c18d07720edc24e845708710816236820503c61f9a102c799084206f400387cf031a0edc1dd8031008e1ac40d4409f800e1f3c11e809e832306fc104418583962b5a04fc1910052027c0c287bd042209dc0df81930b66174c3d48199819209720c2c007030a1f3a04fc0070f9e06140c88029013e1f6c0cc81bf0f79066613b83b50f7a1ea402180c90102087c0c987350b6216dc54d858d0b161d3405589b313e5064600387cf0476064414680070f9e08dc3ec87df05621f220c8c09f0fb5061611b87c8813f001c3e78237000e1f3c11d809e8293071c0f087ca813f1f2415787de811f0324564403d843e1ef2014c029004e1eaa003c007168a1f62003c7af013e00a410a8083030a09dc07780070b7217242e685b5032606640de81d7037e105c2bb803d0f921a7c3f34007840a027c047824b0fda0b6416e8149000e1f7412287a6800f00a4077819104061f2411487df0f660c4c0034149829206fc3e4414980520b6c16e8215010609dc56985b10b6e16cc2e2858b0ba6081c4f989f1092a05245ab83e2840b027c0c88263056e0a7a04fc7bd011e0b641028243013d05860b0817a813f0dc404f4205813e0dc404182150b721734262808f05b208140d181a104b611b410187e7045e07840dc80d709ce1f9212dc1890106080c0c283f507e20ee41db83b5077610e43f084b516761ebc3ef87e3004e03bc18e8577007a0e5c00d4205840a085439a81e103be1f9c3b38798840b066c0f489b1042a0ed436a409f842a020c10287bd0496124c2dc85c90b9a1f6c2c582150106080c0c283b50532079c3d787ef004e03bc12d87e314c627741b7822f013e0dfc134c0d70fc9096e276831d089615dc30e845f0719092e04782d904871f7c12087ec8437124c2dc84610b9e17bc2634205840a1ef2104c1cb0f85081604782d905ba1f6c3d787df01de081418987b2840b1f2401382150106080c10284c50b7217242b98b330f321ecc01881f3025e086c12542058fbe062410183b9076e1fb400381a3045e125c04e84390fce117c0e5855d01060c04122814f0f5203244eb40078fda1f7c10a8083030a1d342ae8301048a053c3d480c900860c2c05585f10b22287400385550ced023e10a8083011e08143de87db05321ebc20887ee840b085404182770052081407787ae840b104c5928208811f08540418203030a09dc1fa83f1076e0eec12d82050b620e8c20a802701de0e84134841d08360ab415582090b92001c01e87c9031611c412181bb011e090400d819d0f81105612d82ad05561eb412087b0840b1714102425b84b61fb2208c687074315d42e5820484b7085404185b90b9217142e882c104b60e843d743a38052074c0c943a18bba16d410a8083030a09dc01380ef04d20ab41558415083a0664003803d074606f41d043a393e20e8c3d287b7047e1f0212dc215010616e42e285d105821f9c0f0825a87470e840f587c887431a7c3e44397847e023a1b8c2ad0f9101de01881f300ed0c7e5318b510b3908764f68b328437037457f421383ea2d9a0e2c3b507762ce2057c443038a118c23d409d88ce0ee41db844d14e101fe01f80cd00ad015627484e309be) (ReplayFast.packedGroup 6 0x95c3b48a070ed6036c09d8a8e845b2a4c116826f8d5e0d0c355422d845a1d241a1874a845b0bfc216826f0ac608b41608311005e005c26a8561006e148c29084b316fa1db43ab87750a0611643b786430c0e14a423c8769136e01d420d832f0ed6145c1c980cd108109be17f8563005e2c5c290826f092a17cc20184590a5e107222cc4030c9e168c3ab876f0ca2140c52484ab01fa11643b5422d85820c0c168895904ae08b439d43dd80521ddc347868d02320f74362816f1442059405c814308cf017407243dd80520d0c5438343027e2df42f985a3151e193c2f885e905ca04043cb41b388ca06cc59b84c6805b00b42824391958a2ca21b5c09308cd08b63a383df0e6d04a6095812881b71abc3b680db0ed505360868a070f09040609f84030a5e0402014c303005205ec0a68b270d9d00a636e8b7f029a08b437686dd05ca02e417f856309aa12e4375899f0406128c20188c707520e44014414d86d608b436b8691012609541608a3307ba05321b5c22d0dda1b5c348856304aa024c3758403026e1b72116c50f0dba04fc58f853106d60ba451a86db0cb60b1c2f5864f0da60b840cd8203045a11ac375450f947a143c2b186ec87230e44373450f8dda143c36786eb0dba04fc2978b7d05ca17c42f482e1040612e2287c50f04ee084434886eb0dba100c09f852f16fa0b942f885f30bd2168c3278a8f0203289c53f86450a86009c28081008a1f1bac36e83df0db50e8e0db83a286872df42f885e105ca26e2058c16f01610ca61ca8342864b1104194432386460c92034c2cb00d113b61498afc89a305c453944c9831a2a2a1efc2e507bd124e53e885f019a1fc221ac0b9092618ea147c3af13c1057e0b781191442294c08689c102be0a3c323415f823205bc510815e864b109c21a8324897313545ba44b594621582116c13f080614bc170822d0a8512be28587748957168c3278a09151d0e6e1cd877489371b7450f86da82cb05bc0b2449780720d7a24ac77514461d7a249c18b031a091a246c01715410c961a7832514ea005a233c0990d7d1076172830d827e17ac58e841c829b0bb40a6846706190afe15f8a4688e31aac50f86ae88cf17c41f0865686cb03041b2439b943e1d7a152c5a30bd60a920b5c2ff02d62a7c00b811e82d70bfc1cd80c107b205aa226c2ff049d111617f824c854b193c15241d983b2246a200c95912c60abc497425b84b61d1a152c9bf054a289a1ffc4bf09d50d8612b88f282ab040c52a4137827e2e8a053c0a70e25046e08d8136814f1dbc2b480a680d3042403440a7814e1e24374840102aa04fc2b3844d152203043c887930f1e0bcc1b086590c910a5614a865a82ab15a40aa83ff0e421dc42b38a1b0ee50ffe222879102aa029c3c4853108021cbc17a8af30cb617ac32782e107fe150c1018af70ea111162b3879282ab04f409f87208153139c11840a78ede159c38987930dd2119c05380a905be1cba054c5690f22119c17a8a0b15e613f4287865b0b4617ac4df82630889029e0b881750e5e1b040aa80a70152273c3c744678596287c3ae4461862e258a16fc2f90635099e1018af6845b129c116410185c20b7c248826702010fde1f483f70709117e11e80e6889f034c478444d8a6214bc3ca444b86322402222cb2d0545110e2588a18883f2da42df8b2a883b193c57b854288370eac546441984a60b0c4ac4417896a0834117437586ea183220ac8d512c20a0c4a94413925625bc10f88a8882313bc29242cf82ea0b3c53343e383960f8a1f2c04108c62a621f1c25f15ad0ede0f5804b88da012a1d1c34f04910e862c985d6872b0c8c1928395002d0e5e4ac8891044626221c6cb070e460bcc3994371811203a21a7c4d7002e134219ac96f115208544a8431f8faa1f4410a87a2863b0ed4559411f94d2047a189c4070c7a2e5425c42fd8a6a29645b2403b880e00ea0a0c1411496283a175c03103490b7606c80cd109d0a1e2108a5c850b0a6455a42798a7213bc2b042739306249413c8287050a268413988de84f3260c492827912f501a60ba806902710ae608d860085630ac40ec81df12390ac64af81d51245096e38c825b0de604f450d873d147a159c39c425b8a7e053c37b825b147a1d0c17887450da6043430d84fd141e09a42d58263052b17ac4df426985960a8a133c4af0af6167a12dc7370e8e2bec38c4209852627d2102c20501a203643fd4205900a033c457419385821b420c8c1d1003e2c620a5c2bd1625027e5bb88fa806f062c0c68248805f159c04f8037032200bc3ac85390a6604fc20183e90efa0a5407e814b0b4e19545204191805e159c3b14183867e2e0a04fc7010dfa027c50a8036813f0fec04f86cb05fa1bba04fc02f0e0d00de1fd819103060bf40c182ff006e00bc29987650306099429c826f032204641fd83e902ce027c15e812b12ed060e0c18036832300bc29985670dc5027e14a877e807b003403d40378a6600bc2b3875a805f14cc01b802f0ebd00de01b802f0dfa04fc5be85f303261d7201bc757005f00dc017803d0a6614e429583e9058a0c2c2f9864f0ca2100c04f819102560a543894191860600bc16282d3013d057e02e8130806f0644017c2e30a7209bc511876f05d614e413782e30a660c0c1fd83e9040a057c0b689bb023200dc14a82d30572)) (q (ReplayFast.packedGroup 6 0xb2c2aa82b7027e100c334866b0d9e1bb45838a0b16aa2bcc28084ff0c9a196c32e865f117a17ac2f285af09a20ad40ab84910362188431445558e4629443bb42d58aaa0b54080886d0a81154e2b380da820315a42a9856701b60b2c37582b7059615b4080821101230244376410182021b122b6c2cb0db9154e2b387170aa6155616586ca8aa71c042f386fc82030bcc08045418dde1c543808a150df912b625685411006078c4754543852e28aa138c01104e1150625681d703aa203a13fc92504fe25ea298c31911d914b615482a305222e32295c22312cd068e118822f0346280201ec011007914961a784ea896b0be408f443781c60d5a153c2a716360a8a054cb9b04420be40b980a8886b05cc17c8435152d02a608f80b9034202a407442678a5e154c32d85eb0c9e099a177c1b7046e12d212ac25505dd00b6141802c86470b0436c430b83c60c2a121c22304850c4e1e28312844310dc19140d581aa08821f2c1d107c909a608682688183030400b8a6885c30864585822484cf14b409f88bd04ce0b8228bc50b0e6102d625f83af0785024609f840305e614b451c865b0b4617ac3278a8f14fe134405a8543012218aa28ac66f00521a02282c1710a09144e50787328a1f1c9c01486ee8a0b046454a414185e2050221ac3eb086913ee38385130ddd04de30d8a0f09fa16ac05385a31382101409b4333880a0cca12cc02904b1134629882e0898f011c12744b9820603ea256c80511f2077447344ab91ea2194069880a893714c459e444f900e113c43044958d6e0bbe24a869a823f2a7c08f425585de095224ac2f50d59064e161819288e3089c4ee444b884210a42614325804a0c92216c0290d411076216841d089511ae01881aa88cf08544504459823a15e2216c42d1095112e45c80cb12cd10b644180d1114101e6007807884db0034136441d81ae0324464421f8f7a1f4c10f87a0800f001c3e94343838e072c4c341c3868620a444180d512cd06fe0e181bf125d0cbe2778aec86230cbc4b4895903ca20a216ec311123620a40ee8968819f0b74067882887cf07ac1aa803115dd0cc60bd8908812b0cc404a41b3891e06ca12fc25f1665033e0678966838706fc0e1891a86c301041b043e18b7e144453143dd87d218fa1e1c3eb14d90ece08c816c82d305fc0b441c3838620a204ac0951105033e06788b88753048c1ed4391851a13ea03ec00f001601f21a1c39106850e6e2078b8a8727192c0b6439181b2034c45042dd85ba20e406887fc814b13e413a40a18a7e12b2001c0a1000602921b0c01f00ad001e00387a086871fd406b883886630cc43fa80c90ff90cc606680d310950cbe197883b03be261a197c1e303c220c2188c311102e078c493431183ae075441d41bf922207540df881e815b00fc06780ac832b06542fe8ade861b04bc0bf430b804a110403f862715bd0c26066825c860702040658302814700ac0518194860f00ac11183770c3e277c052430386e611044ed42ed93da279a15fc2bf05ca0bb438142bf8dfe0bcc38542958e2e1bbc285870084df1c04285871684ab0ba434c422d894214f20b2ca3905e60a5207ec8f310c6087c47440db81b603f20afc2eb034a00d409c414d8052024c04c86b2826f2a3c3a74101826e040206dc0db029a2c1c09b414d93962c1c15e8100826f0c54225410191fa0c5c4c140db81fa036c38e8733143e1c8a06dc0db14c20fac0a1810109a2029a080c67b0d1a287c33c40fd80521d643c18a1f0ec5036e24d86ec80bf22444ac821f124100a651e802900be2dfc3914029947a017c01485630e6500a651e80db00be00a439882c101fa1c8c09f852f05ca1cbc08681010e320b342f18a3b04c617cc3278a3f0c89040602f82510e360b04172852f080628ec18685f281fb017c1608731080603f434e80db00521c8c09f852f05ca0c2439785f10be60434327864509fa28b44e0872b07ce0ea42b8872c81b728f402f80da81fb28f407e805f060603140be8029058223f416683610e3103f651e805f0e460d0c38e40db8e621c8c1ef871c80bf017c01480db058228d40b28143017205bc08c8a210cfa19ec23340db8582036c1768a35142e14b43ba83c50edd036e17682c108e228d41858a17166a17cc1f0852d01fa0e6c2d1876f151e101c1e1876b065a1da204ac829018e22e202fc0950052017c0808563026e2a4c216801705fe1b0c06d86ae826f2a4c1374101812a0954049888280bf0404362868d02ca0fac347805f02be1e4a02fc68f02de0464510868d02ca050c02e82c10eee0c0c3b0826d04ca25dc3c982d100be0e42080c10104ee2a1c12a80930f2e100c09b877682031d841a18776812b0f74014842d002e0bfc549822d012a1abc06d85630d85036e17286c116fa04342018663023217c42f985e90c9e26fc512826309fa0c1c32389c107d629ac19886ba812b158c014822d012a1d2c5be85f10be617a42d1864f02010256014822d01b62df42168a930eda0b0415f873b09aa05343b58095073e1dbc1668119021a2d0c1d98896829b12fc20d876881b700a411682ff085a2a4c2f885f30bd2168c327810101b504ee25f8b40820304fc54782770052040409d879082030b9409f8a8f020104ee0a6878a81b704643b7810d01b61cec5a1876881b717d42cb85f30b46) (ReplayFast.packedGroup 6 0xe7e3c486c1073e1e3a0eec2b10a5a077448c452d83c60ac224cc8f710ce032445943f180522c7c38b438389aa0932196c49908aa1232133c105003505ce24f820e82bf1d8c014870080fb06241d780b902e6024424880b50aa6039c0af807d0aaa07dc1c981370aba15aa03ec15f01720ebc0b980e70c0a05bc2a980b501220624133807d07260bfc2b5426782e6124410b820b01720ebc0b984d7065a0e0c24882170aa602d40c4823b0725057e1d7817309220f7405c80e70aa6135c0c4840f0812099c4e9842707e20d9c0af85bf1486153c1c1859d086611bc137415f82e602e4302816f0336158c0af417381720ebc0b984bb01ce2c841ee84d10946290c296417381720ebc298817301d115561d7828f070e039c202852c8aa700c4073454188a213aa298c56b01720ebc0738031096a135422684eb03d21462296c0730b3914a623b81fa8a3f00a43c0451988ae06a4248451792c6227410a89448a2b0a5c1468646832b11040ca42e188820f92108c0e90b8e039a0d1c21103450a161088284834f08440d3422184220882159c21105c104de15981368123024409b42a7854e04da225c211089502d605a81368a270844394431384220c4a09dc13b026d1426582813685d708441754417882e04da20fc41f026d0bf610882fc8a0b08444e6450184222c2a27fc2110a3d0e0e1c18136886b10d409b44fd842228da26bcb69026d1346108863c899308445b244c384222bd2260c211150512fe1088af8897b084458644b584221d9a259c2110f99004e0098136895f0844557439984220e62251c21113b9126e10884a28343068409b41ad842206b2205c2110815089e1138136841b083409b420b841604da0cdc19b026d06a610881a8834b08440d24491897e04da246c2110985083e108820e846308c409b4229845204da192c4c1026d005e00b813683472bd41244155970e006a09fc1f503e6079c16482110c7a0c64483831910120c6448183250bf627b4195853080d304fc0aa80690d9d05560d1817514a205520bac0690d9504fe09f8174834701a43754017802e068a243c01709690bbe00b82ee823f005c08f439b802e0e6a1c9c0170725110e00b8b8e8873005c2214437802e29aa21ac017096510ce00b8508884f005c32543ff802e13221e4c017168d0dc600b8b4c862b005c57442f1802e121a167c0171499017600b805c820f005c083410f802e043a165c01714210a5600b8a3084b7005c31941fb802e10e200dc017003505d6034815f81b61b2a09fc173012204fc320415580d21bb2058c6e500d3005c0ba80b1059e01bc0fd815f0ace0a54034815482bf15a413b886d0ace036c13b85408163029c05881750ad2057c16581330232096a165c01701620b7c08289e90ad20b2a058c0170ad2057c16f83150162096a165c25b02bf02440af82cb037a0f2403481a908ae04dc1618396834f1084211820f001e06ea0afc1bd0122057c0d3822082bf057c0de8091026e159c18a864105e20e3455d42f182ea024427382f106e22c2a0afc1bd02ea02440af83c982ea024409b8219044a12742738371041d06e606b81b8874b101455383c886c70d8c1d28979050626621d2c363051209ec4c04395846a03921b1c8e511b209f446e42f98c8e030217ac4bd026d0b7e0c6818916120b7a115c22b06c604da178c09105bf086409b42b7802e063453b4221955e085a00bc2210a2a005c04881370866109c261868b0cde2e0434242218442158c34786710a1619f210bc217045f08bc09b4017802e0e9426b8394856b152428c40bb8176039209bc6fb026e036c37d8029056d04de09b86d6827f0be457841378e961bec16f82b50df600a43a6813f078a04343a982cf0d52141409b871a85bf00a43a682cb056a0f1408687530a5a100c27e8a250c9a287451c85670ea90b5617a849b14b50ade2b3874c856b029c3a680290df109be1a583da84d31dec014871084cf0da44e9415782ae0324068889682af231406b8848815310dc1ad4091812215a40ab85670f2e099c05484af0e61055e048856904ce09bc2b380a9071a09a415a81570aa90ad60488a9d0ace1e1a159c3af07fd099e13382a58aa61bf2133c56701b6099a14ac0db0df9099e2b382670e2d09b617982f10de102ee05d848c84d309b436e41538b7e2aa44fa8a28812315a4048411b88c223ca048c11b01221baa08dc0910eea159c13485170f2d0406031811a812309bc2b3810104d20242080c26f02a60a540cd81010ace0e342aa82a502ae16ac28942958aa609be3658567052a09a6080817105bd099e2f3870082f30aa407a82a082a709a40a9817902a6096a0bcc1710da5054e0a9826902e21bac2b3815304de09a40b8809184221a4404886dc82a709bc13481790ace054c39987310e460bcc0ab41538586036c583846102a616b430b85e504cd09be365826902e21bbc2b3826e84d30404159826906350ace0808b9c84db1bb40ab86ea84d30be412d426785660ad413181cb0a5213f413480a682af100c13341018202055c54d82c90aa615a433784350a81055e2b48156836309b4540415782020b542b38157056e096a0abc56705aa04040ab81b1056f02a406d41b18f2e1cc40d882cb0dd506c63ba82b70f8e1d7a0abc56705aa040410881570152154c16a415781b6)))) (q (q (q (ReplayFast.packedGroup 6 0xaa64f78b3a854707cc235429f82f601f40bf429d823226f40b682350ccd09561078b01093627fa0f2c2a303ca0a920bcc2c10e7d054615f80290f060bcc0af412b825604b4255413f83e6144a09ec49b0aa5046e4b78223115103e6283850d03f501a62b38068816302445c88091013203f422b8575001606a425f8af105f60b7c2438089040602c427382d50d2e1a74357813d0d8902c604880990592139c07480890869026648488f30446218a043c569010e0c5c048813f02a2128c0de80090702136c04c83b909f202c43da850481630c5c171800906fe046a04cc13f0012054404384db06fe0a7c18b82e3012204fc15484a2810f04fc04c809102a200241c081790ace138c26d84b101f214f45a280b1063e0954043824c81632d1414680910a0a103c058414783861a4207cc00909620a3418d8009012214f42ba8b45063e27bc07c829d028d054609f800901320544053429f84ea00542ba4151880a0542058c38d0b250266048813f001205e426884bd095e12fc0de800b15560a942ba8091066a0264058844882f30e6427982930a92147426883a4827f05e41148225093a15240048453031e139c143813f080a27f421a429d82b6093209fc091053a002420283b506f61efc1fe854709f204fa0bcc091045205e42648015014905e61128009053e02443df821f13de165c5a98178853f0244114829d87f60fbc1fa83eb0a090a262ae84ea8507138422f427d846a039a13dc60d06e60dd44ca426787960ee4294425593de0cb2125c833159a2052123c4bb001101a62b480688217042c133422185961582109c2c50d8d081e5c9856083cb0d8c0f28223040e10520f2c1e509b1081e103828904f6255a103c8d704fa234a0f2c1e5111e09ec44d41e585120a0c44541c5811627420b9c045008e091c0b9824e835b1d0c01486f6834b06240c6822a832b07a43dd414d8062125a04bc14d012d05d612a82e7092905260a5813b853e0a9204bc695012e1c12089c42d0d2502761ea8359091501fe15082a4800f027403f829d000d01fe1da807f08ba146a04ec07f013a044c01c8213052e001a089c07f0072117404e81e5076a298c09d84d109460b34089817f0f6504ee03f845d076a298c0c483b9069e04ea04ecb450139044e1e583ad1629027604e87da814708cc10b409d813a0ed404887ef0fb209f4152819b0441027610a807f09a20a8c2518039076a298c1dd83cb06fe06543e7820709020d7403a811280ff1f4c0ba81ad052e1f6c03f81e103be071c3f387c903e21e6203fc175038a066c04883b50e8205d40d68297038a01fc3ed84a700520c143f187df088e08bc0d287a10146020411c87a881070bd42a7407f810601fc3e74083838a089c3f4407f82ea06b414b87db031205d40d68297038a066c0a48203045e0f2c3e9807f09ce0d5a03fc189013a0edc0f887e30f421e643f687a90056020c0ef85b90f8a01fa0a4c09104961f6c16087d302920ed43a0424b840608bc04e824b06aa1f4c3ed87a10f921fb43f281c70371092e3e987a10f921e643f680830392177a110c2c105861d020e2c1ad038a165410ac24b0f4107161e68175035a0a5c11083cb06ae0d6c0ca87cf052207a410a824b038a081a125c2d90fa508860d6803508a212240d441c589ba11da0d6c00702e9069612587a082eb0ed40ba8031035a07140d241ad82ea00c41da81ad1606071603a86e8835b05d401881890776085c0d680650416006a0d6c091079605d426683570f66038c0bf417582ea0244110417587960d6c2288359038a0f3c0d684fd0cea05d2110c1c5079e08840bac135076a05d2110c3cb06b607d416842158f3e1e74156879a832b1e8410a87d282eb029c36f80290d9104fe1da80910a0a159c11640b18056139c27184db0162119c4a58195129d02c6015821508ce25b40ca89688133024413b8221153622441448858801302640048175027d02660048091027e0264058444992ca08544a3413f81220dac38880970d2d002626d859b062e0244224859f001204fc448851709c6112c155888c889702444518569112213b429383348013166c224859f0ad202442d181a9089600240dd83170491168e22b859f8452112624e80910892114c2a4848c8893166c22484e302f1104e0db84c282f302442098ac10a4e0c6402f40f5851605e407a891f054906561b981948b370b2424e80910ad2123422b80fc8b2f03f404844679292119c4b342c997220242154c1bd0237242c08d890511de06e443141e5812206b416481a88033079400c428b85520a2c15245939342164c4c1459588ae00d40d44435893a10d2152c2a50b29088611082288b2b1d6401486fc8b27149c4cd45918e262cbc38a43a3885e0e8a170c02505c104fe09f80908b1b126c0484435841e02420c7c18f09e607ea112c2250461005e21a80168b170b044c14229843208a22bdc4a30a320e1a1d1c42b08420e8a2bcc0310385126611d84ea82af055c44088b701962572194c045056d0b5624c82d5108e035c45742d581a22dba102c20511ee22cc066880c807b271401e8328827b04f416a4577886a07ec24284ea8aeb1404113454188ae15022b8c325070d15b60f982ea8abb08f40744555811214022a9c4c907f9010e02186a48a7b13e429e4531852a1582296c1d31059) (ReplayFast.packedGroup 6 0x8c11c8216804724f400e8003134a009446588110102229200fc93d000a00041128031096a07cc4d3802b131100764b58003003a2692002c96b00062694002801d81ae2292002c2250002000c4b58025098a13ac2a084b5035220f400e88128003000c4d288a50002035c4b540018002008c49e4001803e20f44528091004a0894010896b042e09742ea85d30ae6161c56c803d000200140f9842d0135007e4528025003e008c49e881312d5008e01f88a5000626940128225098a00844658081071e032c021893d004620f44b58309074202b2011c189006207a4011400392d6000c41e802701a62292013c093004a0084089802103fa13a44b5802713120c144ce80030146080201fc235042d009e001883d12d60094112802703ea079c49e8b3313da1744029825c804f009401080930225000e049821712d600941128027114a017449e8465007e07cc02b88cb15b6032404085bd0b0e000a02bc021008a015a02ec225114a00c44b58025004207a457783e706a2269c4d1844115be18542ec8199046a232a01fc027114a25ac0128465007e0b6c465403f804e00f44f685d112d62624012823913d6267201ec989004a0abc56e899d0472232a013c225006212d44d3802703e607a44c4893d0057089429389ab09820a4c5af4027898a089425a89a7006225ac01281a9084610ec01388cb005624f40c285c30c2a2b7a015c1950449009e11a82390985000e012822500421a84014809b000600ac1b78acb134500964b5803d107a00944c481e1038e269c0f8893c804b089401e883d004a232c4b588a5019206f4010803f012201741518b0f04ee0a34470897d004e00a435a4027804e27cc2c4859901fd01761128025119625ac45280c9007a20f401f802108a2269c564893d008e015e03b8908807f22944b581bd0042144c27f825105d61b041998093012d00f601288cb12d622940648217037a089401f81df03c6072400f8989134e24f4228846d04660c8401e8a6f035100f647081bd004a232c4528081044a06242628091041a07ec01e828d036100f64ce80210cca25f40c380ef0ade163c055814f02ea09e45174025804a20f44b581bd03c607244d3804b12790096112803d134a229401081bd0062011403d896b042e035c11a893d0396269c1a989a3070e009201ec021037a0894018804500f60d544d3896b042e072c1434023807a1a9a010c02300ae017401040238046268c02b883d09d2269c270896b13520c2c46580e11211008e02b80210046017613e8216804701741d8802280af015c071890880af015c392802080af008411b82168043017449e8021107a015c4d18ab1134e25ac0e58463011e031411284a30fae06ba02bc93d00ae269c010883d12d602bc46580dd01be0a2410b40af8396110423181850b86185423d4057844a13a449e8021107a023c02e80c512d62294012c4b5012213344d2832706e600ac26f89a9004a071c4c486830f122e5c16b40258c6209740028b230ba9008601081c912d50086047802100ad008e4f18224804300940118021134624a4470845d0b7e2c3c1488b6080af010404780c500ae161430a80b5134e0b8405783e5134624a421f80390b7e26ac14c820916c102d6062896b10260962047c225018a023c0c8883d03ee269c05a81e700a624f20fbc191107a085c452896b037a03140f5893d09d2039c11e8361135208742be40b5832220f410b896b00ba11e410082351196039c1d889e3050602d20c8c217114a25ac02e80c500e607a40fb89e3127a269c4d1819107c6232c11e80df09d50646014890901ba038c46583031349023e452896b032220f40f481f7127a269c04781af91960374484419192d606f4062819104c217542c080588323229406281af131207d40f389a7032224f20d7c19b058a0a92029c053134e06f40d7846305c20cac10089a30b86134430a829908f610fc4d5425989be26a205ac9a3061626a202ec22500fa02d402e896b04b20a6a05ac0b509462c8212ac41b09120d1c1ae8b43020627da05ac0b5075e1fa43f5821716420f0c1418a7b007213ac20d808916f604f6202813c816b01f405a806f053502d601883af0af5017603e8189075e135c05a83dd056a09544d38ac7080a290c14d828f138213b408680fb00b909564b58217075e031423c84eb047a232c5648254856b25ac10b83af018a20f453d89d9056a137c11a89a9127a0bb459942b583920a1a12cc36f018a0ad420f88a5037a01bc41e80590afe160c2c385d704b2000a15ac4d116410a6e049833083fb024c35a4195806206540f484210351024e0fe80910536024c452429b80d207f42b4856705361b0c3628403117a194c2d28a7f0d5d0a6e03481fd01620c5c2b386c5133a02441798aac850f08d449e4255846e24f20fec5670e2e02c40fe81710d9507f60588317133a0bdc377411b823626aa0bcc1fd014e05e20fec399045212742a48453091a05e41df83bd09ce16341c24179873208a424e854909b6138c2738453091a087c3df82df0566022415a829b157a09541f4805f04520b7c2b582cb0ac208cc17f81fd01fa05e40388a7a84ab1274229850504aa0a1c14a42b5877e0ef44fe429b85360ad207ec17d01f9099e1e68266855b247c03f4275863202c2125c2750862083a0eec1dd0495)) (q (ReplayFast.packedGroup 6 0x35a0edc171012a20a441d883f087a118c2478adf0472188c30a88350c2617645014137809a139c27081370135075e41482230fe904de0008025087a0ec40b88137029e118c23d86230c4a27b430c832b105220dc3fa8243107d053e40f892f01a621ca09bc2250946134410082cd00b3025c04c404d8196075c07680e7026e01640e9822913c6298c25184d104020b341ae81d5029e0f5c02683eb0295074e073855502a106e63df83fc80b3075c07381510196075c04981ff033600e426d8b590372031402c858303a5076611080d6826f007409b849108be085a0ebc1c302e1075614c854283a7175c0e9825d12d9074e2e085d715c2097449741b9905220e441f882503721fd2063c82b110a031c45d41cf81d20b540b841bb847208a2072c0e50375071e1ca82350377124c0b841af8596035a0d6c1ad035e076441441af83be074c40b41ad906224840ea8958833b04640aa4199868624ea0cac1e1039e24ba0c9c98712b2072c49a419191d2075c48341878762026a0aac45902a9061600d819d15a105fe06f819b01fd019e033809a82fb0074248417182e200a434b404384f6010a0bdc1f901bd0546275823d042d0026004815082f3002414f41778012084a0bac0090de905c600486b482d300240c941658012143a0b1c00915a9058600484fa82bf0024191414f801205820a5c0090bb5051e00482d0827b00240be4129801219fa090c00902f5044e004817681ff002416940fd80121df207dc0090dc103be004870681c300243ac40df80120b5a053c0090f0501f60c78148801b0024587800d03562d7414680fb054d014e26981ff01250076004801d0976014c2b5401d8012014c00e83fb078608941d584d108ba00e419c8a430ad50176004830080a70b7c02984a3044a0b7c02984a3003a12c4205822880a7014c26784b101f9014e02984b708ba0892029c01d08160b2c00e83fb042e08a41bf84e309b6158402e807d04020bfc0048053047e084203ec3ef07ea01f404d816304dd01f6029806f00990176268837f003a0fac14b813f051a0a64517843913f228ac2ce401d8012029c02e8455096212ec26d82df00fa037c00e856b0ab20e8c2ac855705de130a03ec00900ba0b7c26d84bb0962115405380e10432007403e856a81bf0024003871f13dd0176004822500ba0eac05383af06fa001c38f837907fa167422e84d109d2138410b800903120074077856b01be0f1426481b700f2150c10040ef894201f62ac841280bb002411284d10e3e001c01c8189014e03bc03e805d042e05ec108806f0112095409e859c81df0024077817d013103be1ee822509a200e40c480a701fe29144e98a4305320e641b4859d084e2d0c07740ff8012029c2b584d501fb106c04d40ef801205fc05688fc814f128c053837f0449029e25180a701c31efc112821f13dd029e07084a305660024114808907ba12ec2b58559014e03f2070c2df07ba0384005801501660dc407484db0012128c16f83dd097611541f683f30ad600742ac8557049e11d41d482d70326017a070c4a30565037e00485450ad50366167829501af00242b54007876a001c2ce40d580121c7a068c0710135032e1af809a816b01d404d40b1841a03e2057c02907be1c52056c00905821b82015c00100560e5a055c2e50b15029e00483b302d102960d08224814700240af409b80121de4014870c812f00240bf4093801206b2048c0310449023e004851f0e11021e4b489590622073c0ed892f032a246a040c00903da0b5a03fc271037501ee11b822a80bb089402e821680ef038c04c4069801209a202ec0ed096a0a2202bc117020604d2026c0090099014e004817d172101360bd8b908087264c4cb83770c19009e01389a4807f04a40908a04807b088c000402b8a4e0092013c52b11410096451822312d100260048217004e00940588275001202441cb8093007a0aac446822312a9009e048849b0ad20094058800904c62d14021824b014a022c0138093007a159c1c6803f081e029c25483fd080a1dac0b2878c804f159c38080b1009a009c179802a809b02c401280090079010e048827500120e5c0588025012600f42b3838d156e08d41578401044621ca01fc79705e61dd201ec09101261184111889c805705c436640098122002413b8275010e00ac12384bf007e139c271814d0e1900ae0a58179123d00261238009012209d4012802b0962136c27384e3007e01a40d18009012200f40f481c30d2d00fe27384db001212c42b38457004a129c048803f0a02130c0058089035210740f48a7b0d861abc3628a0d147100fe27184e709b600242588567004a02c413a8091034601a40488517001200f41c681e902e2051a01ec4570a32144c0a6857906221a8a015c08704ea024403f81790291009e1368700804b0c5c058402384fe237a010c34507b6013423b401f84ce0ff200ec2cf052a15aa002c103086d000e242831504410006000802103fa00a400080210d2d000600089a909c200044d4896b134a034446580d9107a2424122899d01260084186817f13120c1426f89a703c21d0c03a8778800300140008003134a009411284c5004213ac25a81eb107a128c4528b5301aa268a002c003004a0894262893d12d6001400e801f107a097c011899d060a26240fa84ea8047) (ReplayFast.packedGroup 6 0x31408940e781da05c2071c0e902e10376075817080d701ac0b840d3830e05c2039c07302e10186030817081a303440b840cf875e05c2066c0e302e102e605c8170816f02dc0b840c782de05c2059c0b302e102ee06e8170801f003c0b940b1802a15c204dc015064902361ae809a81170d4404d406b80d6026a041c34b013501e6244809a80e701cc04d40758906026a038c34d013501be1a9809a80db0d5404d406180c2026a032c0650135018e036809a80b70cfc04d4035831600d202cc1e703ea0102028c4e9095900fe0378170805b031c01680cd01a62132016c7f701921ffa010c021002a00b40bf402193c6008401f848907c100fe01c845d103600fc00a8082807f278c01081890a6e14d41e440218312117453180210a0e1524292801f0042298c28889e3005a057c1d88171012e113a010c18908ba00e440d801f0042009c2a782cf08e608040e680928043298c01c845d1036278c0168007003e005417a8020807b033c01dc0e702e1008651581890a9e0fb4167833f15c603c44fc83b109c2008404b803a805b007c01c800714c6278c22e881b005a009c5158189007a04d415c83d3022e006c10b8545038900f601e803914c6278c22e881b078a054c01f83d10cda058a01fc189007211740038a6313c6206c1e28153005a28ac013803d0aca079c01f82170a0e016424f8b4900a1016600f8189007211740038a6313c6206c1e28153005a28ac013803d0aca079c01f812509d60d245c184110852085c2a281c5074e19b41b6831d027a01dc0ad805a807f085c00a803f081a127c2ad8051830603e201fc0b1067e148c23b403d803e00e453189e3005a009c5678a570077085c15b80e4805b298c1e2803908ba206c0a989e3091200b453189c9078a00e422e881b02a600e422e881b000e062400a82f50a9e0fb401f82ce805b298c4e483c50072117440d815313c6062400f8015007604040f38083020a04041e28051002a14cc01683ff047202ec1c6812b02e100ee5318189003e042c00a80e5011200b617a8216803f00cc00f802b08ba298c4f1881b078a01d40a9402b804e089200fc027003e00541184027802a0bd200fc01505ea278c531803308ba206c0c48015042e007c039806107c206ac515820b020d007e4f1834b0066117440d8acb14c62ac400f8683004e14440af402782e205440ab401f831200542a78a2b059e007c08880f1099611bc275401f82e207540cd8aff02d2055a00ac001003e089425a802b002a1174268813f072e009c53185110a4e046a013c01d002b007c10b8027002a126c1c54015803e08940008015027e0e5c04880d5035212d40158215042e01c4013805900c6149c08d8545073200f40e284b30c8e06ca00ac01f042e08940008071004e116c2a784c9002a0f041898078802b007c112845b0076000425a802b00e205c400a819f0126094c08d81951112149c0168396802b007c10b80270a9e132400a8001044a02442b682fd022a079200fc08d093a083c045849b09c60b7c00080270a8e053422b801e829b087c0dc401f8116002c0d481e901aa007a046c22908ae000401881a900e202d404b8b9080e301c404682290f7e009c10f815c811b01c422b809b03a2000203bc15900ed007e22b849d011a136c00f4071844a01c422d809b01520ec40a8814d01ce01cc0d440a983320892038c09b042e009c2a784c9001614d429b8225034a01c422882f1035101c60df82170bf2009c2a784c90016069411281d303ae02a41eb8193042e022400a800b034a039c038812109d608ec21b41d78a6a14dc013845d14c60cdc26884a3059e07541788073169d074e00e8b20837f06fc04c41d180e6144a0dfc0d50f662e44013815d8a8e141203bc15b02ba096a01ec2930981009e013809a8077227c01e8964805725a401e88a2804f009c015854d037e000403b809901ba085c1ce83eb00e601c401d8121093205b20dfc02b033312d40004077880e10240158a63004e0e7404d8199096a01dc1ac419981360e74531835700ef0cf41cf402b8a9a0892013c407081200ac2a68027000201dc0cac36b0e1d009e2a68026805700ac2a68187004d00ae0b8854d004e15342a5811b09d208944418253012600040f9802a805b0a3414b887f005a214a0c9c0e30001023e38a8029011d053e4d08925050225ea07ac20d045101f623f848500fa03d207fc193032a06644b440518682014407f413785ba2e140df401983ba0064158852d1031015600e83f680770f5c25184b506ad00d611982ee804b0d6c04d400181360094112814f026e032c2288001042e039c24481a9006a08f404e8089099203b402a856101ae00ec29f80b902420d64532828501fa00a42c8414f8002053c1d8814f004a0894251800101ce12240a8414f804a089400e89e2804b026c012813787620002050c47d013500962718025045202840658a6313c6128c268835d07ae271c00080e701da02e409040a1803a032a012c4e30002139c0e9400182e2025409b8217046a053c00080a1038613a402081d1004906ce09e8098826f05c427381c28143070c0eb84e7000101361d5809a80830134273800109c2085c09b818702e2053c0ed81b312d225b4247843d0082028419541b38082034c45188a7087a123c59980a1836616f42a886190142))) (q (q (ReplayFast.packedGroup 6 0xec027800701ea062c0fd83b900460f6c04182dc807700bc027800701ea062c0fd83b9004606f41e983d916e5008e0118037800e138c1124023804600ec01b802f009e001c07a84eb00a6009c04180d7059611dc02c403b8076008c0498063005e013c00380f5006601041da8049003e0b7c1148083041606bc1cd4049876a00cc207802f009e001c07a822905be0d94105842700ce07e4234804903f60e6c27784f70559019e0178065892213aa020c033081e00bc027800701ea08a4563833b031a082c27582670106019c1c0837b0136109c00d81430081018e017800700c500ee0498007007600bc031c229047200f201dc02f000e08941148239007602d40748100804700bc003802d00de008a016c033045208d401e4023805a018c0c5802f009e001c07a8093036e07ec032800701ea062c0db81fb077206d401782250452082c11a803d03da008c0798abf00e209cc152407181aa043c15440238516063c011813a807701cc01d402d80c6001c049802d00df08cc114402d805e001c038806f006600b2037c1b5000e01ba016c229046a00b401d406f8316047c03b806e80e302f4105824c80df062c1c982350451019600384f909e2053c15282a103de258c4cf899b03022492031c18b005e013c00380f505c6024c0db800900b30b2c298404f88aa2d2a01ac18d006900e60e38228805f001c010c4e7044900461128007809e001c152802f004216fc22e801100b2279401c897704ca028a02cc2a5002206f402c808f032e0a92027c007005e057c22e8007054600bc037800700e616fa020c3db07fa157c060402f805e013400385bf00f2001c2df80b5005e010404280f880831244017403983ea079c0de8040805f00bc00385bf016a008404782a5037a140c04a82c500f200e402781e70081013e4c589c9026900e608c806501d6034a017c0070b7e02d4010808f054a06f415e80590a0604e44e488fe804301c40104029858e095c4ac40078116030c0c480630072298c086802f0042066c08c80d5000e04d414681d505f20fac01480d6800f024c0038ab1159604bc02780fe8187066c0498095058e05942d480a28117066c04580630042066c04980d701a6032405c82ff09aa11341c18471018613aa055c0c901460bfc05540c982420032031c06302f2066c023408b80fe024a031c0e10116032422e80390336035400381890a3201541c483c306ce0da403184b9022e0a4c0768a45035d03860cd80390a3201340708085810a085a070c04d01c2066c01c8519019203e405083c301aa1174003818907fa085c01e8367047207642198a4481c3066c01c8519009a0f7206dcb5d072103261f4837d0702101420480c9042e070c56384eb047a1072064c45d0312034410b803d047a035c11c8561082e0b2a058c2c10161030e11a81f10079030627a822c802300440bb40b1802205d2053c01102c1027e0088306813300443894095802203ba044c0110e2d00962748024810b08f401e4071809a026c03883dd148901c6042807900e1021600882a5009a026c112807102a200f40398683016a05dc0ab4071809a026c05885bf044901be04b88fc80c7018c037406587ae048c046404f9622013c032808c80df019400d40458842109400b402f823200bc59f813102120304072402f823216840318065023e055400d81bb0a2a0112014c11913f50046008802901f5004601480fd002200bc0b2806f010a036a037c02f02ca00a41e2808f14a20214053402f805e046405a89c6805f00a407080db0ac60bfc26a802f011e158428185210146081c132897f065e2a9c1124011805203f40448165002200a407080930576028c06d826505fe13540178147040e25da008c093001a00a40948099018e024c0088001025e1062008c4d505fe031c08c809300de04bc0088071017e0252038c443034201c2008c0110a2a01c2037c10d0232103c1da8135013e00443238b1101fe0924037846900ea08340c783c6813f2b440d080c1098e110a04cc3c501ad022601480a3010a142c05340858146158c04784030a5e283c0a085ab0406193c31b821680ff025c0064071826e06b2036c4570a2500ae0cd802a80a301cc073404b81322e442aa81ce808f024c006c047001a2e44271822e801b0034404804b11da0724479400d801a012c5b8400d801a2e72022c103022e04ca006c047099a12d401881bd08a201c403681cf008a0ca4044851502fe003406883f91732030a025c04703e223cc02581bd01ca08d404f807f01c5012e0238051009607c4042404b808e06f40254051808e0144272822a80a306f4023823508da1eec0288085840a0372023c8f30322021408381050192115c0238b91046a04fc0724047837a089c02340c9820a085c43188f3046e08d427588b10192034a082c10511e501fe146807f16b5041e042828d037a06c203fc425084201fa082c8ed0396241a080c4e705a9021604288f281c720240ef88fc813f08fc04f408591fa07844834047813e08fc458809f11e603940f8890703c223f4023824103162e4411482170062021442e80c909ce038a042c0851216086c2a8805d033a037a04fc09f014503e602684eb02fa032a02ac3dd00aa124201ac2cb006903b604183da818b034c06540c3818a030a075c0c50279025e062809681d3) (ReplayFast.packedGroup 5 0x4c17f8167029605b400480bd017e0b7c006812f0036066c0c2850901ea01f414e401b8052001a006c2ff05be135409a82cd001a00941ea805b0a61003617f82df09aa032c04e80a10a61002605e82ff05be135421180450002068c159820f042e07a40364007800e034c004806b01cd0026069800d05be002405980b70036007c00380d114ae0262006c0b90013001c0068093000e034c03980dc800f001c0048000800f001c26f801c800f00240038021004e014c26d807a80430084003c00700120312013c01301950076009801c802f0b7c00b401d801200040698079014201d404e84e3007a007405281a5001202cc05b80b90036048400b822504d6015c25c83fb01b5007605182a5003200461528563002100661f88094802302bc04a4009803a002401380d6801301cc0588009072e04bc06f400980e602c405d801d005a004410b823704760894066802f00120062017c12f02fd004600882170476024411282df156212d410580d100c2006c4dd838d02f605a44ad8991131a027c449402d8022007405d80cd09d62ac40f8824f00ba031c056817b008601a200ec0bb019a00b401f84d505be048417f844d015a00740f481ed00bd00b6068809301be02ac07d401d89aa0934127820d036e00d42128576803324dc461895b131e055c56440118022035c26a802d009a0194026801d005a032c0188019025e02d4049802f010d00c6026801d005a032c00c80b5008d00660178019012e23ca017c04d003a00b4065801904a6024c05a8097009500b6018807901be00c4017812f005900be27181a5005e137c00880d705fe028403a80d900b21294000820c8063006403c8029812600a404a402f803203ac016c00d00f2024a008c015009a026c0084019819e0062011c0310035007e064812100a2024a00cc01f003200040118073008d008e00080d10241006600f801900e6000200cc0b90032007c00a80d709aa111417f844d09d6245424e81a700aa088200fc4910021006627180a9002300441c34013805e001c0118037002600cc01684d2802700bc01b8023037a013c00380f5007610ac00f847508e6010406a80130032037c5c18038802703540178037009e008c0de803b0856001c07a801f008211cc23a83db0452001c009811701e203dc04081488083001c1dd80130451007e017800709a60104275801f085e013c0d7401f8136007a020c05b08ed00ee0178037004606f4027800701ea00ec3dc84d30382010406f812701da0b7c1334041809e051c06f812d16da0b7c0fd403b805e00dc2758023037a009c020803b081a035a020c3d50f76023201dc02f006e)) (q (ReplayFast.packedGroup 2 0xe29f80d70003029c00080110145000617f800705be1354004800507ae0f6408c811d0ac201fc04b85390a76024c0b5800300162a8c000400985fe13541fd81450286158429085230003005c16f80010566003c011400585be0bfc0a5800502da02f4004800d00020acc05a8512800b0424002400d89aa) (ReplayFast.packedGroup 1 0x12a000c04780010112005400380a300320ba452d82a50cc217dc187802b0125)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16169 : (runProg 6 (evenMask 217) (s16169,get4 s16169 0) p16169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h27 h30 h44 h60 h64 h70 h78 h87 h88 h91 h93 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u41 := (R u44 (R u43 Z2210 43) 44)
  have u47 := (R u44 (R u43 Z2211 43) 44)
  have u35 := (R u44 (R u43 Z2212 43) 44)
  have u59 := (R u44 (R u43 Z2213 43) 44)
  have u11 := (R u44 (R u43 Z2214 43) 44)
  have u108 := (R u44 Z2242 44)
  have u42 := (R u60 (R u44 (R u43 Z2245 43) 44) 60)
  have u48 := (R u60 (R u44 (R u43 Z2248 43) 44) 60)
  have u36 := (R u60 (R u44 (R u43 Z2250 43) 44) 60)
  have u12 := (R u60 (R u44 (R u43 Z2252 43) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s16169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6744,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u88 88),(R u45 Z2338 45),Z3637⟩,⟨⟨(R u1 Z195 1),(R (R Z6972 u70 70) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1316,Z2664,(R (R Z4572 u48 48) u112 112)⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R (R Z7362 u16 16) u30 30) u94 94),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R (R Z1621 u91 91) u93 93),(R u60 Z2957 60),(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7728,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1986,Z3353,(R (R Z5781 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6801,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1108,(R u113 Z2506 113),Z3774⟩,⟨⟨Z271,(R (R (R Z7003 u30 30) u70 70) u94 94),Z271,Z271⟩,(R Z1355 u94 94),(R u113 Z2725 113),Z4789⟩,⟨⟨Z592,(R (R Z7444 u30 30) u94 94),Z592,Z592⟩,(R u113 (R u65 Z1714 65) 113),(R u107 Z3037 107),(R (R Z5262 u42 42) u93 93)⟩,⟨⟨Z926,(R (R Z7774 u30 30) u94 94),Z926,Z926⟩,(R (R Z2072 u36 36) u56 56),Z3451,(R (R (R Z6066 u30 30) u70 70) u94 94)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6854 u30 30) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 Z1192 87),(R u49 Z2525 49),Z3854⟩,⟨⟨(R u87 Z346 87),(R (R Z7128 u30 30) u94 94),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u60 (R u27 Z1420 27) 60),Z2780,(R (R (R Z4889 u42 42) u48 48) u112 112)⟩,⟨⟨(R u45 Z634 45),Z7553,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u107 Z1819 107),(R (R Z3181 u30 30) u64 64),(R Z5376 u42 42)⟩,⟨Z991,(R Z2202 u108 108),Z3505,Z6318⟩⟩,⟨⟨⟨Z174,(R (R Z6922 u16 16) u70 70),Z174,Z174⟩,(R Z1227 u56 56),(R u49 Z2576 49),Z3886⟩,⟨⟨Z388,(R (R Z7261 u30 30) u94 94),Z388,Z388⟩,(R Z1490 u30 30),(R u128 (R u120 Z2874 120) 128),(R (R (R Z5016 u12 12) u48 48) u112 112)⟩,⟨⟨Z758,(R Z7650 u88 88),Z758,Z758⟩,(R u45 Z1892 45),Z3263,(R (R Z5646 u48 48) u112 112)⟩,⟨Z1007,(R u45 Z2311 45),Z3572,(R (R Z6572 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1067,(R u109 Z2363 109),Z3689⟩,⟨⟨(R u65 Z232 65),(R (R Z6978 u70 70) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1323,(R u120 Z2673 120),(R (R (R Z4676 u42 42) u48 48) u112 112)⟩,⟨⟨Z499,(R (R (R Z7366 u16 16) u30 30) u94 94),Z499,Z499⟩,(R (R Z1647 u30 30) u64 64),Z2979,(R Z5155 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7737 u30 30) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1993 u70 70),Z3375,(R (R (R Z5823 u42 42) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1142 u70 70) u88 88) u94 94),(R u113 Z2511 113),Z3800⟩,⟨⟨Z309,(R (R (R Z7007 u30 30) u70 70) u94 94),Z309,Z309⟩,(R Z1359 u94 94),Z2754,(R (R Z4808 u48 48) u112 112)⟩,⟨⟨Z602,(R (R Z7457 u30 30) u94 94),Z602,Z602⟩,(R (R Z1755 u36 36) u42 42),(R (R u60 (R Z3074 u59 59) 60) u64 64),Z5276⟩,⟨⟨Z932,(R (R Z7791 u30 30) u94 94),Z932,Z932⟩,(R u120 Z2085 120),Z3460,(R (R Z6134 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6891 u70 70),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u87 Z1196 87) u88 88),(R u49 Z2529 49),Z3866⟩,⟨⟨Z356,(R (R Z7139 u30 30) u94 94),Z356,Z356⟩,Z1450,(R (R Z2810 u23 23) u56 56),(R (R (R Z4915 u12 12) u42 42) u78 78)⟩,⟨⟨Z689,(R (R Z7599 u30 30) u94 94),Z689,Z689⟩,Z1864,(R u128 Z3195 128),(R (R Z5438 u48 48) u112 112)⟩,⟨Z995,Z2206,Z3521,(R (R Z6366 u30 30) u94 94)⟩⟩,⟨⟨⟨Z178,(R Z6933 u70 70),Z178,Z178⟩,Z1279,(R u113 Z2603 113),(R (R (R Z4101 u12 12) u48 48) u112 112)⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R (R Z7298 u16 16) u30 30) u94 94),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,Z1576,(R u128 (R u120 Z2883 120) 128),(R (R (R (R Z5042 u12 12) u42 42) u48 48) u112 112)⟩,⟨⟨Z774,(R (R (R Z7655 u30 30) u88 88) u94 94),Z774,Z774⟩,(R u109 Z1925 109),(R u128 (R u120 Z3305 120) 128),(R (R (R (R Z5720 u36 36) u48 48) u93 93) u112 112)⟩,⟨Z1018,(R u109 Z2316 109),Z3589,(R (R Z6586 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6779,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1095,(R u49 Z2490 49),Z3696⟩,⟨⟨Z249,(R (R (R Z6992 u30 30) u70 70) u94 94),Z249,Z249⟩,Z1341,(R u49 Z2688 49),(R (R (R Z4746 u12 12) u48 48) u112 112)⟩,⟨⟨(R Z506 u78 78),(R (R Z7402 u30 30) u94 94),(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2991,(R (R (R Z5167 u48 48) u78 78) u112 112)⟩,⟨⟨Z883,Z7744,Z883,Z883⟩,Z2012,Z3385,(R (R (R Z5855 u42 42) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6839 u30 30) u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1147 u70 70) u88 88) u94 94),(R u113 Z2515 113),Z3817⟩,⟨⟨Z328,(R (R (R Z7059 u16 16) u30 30) u94 94),Z328,Z328⟩,(R u27 Z1371 27),(R u120 Z2763 120),(R Z4858 u93 93)⟩,⟨⟨(R Z613 u108 108),(R Z7507 u88 88),(R Z613 u108 108),(R Z613 u108 108)⟩,Z1772,(R u45 Z3121 45),(R (R Z5305 u48 48) u112 112)⟩,⟨(R u27 Z945 27),(R u120 Z2094 120),Z3488,Z6202⟩⟩,⟨⟨⟨Z139,(R Z6897 u70 70),Z139,Z139⟩,Z1212,(R u113 Z2552 113),Z3875⟩,⟨⟨Z363,(R (R Z7193 u30 30) u94 94),Z363,Z363⟩,(R (R Z1461 u91 91) u124 124),(R u120 (R u87 Z2817 87) 120),(R Z4942 u12 12)⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),(R (R Z7603 u30 30) u94 94),(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,Z1876,Z3211,(R (R (R Z5494 u42 42) u48 48) u112 112)⟩,⟨Z999,(R u107 Z2235 107),Z3545,(R (R Z6416 u30 30) u94 94)⟩⟩,⟨⟨⟨Z185,(R (R Z6947 u70 70) u88 88),Z185,Z185⟩,(R Z1304 u91 91),(R u113 Z2614 113),(R (R Z4236 u48 48) u112 112)⟩,⟨⟨(R u65 Z434 65),(R (R Z7333 u16 16) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1584 27),(R u113 Z2924 113),(R Z5072 u78 78)⟩,⟨⟨Z809,(R Z7669 u88 88),Z809,Z809⟩,Z1955,Z3321,(R (R Z5741 u42 42) u93 93)⟩,⟨Z1025,(R u109 Z2322 109),Z3614,(R (R Z6715 u16 16) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6788,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1101,(R u49 Z2495 49),Z3756⟩,⟨⟨Z267,(R Z6997 u70 70),Z267,Z267⟩,Z1348,(R u113 Z2712 113),(R Z4773 u93 93)⟩,⟨⟨(R u107 Z545 107),(R Z7424 u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u128 Z1670 128),(R Z2995 u124 124),(R (R Z5203 u48 48) u112 112)⟩,⟨⟨Z908,Z7764,Z908,Z908⟩,Z2047,Z3415,(R (R Z5994 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6850 u30 30) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u87 Z1188 87),(R u113 Z2521 113),Z3824⟩,⟨⟨(R u87 Z334 87),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u27 Z1414 27),(R u120 Z2773 120),(R Z4868 u36 36)⟩,⟨⟨(R Z617 u108 108),Z7526,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1781,(R u109 Z3143 109),(R Z5363 u93 93)⟩,⟨(R u87 Z981 87),(R u109 (R u107 Z2140 107) 109),Z3496,Z6296⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z6908 u30 30) u70 70) u94 94),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,(R Z1222 u23 23),(R u113 Z2556 113),Z3881⟩,⟨⟨Z372,Z7244,Z372,Z372⟩,Z1477,(R u87 Z2833 87),(R Z4981 u12 12)⟩,⟨⟨Z751,(R (R (R Z7643 u30 30) u88 88) u94 94),Z751,Z751⟩,(R Z1885 u108 108),(R u128 Z3241 128),(R (R Z5612 u48 48) u112 112)⟩,⟨Z1003,(R u107 Z2240 107),Z3551,(R (R Z6498 u30 30) u94 94)⟩⟩,⟨⟨⟨Z189,(R (R Z6959 u70 70) u88 88),Z189,Z189⟩,Z1309,Z2628,(R (R Z4450 u48 48) u112 112)⟩,⟨⟨(R u65 Z449 65),(R (R Z7338 u16 16) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u87 Z1606 87),(R u113 Z2937 113),(R (R Z5096 u42 42) u78 78)⟩,⟨⟨(R (R Z825 u78 78) u112 112),Z7693,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,Z1970,Z3326,(R (R (R Z5756 u36 36) u48 48) u112 112)⟩,⟨Z1035,(R u109 Z2326 109),Z3620,(R Z6727 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6764 u16 16),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1042,(R u45 Z2339 45),Z3639⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z6973 u30 30) u70 70) u88 88) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1317,(R u120 Z2666 120),(R (R (R Z4604 u36 36) u48 48) u112 112)⟩,⟨⟨Z488,(R (R (R Z7363 u16 16) u30 30) u94 94),Z488,Z488⟩,Z1625,(R u60 Z2959 60),(R (R Z5147 u78 78) u93 93)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7733 u30 30) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1990,Z3357,(R (R Z5782 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6802,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1111,(R u113 Z2507 113),Z3793⟩,⟨⟨Z272,(R (R (R Z7004 u30 30) u70 70) u94 94),Z272,Z272⟩,(R Z1356 u94 94),(R u113 Z2726 113),(R Z4790 u36 36)⟩,⟨⟨Z596,Z7448,Z596,Z596⟩,(R u113 (R u65 Z1720 65) 113),(R u107 Z3042 107),(R (R (R Z5263 u48 48) u93 93) u112 112)⟩,⟨⟨Z927,(R (R Z7778 u30 30) u94 94),Z927,Z927⟩,(R (R Z2073 u48 48) u56 56),Z3452,(R (R (R Z6068 u30 30) u70 70) u94 94)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6865,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z1193 87),(R u49 Z2526 49),Z3859⟩,⟨⟨Z348,Z7129,Z348,Z348⟩,(R u60 (R u27 Z1422 27) 60),Z2785,(R (R Z4896 u48 48) u112 112)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u107 Z1828 107),(R (R Z3182 u30 30) u64 64),(R (R Z5377 u48 48) u112 112)⟩,⟨Z992,(R Z2203 u108 108),Z3506,Z6330⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z6923 u16 16) u30 30) u70 70) u94 94),Z175,Z175⟩,Z1254,(R u49 Z2579 49),(R (R Z4030 u48 48) u112 112)⟩,⟨⟨Z397,(R (R Z7263 u30 30) u94 94),Z397,Z397⟩,Z1572,(R u128 (R u120 Z2877 120) 128),(R Z5019 u12 12)⟩,⟨⟨Z762,(R (R (R Z7652 u30 30) u88 88) u94 94),Z762,Z762⟩,Z1913,(R u128 (R u120 Z3292 120) 128),(R (R (R Z5712 u48 48) u93 93) u112 112)⟩,⟨Z1008,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3574,(R (R Z6574 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6771 u16 16),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1071 87),(R u109 (R u107 Z2419 107) 109),Z3690⟩,⟨⟨(R u65 Z237 65),(R Z6982 u70 70),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1327,(R Z2678 u124 124),(R (R Z4704 u48 48) u112 112)⟩,⟨⟨Z500,(R (R (R Z7367 u16 16) u30 30) u94 94),Z500,Z500⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2982,(R Z5156 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7739 u30 30) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1994 u70 70),Z3378,(R (R Z5830 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6821 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1143 u88 88) u94 94),(R u113 Z2512 113),Z3810⟩,⟨⟨(R Z321 u23 23),(R Z7023 u70 70),(R Z321 u23 23),(R Z321 u23 23)⟩,(R u27 Z1361 27),(R Z2755 u56 56),(R (R Z4833 u48 48) u112 112)⟩,⟨⟨Z603,(R (R Z7459 u30 30) u94 94),Z603,Z603⟩,(R Z1756 u42 42),Z3105,(R (R Z5287 u48 48) u112 112)⟩,⟨⟨Z933,(R (R Z7792 u30 30) u94 94),Z933,Z933⟩,(R u120 Z2087 120),Z3462,Z6174⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6892 u30 30) u70 70) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u87 Z1197 87) u88 88),(R u49 Z2530 49),Z3868⟩,⟨⟨Z357,(R (R Z7141 u30 30) u94 94),Z357,Z357⟩,Z1451,(R (R Z2811 u23 23) u56 56),(R (R (R (R Z4916 u12 12) u48 48) u78 78) u112 112)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7600 u30 30) u94 94),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1867,(R u128 Z3196 128),(R (R (R Z5459 u48 48) u93 93) u112 112)⟩,⟨Z996,(R u107 Z2232 107),Z3522,Z6382⟩⟩,⟨⟨⟨Z180,(R (R Z6934 u70 70) u88 88),Z180,Z180⟩,Z1290,(R u113 Z2604 113),(R (R (R Z4103 u12 12) u48 48) u112 112)⟩,⟨⟨(R Z404 u88 88),(R Z7302 u16 16),(R Z404 u88 88),(R Z404 u88 88)⟩,(R u27 Z1578 27),(R u120 (R Z2889 u88 88) 120),(R (R (R Z5049 u12 12) u48 48) u112 112)⟩,⟨⟨Z775,(R (R (R Z7656 u30 30) u88 88) u94 94),Z775,Z775⟩,(R u109 Z1931 109),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R (R (R Z5727 u48 48) u93 93) u112 112)⟩,⟨Z1019,(R u109 Z2317 109),Z3591,(R (R Z6588 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6781 u88 88),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1096,(R u49 Z2491 49),Z3733⟩,⟨⟨Z261,(R Z6993 u70 70),Z261,Z261⟩,Z1342,(R u49 Z2694 49),(R Z4752 u78 78)⟩,⟨⟨(R Z507 u78 78),Z7406,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1657,Z2992,(R (R (R (R Z5178 u42 42) u48 48) u78 78) u112 112)⟩,⟨⟨Z904,Z7748,Z904,Z904⟩,(R (R Z2018 u35 35) u47 47),Z3388,(R (R (R Z5856 u42 42) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6843,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u87 Z1185 87),(R u113 Z2516 113),Z3818⟩,⟨⟨(R u87 Z329 87),(R Z7062 u16 16),(R u87 Z329 87),(R u87 Z329 87)⟩,(R (R u27 (R Z1383 u11 11) 27) u59 59),(R u120 Z2764 120),Z4860⟩,⟨⟨(R Z614 u108 108),(R Z7508 u88 88),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1774,(R u109 Z3134 109),(R (R Z5306 u48 48) u112 112)⟩,⟨(R Z959 u23 23),(R Z2097 u112 112),Z3489,(R (R (R Z6258 u16 16) u30 30) u94 94)⟩⟩,⟨⟨⟨Z141,(R (R Z6905 u70 70) u88 88),Z141,Z141⟩,Z1213,(R u113 Z2553 113),Z3878⟩,⟨⟨Z365,(R Z7227 u88 88),Z365,Z365⟩,(R (R Z1462 u91 91) u124 124),(R u120 (R u87 Z2820 87) 120),(R (R (R Z4947 u12 12) u48 48) u112 112)⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),(R Z7633 u88 88),(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,Z1879,(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R Z5501 u48 48) u112 112)⟩,⟨Z1000,(R u107 Z2237 107),Z3546,(R (R (R Z6458 u30 30) u88 88) u94 94)⟩⟩,⟨⟨⟨Z186,(R (R (R Z6950 u30 30) u70 70) u94 94),Z186,Z186⟩,(R Z1305 u93 93),(R u113 Z2616 113),(R Z4291 u42 42)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1585 27),(R u113 Z2928 113),(R (R Z5077 u78 78) u93 93)⟩,⟨⟨Z811,(R Z7674 u88 88),Z811,Z811⟩,Z1956,Z3322,(R (R Z5742 u42 42) u93 93)⟩,⟨Z1029,(R u109 Z2323 109),Z3615,(R (R Z6719 u70 70) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6794 u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1102,(R u49 Z2499 49),Z3763⟩,⟨⟨Z268,(R Z6999 u70 70),Z268,Z268⟩,Z1349,(R u113 Z2713 113),Z4774⟩,⟨⟨(R u107 Z547 107),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1672 u88 88) u94 94),(R Z2996 u124 124),(R (R Z5217 u48 48) u112 112)⟩,⟨⟨Z920,(R (R Z7771 u30 30) u94 94),Z920,Z920⟩,Z2048,Z3417,(R Z6046 u70 70)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z6851 u30 30) u94 94),(R Z87 u70 70),(R Z87 u70 70)⟩,(R u87 Z1189 87),Z2522,Z3825⟩,⟨⟨(R u87 Z336 87),(R Z7110 u88 88),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u27 Z1415 27),(R u120 Z2774 120),(R (R (R Z4871 u36 36) u48 48) u112 112)⟩,⟨⟨Z618,(R (R Z7534 u30 30) u94 94),Z618,Z618⟩,Z1782,(R u109 Z3145 109),(R (R (R Z5368 u48 48) u93 93) u112 112)⟩,⟨(R Z986 u91 91),(R u109 (R u107 Z2141 107) 109),Z3498,(R Z6304 u88 88)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z6915 u70 70),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,(R (R Z1223 u23 23) u56 56),(R u113 Z2557 113),Z3882⟩,⟨⟨(R Z377 u16 16),(R (R Z7248 u30 30) u94 94),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1483,(R u128 (R u120 Z2868 120) 128),(R (R (R Z4986 u12 12) u48 48) u112 112)⟩,⟨⟨Z752,(R Z7644 u88 88),Z752,Z752⟩,(R Z1887 u108 108),(R u128 Z3242 128),Z5615⟩,⟨Z1004,(R (R u107 Z2241 107) u108 108),Z3553,(R (R Z6534 u30 30) u94 94)⟩⟩,⟨⟨⟨Z190,(R (R (R Z6962 u30 30) u70 70) u94 94),Z190,Z190⟩,Z1310,(R (R Z2651 u36 36) u56 56),(R (R (R Z4534 u48 48) u93 93) u112 112)⟩,⟨⟨Z455,(R (R (R Z7344 u16 16) u30 30) u94 94),Z455,Z455⟩,(R u87 Z1607 87),Z2942,(R (R (R Z5097 u48 48) u78 78) u112 112)⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z7697 u30 30) u94 94),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,Z1975,Z3328,(R (R Z5763 u48 48) u112 112)⟩,⟨(R Z1036 u88 88),(R u109 Z2327 109),Z3632,(R Z6732 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6767 u16 16) u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1063 u23 23),(R u109 Z2360 109),Z3661⟩,⟨⟨(R u1 Z206 1),(R (R Z6974 u70 70) u88 88),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1321,(R u120 Z2667 120),(R (R Z4632 u48 48) u112 112)⟩,⟨⟨Z489,(R (R (R Z7364 u16 16) u30 30) u94 94),Z489,Z489⟩,Z1630,(R Z2971 u42 42),(R Z5149 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7734 u30 30) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1991 u70 70),Z3359,(R (R (R Z5809 u36 36) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6809 u30 30) u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1114,(R u113 Z2508 113),Z3794⟩,⟨⟨Z273,(R (R (R Z7005 u30 30) u70 70) u94 94),Z273,Z273⟩,Z1357,Z2731,Z4791⟩,⟨⟨Z597,(R (R Z7453 u30 30) u94 94),Z597,Z597⟩,(R u113 (R u65 Z1723 65) 113),(R (R Z3047 u91 91) u124 124),(R Z5267 u93 93)⟩,⟨⟨Z930,(R (R Z7783 u30 30) u94 94),Z930,Z930⟩,(R u120 Z2078 120),Z3456,Z6110⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6878,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z1194 87),(R u49 Z2527 49),Z3860⟩,⟨⟨Z353,Z7131,Z353,Z353⟩,(R u60 Z1426 60),Z2787,(R (R Z4897 u48 48) u112 112)⟩,⟨⟨(R u109 Z659 109),(R (R Z7597 u30 30) u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z1830 107),(R u128 Z3185 128),(R (R (R Z5403 u42 42) u48 48) u112 112)⟩,⟨Z993,(R Z2204 u108 108),Z3517,Z6332⟩⟩,⟨⟨⟨Z176,(R (R Z6924 u16 16) u70 70),Z176,Z176⟩,(R u27 Z1255 27),(R u49 Z2588 49),(R (R Z4031 u48 48) u112 112)⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z7288,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,(R u27 Z1573 27),(R u120 Z2878 120),(R (R (R Z5031 u12 12) u48 48) u112 112)⟩,⟨⟨Z772,(R (R (R Z7653 u30 30) u88 88) u94 94),Z772,Z772⟩,(R u109 Z1918 109),(R u128 Z3294 128),(R Z5715 u93 93)⟩,⟨Z1009,(R u109 Z2314 109),Z3575,(R (R Z6578 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6773 u16 16),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1072 87),(R u109 (R u107 Z2420 107) 109),Z3691⟩,⟨⟨(R u65 Z239 65),(R (R (R Z6983 u30 30) u70 70) u94 94),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1335,Z2681,(R (R Z4706 u48 48) u112 112)⟩,⟨⟨Z501,(R Z7399 u88 88),Z501,Z501⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2989,(R (R (R (R Z5160 u36 36) u48 48) u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7741,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1995 u70 70),Z3382,(R (R Z5831 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6824 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1144 u70 70) u88 88),(R u113 Z2513 113),Z3811⟩,⟨⟨(R Z323 u23 23),(R Z7031 u70 70),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u27 Z1362 27),(R Z2756 u56 56),(R Z4849 u93 93)⟩,⟨⟨Z605,(R Z7502 u88 88),Z605,Z605⟩,Z1768,(R u45 Z3108 45),(R (R Z5293 u48 48) u112 112)⟩,⟨⟨Z934,Z7827,Z934,Z934⟩,Z2088,Z3463,Z6178⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6893 u70 70),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u87 Z1198 87) u88 88),(R u113 Z2549 113),Z3873⟩,⟨⟨Z359,Z7154,Z359,Z359⟩,Z1453,(R (R Z2812 u23 23) u56 56),(R (R Z4920 u12 12) u78 78)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z7601 u30 30) u94 94),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1873,(R u128 Z3198 128),(R (R Z5468 u48 48) u112 112)⟩,⟨Z997,(R u107 Z2233 107),Z3524,Z6384⟩⟩,⟨⟨⟨Z182,(R (R (R Z6937 u30 30) u70 70) u94 94),Z182,Z182⟩,(R (R Z1301 u91 91) u93 93),(R u113 Z2605 113),(R (R (R Z4104 u12 12) u48 48) u112 112)⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R (R Z7311 u16 16) u30 30) u94 94),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,(R u27 Z1579 27),(R u49 Z2902 49),(R (R (R Z5050 u12 12) u48 48) u112 112)⟩,⟨⟨Z776,(R (R (R Z7657 u30 30) u88 88) u94 94),Z776,Z776⟩,Z1939,Z3317,(R (R (R Z5733 u48 48) u93 93) u112 112)⟩,⟨Z1023,(R u109 Z2320 109),Z3595,(R (R Z6590 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6783,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1098,(R u49 Z2492 49),Z3739⟩,⟨⟨Z262,(R Z6994 u70 70),Z262,Z262⟩,Z1343,(R u49 Z2700 49),(R Z4758 u78 78)⟩,⟨⟨(R Z510 u78 78),(R (R Z7414 u30 30) u94 94),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u128 Z1658 128),(R Z2993 u124 124),(R (R (R Z5185 u48 48) u78 78) u112 112)⟩,⟨⟨Z905,Z7750,Z905,Z905⟩,Z2043,Z3390,(R Z5862 u42 42)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6848 u30 30) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u87 Z1186 87),(R u113 Z2518 113),Z3821⟩,⟨⟨Z331,Z7091,Z331,Z331⟩,(R (R u27 (R Z1385 u11 11) 27) u59 59),Z2770,(R (R Z4863 u48 48) u112 112)⟩,⟨⟨(R Z615 u108 108),(R (R Z7522 u30 30) u94 94),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1778,(R u109 Z3137 109),(R (R Z5322 u48 48) u112 112)⟩,⟨(R u87 Z968 87),(R u109 (R u107 Z2129 107) 109),Z3491,(R (R (R Z6260 u16 16) u30 30) u94 94)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6906 u70 70),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1215,(R u113 Z2554 113),Z3879⟩,⟨⟨Z366,(R Z7228 u88 88),Z366,Z366⟩,(R (R Z1463 u91 91) u124 124),(R u120 (R u87 Z2822 87) 120),(R (R Z4960 u12 12) u42 42)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R (R Z7634 u30 30) u88 88) u94 94),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1882,(R (R Z3237 u47 47) u59 59),(R (R Z5502 u48 48) u112 112)⟩,⟨Z1001,(R u107 Z2238 107),Z3547,(R (R (R Z6460 u30 30) u88 88) u94 94)⟩⟩,⟨⟨⟨Z187,(R Z6952 u70 70),Z187,Z187⟩,(R (R Z1306 u91 91) u93 93),(R u113 Z2617 113),(R (R Z4296 u48 48) u112 112)⟩,⟨⟨(R u65 Z440 65),(R (R Z7335 u16 16) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1588,(R u113 Z2930 113),(R Z5078 u78 78)⟩,⟨⟨Z820,(R Z7682 u88 88),Z820,Z820⟩,Z1959,Z3324,(R (R (R Z5745 u48 48) u93 93) u112 112)⟩,⟨Z1030,(R u109 Z2324 109),Z3617,(R (R (R Z6722 u30 30) u70 70) u94 94)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6796,Z35,Z35⟩,Z1105,(R u49 Z2502 49),Z3769⟩,⟨⟨Z269,(R (R (R Z7001 u30 30) u70 70) u94 94),Z269,Z269⟩,Z1353,(R u113 Z2714 113),(R (R Z4779 u48 48) u112 112)⟩,⟨⟨(R u107 Z551 107),(R Z7429 u88 88),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u49 (R u1 Z1688 1) 49),Z2997,(R (R Z5242 u48 48) u112 112)⟩,⟨⟨Z923,(R (R Z7772 u30 30) u94 94),Z923,Z923⟩,Z2049,Z3418,(R Z6058 u70 70)⟩⟩,⟨⟨⟨Z88,(R (R Z6852 u30 30) u94 94),Z88,Z88⟩,(R u87 Z1190 87),(R u49 Z2523 49),Z3830⟩,⟨⟨(R u87 Z340 87),(R Z7112 u88 88),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u60 (R u27 Z1417 27) 60),(R u120 Z2775 120),Z4876⟩,⟨⟨(R u45 Z622 45),(R (R Z7535 u30 30) u94 94),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u107 Z1815 107),(R Z3153 u93 93),(R Z5372 u93 93)⟩,⟨Z989,Z2200,Z3500,(R (R Z6314 u30 30) u94 94)⟩⟩,⟨⟨⟨Z172,(R (R Z6919 u16 16) u70 70),Z172,Z172⟩,(R (R Z1224 u23 23) u56 56),(R u113 Z2558 113),Z3883⟩,⟨⟨Z384,Z7253,Z384,Z384⟩,Z1484,(R u120 Z2869 120),(R (R (R (R Z5007 u12 12) u48 48) u93 93) u112 112)⟩,⟨⟨Z753,(R Z7646 u88 88),Z753,Z753⟩,(R Z1888 u108 108),(R u128 Z3246 128),(R (R (R Z5638 u42 42) u48 48) u112 112)⟩,⟨Z1005,(R u45 Z2300 45),Z3557,Z6538⟩⟩,⟨⟨⟨Z191,(R Z6967 u70 70),Z191,Z191⟩,Z1311,(R u120 Z2660 120),(R (R (R Z4536 u48 48) u93 93) u112 112)⟩,⟨⟨Z459,(R (R (R Z7353 u16 16) u30 30) u94 94),Z459,Z459⟩,Z1608,Z2946,(R (R (R Z5122 u48 48) u78 78) u112 112)⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R (R Z7701 u30 30) u94 94),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,Z1980,Z3351,(R (R (R Z5774 u42 42) u48 48) u112 112)⟩,⟨(R Z1037 u88 88),(R u109 Z2328 109),Z3633,(R (R Z6739 u30 30) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6769 u16 16),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1065 u23 23),(R u109 Z2361 109),Z3682⟩,⟨⟨(R u65 Z231 65),(R (R Z6975 u70 70) u88 88),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1322,Z2670,(R (R Z4656 u48 48) u112 112)⟩,⟨⟨Z495,(R (R (R Z7365 u16 16) u30 30) u94 94),Z495,Z495⟩,(R (R Z1646 u16 16) u30 30),Z2978,(R (R (R Z5152 u48 48) u78 78) u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7736 u30 30) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1992 u70 70),Z3373,(R (R (R Z5810 u36 36) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6819 u88 88),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1128,(R u113 Z2509 113),Z3799⟩,⟨⟨Z300,(R (R (R Z7006 u30 30) u70 70) u94 94),Z300,Z300⟩,(R Z1358 u94 94),Z2734,Z4792⟩,⟨⟨Z599,(R (R Z7456 u30 30) u94 94),Z599,Z599⟩,Z1731,(R u60 Z3067 60),(R (R Z5272 u48 48) u112 112)⟩,⟨⟨Z931,(R (R Z7787 u30 30) u94 94),Z931,Z931⟩,(R u120 Z2081 120),Z3458,Z6130⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6885 u16 16) u70 70),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u87 Z1195 87) u88 88),(R u49 Z2528 49),Z3861⟩,⟨⟨Z354,(R (R Z7137 u30 30) u94 94),Z354,Z354⟩,(R u60 Z1431 60),(R (R Z2809 u23 23) u56 56),(R (R Z4911 u12 12) u78 78)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z7598 u30 30) u94 94),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z1833,(R u128 Z3186 128),(R (R Z5410 u48 48) u112 112)⟩,⟨Z994,(R Z2205 u108 108),Z3519,(R Z6356 u88 88)⟩⟩,⟨⟨⟨Z177,(R (R Z6926 u16 16) u70 70),Z177,Z177⟩,(R u27 Z1257 27),(R u113 Z2602 113),(R (R Z4032 u48 48) u112 112)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z7295 u16 16) u88 88),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,Z1575,(R u128 (R u120 Z2880 120) 128),(R (R (R Z5037 u12 12) u48 48) u112 112)⟩,⟨⟨Z773,(R (R (R Z7654 u30 30) u88 88) u94 94),Z773,Z773⟩,(R u109 Z1924 109),(R u128 (R u120 Z3299 120) 128),(R Z5716 u93 93)⟩,⟨Z1017,(R u109 Z2315 109),Z3579,(R (R Z6582 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6774 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1093 u93 93),(R u109 (R u107 Z2421 107) 109),Z3694⟩,⟨⟨(R Z244 u70 70),(R Z6990 u70 70),(R Z244 u70 70),(R Z244 u70 70)⟩,Z1337,(R u49 Z2682 49),(R (R Z4708 u48 48) u112 112)⟩,⟨⟨Z505,Z7401,Z505,Z505⟩,(R (R Z1650 u16 16) u64 64),Z2990,(R (R Z5166 u42 42) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7743,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2006,Z3384,(R (R (R Z5838 u42 42) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6825 u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1145 u70 70) u88 88) u94 94),(R u113 Z2514 113),Z3813⟩,⟨⟨(R Z324 u23 23),(R (R Z7056 u16 16) u88 88),(R Z324 u23 23),(R Z324 u23 23)⟩,(R u27 Z1365 27),(R Z2757 u56 56),(R (R (R Z4854 u48 48) u93 93) u112 112)⟩,⟨⟨Z608,(R (R (R Z7503 u30 30) u88 88) u94 94),Z608,Z608⟩,Z1771,(R u45 Z3115 45),(R (R (R Z5298 u42 42) u48 48) u112 112)⟩,⟨⟨Z936,Z7837,Z936,Z936⟩,(R u120 Z2091 120),Z3465,(R (R Z6198 u30 30) u94 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6895 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u87 Z1199 87) u88 88),(R u113 Z2551 113),Z3874⟩,⟨⟨Z360,Z7167,Z360,Z360⟩,Z1456,(R u120 Z2815 120),(R (R (R Z4932 u12 12) u48 48) u112 112)⟩,⟨⟨Z724,(R (R Z7602 u30 30) u94 94),Z724,Z724⟩,Z1875,(R Z3209 u94 94),(R (R Z5483 u48 48) u112 112)⟩,⟨Z998,(R u107 Z2234 107),Z3525,(R (R Z6414 u30 30) u94 94)⟩⟩,⟨⟨⟨Z184,(R Z6942 u70 70),Z184,Z184⟩,(R (R Z1302 u91 91) u93 93),(R u113 Z2612 113),(R (R (R Z4172 u48 48) u78 78) u112 112)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1582,(R u113 Z2921 113),(R (R (R Z5068 u48 48) u78 78) u112 112)⟩,⟨⟨Z808,(R (R (R Z7658 u30 30) u88 88) u94 94),Z808,Z808⟩,Z1943,Z3319,(R (R (R (R Z5738 u42 42) u48 48) u93 93) u112 112)⟩,⟨Z1024,(R u109 Z2321 109),Z3613,(R (R Z6594 u30 30) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6784 u30 30) u94 94),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1099,(R u49 Z2493 49),Z3741⟩,⟨⟨Z263,(R Z6995 u70 70),Z263,Z263⟩,Z1347,(R u113 Z2708 113),(R (R (R Z4763 u48 48) u78 78) u112 112)⟩,⟨⟨(R u107 Z542 107),Z7419,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u128 Z1661 128),(R Z2994 u124 124),(R (R (R Z5186 u48 48) u78 78) u112 112)⟩,⟨⟨Z906,Z7755,Z906,Z906⟩,Z2046,Z3395,(R (R Z5868 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6849 u30 30) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u87 Z1187 87),(R u113 Z2520 113),Z3823⟩,⟨⟨(R u87 Z332 87),(R Z7108 u88 88),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1413,(R u120 Z2772 120),Z4867⟩,⟨⟨(R Z616 u108 108),Z7523,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1780,(R u109 Z3139 109),(R (R Z5347 u48 48) u112 112)⟩,⟨(R u87 Z969 87),(R u109 (R u107 Z2139 107) 109),Z3495,Z6294⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6907 u70 70),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1218,(R u113 Z2555 113),Z3880⟩,⟨⟨Z369,(R Z7236 u88 88),Z369,Z369⟩,(R (R Z1464 u91 91) u124 124),(R u120 (R u87 Z2823 87) 120),(R (R (R Z4961 u12 12) u48 48) u112 112)⟩,⟨⟨(R (R Z750 u11 11) u47 47),(R Z7641 u88 88),(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,(R Z1884 u108 108),(R u128 Z3238 128),(R (R (R Z5603 u48 48) u93 93) u112 112)⟩,⟨Z1002,(R u107 Z2239 107),Z3550,(R Z6476 u88 88)⟩⟩,⟨⟨⟨Z188,(R Z6955 u70 70),Z188,Z188⟩,Z1307,Z2626,Z4367⟩,⟨⟨(R u65 Z446 65),(R (R Z7337 u16 16) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u27 Z1591 27),(R u113 Z2934 113),(R (R (R Z5083 u48 48) u78 78) u112 112)⟩,⟨⟨(R Z824 u78 78),(R (R Z7688 u30 30) u94 94),(R Z824 u78 78),(R Z824 u78 78)⟩,Z1962,Z3325,(R (R (R Z5746 u48 48) u93 93) u112 112)⟩,⟨Z1031,(R u109 Z2325 109),Z3619,(R Z6723 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6797 u30 30) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1107,(R u49 Z2505 49),Z3773⟩,⟨⟨Z270,(R (R (R Z7002 u30 30) u70 70) u94 94),Z270,Z270⟩,(R Z1354 u94 94),(R u113 Z2720 113),Z4783⟩,⟨⟨(R u107 Z556 107),(R (R Z7435 u30 30) u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u49 (R u1 Z1697 1) 49),(R Z2998 u124 124),(R Z5258 u93 93)⟩,⟨⟨Z924,(R (R Z7773 u30 30) u94 94),Z924,Z924⟩,Z2053,Z3420,(R Z6062 u70 70)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6853 u30 30) u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 Z1191 87),(R u49 Z2524 49),Z3848⟩,⟨⟨(R u87 Z343 87),(R Z7114 u88 88),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u27 Z1418 27),(R u120 Z2776 120),(R (R Z4878 u48 48) u112 112)⟩,⟨⟨(R u45 Z628 45),Z7548,(R u45 Z628 45),(R u45 Z628 45)⟩,(R u107 Z1818 107),Z3158,(R Z5373 u36 36)⟩,⟨Z990,Z2201,Z3501,(R (R Z6316 u30 30) u94 94)⟩⟩,⟨⟨⟨Z173,(R (R (R Z6920 u16 16) u70 70) u88 88),Z173,Z173⟩,(R (R Z1226 u23 23) u56 56),Z2575,Z3885⟩,⟨⟨Z386,(R (R Z7257 u30 30) u94 94),Z386,Z386⟩,(R Z1489 u30 30),(R u128 (R u120 Z2871 120) 128),(R (R Z5015 u12 12) u42 42)⟩,⟨⟨Z755,(R Z7647 u88 88),Z755,Z755⟩,(R Z1889 u108 108),Z3250,(R (R Z5645 u48 48) u112 112)⟩,⟨Z1006,(R u45 Z2301 45),Z3559,(R (R Z6570 u30 30) u94 94)⟩⟩,⟨⟨⟨Z194,(R (R Z6971 u70 70) u88 88),Z194,Z194⟩,Z1315,(R u120 Z2661 120),(R (R Z4570 u48 48) u112 112)⟩,⟨⟨(R Z480 u12 12),(R Z7360 u16 16),(R Z480 u12 12),(R Z480 u12 12)⟩,(R u87 Z1618 87),(R u60 Z2947 60),(R (R Z5138 u78 78) u93 93)⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R (R Z7703 u30 30) u94 94),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,Z1981,Z3352,(R Z5777 u42 42)⟩,⟨(R Z1038 u88 88),(R u45 Z2337 45),Z3635,Z6740⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16169 ok16169)

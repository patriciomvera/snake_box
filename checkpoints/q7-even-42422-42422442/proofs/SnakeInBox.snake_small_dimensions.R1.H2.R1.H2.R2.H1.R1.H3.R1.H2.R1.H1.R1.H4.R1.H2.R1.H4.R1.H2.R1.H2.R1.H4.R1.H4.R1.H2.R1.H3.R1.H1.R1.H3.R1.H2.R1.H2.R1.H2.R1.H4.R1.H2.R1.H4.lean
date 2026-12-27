import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s17807 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144026463994478656) (lf 57349) (lf 57349)) (lf 16443138197) (lf 876647) (lf 3424633)) (node (node (lf 11476770955) (lf 1098966279136378888) (lf 11476770955) (lf 11476770955)) (lf 99135754527527676485861384) (lf 16040943823) (lf 139648916504620)) (node (node (lf 10268893331) (lf 792714902036152340) (lf 10268893331) (lf 10268893331)) (lf 6510223437) (lf 141304358887615) (lf 900803493190123544)) (node (node (lf 1315075282931302404) (lf 8560226092389193351210) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 729113) (lf 3359035) (lf 1008893184392396830))) (node (node (node (lf 1597579) (lf 122606285029384) (lf 1597579) (lf 1597579)) (lf 69823350956091) (lf 7852564517) (lf 89620398686232)) (node (node (lf 112159649513604) (lf 1152999579327774732) (lf 112159649513604) (lf 112159649513604)) (lf 13893214411) (lf 2007157) (lf 113262784528448)) (node (node (lf 10330573028832560971784) (lf 936838893184614436) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 696403) (lf 3350935) (lf 8265069170114444247064)) (node (lf 15570698404) (lf 1007643) (lf 3408201) (lf 7822338308443889827870))) (node (node (node (lf 13221568645) (lf 122606553661476) (lf 13221568645) (lf 13221568645)) (lf 1663171) (lf 1908841) (lf 4496818204)) (node (node (lf 3288457225) (lf 738667308461096972) (lf 3288457225) (lf 3288457225)) (lf 130306960629957) (lf 7986913337) (lf 954876383787122766)) (node (node (lf 86871821664394) (lf 1062942981286101034) (lf 86871821664394) (lf 86871821664394)) (lf 729159) (lf 3473689) (lf 109955994976284)) (node (lf 59926672416781) (lf 6241755165) (lf 3473749) (lf 116553870213164))) (node (node (node (lf 4899020807) (lf 1098994321514725456) (lf 4899020807) (lf 4899020807)) (lf 1630279) (lf 16040943787) (lf 89620801388574)) (node (node (lf 46731190542357) (lf 7674512145478718750734) (lf 46731190542357) (lf 46731190542357)) (lf 8191291231262545068174) (lf 2105595) (lf 1008889885857382424)) (node (node (lf 8191210140627843104910) (lf 1062957274937262148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1728663) (lf 3309861) (lf 116553870213148)) (node (lf 1450033) (lf 12986944728738600517712) (lf 3539297) (lf 1144024264971190330)))) (node (node (node (node (lf 90119) (lf 1008922871206674496) (lf 90119) (lf 90119)) (lf 134152365310100) (lf 1876163) (lf 3187075)) (node (node (lf 11476885643) (lf 7674638242969750470664) (lf 11476885643) (lf 11476885643)) (lf 128107132035269) (lf 1144045712696983758) (lf 13086752826)) (node (node (lf 10671546515) (lf 8560226080294565445652) (lf 10671546515) (lf 10671546515)) (lf 6510223433) (lf 9445881518900173848766) (lf 1008889885857628184)) (node (node (lf 1351813) (lf 1044949469739221048) (lf 1351813) (lf 1351813)) (lf 15101272265) (lf 3408193) (lf 918821190502924318))) (node (node (node (lf 1089541) (lf 122606285062156) (lf 1089541) (lf 1089541)) (lf 2089151) (lf 15638241477) (lf 1008913529116033048)) (node (node (lf 5301854223) (lf 738678309214519308) (lf 5301854223) (lf 5301854223)) (lf 13893197963) (lf 2007283) (lf 139646432968739)) (node (node (lf 720660063086346376) (lf 140748495519780) (lf 720660063086346376) (lf 720660063086346376)) (lf 1728659) (lf 3211529) (lf 9371954879332323426328)) (node (lf 32438613270539) (lf 1810587) (lf 3391821) (lf 9371900839435329765406))) (node (node (node (lf 13221666949) (lf 14966587448) (lf 13221666949) (lf 13221666949)) (lf 97926681115941660810297348) (lf 15638257865) (lf 112163272884252)) (node (node (lf 5436219401) (lf 140746884055052) (lf 5436219401) (lf 5436219401)) (lf 8117504253868195217548) (lf 1693418338862825528) (lf 1144030864524427348)) (node (node (lf 1279072873654468620) (lf 882802294725836848) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 778263) (lf 3440925) (lf 123151745122332)) (node (lf 12819243179) (lf 14832804045) (lf 3424599) (lf 1144026463994478636))) (node (node (node (lf 9740205143286557491204) (lf 7674476113383164837896) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 5302181895) (lf 7315742765) (lf 1008895937332641822)) (node (node (lf 10268876947) (lf 140748226936846) (lf 10268876947) (lf 10268876947)) (lf 1712209) (lf 2105581) (lf 711652308303462424)) (node (node (lf 10805821592) (lf 140751448309840) (lf 10805821592) (lf 10805821592)) (lf 1630359) (lf 3227943) (lf 954873077803057180)) (node (lf 532529) (lf 1585320401457315920) (lf 3285391) (lf 1008919572671742010)))) (node (node (node (node (lf 1138821) (lf 9371873840927309676616) (lf 1138821) (lf 1138821)) (lf 16510238870) (lf 8929278100447367282850) (lf 3383707)) (node (node (lf 1946263557) (lf 7674728314962298044424) (lf 1946263557) (lf 1946263557)) (lf 7969930299079227113608) (lf 7315726385) (lf 116559171977274)) (node (node (lf 1253401) (lf 1153035863748902932) (lf 1253401) (lf 1253401)) (lf 123709085573325) (lf 3162371) (lf 927825091357048856)) (node (node (lf 1324114368157466630) (lf 8560226103384309628990) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 761931) (lf 3522881) (lf 1144001175226892318))) (node (node (node (lf 1409392645) (lf 140746884276236) (lf 1409392645) (lf 1409392645)) (lf 1441187619047669808) (lf 15369543845) (lf 1144021517937393688)) (node (node (lf 13892706443) (lf 801728703997820940) (lf 13892706443) (lf 13892706443)) (lf 100344827939109294114947084) (lf 2023543) (lf 927851487487967304)) (node (node (lf 972865490711134344) (lf 127554087092262) (lf 972865490711134344) (lf 972865490711134344)) (lf 102762089264516544363790356) (lf 3440913) (lf 900806791724777500)) (node (lf 26941055131685) (lf 1663131) (lf 3359055) (lf 112155286781996))) (node (node (node (lf 4764803079) (lf 17181597856) (lf 4764803079) (lf 4764803079)) (lf 112713432342661) (lf 7315742763) (lf 139646432731164)) (node (node (lf 1225023082331209736) (lf 8560226075896518934540) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 8707854109071898083468) (lf 2056315) (lf 711652306021744664)) (node (node (lf 10551960982613777399830) (lf 140749300826160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 103367511432038938879508502) (lf 3408159) (lf 112155286781980)) (node (lf 16040583345) (lf 778319) (lf 3539291) (lf 1144037459110920236))) (node (node (node (lf 13490004101) (lf 720657313366704136) (lf 13490004101) (lf 13490004101)) (lf 15503843527) (lf 15906676941) (lf 13086703660)) (node (node (lf 14295408773) (lf 87970862645268) (lf 14295408773) (lf 14295408773)) (lf 53331750412361) (lf 1153058959936815324) (lf 83566776385560)) (node (node (lf 303139) (lf 140753058922600) (lf 303139) (lf 303139)) (lf 5973385289) (lf 3244331) (lf 1008919572671741980)) (node (lf 1378164161560985618) (lf 141302345441441) (lf 3457393) (lf 1144037459110920250)))) (node (node (node (node (lf 1138823) (lf 9371900864724097204300) (lf 1138823) (lf 1138823)) (lf 34638576115755) (lf 7852630117) (lf 3506559)) (node (node (lf 42334217805837) (lf 9002947931467330224136) (lf 42334217805837) (lf 42334217805837)) (lf 8560262142083443753096) (lf 1657385142991847472) (lf 139648916504634)) (node (node (lf 10330573011789929414664) (lf 792723705108496420) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 114912791199944) (lf 3252619) (lf 7600959361861928157208)) (node (node (lf 15637815461) (lf 1153049061915164752) (lf 15637815461) (lf 15637815461)) (lf 1007699) (lf 3260741) (lf 954849988058808350))) (node (node (node (lf 4630814725) (lf 122606285127700) (lf 4630814725) (lf 4630814725)) (lf 175926222979120) (lf 16040927463) (lf 13086588956)) (node (node (lf 13892837519) (lf 1062937482385784844) (lf 13892837519) (lf 13892837519)) (lf 112713566560397) (lf 2023667) (lf 954875284275494988)) (node (node (lf 3959660571) (lf 93469226237994) (lf 3959660571) (lf 3959660571)) (lf 8117540287063797563540) (lf 3293461) (lf 1008893184392282140)) (node (lf 59926403964965) (lf 6510321741) (lf 3539279) (lf 139646432919596))) (node (node (node (lf 13355786375) (lf 950373882396278832) (lf 13355786375) (lf 13355786375)) (lf 7822338331541218279556) (lf 15906726091) (lf 89620801224734)) (node (node (lf 7748434236364146507923) (lf 1153049057351761932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100949364644900102929432590) (lf 2056427) (lf 900803493189877784)) (node (node (lf 88521357615247) (lf 127554087092280) (lf 88521357615247) (lf 88521357615247)) (lf 2023641) (lf 3522847) (lf 139646432919580)) (node (lf 16040419471) (lf 1827023) (lf 3440993) (lf 116553870213178))) (node (node (node (lf 2885787659) (lf 792721504474628104) (lf 2885787659) (lf 2885787659)) (lf 57729259970569) (lf 8523735143) (lf 13086752812)) (node (node (lf 2080579607) (lf 1044923084413141012) (lf 2080579607) (lf 2080579607)) (lf 6510223439) (lf 14093884496544365527102) (lf 927825091356885016)) (node (node (lf 1351843) (lf 8560226089090658467876) (lf 1351843) (lf 1351843)) (lf 794713) (lf 3195187) (lf 86865311268894)) (node (lf 1466517) (lf 9445746397716005191840) (lf 3309941) (lf 1144024264971190336))))) (node (node (node (node (node (lf 90117) (lf 954876376337989696) (lf 90117) (lf 90117)) (lf 1351829) (lf 942183) (lf 3449251)) (node (node (lf 13624254603) (lf 7674584199774221926408) (lf 13624254603) (lf 13624254603)) (lf 114912455614661) (lf 17114718439) (lf 139651063988268)) (node (node (lf 10671562903) (lf 7674638249566820237332) (lf 10671562903) (lf 10671562903)) (lf 6510223437) (lf 9445881521099734106334) (lf 918817891968040984)) (node (node (lf 1315106069726666786) (lf 7674728336952530599984) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 15101272277) (lf 3391803) (lf 1144001175226777630))) (node (node (node (lf 1335443) (lf 950373879711924232) (lf 1335443) (lf 1335443)) (lf 69823350956063) (lf 6778560549) (lf 107212584730648)) (node (node (lf 13691363460) (lf 720657313635139596) (lf 13691363460) (lf 13691363460)) (lf 15772262603) (lf 7852679253) (lf 116559171977280)) (node (node (lf 88520954929301) (lf 1044925284241702948) (lf 88520954929301) (lf 88520954929301)) (lf 1745107) (lf 3482023) (lf 9371873814539030609944)) (node (lf 15570600072) (lf 104576584825608356753915930) (lf 3424585) (lf 8265060166213724373022))) (node (node (node (lf 10000375941) (lf 14966587430) (lf 10000375941) (lf 10000375941)) (lf 1613893) (lf 860263) (lf 13086752796)) (node (node (lf 5435940873) (lf 765688906225369100) (lf 5435940873) (lf 5435940873)) (lf 121509793800333) (lf 7986815033) (lf 1008919579315667022)) (node (node (lf 1279038238836817932) (lf 1098971778305130538) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 974937) (lf 3490073) (lf 112155286667292)) (node (lf 59926403915789) (lf 15101305045) (lf 3539285) (lf 123151745286188))) (node (node (node (lf 1677795333) (lf 1099008066416705644) (lf 1677795333) (lf 1677795333)) (lf 5302198343) (lf 15772246187) (lf 107212987432990)) (node (node (lf 46731190509573) (lf 738678309348737038) (lf 46731190509573) (lf 46731190509573)) (lf 8781650092566125297806) (lf 2056429) (lf 1143997876691763224)) (node (node (lf 8191210140627843072142) (lf 1098986071956291652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 2023647) (lf 3326245) (lf 123151745286172)) (node (lf 4362477613) (lf 12986944728738600517712) (lf 3195235) (lf 954875276826345530)))) (node (node (node (node (lf 155655) (lf 1144030862041055296) (lf 155655) (lf 155655)) (lf 12752142486) (lf 1876131) (lf 3219847)) (node (node (lf 13624500363) (lf 7674647250169005228040) (lf 13624500363) (lf 13624500363)) (lf 114912455598217) (lf 7449976937) (lf 109964249595962)) (node (node (lf 10671546503) (lf 8707800032884510294036) (lf 10671546503) (lf 10671546503)) (lf 663625) (lf 9408965512754617893054) (lf 1143997876692008984)) (node (node (lf 1876133) (lf 1062963868517138488) (lf 1876133) (lf 1876133)) (lf 15101272217) (lf 3440961) (lf 927828389891883038))) (node (node (node (lf 1409359877) (lf 936825693877698572) (lf 1409359877) (lf 1409359877)) (lf 17114325151) (lf 15906676933) (lf 1143997876691820568)) (node (node (lf 9961593097067773902854) (lf 87970325774348) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1679437) (lf 16443547861) (lf 139646432993344)) (node (node (lf 7969714099905612644488) (lf 93469226123302) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1744981) (lf 3244303) (lf 86864371630108)) (node (lf 10994736873683535806474) (lf 1728715) (lf 3457357) (lf 9371954882630858309662))) (node (node (node (lf 13221798021) (lf 122608298491966) (lf 13221798021) (lf 13221798021)) (lf 97926681115943859833552900) (lf 15638241481) (lf 113262784528412)) (node (node (lf 1225005487863463944) (lf 7674728317161321299980) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 8707800064226900869260) (lf 1693418338862694456) (lf 1144030866671910996)) (node (node (lf 1279072873654419468) (lf 1044931881311469616) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 974919) (lf 3473693) (lf 139646432804892)) (node (lf 11879669903) (lf 1810645) (lf 3473751) (lf 1144027563506122796))) (node (node (node (lf 10268778631) (lf 1152998479547695112) (lf 10268778631) (lf 10268778631)) (lf 13893181639) (lf 7315693613) (lf 1008913529518686238)) (node (node (lf 14295408787) (lf 8560226076996030562318) (lf 14295408787) (lf 14295408787)) (lf 44535523156041) (lf 2105565) (lf 7822131139562495524888)) (node (node (lf 123156108132504) (lf 1062977066146562152) (lf 123156108132504) (lf 123156108132504)) (lf 2023575) (lf 3260711) (lf 1144024264971190300)) (node (lf 1466419) (lf 123709890896033) (lf 3375473) (lf 1144027563506122810)))) (node (node (node (node (lf 1204357) (lf 8265096218100487585864) (lf 1204357) (lf 1204357)) (lf 16510337174) (lf 1876069) (lf 3408255)) (node (node (lf 3020136461) (lf 8560226073697495678984) (lf 3020136461) (lf 3020136461)) (lf 8560226109437932765320) (lf 1657385143260479568) (lf 116561319460922)) (node (node (lf 31337759301641) (lf 1153052356423565332) (lf 31337759301641) (lf 31337759301641)) (lf 123709085573321) (lf 3187075) (lf 954846689523925016)) (node (node (lf 1324114368157466630) (lf 8560226106682844512324) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 1007709) (lf 3547567) (lf 900806791725056030))) (node (node (node (lf 2483134469) (lf 140752454778892) (lf 2483134469) (lf 2483134469)) (lf 175926223028280) (lf 7047274535) (lf 107212987154460)) (node (node (lf 10671480967) (lf 87970325921804) (lf 10671480967) (lf 10671480967)) (lf 100344827939109294114897932) (lf 1040503) (lf 954873085252239432)) (node (node (lf 972865490711117960) (lf 134151156957222) (lf 972865490711117960) (lf 972865490711117960)) (lf 102762974726248130400632852) (lf 3457297) (lf 918821190502694940)) (node (lf 26941055131661) (lf 2056347) (lf 3408207) (lf 113254932627500))) (node (node (node (lf 2617368583) (lf 17181696160) (lf 2617368583) (lf 2617368583)) (lf 125908377215173) (lf 7449960491) (lf 139648916504604)) (node (node (lf 1204243) (lf 8707800028486463782924) (lf 1204243) (lf 1204243)) (lf 100949364644900102929465414) (lf 8523833403) (lf 83565836730392)) (node (node (lf 10551960982613777399822) (lf 1044932980823097394) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1777875) (lf 3440927) (lf 113254932627484)) (node (lf 16040468623) (lf 1040479) (lf 3318163) (lf 109955995140154))) (node (node (node (lf 13490135177) (lf 7674512142180183867400) (lf 13490135177) (lf 13490135177)) (lf 13893165191) (lf 130307833233612) (lf 4295327779)) (node (node (lf 954846693886673028) (lf 765699907515662356) (lf 954846693886673028) (lf 954846693886673028)) (lf 5436465225) (lf 2089087) (lf 83567179038744)) (node (node (lf 319523) (lf 1099008062188847212) (lf 319523) (lf 319523)) (lf 729173) (lf 3260715) (lf 1144027563506122780)) (node (lf 1466515) (lf 141302345375905) (lf 3482023) (lf 927851479636181056)))) (node (node (node (node (lf 1204359) (lf 9371954907919625748556) (lf 1204359) (lf 1204359)) (lf 11585104751532957909018) (lf 7315693637) (lf 3539327)) (node (node (lf 9463480452) (lf 1153035862943596552) (lf 9463480452) (lf 9463480452)) (lf 1663051) (lf 1657384043480219696) (lf 139651063988282)) (node (node (lf 10330573028832560988180) (lf 801730904363253796) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 123159329751244) (lf 3293443) (lf 9371846792941266337816)) (node (node (lf 15637717129) (lf 1153051260938453072) (lf 15637717129) (lf 15637717129)) (lf 679963) (lf 3293509) (lf 1008893184392560670))) (node (node (node (lf 9463472261) (lf 950373880517230612) (lf 9463472261) (lf 9463472261)) (lf 565315) (lf 16577798375) (lf 13086703644)) (node (node (lf 927828394254614662) (lf 1071944681640542220) (lf 927828394254614662) (lf 927828394254614662)) (lf 130306155323589) (lf 17114783975) (lf 1008918479804039244)) (node (node (lf 3959676955) (lf 882798996190953514) (lf 3959676955) (lf 3959676955)) (lf 9003002018649834406036) (lf 3375385) (lf 1144001175226662940)) (node (lf 59926403964941) (lf 6510321693) (lf 3375445) (lf 109955995140140))) (node (node (node (lf 891795199122014343) (lf 116012436029496) (lf 891795199122014343) (lf 891795199122014343)) (lf 8412634141899923931268) (lf 15906726059) (lf 86865311195166)) (node (node (lf 1220629) (lf 9003074034455920082956) (lf 1220629) (lf 1220629)) (lf 100949364644899552838074382) (lf 17114816755) (lf 918817891967795224)) (node (node (lf 105014166282395) (lf 129753110380600) (lf 105014166282395) (lf 105014166282395)) (lf 1777815) (lf 3178789) (lf 109955995140124)) (node (lf 16040583311) (lf 2089183) (lf 3473761) (lf 123151745286202))) (node (node (node (lf 2885804043) (lf 87970057486344) (lf 2885804043) (lf 2885804043)) (lf 99135754527527676485877828) (lf 7449927759) (lf 109964249595948)) (node (node (lf 1677910023) (lf 1062937482922655764) (lf 1677910023) (lf 1677910023)) (lf 663631) (lf 14093884494345342271550) (lf 1008889885857513496)) (node (node (lf 1400995) (lf 114354578456614) (lf 1400995) (lf 1400995)) (lf 6510288921) (lf 3227955) (lf 86865713922078)) (node (lf 2007219) (lf 9445746397716005126304) (lf 3252619) (lf 927853678659469376))))) (node (node (node (node (node (lf 155653) (lf 1008919572671742016) (lf 155653) (lf 155653)) (lf 2007205) (lf 106994141370981130044981282) (lf 3473785)) (node (node (lf 10403045515) (lf 936823494652772360) (lf 10403045515) (lf 10403045515)) (lf 128106595147913) (lf 16040911055) (lf 4295442467)) (node (node (lf 10268893319) (lf 1153018271562596372) (lf 10268893319) (lf 10268893319)) (lf 663629) (lf 9445881521099733975230) (lf 927825091356999704)) (node (node (lf 10773348923200854310916) (lf 8560226095687728234544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14564368585) (lf 3350935) (lf 86865714036766))) (node (node (node (lf 1597587) (lf 1004417075240370184) (lf 1597587) (lf 1597587)) (lf 69823216705567) (lf 15906709733) (lf 107212584779800)) (node (node (lf 1171471) (lf 7674512144379207122956) (lf 1171471) (lf 1171471)) (lf 13758980235) (lf 7852564565) (lf 116561319460928)) (node (node (lf 88520954929289) (lf 1062939682751217700) (lf 88520954929289) (lf 88520954929289)) (lf 1728707) (lf 3514795) (lf 8265096191712208519192)) (node (lf 15570698376) (lf 1827037) (lf 3457353) (lf 9371864810638310735902))) (node (node (node (lf 11074117765) (lf 122606956314666) (lf 11074117765) (lf 11074117765)) (lf 46734412161093) (lf 860261) (lf 109962102112284)) (node (node (lf 3288440841) (lf 936825693676175372) (lf 3288440841) (lf 3288440841)) (lf 130305886822541) (lf 7852597305) (lf 1144027568137027662)) (node (node (lf 10478164980977407000588) (lf 801737501433020464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 729111) (lf 3375389) (lf 113254932512796)) (node (lf 11068262641749675245580) (lf 15101305037) (lf 3359063) (lf 139646432968748))) (node (node (node (lf 4899020805) (lf 140753864745076) (lf 4899020805) (lf 4899020805)) (lf 6912811079) (lf 1941613) (lf 918841536971112478)) (node (node (lf 10182981044251920580612) (lf 765699907113009166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8781650092566125265038) (lf 17248985325) (lf 711652306961285144)) (node (node (lf 8191210140077751713934) (lf 1044949473497514064) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1826967) (lf 3162407) (lf 139646432968732)) (node (lf 4362477613) (lf 1585320401457348696) (lf 3309923) (lf 1144026463994478650)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144037459110920256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16510337202) (lf 1892547) (lf 3416479)) (node (node (lf 1155085) (lf 936823494652919816) (lf 1155085) (lf 1155085)) (lf 128106595131529) (lf 7449976881) (lf 112163272884282)) (node (node (lf 1302679) (lf 8781587009179482718228) (lf 1302679) (lf 1302679)) (lf 794705) (lf 17249067233) (lf 900803493190172696)) (node (node (lf 161630826807302) (lf 1071971067906097208) (lf 161630826807302) (lf 161630826807302)) (lf 14564270233) (lf 3473729) (lf 954849988058759198))) (node (node (node (lf 2483101701) (lf 950373879980359692) (lf 2483101701) (lf 2483101701)) (lf 17114325151) (lf 15906676901) (lf 1144003925751349272)) (node (node (lf 10671480971) (lf 765699906978791436) (lf 10671480971) (lf 10671480971)) (lf 100344237589254090412032012) (lf 2007269) (lf 139651063988288)) (node (node (lf 972865490711134356) (lf 96767761055782) (lf 972865490711134356) (lf 972865490711134356)) (lf 64327135043605) (lf 3375377) (lf 86865311154204)) (node (lf 10994736881380117200906) (lf 1728667) (lf 3490125) (lf 4295442476))) (node (node (node (lf 1006706695) (lf 129757338665068) (lf 1006706695) (lf 1006706695)) (lf 117111747322053) (lf 128108541542600) (lf 116561319460892)) (node (node (lf 1225023082331226124) (lf 8707745985290935238668) (lf 1225023082331226124) (lf 1225023082331226124)) (lf 8707854109071898132620) (lf 1693418338057388088) (lf 1144037461594194016)) (node (node (lf 1302559) (lf 1062946279820984368) (lf 1302559) (lf 1302559)) (lf 581655) (lf 3522845) (lf 4295442460)) (node (lf 16040468651) (lf 1810637) (lf 3359067) (lf 1008922871206674476))) (node (node (node (lf 13490004103) (lf 720654014831771656) (lf 13490004103) (lf 13490004103)) (lf 15503794375) (lf 7315497005) (lf 1144021518340046878)) (node (node (lf 10268876933) (lf 1153049057485979662) (lf 10268876933) (lf 10268876933)) (lf 5436465229) (lf 2007277) (lf 8264852997332330070040)) (node (node (lf 15033704606) (lf 1071984265401319528) (lf 15033704606) (lf 15033704606)) (lf 9076798002143725928598) (lf 3162411) (lf 954875276826345500)) (node (lf 1378133375235407890) (lf 141302345474209) (lf 3408241) (lf 1008922871206674490)))) (node (node (node (node (lf 1335429) (lf 9371900862525073948744) (lf 1335429) (lf 1335429)) (lf 4362543129) (lf 7315726437) (lf 3441023)) (node (node (lf 5167620109) (lf 8707800026287440527368) (lf 5167620109) (lf 5167620109)) (lf 8560262138234951729288) (lf 13577299093589848621104) (lf 123158389325882)) (node (node (lf 31337759285257) (lf 90170691207204) (lf 31337759285257) (lf 31337759285257)) (lf 123709085556937) (lf 3195139) (lf 1008889885857677336)) (node (node (lf 1324114368157466630) (lf 1153035866970128452) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 761883) (lf 3178821) (lf 918821190502973470))) (node (node (node (lf 2483200005) (lf 122606285078542) (lf 2483200005) (lf 2483200005)) (lf 175926223028272) (lf 7449927719) (lf 2953076764)) (node (node (lf 113810124955783) (lf 936836692819181580) (lf 113810124955783) (lf 113810124955783)) (lf 130306155323595) (lf 974951) (lf 1008916280780783688)) (node (node (lf 1269787) (lf 792727003643379754) (lf 1269787) (lf 1269787)) (lf 134704470204565) (lf 3522833) (lf 927828389891653660)) (node (lf 59926672416811) (lf 9224371956932425629850) (lf 3440975) (lf 116553870164012))) (node (node (node (lf 9597689991) (lf 140752454975524) (lf 9597689991) (lf 9597689991)) (lf 117111478853765) (lf 16040960235) (lf 139646432993308)) (node (node (lf 3422724115) (lf 8781587004781436207116) (lf 3422724115) (lf 3422724115)) (lf 100948774286038799349235726) (lf 2089211) (lf 83566776254488)) (node (node (lf 10551960982613777367054) (lf 107762877497400) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1827033) (lf 3473695) (lf 116553870163996)) (node (lf 12819193999) (lf 778271) (lf 3375457) (lf 112155286831162))) (node (node (node (lf 900803497552822404) (lf 738678308946083848) (lf 900803497552822404) (lf 900803497552822404)) (lf 1646665) (lf 1957999) (lf 10939269164)) (node (node (lf 1237015) (lf 792721505279934484) (lf 1237015) (lf 1237015)) (lf 5436465225) (lf 14093884496544902529118) (lf 900803493190008856)) (node (node (lf 352291) (lf 765702100364902436) (lf 352291) (lf 352291)) (lf 5973385241) (lf 3457325) (lf 1144030862041055260)) (node (lf 1990835) (lf 9445746397716005191888) (lf 3506545) (lf 954873077803057216)))) (node (node (node (node (lf 1597575) (lf 9371900865823608832078) (lf 1597575) (lf 1597575)) (lf 1564735) (lf 7315693605) (lf 107212584484888)) (node (node (lf 112159649513604) (lf 1153049057083326472) (lf 112159649513604) (lf 112159649513604)) (lf 5302231115) (lf 7852679219) (lf 109964249595968)) (node (node (lf 84628054252196339615170568) (lf 90170691354660) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 123159329751240) (lf 3318163) (lf 7822338305145354944536)) (node (node (lf 15637815433) (lf 1153052360450097232) (lf 15637815433) (lf 15637815433)) (lf 1007691) (lf 3342661) (lf 1144001175226941470))) (node (node (node (lf 10000343173) (lf 140752454844436) (lf 10000343173) (lf 10000343173)) (lf 1614019) (lf 15638257863) (lf 4295254044)) (node (node (lf 1006739465) (lf 1098966279404814348) (lf 1006739465) (lf 1006739465)) (lf 114912724033677) (lf 2089207) (lf 1144026466477916236)) (node (node (lf 10671579283) (lf 936842191719497770) (lf 10671579283) (lf 10671579283)) (lf 9002984002601856041108) (lf 3408153) (lf 3892674588)) (node (lf 26941055082509) (lf 6241820749) (lf 3391829) (lf 112155286831148))) (node (node (node (lf 1122313) (lf 1099000917779185732) (lf 1122313) (lf 1122313)) (lf 8412670170696942895236) (lf 16846282987) (lf 89620801339422)) (node (node (lf 46730922074131) (lf 1153052355886694412) (lf 46730922074131) (lf 46730922074131)) (lf 131405666967695) (lf 17114816747) (lf 927825091356753944)) (node (node (lf 8191075032088930599054) (lf 17181179960) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1728711) (lf 3195173) (lf 112155286831132)) (node (lf 130854635831438) (lf 1826975) (lf 3490145) (lf 139646432968762))) (node (node (node (lf 9597722763) (lf 1044923083607834632) (lf 9597722763) (lf 9597722763)) (lf 99135164195684672269221896) (lf 8523735119) (lf 113262784528428)) (node (node (lf 2080563219) (lf 1071944682177413140) (lf 2080563219) (lf 2080563219)) (lf 5436448841) (lf 115457101795695841518534718) (lf 1143997876691894296)) (node (node (lf 1466531) (lf 1044949469739221030) (lf 1466531) (lf 1466531)) (lf 729161) (lf 3277107) (lf 900806791724892190)) (node (lf 12013838485) (lf 843877) (lf 3375481) (lf 954875276826345536))))) (node (node (node (node (node (lf 548869) (lf 1144027563506122816) (lf 548869) (lf 548869)) (lf 2007189) (lf 1925349) (lf 3506553)) (node (node (lf 11476787339) (lf 7674611221371986198536) (lf 11476787339) (lf 11476787339)) (lf 119311039013061) (lf 17114718415) (lf 10939269178)) (node (node (lf 1253527) (lf 936830091722686484) (lf 1253527) (lf 1253527)) (lf 6510223433) (lf 9445881521099197104318) (lf 954846689523875864)) (node (node (lf 1315106069256880132) (lf 9002947953457562779696) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 14564368537) (lf 3375425) (lf 900806791725006878))) (node (node (node (lf 7158066364012550996100) (lf 87970326241292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1564831) (lf 16443580645) (lf 927848735823216664)) (node (node (lf 2080497675) (lf 1153002877862707212) (lf 2080497675) (lf 2080497675)) (lf 15772278987) (lf 1675403390463279188) (lf 123158389325888)) (node (node (lf 88520954912905) (lf 1098968479770247204) (lf 88520954912905) (lf 88520954912905)) (lf 1990867) (lf 3178761) (lf 9371900836136794882072)) (node (lf 1400875) (lf 1810635) (lf 3539273) (lf 8265096195010743402526))) (node (node (node (lf 13221601413) (lf 122607358967856) (lf 13221601413) (lf 13221601413)) (lf 97926681079912863791333380) (lf 860233) (lf 109964249595932)) (node (node (lf 5436219405) (lf 1062926485121597452) (lf 5436219405) (lf 5436219405)) (lf 8707854109071898132676) (lf 1693418338862825560) (lf 1008922877850550356)) (node (node (lf 1279072873654468628) (lf 96767761121328) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 680007) (lf 3391773) (lf 116553870049308)) (node (lf 11068532859376786243596) (lf 1843421) (lf 3408215) (lf 1144024264971190316))) (node (node (node (lf 4899151881) (lf 720652915320127496) (lf 4899151881) (lf 4899151881)) (lf 4899528711) (lf 7315742797) (lf 927848736225869854)) (node (node (lf 10182981046450943836164) (lf 792721504877281294) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8781650092016033906830) (lf 2105589) (lf 711652307900809240)) (node (node (lf 123705863954585) (lf 1098992669026058320) (lf 123705863954585) (lf 123705863954585)) (lf 2023623) (lf 3211559) (lf 927851479636181020)) (node (lf 401453) (lf 1585320401457348688) (lf 3342691) (lf 954876376337989690)))) (node (node (node (node (lf 1106053) (lf 9371864833728054919240) (lf 1106053) (lf 1106053)) (lf 135252682358934) (lf 1925315) (lf 3359103)) (node (node (lf 1946263563) (lf 7674701293364533772296) (lf 1946263563) (lf 1946263563)) (lf 8560262142083443769540) (lf 7315726417) (lf 113262784528442)) (node (node (lf 1237127) (lf 9002947938064399990804) (lf 1237127) (lf 1237127)) (lf 114912858317001) (lf 17249059040) (lf 918817891968090136)) (node (node (lf 161635054706722) (lf 140753326932024) (lf 161635054706722) (lf 161635054706722)) (lf 1008925627771322520) (lf 3506497) (lf 1008893184392511518))) (node (node (node (lf 4630585349) (lf 1071933684510777356) (lf 4630585349) (lf 4630585349)) (lf 35738356228145) (lf 16443547845) (lf 1143997876692082712)) (node (node (lf 113810124955787) (lf 792721504743063564) (lf 113810124955787) (lf 113810124955787)) (lf 100344827885064449117683724) (lf 2007253) (lf 918844288233209928)) (node (node (lf 972861642219094152) (lf 10737877030) (lf 972861642219094152) (lf 972861642219094152)) (lf 102762974726248130400632900) (lf 3408145) (lf 86865713807388)) (node (lf 128654337392778) (lf 2056395) (lf 3539277) (lf 109955995090988))) (node (node (node (lf 2617319431) (lf 130856850292846) (lf 2617319431) (lf 2617319431)) (lf 125907840344261) (lf 1925227) (lf 123158389325852)) (node (node (lf 1225023082331226120) (lf 1153029266142167052) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 8707854107422429315212) (lf 1693417238545760312) (lf 1144037463741677664)) (node (node (lf 10551960965571011592206) (lf 1098975076840013872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 974871) (lf 3359007) (lf 109955995090972)) (node (lf 12819243151) (lf 794719) (lf 3391835) (lf 1144030862041055276))) (node (node (node (lf 10268778629) (lf 7674485120582419595272) (lf 10268778629) (lf 10268778629)) (lf 13490512007) (lf 15906726093) (lf 10939220012)) (node (node (lf 14295441557) (lf 738678309751390228) (lf 14295441557) (lf 14295441557)) (lf 5436465229) (lf 1941725) (lf 9371657641756916432920)) (node (node (lf 15033704600) (lf 1099005863165591656) (lf 15033704600) (lf 15033704600)) (lf 6510288981) (lf 3195179) (lf 1144026463994478620)) (node (lf 1378164162030886946) (lf 123709622460577) (lf 3441009) (lf 1144030862041055290)))) (node (node (node (node (lf 1597573) (lf 8265096220299510841420) (lf 1597573) (lf 1597573)) (lf 171528109367320) (lf 7047258181) (lf 3473791)) (node (node (lf 5167751181) (lf 8781587002582412951560) (lf 5167751181) (lf 5167751181)) (lf 8560262142083443769480) (lf 1657385143260282928) (lf 139646432919587)) (node (node (lf 10330428896601853558792) (lf 765702107344224292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1008921229322191048) (lf 3219847) (lf 1143997876692058136)) (node (node (lf 11879620745) (lf 8781695128555888640080) (lf 11879620745) (lf 11879620745)) (lf 680011) (lf 3195205) (lf 927828389891932190))) (node (node (node (lf 4630683653) (lf 116009215361044) (lf 4630683653) (lf 4630683653)) (lf 1441187619047669808) (lf 6912794663) (lf 4496654364)) (node (node (lf 13892706439) (lf 1044923083876270092) (lf 13892706439) (lf 13892706439)) (lf 130305886871749) (lf 17114783987) (lf 1144024269602144328)) (node (node (lf 2080612379) (lf 801734202898137130) (lf 2080612379) (lf 2080612379)) (lf 9003002018649834406084) (lf 3178773) (lf 954849988058529820)) (node (lf 24741897609229) (lf 6510321749) (lf 3457359) (lf 123151745237036))) (node (node (node (lf 10134560903) (lf 17181696038) (lf 10134560903) (lf 10134560903)) (lf 8412670172896167502018) (lf 16846266603) (lf 139651063988252)) (node (node (lf 10403094675) (lf 9002947933666353479692) (lf 10403094675) (lf 10403094675)) (lf 100949364644900102929465358) (lf 2056435) (lf 83567178907672)) (node (node (lf 88521357615255) (lf 114359947362360) (lf 88521357615255) (lf 88521357615255)) (lf 1777863) (lf 3490079) (lf 123151745237020)) (node (lf 16040583339) (lf 1843423) (lf 3408225) (lf 113254932676666))) (node (node (node (lf 1138699) (lf 765699906710355976) (lf 1138699) (lf 1138699)) (lf 40136939708425) (lf 8523735147) (lf 4496818220)) (node (node (lf 1677910035) (lf 87970862792724) (lf 1677910035) (lf 1677910035)) (lf 6510223439) (lf 14093884496544902398014) (lf 918817891967926296)) (node (node (lf 417827) (lf 1062939679261130788) (lf 417827) (lf 417827)) (lf 6510288969) (lf 3162419) (lf 1144037459110920220)) (node (lf 1466533) (lf 8302034753247350751392) (lf 3277173) (lf 1008916274136809536)))) (node (node (node (node (lf 1204363) (lf 9371954912317672259668) (lf 1204363) (lf 1204363)) (lf 35738356244511) (lf 7852564549) (lf 107212584615960)) (node (node (lf 13691363466) (lf 720654015100207116) (lf 13691363466) (lf 13691363466)) (lf 5167996939) (lf 9224480056519836713138) (lf 112163272884288)) (node (node (lf 10330573028832560988168) (lf 882795697656070180) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 123159329734856) (lf 3326211) (lf 9371864807339775852568)) (node (lf 11812503688) (lf 614427) (lf 3375433) (lf 9371846796239801221150))) (node (node (node (lf 11074084997) (lf 116009483894820) (lf 11074084997) (lf 11074084997)) (lf 1630403) (lf 16040911047) (lf 10939269148)) (node (node (lf 3288457229) (lf 140748226920460) (lf 3288457229) (lf 3288457229)) (lf 121510062301325) (lf 2023655) (lf 1144026468625399884)) (node (node (lf 10671579275) (lf 1044928582776586282) (lf 10671579275) (lf 10671579275)) (lf 9003002017000365523092) (lf 3424537) (lf 4295327772)) (node (lf 59926672416805) (lf 6241820701) (lf 3424597) (lf 113254932676652))) (node (node (node (lf 1677795335) (lf 1044951125986181200) (lf 1677795335) (lf 1677795335)) (lf 8412670172895966150788) (lf 16040943819) (lf 107212987383838)) (node (node (lf 46731190509587) (lf 1153055654421626892) (lf 46731190509587) (lf 46731190509587)) (lf 8781650092566125297862) (lf 17249034477) (lf 954846689523630104)) (node (node (lf 8191210140627843104918) (lf 1044942876427747396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 2023635) (lf 3227941) (lf 113254932676636)) (node (lf 130854635782286) (lf 1843297) (lf 3514795) (lf 954873077803057210))) (node (node (node (lf 10403029131) (lf 1062937482117349384) (lf 10403029131) (lf 10403029131)) (lf 99135754527527676485877768) (lf 17114718443) (lf 123158389325868)) (node (node (lf 2080563207) (lf 140748226986004) (lf 2080563207) (lf 2080563207)) (lf 5436448841) (lf 141304358953199) (lf 83567179153432)) (node (node (lf 1351717) (lf 1062942977796014122) (lf 1351717) (lf 1351717)) (lf 5973286937) (lf 3178809) (lf 927828389891768350)) (node (lf 16443138213) (lf 876645) (lf 3408249) (lf 1008918473160097856))))))
set_option maxRecDepth 524288 in
private def p17807 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x51222fc37b07c9114627b860f0c2210e62c38232880309ac14b43ff87aa087c09d815087fb0a042de82c58c1a168215cc6030b7d08661df832106de0ccc4e589a883df0ccc08d81dd8b7a183429e41d782a20d3c27b41cd866616fc3018549028d06c621c8502835b041c09641958c1a151a0c7c5dd0bbe181a0c2c2330303153c040c6110b0d01ee0a380398a9e18442a2403387ae276a014c3c9049a0ce2005c2150702047a001c4bd0a09000607388830006222400081b1037e06f4443889510d205ec28c400180022212004c607000f177c2a1400181ce220c168888b000205c4014855b0c1215942bb818d001607b2002c4630a550006000888f05a2222c10c888702f6000c44480e7110605c4442800510de076444b84350066063a002c0031112039c441888505a2222c000888f0432221c0b880a500a607740c684610aca18242ad802902f6039c44181bd0a2e020443440038002223c168888b01ce220c0b8889b1132108424e80030432221c0e581cd10de221444b8053086a06542b285670c12182c2ad857903e200140c34003910a001c44382d11116226c44c849d01ce220c0b881ef0afa17a42b58573001221bc0e9889708a610d4001400980f6014c15c81ac800f0b44445889b11321274073888302e2072c0e6886f110a225c029843503de278c0ca4003832a00240d64001910a039c44181710072221c0038895083a11440dc80010bf615c40d58003001206144d3818c800305c42af8569030a00040c64007800e00e444380e7110600a40c8855b10de18240ed8514800f00e444382d11116039c4418171036222240e781d110de225c229843513b215942b386090c16156c2f184ed1132108424e8187000e101201cc0e7110605ec0e481d71112225c21a853900671594304855b005206f40df857b10d100a6073888302e206040c18029007200d4019841d084222444398869112a2264162845e85a322141ff83fd0ab618242b6856501ce220c0b884e3031e0634443840105a10ffe1ff88231111028e04483b4813f027c00880a287ff22141ff85650c12156c1fe43ff81ce220c0b8818f031a10d4029889287fb039c441817103f607e444c8873084200d40c3419180a605c41ff819107fa10040c189dd13cd0ffe0b885650ace1824305855b0ade060c1ff89e780f606aa4f2c3c306750ae6200819481430ed44d182b9014127764f2855a8b37174c2cd49a78bce156a449c89703a621ba412c26f004d092611d832d0491208e0be80e7110606f40d881bf10d2221c2bdc8950a3302044f34515912e10d422985148a2f039c44181b1035e221a277c38506d9039e2778885110e05d407381f71116063c2b385170af213bc4438175040621cc06a81f1093a27b228ac1750aca15b40c882d1801206aa073c40309de2214443817503ee080c445887301ce0354004851481cf13bc442888702ea039c2008403035615bc2b885170a32159c2bd82d1031914560f889e303191446288800c89df1454449817909de05e44f3451591262224040808713b910b628a800c81cf224c444817901ce101c2168895038206d44348887010206ba271c173031e063421a8053112e076443740e791262224101887301ce00a4018803710d222442718895036a208c44344e3858a138a411c89302f2020405082c509dd039e449888901ce22540e081b510d2221c040889302f213be0d78461134d039e101887301ce21a410281f71132222c27182ab058a2244289845a89c701144118825014213bc27189a284bf08f4162825e88b708ec20f832d0495039e101887313d6128444988890366221c0bc845b135e208c41280db13e207dc44580e7112227a427182b693d308f412f89e907960b061c2833a856f0b0415b83b481cf035424e823b083e0cb4289824b0132039a4f8c893111206cc4438179002206ba2fcc6090aed039e25380e70a3b14742fc49ef847a097a2fbc5e90bed144e06a849d02ee1654289857703e1179e30485648a4314642b44459880a14842f3445788ae11641da489b89ce226a449c89313db081444c49eb89da22624f4c23d009610c412d49e788b606ba449c88d0332224a29cc173031d147628e853893cb18242b649e38ace278630585789127131444942d1801607c2165c2d1074e0b2a4efc1730329118e2fd855e8117118c04581ae93bb21a405f886e93b70f0c1c183f693b305d402981908a4b18442a74523885613c20c9c04f0325047630286070a4614942d2854304fe0d3408e49d78be616924eac3d706460e0c1b649d387ae0c4415082e093a326b40b28299827e009a0c9c43303250a4e14c83570525117e11e8335085e097a22ec45f08ba0ed24e7c38d025d27361c681309397175c4e4c60d0b79271e1df8331028a27162df86030a91270e1dd814507c627062a3860d0bad26fe14e82ac937b0aa41734349869e0d2427b49bb87b209ac150830f05c126e613582e4936f09ac1eb831305c126d61eb8315078a0fd24d9c2a1058d26c62a786110a75155e1ea813b09a6054c099c4f70aae177c30c412982660d6c09449af811206ba4d6c109027a05924d5c427089911be2378471082126a61e7836f076e0f924d3c897112a123444449a5879e0c341bd83e887c30dec1f049a380fe020c1da49a182e206124cfc0430139) (q (ReplayFast.packedGroup 6 0x13324e1c29d05a516f61dd85bc911315f42df80f104b51846024825a8c1b15140a3460b8a2215fa304c21d0415180e15a83b48c0310a412b4529885a14a22f9c03d00820ce22f4c3c307e9178e1e885e28bcb0f3c2f4407b87aa01ea0e6c3bf0399153e1e7854e823b0dfc08e45d187ba27422e7c321138d17361e789c28aaf08942ab43e9879e2222125c1670e5d054e1ea8152831b05cc0c641f1879e0fa20bbc17703e107b60bb81ec835705d40d542478476091a0c1c23b049505c60b8818285ab0f4416a433386420cca197c321065d0f9e1e783e689ef0f4c27b414f87aa053a0aac3d502a913e61e984f889eb0f4c27a44fd87a613f216dc3d105b50b661e882d885a70f4416942d787a20b5a0c3c171030d10b6305842c8b2f182c2cb455d8c1615722d5c5f30b5515d62f985748a6717cc29945c78c06171a2e5c6030c01172630685c88b5318342d4459d8c22172a2c0c6110b0116162c2859c8a23182428844058bca10121d1c5d10745172e2e683a28b93173c1d143518b960d422e3c5c906a1147e2e38350801b147c0064a4d896627c6269813b13e1157e1e7855e82a30f540a845bd86f60f8e1e783e287930e141e485bc89f70f4c27d42538796094a0d8c3db036122161ed888488b700dc22d49bd87b226f212bc23d04ad097611e825c893f0c9c24f49af82f626ba06cc32901b10fee1eb83fa87f30f5c1fc43f787ae0fda1fac3d707e90cfe191833e86730c8c19c433d86460cf212cc23d04b1267e03f899e84b708f412d42e187b20b820d7c17b035d0b8e1ec82e285bf0f6416f42e587b20b92173c3d905cd142e1ed850a8a070f6c281450787b6141a0b1c3dd02c505761ee815c82bf0f740af416187ba0582282c3db0a0914261ed850894870e24521408b82f6022a4dac389136926b61ee89ac82cb0f740b24a4b87b6029405487bf045209ac24382e7075e142a524c26d06d9178e0a7839f05a90f861bd83cf023e178c1f04a4785420b3225dc22b0a2d094e19184ab04a506c625d81b0944712cc5114a45811a0b32521c3d7078a0c541fb4a4187ae11d423e87bf04d60c4c16f83a707ed28fe08389ce947b023416445df8b4214f408c834d061609fa2d6c5df0b590b1613189bf04fa0b142d44a3b811a052a51cc77b01b604dc0a3449388ea124a51bc107025d117e1e7845e8b4b17cc1a585a504fd0f961e783e48013047c00484cc946b0f1418882c693730f4c2a88613029e13d405280a908ea26e24f3c0ef13cd28ce1ea80f902a128c61df80e10af128be0018168945b0c1c24c4a2b81b616fa514c0810461136626c84d70821168e30185a28b27178c08b454d8b261532228c3d309a61142513c4cd0bfa183e30883d30c1e13da441c3d71105075e1dd84d3027208940eb8345068604ca512c4bd07b611d4114850a8a5713541ed84bd0a5528861ee8a2094471f141c3c4d500050cee1c3833a80070f741158002944308b40af49f589a60f4c1ee84f709ea087423e89f502c50cc61908330943f0f741e3838b02ce0fe2500ca01047107be1df80e103dd27961ea89e4943b0d3c2664a1b832a162250cc4b30f89285e1df89f2942b098c13f4a138b6214b24f4c3c113d12846122827a941f0f341e587bd141b09143e045d393761efa28dc00d0ba6146a19dc4af067526e64dc87be916b1ef404f8095060622d2447c88f0f79151e2eb860d0a8e0522505c107139928262588a07820e0db2502c1950a5d27f6266847d13fa181229ac5930a6916c630885b0824300ec04d411782420d1408b4a0387420e4c0a34a01823614fc2c545bd864616f24ffc09505de0332014c323005127f624c85f18be617c24fdc7bd012a052a44cc3cd09e10cde1e7889884a7094c19b42c186460f2c25782c093f304d40a3489186ea224219dc32307960cea4fbc47d093117762ee85df0b1e08e244cc899111127d605c87be93e703840a3418587aa06120c0c21f01f208cc0c083fe93e30894099c3d3026527b64ed84ca93d7111c13f49e9812a0512106c34d0235082e105836b041904ce099815093cf041c1c3812c88a312cc110845093cb05440c0823693c70f4c259822109a607a427b89dd810208d228bc3a9074a145a4edc9c90bfd160e3068582939711fc25b489b88c617f22e2c6110b8a0d4225bc4b70976104244cc4ed046d16462c98590912f185c2dbc5f30b6d2256033811e912707a411c489181c2046a447c09f012a22fa445c095117122261bc83bb07c9221e23e8492910b1434441c3c707f10cee077833a90e70df4437c447099921a603380009047019c08c455f86ee0c241f1445f8776117a2a7c5870b1e18442ef854f0bba157c0a845fb864627922acc5930ab117a61dd837b08be046c2f1c5d90a7f180c29f453b86a214ec30885c4830b06140a840818102183a28cc5190a9d16fe191833a8b7b093419b457d86460cda2bdc5df0bb915e609c81468aef065429e407b826e03e403d81508ae726c408d456f81f20ffa2b6c3db045a14122b5c54f0c2215a62c382348acb11d424c455f868a0f922a1c47f0821120e23f8483082114ae1148504839b038419081cc83af0f4c0eb45198c22175228bc10d02bd075e1f285d50c22153c30781d683df0dd419081ee8a2b08cc276c5dd0bbe163a271c5d508c718443074461817a) (ReplayFast.packedGroup 6 0x168c2e582530f76019c53f42538de61cfc3e1830d0b7a0eec070837b0bae272419984a10baa149400d825504a60d6c510877b01f204dc2b6814e84ab1f0c379873f061a16f42ea846300361f1428784b310a621444b4888f079a0c3c3df82a70c0613c2129c6f30e7e1f0c18685bd0bb214fc070837b0036094c08c80f501f228843bd425389aa1f0c379837b0e7e03841dd830d0b7a175c4e483310486175423185b1003601742e6877b04a622d412a831a84a713541e68a7104a60a522e6c5bd0baa14941bd80f9026e053c05e85cc905b0e0437943fd848a0ef41fe8330905702a42ab45ff93da0cca2f7c7bb00ce29622efc22514651706169889709e915b625e8a4a8a8704341f5445d84c602a41f78a8283bb077419943ef8b4609fa1f5c22702bd09f61bf84a1067e090c1408a8104f90d4625e822b0a15006e00d82e90de605bc1f583ef06a21ef41c0845d0f821cfc1e0809514c6052c2a581950b56150c3df83130f76019c22385de8a8726fc12184e5895e15f222ec6f307020d443de83bd0e7e0254070814b0a920ae41988333048a12843dd83510f7a006c0b783130f7e0a74379873f01c2025404f83bd07e60fac174845d09aa13c4232814b056216ac2a544df8b76170c231854d09ea0e840a2445d8f8a1efc23e88dd0cea19e422e844b08921364244845509e1127e26a856c88bb237c46c84c511910d4600d816f07de0fcc1f582e90de60c5418887bb0f7e019c1bf8263088e09fc2cf85a10b4614942d88463139217bc1a8877b14461cfc22e87c1095e15f415d82a709e1117651180e1077e0ccc25082a709e2000c23288870f8902d625980b486a303e405485e285bb16dc2aa42a789a2135405a87c484ab29ec11584bd05ba142a129c3dd0cea19e42258449021a08ac25e850b06da0c9c2a14201869e132a05ac47d09e90166020803b0595006e0b4810d00360d64549401b82d202d43dd816f078e111c086830b0e7e006c3de809f012a23441138213097e26ac22684290afa2834465401b82de0f1c1fa86f3016a1eec0338381088e0c2c000816915121f14259801b0be601d402c805513a61eb43df84d304c611f413f84f508c6167a00dc6f3016a1eec0338381088e0c2c000873f0f820efc07085df13920cc4121820100ea006400d8055013603cc47088a5121202fc0ce8902840300ec27482ca816b05bc1e3816915121f1439f83d70cea19e41c480b50f7a027c04a8305105a08045318253021a098412a89d5097212fc20884d9054e1efc23e88d508ba089c0ac85d100da016a153c2a7076a056417042b7878206542d482b684c320b41e087c504c209ac13687bf053a11f416988d50b6612240ca845d026a051215bc145073e0ab2100c7bd060a1cfc04a809f0f8a1bcc3e080e1114a0804000807101e607cc152c227041508063de8305012a1bcc3e080e1114a01741008291052e0124126c44b13dd08061828095105612cc379838106a2044c46240b582de0f1c1c483f502d22a241eb86750cf2093410082fb0f7e0a8413589bb02b202bc05a82a500e2094414842a58136009c16682c90652137c15b424d80520f2412684e5058e0b2c15282858086026a100c73f0f82127c00080710f8a2a441a686f30966043407083bf070219d433c8285131a217c19985c1139214cc2ff84c708820a3c127890b097e0db41088861040220ea485c10d09b2242c0798329027a0db41da84b9121f0a8c208490b921e1394254890b082212441518a4501a1217e03884a1098a2a3c086824f051a217c484836d01e612e425f813d08221364537498d822e241c42d853d01e60db44e4801f097212fc198809b08de29d2142c0710e7e1bcc3e080e1077e1f14259838106ba0a14135826d0f7e11f44c68a95098a0ccc2dd85b108c62a3254ac909152a265a4c6c907131a2a560798489027a117224fc6f301c20e0402e810d0f8a12cc33a8679093e0d9c549c22704252a4637984b301c20efc19083810cea19e41a8849f00ba046429e89c906620ccc12184a1151f0a3c225844909b207d4208846f05460b1a24fc3bf05220a5c121824f0882112419884d90b8627242a685ff098e12840fa841108de0a8c51d82cc83eb12e40fa849e86a30f4c130826b06a2171c3df85b70c2a11f4546c2d315170e7427a4a89878e143426a83f506b215b212ac07104aa0a42543c50d0a55174e05280a90ba517a61c185e88a7714ec08c4a85896613d2541c5530b6a178a540c34d098a047a52cc447050209fc121834d0696046426380db14b129fe1bd8447050209fc1a6834b023229f619684c694f704340b2821d04561eb43e28a7989a629de25984f694eb090c1654a7187ba0da4130835d04d60ed43df829b05a60b5423e80a514e21f12539c04104b129c6116816494df0a8c1da4039828a00e40a74a6d89c60f924f5c26313d529ae257833e94d30a8416f4a67873e0b5206cc10901b1299610e816494c7036c25785be94c3146c2024a5f8af21eb252ec21d14ba1f1452bc50d14ad297611287ac94b710a412d4a1d8a7e172c1c08a1d112107760ee811894a3111c14041a5888206924e3c5cb138e29441218a5989420cfa527c11f0a7e293a52bc4bd14ab13542824a53831e07c2528c447099d293e2ec81f093a317540f849c78b46172c223827b0696))) (q (q (ReplayFast.packedGroup 6 0x48c1e3801b07160fd4174873f077e059c3bd8137136a0c443dd87bf03121832028c0610f820c8439f82170f7a027c04a88a701c6037c1b980510f76091422388cf0c022362028c123078e006c1c583f505d2059c3bd81110cee19cc13a8073139e0c4c43581050f7e02a409988a100a202ec03480770a51085e09183c700360e2c1fa82e9064226d418887bb0f7e0dc413184470312167c13f805d0265062600d812302ce1dec29285b108c609a2099c01b0246059c3bd80a907aa0e2c1eb812f031203d454140618f82048c1e3801b0e7e059c3bd813707160f5c1f9850d0f8a0dcc03087bd013e0254182813301b6049c2e78243048a1eec130829082671cfc3de8095013e1f0409984ad0aba1eec12b8245119504ce091801b013e1cfc3de80950f82229446284b3077e059c3bd813707ae235c19684c511962344214825700e6273c0a487ad01ea065426989b880c31f0400d8133024e036c091850d0f8a12cc1b983f30e7e0efc19081670ef604dc1ea81110cee19cc2e987bb0616111c000806500c2297405e827707de15442a981950b96171c0a284cd01fa023c305821687df006c08886770ce605440a980fd014e1444216857f0ace085c0c6897a817b0efc09b83310b9e16ec05e852502a504ce2e987bb0616111c2e987bb024614343e284b306e61f0c02e801b02461cfc0b3877b026e297409984d30f5904ce09984f7069a0fbc30a45d3824614343e284b30036059c3bd85d30aae1eb23e1c01b02460e2c51b46f393820f92301c57b07c917be03e809a8bc7017409845bd80ba16ce08381308acb09ac16f412380360cec091455d856e006a29dc39d0561134614e859c86d70dac096449387620b321c3c26313850a0612e842b059909b60b280ad815a02cc01341898036157409780f506c228242e341238f861f041db826d0f76048c06d873f0abe175c0ca8a5e82471f0c3e0826d0f760edc2af85d90b46172c2eb8195088e048c183836f003604a402e828104fe0914507834b04c61ef426387bf065a0f64150873f11fe20dc28784d513f20ed2091c7c304da1eec18387c1076e0dbc00d83e30bae065439f8189024605b424987c30f8209b43dd8189076e0c1c1b783e3088e006c09385db0be2175423185b1063a1efc000826306a611f43e283871449124e06d8227017227e40b2435385b20a9e060849883131f0c13687bb060e1f041b783b707c617642d1801b0cea19e40c4805d024a01bc035816d088e09fc13182a683131cfc3e1826d0f760c1c3e0844703121ef418f809f048a025446886011195062600d87c30f8209b43dd816d02060dbc18383b707c617642e5812f06a6157422385db0be2175423183cd03120a8429d87c50a1e12cc26384a1092613441d984f7043a02e40b2449387ba0ed4278815908ca124c173453b87ba13541da81590a75062600d87c30f8209b43dd816d02060dbc18383b707c617642e5812f06b20d4c22385a30baa118c18e87bf0002098c1c3827b03121f1428784b314fa24420c4c3dd0baa16c40c482d905aa11d414d850b02b60ed20c4c5db0be2030424c8227031115761ab8369025d0a9e3df80b9044e1742134c2630152178c134834f054d14f605280c10aca0b9a29dc48705cd137e2db85da88ab040c09842b5869a0b52136c01b071a1f0c3e083b706de1cfc03983e50bae065413681310252040c51c426d80361f0c1b783b707ca175c0ca807302da040c4e780db13f61f0c1b783b707ca175c4e4801b00e605b408189cf01b60cc41218333094203b407483dd061a06542ea84630b620e3433a8679079a09b418787bf070e115414a844b08920ad44fc84de856b0f341d582a3056a0db427884b70a1d137e1e683b5064e11bc51d82ce88ab19d433c826f053229c21c3c4d514320a9a136c01b00e60e3433a867905220a4c137826d0896009c26c813f14e10ade0398a3e84d3094c2de87c484a711f4106c2d905ae0d340fec39f029d062623a850a81a71154239401b84a6006c069830b060a1eec52187bc81a7094c379801b105a0f1c0698383110a298c3e284b303fa1eec0338447031204642a0800713ae181c14084c7048612842be41fd8036094c1c188850f8a0f1c1fc86f30e7e298c019882d14860c4c52087bd013e1efc27380950afa22f412181fd056e14f20fec29d012a12842be824305120adc45b85b3098a083416940d38f82034c3dd882d0e7e1bcc070806704a6111c1fe87bd077e0f1c0c481190a7a15040ca89c913ae0cc413f87ad0486098c09c87bf028a0c441508a3c83131bcc033801b04a620b422380f5069a0d3c07c827f0ef6167c23187ad13ea1f140b8c50d070d034e39f87c1077e1bcc07083210036094c1e3882d14860e243de809f110a0fdc04a87c50626209c2598a410f7e137c19980d300be03ec134853a81a71cfc3de8095013e006c455818d0ace15744f086f30e7e027c3e080e100361ef404a88a3094a128c0b888a9031207f407988b101a605da2deca2505b1094e12987c10de61f0c1bd873f061a16f42ec85cb0b4614fc1e585ef0f86094c3e083cb0de61cfc18685bd0bae06541dd838514c627ec12987c10b9b12bc1e442b7812a0ada2b6c07d04ab094404d42538e7e1bcc07087c307760c342de85d7032a27e4379873f0f860c342de85d90a7e) (ReplayFast.packedGroup 6 0x10342264845887611322ffc3730bfd17d60f385f490870914383483d8966134c1128a26907711b424d45ed88da17b2159c08b07690abe1578391056520e62318a7685130a2452d483781520b5241ac95b11f6045443f483381f20572409c37306fa204a05bc4b3104102c605882e5016e009a416c22514f120a60a780a505cd02be05480ae863f0b8c173826b063d06962208292823f0e0408f84cd00ba0692410c0f913e110061c48313080110e611184390a4a118c410482783c608e23dfc13b043e27922f6c7bf12b514ee2f585ed08c616a427b83930a7510e610a84388c1f12cc111823713ca161c1d0860e9043088c53b83a114651f2e1108a2908a51f1610f80f9104e26c400547bf931e0fcc4c547bd8a4a118c0a983a114ed1eee1c08215099900261c080088ef704ec10f82a88beb0c1404b846d0566126c2d6c5ad0be91bce3c180a90f9519f62868a548ce708fc192836c8ba711b424b436b86b20daa2b8c10500b508460838211026109be137805a899f12cc4fe44c989920d0c267455d845212f40838212816302c44de449f91060d6424f45478966134c23e85c084630794118435b87120c4c1fb416182c605841ad83a907ed148e086822702c514861de855c885f148c33943fd86e20ff20eac42f03a914661e285d289df0434510445389a6088453b443588fa0b4c27c42a98ad6054a139c2e505c609cc1544421864613ba108c35904210fbe17683ee87f308f41208a34874b0e0c1e1857c86cb19f423e868286c701cc11e823f071a0a521aac22509ee0cd61a78150851b0f6c192823f04bf12f4503422f876e151c16241db8d7e1adc12286ca8237085408d41d5866a09720e6c375039906be1c5888483270f9c28c815282e705cc0c9405382f606bc207802680630d941b180310f8a0752018c031074a0d543dd81f703f607e42df87bd10722104421803503b6061c2ad85e7031a013c0298821051a20d20edc4130846108420e885d10c6011c12f41d587ae0d941ee835502da04b203cc5dd135100c61fc8079006220d441487bf1092211c11781b310960754422407980621bcc1fc88351052212c0ea81db108a213c4218453086a01e429085708de70f6c1ee86f30f06087c3dc46f3844608843bc40318ef60d8c1b2821103f207dc0fd8833107a219442a8857006210840c380530de5209e09d8a328f8b07e410847c383f2083a3dfc7bf10a613a442681bb039221123e0c799048a1e4a3dfc36306ca084a004c0f900111ef61eb83dd02d51eee1b183650421148629085388f5b013c4ef477b87b60f5c287428d87b20f7403e828c8e7f014c4ef46f38ab6179c0c6467986f207c2162c36f058919de2a383e687f30f5c1ee816c851b015405d41ab87160fe203cc0790355010614684290082097206bc333138a27a2042c0d7010a009a1bbc37703e119d638683c90e1d0c6e259831a8ce71cf404a87b08c1b111c35a460b8c020c1c18086ae8c031ad417986c28bc714d42f045df812a03422e9c31107e9148e04980970ea10a164d1828489570f2c25585230af90ce64d183390135052e1e1838307f1050e0a183950295170e1dc830107c516f61bc830714a621ba2a9c5550b6e154c1ea80a904c6171c1cb82d482370e0408d42d3873a0b4a1f7c29d08fa0ac41f784f48637132c44d84f480530c74014831a85c326b42de81650ba20ec413982e08b7b0da408582e105530aa4013458585ca0b8c1b4850587620592014c385005112de1ac85be8673010c0238338853303640b1816102160a621d7c4b70a1104f628289cb0a0d04261d782c681b304f4084815e812304f406c400d812200322bfc44712e115ce04a83c10291158e07c8573146510f61c983e4887710f421d836c87fb0bf41fe455d848a0cc2294c3810b9614fc266834f0235116622c85628a370e241fc4511861a0f9a281c3790de511e609c814888ef03842f24461817226ea225c01100e9077626288d8811f03e409b837501c20efc0ee83330b76170c292854d08c2053a006c095011e091c2c2800c80bf116402f800c880b146c23c8477080910ae12083b4858b0edc1f1428f80da01c401342698892112c208425b880a166c12342578896093c1474217821a084a0fec0a903fa0b5a0aec0a9029d048e09d85de81df10ac12d40af8a06141423a821d042e0b6201cc027027e02bc0ae401b803600e407782c480a3029410e81628073014409182690f7a0f1c39f82c501b61f041b9801b02460e2c1fb82e9077a095c3bd80390f76111c2de83fc807304dc00d812307160fdc039831302621efc07a8095015200e2162c12300a2006c1c581ac84af006c08187c1077a048c1c58257026204fc02e807302ba1eec04a82ff015e0dc412282c50f7d0936148824d052d12360398a0a87df16b430c42b593b6131a134c7c10642014400d812307160f1452183f70f760ba418883710f7e0f4413188850f8a111c259847d04c216d430a8a8c84c3168c2e3827f01ea178a12bc01b02460e2c33a867901d203b4013806b0261085e2dc855902a504ce2a285250b62018615a814e80a3006c19d801b02461cfc3e083bf078e059c3bd8137071601841fa82e900a2036c09987bd012a05142a2854b0b6214cc2d583730b9e09143dd83130f7e02a414e82d7031327fc24682b08267)) (q (ReplayFast.packedGroup 6 0x15e40f9835901b601be51b89ef00de01ae05685d080731afc35e83c70716059c1fb810311362344098812d063201ac074803884fb0b0440c411b8bb214fc2d185cb10020f7c1c08215022205bc2df88190236203c03383090a3a03e410087a504fa089c28b45bf8bae06543b78a310fc9046e2ec853f0b9620041ef81110ede05bc2df84a10236036c16045bf870a176429f85bf0f4a27a41e58a2a8b7f0eec1c285d7032a089c28b87e512f616fa33bc5911125156640c855581b623822a8c3bb0272024c33b42d78ab2186c2aa85b7015211f416b43498c261544269834907fd083e09c820e80bf018c02f435189de0ecc1a842d984c60bd416c49d1876e1db226bc13702a208d41a785870b12118c0ca8a0309ed07d626b81f485df0eec04981e305dd27360708330937f0eec2bc49a7877e26fa08dc2150402046a2c2c0b908ea161206bc0e106ea035a4d0c1370ae505161df80e1028920961e08095104909f613e80db022e0464262811291bb0f2c1da43e780de04ba177c17707cd04ce09b809505de04ca307c0f9042a183a445c103111513c60be820a85ab0a7427882d491a301cc4e645938b260f9228ac51508bd133e17d84ce84bf0f6c12f485f887a08d23d6c4b311a220b2016c02d0f5a269c4d044c386fa0bd42d1853f142a130c28e405589660152301c3c510bd08a63018234842f08a425e8216912b0c444f6488b82ce0e2c41b803d02bd1db61bc8a6d08a515a610a8450866b088c19a85688bf304342f1c16f02bd096e11d825a8abf0354072451d86fe225224ec0b902de148a20bc0d5065a1274072851d094d091e236824687730edc1dc83bb0ed9064e0ca85d707cd063e09b819282ef178c06640858bce17e43d6840302ed01561bc84470abe063c263403d826204b402a803d010905ce20b8173048e165c2b345b9868a0d3413f411386fe0d34089827e89c719e42718452841f17542c0821b03d6083a29ec5b108c60b5a285c381042a132a284c0db11b913f649388ef065a247a030c5b10a4a0182181c3b906060f9a278ca1313fd0e7e1e584d509e1033e18480ce869712f428542d785b20b5c1a58a8a85b70be429e85d5141614220aac15502a60d341a7839f07420b6c44b84fc83130a7417780a90782025409b814f0b7215442aa85a90a66062241bc10302ce058a3e2c30d06161fda2eec1e90bba1442064c21f02760de43e28a330f7e149406489d09053027c445407b81c201ea409c2230f790da607a83691051154e2a98225043e201a2a9c7d704461faa29ec5b10a4a277a284c3e703e20e44506420d815214942d889fd043a142423a820c85bb27f42ea82dc8a4301b4137449f8a1a127a27dc37910250dc61b8852084c30df4130435385f60d4a24ac0c30a79035e1df80d686730c8c19c439585ea154a1aac47509290d0609d84630a4a134c1aa42dd81520be427d81f1072a0e441a0815305ba20da506c3450b71282e1ca83e68b7302a42dc82d683fb02a417c84fb07ce08742ea850b0a4a16c423a81fc94130c241bb44fb85f20f9c4fe85d4866b149423184f909f60e8419a443589f60d2c21a4a079376074c18749fd8b621494054815502a60d3453344ed861a13b40f849fb842a08e2215c32508551efe07c82150f7d27e621882b704b927d618681f093df01ac51b402784a2009a4f6c2a105c527a607c811a939f01cc4e749e580ba04ba4edc30900ce293a129c0a904a5271e14f8a6093730de422389b9060e176443f89c680b70d9c02d41fd93b607f222cc459030d07f617c81fc93bf02a4106483b83ce20ea2e9c1e70ba5276e1a682d893ab079c24d430f85420c3c2b240cf80ce033a030c0a900c10ff612782c68667135422642b5856a0cca095c05d01b60ff2080c10101d204aa4e5c0ed0499270e23e875e937f038419946bb805a10740c34425848a1aea0d8c1b1084a26ac27841d5809207524dec1c3129926e618381f0936310c412e498f83021d624c6c447145925ee06d857886d7036c1b546038c06163a488c4b3144d242e10f82230eb1210e4218702887b0de42c3858f08c615ec21e48ff843e088c3f048e1895e17ea33ec88506b219f246ec4a10bf5236605289ba91af010c07945b98b7215640a748d589420cf2468c6150b96131a45ac4470db122c611a8a1b029122ae11188a593ba114a21ec43d14ed0a0614082c891470e440a4489b80de03b4094488f878202640a4488783d6086a43fc0db0a5121be0f482348ad7078c11a4387812605220a8c56b02a10bae175838690cb120c2264863897a08a41094563842a158a430c1e901520aa242fc31107ed1dee054877a8e330bec185871884030d14100485d890e1132099c0a9053a04cc0a448558782215242bca1b0471215604a814910a706542c48892865f09141b983bd065d12e614e82b087b312fc52443278676207a118c3d904d60c9c25c836c8103114c040823090a30df41de8245065e131413d484f83ca174a426c2fd1421150618280970a820ac2425c09708da22e2424c38906260fd2412c2ef137d17ee1c185fa8b5f0e2413583130521169611f88248a83033429a85ae889b12f4114850a816309ac05842b1860a025c23682b0801300242d28540868f0d1c2e44425884a11323f8c8490fb6088c3f84849843e089440648478812) (ReplayFast.packedGroup 6 0x65c4c088eb032225e2020c19d0082260c42c832d087626ac4c340fd9206067448440b187160fcc188812d026204ac3d840a787160adc0398313052210040248269090202c2017c1990e7a12cc31a863700360e2c1e38341149a155c2fe859f0b7617ac1a680a5014e02a419d87450e8e066c0f4802f01aa1d041f982b700e626ec13589ca805f03fc07e834d068a0c2c223827b0f5a16e424c802f083e128c202419b87ea146417483130e861d044288872833313cc00d819903d205743bc4199820e059c11380d5091a148c27882130172222c25f840f108e0d94244818d888e25b20c4c227111501ee03d830283070f941a283fe82eb0bec0ba415588c616c423e82fb086903560aa848d01a905fe05481e903120d3416a4175844604ca0b9c47d150a151c1a3861282ab05543e3801b13c61eba0aec221114905560d780d4826711f416b80a902a9035606a86f502661df400d81e90f7e1eba099c49f0036035437a87c703d208543e587ae81ab006c1c48a4301aa1bdc36983c7110a0d6c37e86f9013e11f40f48095115e22ec0e9889f0152148c37240e593ba13e206aca430712221404f801b01aa1f2410a84510f61035600d80d50e9607a410a87cb0e79035600d8095042a22ca061c3950b8e0e6c0ae40a186fe208a042c2f508b901f610e8a5680f727042b940698aee0462027c4af073d011e0ca8572808b012412c4043804200940a0842a806f0efc03d4035878204ca015c03500fa06ec01588a9006e247c0238841107e027c04d82c302e500ae01b807d036a00ac4a48955040a258c0cc84c512bd00ae03e81b50096080c10281f70086251c4a788f5128a0354262894b033621e449681150056021402785270a6e01a40728275065626c2021c2050376066402280a1008622cc45b84c5117902864b28957098a259a022c199032e07dc101848f11f2254c43e8959126204540158085009e149c185806880870af404f403f808e028201bc03f00fa00d401b804311de00bc11d804503f6246c06a891502ea013c0c6856713c210b40d481ec808b06ec454824309fa011412184fd124e106c2cc85f70b2a179c25384030a722452021c035006e01f401f81bb1152010c2f788e3108220fc04f809b01860afc0b9c9a309c224a2061c0c312410116017841b0f4a060a01bc03f006e0114101820512de256401788f9022a05cc0fb895282e7106c20b4045807e01f40da8203005e106c102819903ee251c47a894f128a045420b403f806e01f40da803f008a21e40cc887c808b066c0cb894a807f00d443a8035006e248c03e81b5033a246201bc035006e1b6c01f80350b2d00de01b827900fa06d41028045129e065c4404045806e09e403e81b5098a21ec0cb8946807f1314493403780fa00d401f802f006e011447786db098a081c4934045808a065c102887b098a2202022c1b5123208140d9403f807e10cc0b98035007e10cc48a403f808a00fc0b98035008a00fc48a4045808a01f401a89d902fd06ce4a384c5129d05fe48a8173925e13141028932808b106c1238566807f05cc03e81bb036a00d4022803f032e22a4471803b807617ba01fc919115e239c01f85ee808b21d4433886d008a17ba0b9c279005e11b40b9407d806a245c03e88770336065c49f8491126901f649c892b006a245c03e8275009e05fc479802b022a01a42938419010b0354042417f806a080c48b407d806a245c03e887702fe066449f892b127206cc49d8249009610c412e832b03aa07fc47989370056045406a855f010a14da0d9c17f006a245c0cc893f00fa105443b8279005e06ca124c4c5128506ce101820511e6250c1248205083a250a0bfc035122e080c01a891708ca06cc28b804500fa21dc479802b02fe24ec4d8832b03ee24dc49c80d5022a039442b8536883b144c20cc1f7126d05fe0158035122e08144a18419127207dc08a8417126d01f601a8917033624fc1028559128500d60df81b9126a116c43b846502fe1b6c03e803511e6081c2b0407d8372116c43b81c3115a107423281870ab6179c2cd85bf125610cc01d809b00fa1cfc472459b837206fc49a845b033a21da2b0c6bf033a203a22dc17f08ca206c35e81b9038622b435d855b0ac2179c2cd87a508b623cc02185ef11ca01340c6892a88b7116c4a181fb126e035442bc0851255206e0dc81c3115a011c04f85ef057a2394061893c901f13142df47a58556027a35ec6bd123d1b6e48e81b91271165e2738928848f165c12346bf928606e44b946bd92c206e449d45bf927e06e44b54563812e024c36d4559898a24e20d9c1b3038206ec49a41b3928206cc4a64517915e22e40da88ac801303e41c08215088e0c2c03380090a3909f601c876e823702a409b809303c60334296852f00c20654451403980721e940f4811b10320efc09b87e5043e22c404987c88237046c19d871e823700e43d281370702046c13e880f00721e9407c8381042a145c4ed881a84fb156406d80e104f915661c080390f4a04dc08dc563043e1f9201cc0390e3e156440d876f02360fa22acc7c900721c7c3b78517042a078c04988570285145e0708558846f019c10a830b088e08dc2c585a30a7e0b062dc851c80731dbc01c881b07d217842c8886f043a00e440d83e90bae06541dd81030d7e1af43f2820b0426)))) (q (q (q (ReplayFast.packedGroup 6 0x17410c83e50bb207bc25081af0d260e1414a833d088221fa0d7c07d0d12188c1bc821504320f942ec853f0bae065431d889101ea18ec31183df044e178c09a81ae83df0de403e821504320f942ec85cb07ba08fc285820109620434210869303de18ea10cc3bb0c7507d631d821506f208f41dd83e90b26176406d80e10b9614fc349800b070a235410041f18d12188c3458447042a0bc41bb85d90b960de426684b3042e1a6a0edc07d03521a240ed855d0d35076e31d83e90bc216440ed88270ce1076e0ed863b07d2176c2f884c50ce20bdc0f289f683b718ec1f4833b0d26175423185b10432036c15b802f0d15075603e865e82670bec0994153826e054a0e7c02b129906e604b88d282e705cc48941b58c76025434641b181b627920d7c3bb13e5067626980b482e70fcc486415587a2134c0b9407d833a073c0d481b500fa05540d781e90372057431481d50d9d06be0aa81b903d205741c481af0c62221428684d5145d06be0f4815d035e041c0d8816711a106e610a88531461055632781b90c920ef414e81e902aa187410a82390b1216a4158863882ab0bec0f481af0cae08840aa847d0bd61264220836280fb06d403e864d03fe193a03ec1b5033a073c09c81db0d8e07a40ae86cb03721ae41e0809500fa22c20edc1f1033906d60ce81cf0352076c0fa83bb07d217842c8876d036a081610a889283eb19340f8c38503db08f41e584e483b7073c0d483b703b61db432b84d5097a06a41db81fd042e18ca0edc3b707d21db42eb8195146206d617c855103ea1a0a072c4d3044211f4072419d833a0cec0e781ed033a211c0da860d0c0218a410a831d131106d60d4837905ee07c42eb8195036a036c0ed89bf0c39076e1e58215137226fc32341b5879608f4535419d83da06d40e781db09aa2894102860b062e13ec42381a9047a091c2238993132e140427f8991043e092412a819d0cc909562e184df05d5092621286c6848f182c35a86b30d5e0b142ed85f1048d08163058317108e266430684470d661abc16285db0be20814123c84f0cf508164cc840f0812122c239899a83b7182c18b81a9047a103c20684890a1e26744ca847d03b506d60f683cd047a005c1208021063a06d20cec19d0aba0e3a0fac55d0c3d07b60fa83d703d907fe11e81fe83db0f1c26a850d03d907fe25783a483eb073c0d481f513c606c60d8866d043e21820fac1cf13c6211c00b801d0d6e111c0fa8a1f0c6201d4033889c83eb1adc0d482f30cae0f1c11e80170482008427484e7074a026c00082cf01260c640ed88ca83ab0c9411f838d04bd073e0e781d5078e135428681cf07b607b6001804283ab073c0ea855d0c490756353837903520bec32183bb07c6175429281cf0366085c33141cf83520bec35684d308fa2a1430c857b039e19e435341cf83521ab423e84d3150a18542d186170b6e17c407f869d0c26103c206848907a2005c0108643027206e434f809d053a02541e0882f0b9106e611e8017048200841e28315036b026c16440ff85f60df4223826301fd06ce09d8832836304ec09c8632835306c433381a90d8a05c40d941b1829a06a436281b307ae0f1c26a8042835306cc34781b50a8a17f40d486270d4208f410a84b30702132c25083a5036106ce0d986c50352189c361864b08be17540dac4630d1e114c35041b38d8606a431386a1036a192c22f81b30bae17641a781950b961eec25e819d088e1ac41c2868f14621b020dac6c30cce06a431380f90c9606ce0d486270d42085411e84770bca1b0406d83cb14d506c63608a310c9506a60d886c50d4206a4333822303d2229434741a98c9606a4361838b03661b040d886c50d42059c34784530c2606541df897b035906ce0d486c302ce279a0d8c1a90d8606be1c5828c83531a8432583e90baa118c34784530aba1b120cec3dd021a19ca0cdc8c1118606e4463419982ee0f8a0cbc3cb0af906461e383f4825b0c342a8412b8a8a15ca07fc353142903f609c837f048a025407085ce81ab111c488403988ea029444a4001800200e205ec4d5036102c614b829304a2169201cca87003600e4113874b0f721a0c340888b0dfa08544498589032a28c43e788e1014f07e41054039950e1d2c00d86810d060f1c3c18137014e1bf419d80410f9e1ee41df821f03d222c4154808d012a029437980390542274c138831108de0b32053c01b150e08540c087b8805f098c179847d05a62a12000c0a70002085400d40018036029c2b4800109661ebc003c067088e0c2c43986050c0e275c00382c08003010413a80d50712029c00083c707ae05a40868227005e006c10a85690ce219bc109835f06ce12fc058825708de136420882a3076a0b1c166813f04a902c604f87b1085e0c14462402f84ea03541f983150036085401740a78002006c0f4815d0de100be04f8451085e2322000c199005e04dc00d822302ea07a40ae80010716006c19d87b30f6a14641df842f1161000600d8199005e07a40ae81750966088c3d986710cde000415b826b01d2029c020c4a903e9000619d87b5077e0dcc3378671003607a4083838b078e0f5c3d7830b088e02c41fb8041146e000406d80ed01d202f415a8243048a12843d881f505420a0416385ef08de09cc21f89d28083049c07e8041132226144be81c9039e) (ReplayFast.packedGroup 6 0xaa20aac13703d2087c0ae82a9046a218440e80a50b1a22544dd85f108ea094c40a40cf80a2011c067824102aa0f0404a83e90bae065423c83050bc2164408382928483011c0678095029a05b4155855d0a1e027c45f40cf80a2011c067815583d2157440f815d0fd901460aa804700a21e6435286a303110146140880b02aa01443ec423185420c3c24084850462104423783fc80a304dc25989f1068220ac2ab859f0a8a17ac4018051014a0c444f689bb08ea1fd4223830b054e16e20aac809019e0a0440580470532040c3ec880906f2170c2ea846305560c041dd813914f20554269821d10062a1405c847504810a6640480cf06f2170c2eb819513421e62140c55d008d05de0b4851a80a315cc064404780a2011c0bb8707150e278c3934177808e01440bb810d02e2085411382810fde12cc00387df053203241e082bf057a1f9a161c8f5120a0fcc48142bf817214144db42bd88fa0a7412b800085331a4c348822708c20a643f34281844e05c410a85690586224c36486cb0192162c29f8281102a118440e829985f60c541c4810d07ae010442d821307b20d9c0874281842a001c1a7851c82ef011c0288215150e05dc3c684390fdd05de0c0829880a30144140872480a3011c15e82bf021a05bc04a81e9042a0b0c3f6817700a20cda161c13910a90afe02382bd078207a410a85dd0fda1efc3d342bd819e011c39287ed0ad2207c10a8181042e1e9a12bc0bb0b5a0ac2023c7d9057a1f6409c8713150e202c259882109a61e6412b80c907820c140aa8803021a12cc11380b902ca0ec4109836705ce11d427a80470c25095e4058713096620843cc810d0d4a1a8c113804104260d641af8367097e043c3fa82b51006094605c89d2821f11bc08683c707ae290c18a825709b2104415183b5058e0564128810e857b2024067871308be175c0ca828300350ad618581ef0b460ace1c0806713d504ae1a0812a82ab0a740aa428788da231a141c139111d083e0a181bb940a0342067c0c9037606cc067855d041d033e3b086df041e12f41ed83df02de0c340f489a50baa17842ed85250a6a17c42b78737045604341a884ef0976058c23a83ad0762029424b80cd019e11940468769059a0b3c141828706d9083e3ba8761061a138a102c3410baa27d41a2834313e106ce0dd81b30aba075c1dd876d025a1f3a0ebc12d0035060e06c80ad02c5031e04981e31161027609c83bb043e153c11a81830292031c05f809c830715140ca85250bae060a0d9c1d7042e075c0dd828108be17842c885d50a4a04e406482050f3206cc40182a1090e0da443141d78502117c2f085910baa118c0dd83df03ae0acc113810d056a083c10a88270f9d0ad640584d3016a127440142b38f521e64110886e841f175423184d3044213dc258820e85331ea42b4879883af117c2ea852503ae15bc4054281837604e414082170e261bac10f8020851b04e41c3410f821e1742140c3bb0e261db439341bb8eaa06ec14087d9020e0eec18685110bae17840ca8591051a0a4e3c682550f690a363ec813704460082140c55d0fdd06ee3aa87070fb20fa42f08591042a1f6441387b481931ff43f180c9103206ec40b83b90ed90906282831e8193085c3d080c90ff9030e05480f907aa0dfc03382f504c62a0c26180c2836f0e640db41bb83761ff2064c2410376032440b42418aba1c72064c0c90fc506ee0f487e3037608741108a57103106ee11a858708c62a1c2298818836f0e5c2e0419b837625fc0cd81b712ed08fe11f824105be005a0d2c243034909ee19188dc84eb00ac4ad4271815a0a620dec2fd048a0aba00ec271003a24940de88b884e324644de88ae84db02e400b408788fa021a12fc225006d09660498142803f04dc04982588027007c009809a84bb0d042a242598a0605220bbc30d02ee269212ac3bb070e15ac1778135014a2992129c447061612620e1c9af056506ee0cd81bb038625d2124c10d044e09b2123c3a50c2217ea11ec9c506e108ee1e682cc843300ac45c8941036e2492100c3c706b5064e1dd8193028507d626d84dd09060eba0f8c429084e15f20d5c1670355076e1d984ee83ab0a2c5394049809203ca0e0c27d100106d603e816c835f0914466402583ce00920d6c375139906a61ba89a6821f043c290418f87f2005a006c23b0019063617d825282e7079c2a0404b809627e205dc3050ba502ce182883a810f13d444b82d8804307a40a88235068a13b200ec1bf038222a2008c17b01b20044029801d01660a62008c17b002200840438298813b0eec0c7407d878e0fec0c8838b02d1009604980cc802f01f43448017004a06a404e869505f20b7416d822308ea0ccc34d409d8d1205d4286869a802f009403e81730d2a05340d48021003a02ec0548017136a1a2c423844711d9005e00b8021013a06d44504173804a0f7c0a6816d004a05340d48021003a02ec05488e8804b063403e86230c7606bc34a81ff0d26038400b802501e606a40ea81710d36103c206848908fa23f417d8172831b075408181af07ba01f434a838b0ce612f40d4807d0d3611f4207840d09120e2c0b381db031a06b20edc10302ce0faa0c6c1db0d16211c0c641ef8b6a185401741db9486267c0da88ba835f07541bc807d035208f411f868903b6188c10a81f103ea)) (q (ReplayFast.packedGroup 6 0x2436786cd0206089c02d821304160d640f9806e815b27bc035405b844e040c07680e90502016c056806b06ce049c2b840f7800603dc2ae83e90bae06541dd80fb01b615e43dc40fb8206089c109835901e6082c0f984f113de1a0c03540f78006157400487d0809f0fa42f085910bae0654081830d04a9003604981b10285000e001804f001a04b4001800d07761db43784003800603dc07d812d87d2175c0ca83bb025a0e1c09b86e681f703dc1dd80030dfa1b9426a844d097a121c0fe86f881ef000c00487290df61bb4067872109aa2172001c00902de000c1dd83e90bae17840ca859101ee15ac10e810d02be04d41c340f7842e1bf2001c00902de1ca437d81e5021a0ccc115800302c6074c0ec84e9039d013e004800d07760fa43b685d7032a1bc40bc8386801b002437d81e302ba1c22004c00d0012013c01c83bf053103261df83c1019101961df80f702b9002654381e9009e00e41df800d001209f404a817f02aa1fac03283130fc2111c12285f500010196004800d009e00e41df81e904fa02540aa8305026e15cc45880fb0a92152c10e838b020e0ae429985df00ba28dc06d80ed042605f41b3824c8013002418880648013019415081e9009e00e41df800d026e053409f8009088e0c2c000825901260e1c10e81f10a96041c29985f1042600940688367092904fe03281e9009e00e41df800d026e0f1c12c821f11fe1a6c34c80fb0712041c1184065809e00e41df800d026e01942a9825880cb00340678000801b00341c5804f00720efc032813f03d20574083804101e6060c10e820b04260d9c25f817703121e1a0bbc0010cba197c22381a50f16069c0bb8788834f0f1c4e9846f0bde01420bbc2450be90036027803900ca04fc0f4815d0dce196c006413f807a04fc10a804f0072038400088270b1206540ed413f82ee013c01c83bf021a089c00081e502ba1c043108389057e024c382847d05f60a4c0528165135a04d409f83870a9614cc2f880d1093202ec02e84410e060c5405841a585e600ba0bbc177009e00e41df800103c60574223830b021a089c1098367005e1c1405c89d3108617d4381402f888e00ba0c1c00104b215ac1d088390b0d05de10a80078966001a09ec1a50359019654380648217042c09e4065809e019401c83bf02ee04e412c821d0416060c0c4c1f9056d060e03281770272013c01c83bf04b2087400081e3051a13c40c1838b0416152c29980930f3e0c2c068805d03f228da0c1c83704da222a0bbc6990d3606243c84065809e00e41df800103c603ec14681950b1227ec0278039077e0a342a585f10b5615d429985490b9604e404981e30c6218b437780c7043a0104086821306b20d7c1b384b1097e019438d82bf021e1c8c25c827c80cb18ac3178373088e0c2c059849b0932131c06680d10e3e11a4235847509460294032825303be1c8c0d3847b08b2071207dc697001a1c2a07bc4b305b2155c0ca80bf08f103be1348315051e02c2006c21501c20efc1b98a0104720d3c07b80fb0b12162c2ff8195139214fc50e84a5028606b408b82790019013e19d804e80b7040c1138182805f11f424c85eb0b62118c017404f809e0e0410a88e101b600040f28a01069e0aea027c05b009e0f0c1c184af0afa090c47080db000207942b1815d02861c0c2a5846d060a16ac157405b809e238406d805b00020794137815d0dcd016e25783c9009e238407580f101b607fc00081e502ba1c04310830b012602b40868227041e084c2e8805d00b5013e47080db009e03bc0bb827d078207c43858579032a16242b5800082ef013c07786ef026e0e0c0b486030e4607c4430404f809e18b41e18383095e15f412188e101b607fc38581fb04fa0f042bc854b0b5605dc412872283f7013c31688e101d603c406d84af03fe0f2438d830b03d2043400082cd01260874107805d015a2a4c02d806a81df07ec077404f8a1a07ec027423f847e09ca0d6c3bf03590aae155882882ff0bb40bf423783d208da16cc22506910aee10a82390b12162c0ca85cb03b6142428541f18e16087c37740d383e22112027c14b07860e0c19183d709aa013c255847301a6115c0ad8506827b08b409e41fb8a1a17a4257804f05760e920fac1f903f617ea0bbc0b90a46089c08682bf11c205dc07883f305c105de1e18383095e238444480f101d6102c25583b3049103be25783a511c203c41e3850d009e05dc07741b383d222aa09ec1f5027901ee03d81b285af024c10742d5861621a2162c24305890b3e18580d0836306c4065403d8716040c0b382270a86148c27880b9002e00f2166c00103b6286c2b542c987a21342162c29b058d0af604a823d847a050a153c1bb05190a6609b822304b10a4e17d802508fa14f4296428182062a4a137c22309ad093e16582cd049e243a12cc0c70001094e1888a6884830d744e941db84b200020bec7e506e21f820bcc1350237089c2fc410b895a11c444c40f381da0f9a067c2fb023501461888a468047042c137401582fa0054011817901e60822023c0a10616044a001c1db000500e60678051008e07a401c824102ba1a4434981890f1909062ae87a90d921b2c0c440398aba04dc0f4803901920f0404a81550fde088c4584155826e087c4584039826e07a40aa87ef044605d43f383350072) (ReplayFast.packedGroup 6 0x3c1eb84e909c207fc47083390036080c07580f1033605ec045827b0112050411380d880a7003c01c8373077e041402983f30a1a1f7400d809302521e140af86ff01c205440a187d30a920ae409e8a1c825312cc09b81490a8a152429285b10b96063426688730fae110420087d280a700e400784e909c213ac00d805302521bfa082c039077e003c09c810507e60fc41f684e90a1a006c0b08169031603840a38549143a1104113820b03ee068a0c5c139077e0c8438b83d30966134c14685450a92118c2ce85cb033a2a1414d88730e2211d42b2870c82c3006c09c83bf06420f5c0af81610f3a0f4c25984d3051a15142a484630b3a172c0ce8a85053621cc3cb84750aca1e4a0b0c01b02720efc1b98a3701b604c40a3809f01261514463834108da0702098c3bf01b602440a382430a920ae419841058072003c27484e109d6143400d8053020a04a6070818a820b006c1df83730e2e134c08081050e1e0c142f6410594861c3400680d50e22087418880b902c1040637480a384ba0a32029c3d707160404094813101da080c1b08105050a066c04580a300a5062e08880931166021c47b40d981b209c20c4c5550071060e2e687f882a30c2c033888c80df01bc4f940b183ca1b4a03bc077016103ce1c585b2815b0fcc45c401183920042007c00f071602b40b38454815b1434001800101e61cec056872c81e7000c28680cf0002003c1c581790ca61d640f2813b10c20544154877301ea02942d98a3701e60fcc074820303f208fc0cf81d1041505e60f2800311560cd411a847508fa161c2c4875308c6204c2d48a77014a0e4c1ce889505621d42007c00f030613a428681790312000404f884a831308540c24179801e060c274850d042a0fcc0c283050002027c0bc418580060704228875083071434001817f8dc61b54110817e8303143400186e30da2088c36a817f8006114c30d85910ad61b4a0bec30502f311b40dc4081844202020b1c2150006058c4c7873a82c70854001845108721cb2007c50d0002003c5218177004f085400181e30472162c2d1853f004d003e28684e900060fcc1f8816902ee08540f182390b16168c29f800f004f058c0b5400f842a08e42c585cb0a7e063c1e280030b9a05f432986510caa1dd40bc8441089213243dd8529094a128c1a784b501ba01040058269049e113c1518013001e017c1638077004d05f610a82390b16172c25987bb088205e60868227052e0d9c109417780061b8c05686d482d71dac228874e82c70854223806706160b020afc16702bd01be2a4854d057201ba0afc38b08a9055601c8760827f0b941718357074e0fda00cc0190895003e0078019013504b61d48492823f270c3b240fb8e9a03ec36b410991561dca07dc0b70ec903de3b782450ed5033e485874d044a1d92063c0a90ebd0316106858681830704060878904421e52060c223044a1f5205fc7c10f2900b63e980670616111c01640a18fa61f5c04ec1e7005d024608482cb058e0eac142402b805623ea043c01311ad01be19081ad058a0e8a032c06304b501861e3851909d20142018c2fb006100263cb80090f25013e23682aa806304dc05480250a5a14bc030819507220e1a016c5b901410036223837d061612cc04381ef04c600bc2d180c104fd0026259847d0012098c0db400989660f4c22381ef04c60982001c003001a03e400483e90bb214fc00582150bc2164411c81370776175c0ca80c50291002601684d50012000c00680f9026e08540c08185043a0d2c3db80cf090e1fa2016c0090006003407c8137042a1fc40c2400d8006085401883e90bc21644413804f09aa11342438017008200c4001821507d217842c8823903c2176429f85cb07760024088800d02d619643bf886510c60bdc209818b01ea2474497811f07c212d40164031809e13540048003022200340b58031042a1e04335866900821134432847f104e16240ca878f14620a0c01c87a306460f2c23881c304e9013e027806507d217842c8800900060444006816b042a145411c821d041625740fb84e9123a06fc4ad4065801a000c3c185690ef1013e027800d842e002400181110a1e05bc006404f800600243d585690f1d0036001821512b9000e037804f00060274001804f026e0fa42ea806504461ef42eb819507760034004816d0122143c4a880bf02910246027800300ca088c1dd837903c208a2032c04f07d2000c09b85d7032a0eec1c387b88007013c1dd800d00ca1db43bc8003020e013c1f485e10b22175c0ca800d001205b42b58093043a050c1b5821280cb013c1f485d7032a0eec0068791051a1e0a027c003009e0244006800902da279c0328223026e002406381e3077e22ac3f6406580121edc03287cc81230024006878f009e0884229861b0b2215ac3c0406f8aba000a027c0030aba00240018327077e013c3f881370012031c3e8404f80120034001855d0f550036001800d00de0eec3b6805b009e19c2037c00d00060024048805b015a1a5202dc103044e084c1ac80f309e201bc02d40ad83c60572048c2270206002403784f104260d6433f80f300b7016c056406f81d207cc048400d800603dc037855d07d2178429a85910bae06541dd810304aa078c1c3856b05f20c2409a821d02ca029405c800d071a2042037c0030aba))) (q (q (ReplayFast.packedGroup 6 0xce4145820300ee0122030c1370e2e1bfc04983410a8a0042027c375142e0384034403b862200ea01ec00302121d4a004c00907160cec000803d03d2143427584e909ce000c007804f013e01841f9817d04fa1ccc060817880c30fdc17481d50006018439d87330e5a12cc040809708da088446d853b00cb131405940618006033c0258179040209f43ba80f7012e11b4466404f83d2143427584e109d2003c02783f30076012c01fc0030e761cb40728734807701641eb82a100c20b1c01d809b00fe090401f404f8006180c52183f705d2012c017c73b0e6a00bc398404b8006033c0bc87590ef61dca004c00f0012139c27484eb0a1a0cec00d876100961d7404f809708da015c0ea88cd00e609143ad404b8e9a1d94269838b0096059c301804f016a1d7a025c74d0eca134c259838b0e5e20b4067813b0c26160c10d81eb009e0fcc09385570412031c02589b2809f185c2f885b70c2a168c3018a43023e1d7c07f875a8013157400784e909c213ac01e80088087024c1534009867600e41df801b07ae010c004809f009e0fcc0be805f8faa1e540518800809f006c02f804f0381017e00d833b00720efc02e807300bd002619d8039077e0dcc190801b00ba00241f9812500ca1f743ce809303ce0a342a585330196034405280a90616201c3fc82a1136d019600d833b00720efc1c5809300be01943c28687026e00442a285250b62063411887d680cb134c146854508c60d0405a866104621e5a02fc09303ce017c3c287d3026e0c2c0dd801080bf024c0f3828d0a8a152c1a08533059e014a004c38b07ee180c52182e900121f743ce87f9100e0f54223808504c60a341a782610a91002600480a30141015e3ae817d0035014e3c980030e6101262f9832300ea068402b80d2808f1e5405b87d4805b0d043eb40238e2e1c343888719013900460298148801f003c00880230eba13a400d809f012e05f423680ac80470f14008800f0046011c02f86d70c7e190c1eb810d09ce13a4270850d00821d94032875b0712173418a80130092020c016811500dd00b618a8389021a0f1431f8643005a0bec118875e8107290c18a8389078a0f5c1af8367097e043c148824f02b600fa037c3150712043400d81e7078a18fc32182310ebe047c17d890d05860744109406585aa0ad406c405f829a0e2c1258454805b039c1688208802314340238023001e139c27484e109d600441f983f102be006c00e804101260f5c16a801511c207d419c80db02fa050c2a2854908c6168c29f806500be1f542e6802c80cb060c0e0405f8c1229e200ac10d0036024c1eb8039002a03840a185450a92152c23185a30a7e0ae42f881a9035a13142608243016601bc02f86890faa0194016406f87ae1ab40e087f900cb0b2c163801301060a8c077405f82720efc1e984d3033a29e403784f50ff608742c2401d81261c5c37f8227003a184c0ca828d00a7050c1df8188803b134c259819d09ea161438840118036057c0088039077e0074070802b80be089c29180a7039600aa00ec7170dfe0a342a2852308c602e40ce871080230f5c1c188e10672080c078821900220072023c0530222003c023872f0a1a03ea029c00f008e1b5c1c5800f008e1cbc31f83d709c213ac28687650e9a006c07984b3105a0fcc4f885570c2e03d405280c70be204bc07680e9047e11d405d875d13a601841ae8284808f014c08881690046003c1eb80650f0a13a427084eb0a1a1e7400d809303ce021c09c80e1039a051426285450a92118c2d1853f033a011c3cb82010f2501960298023001e13a427084eb0a1a006c04980f9022205a41eb81e70112293434280648113006c0f3809307ae1aa4032c065010f00e41c188e103ea0ce410188af00ef08640e4820a80cb024c07c813707aa0e0419080e1006e023c25284a3028a173c10e84c5098215242a58195014e147c2d1853f0be223c441a8871008e02cc21b846900c9014e029816907e20fcc00780770a1a0cec3ce8785003600e41e984d30272024c19083bf02921514231859d14ee2a140ce829b043a11d43cb8a37020e0b7c1b387c280ef014c0b483ed07e20fcc09b800f07ae01dc274833b146e006c01c83730262027c0be87d480ef04dc00783d709d2143419d801b0072024c1df8373029228dc2a281310682027c0be880080a7003c1eb84e109d6143400d80f30e2e1bfc0298101077e0f0401c870f07060ce4030405f83ce024c47a8087115d014e02986e902661c42029c6ff044a1ba2011c00f004613a4275850d0eca12cc029876111c20cec06d86d7011203542e6875a80a70dcc02980fb0e5e1b5c195874d0eca134c00d863f0c860f5c020810d01aa03ac3ad8389062a004c024809101ba017c03085af0ada26ea02fc37303ce1d9431f863d0c821d7c08f82fb099e0c6c4c5888d0882111422184a308d201dc02f40918036079c4808907140e0bec3af404980920242009c32900260f6412740eb82a2003406cc3110ebd035600d875d0117027c04b828681130c2c2238067023a21ca029c74d0eca134c0af872f019e20f406a84410eb61004099875e8047014c1e183830646003c1eb808907e6139c27484e1067607b44708339003605a410180f1033605ec04581c304f608ec203815902b6055c12380230ba1022602983c30706) (ReplayFast.packedGroup 6 0x87453b822d0fb9004609c800f06760eec00d807b002226a2007c00f03ae085c3ee400f80360004279850f03ae1bfc00787d302de024c0f3830d032622fc4a8896901b6038404f8a07005200e2007c1d707761bfc259845f0bb214fc2d185d7139217541bd83cf000216f402a8307088e1284089800f023604341138a9300720ea405384b68023175c0ca828c801f0c8407081ad0b8a09dc08c400d8c9e000c353400b8fe208843cd400983ce019c1858042800f016c3964001950e002c1c58009000e000400688010eca1aa43558a1f03221e741748035026e201c2b983130a92152c3fc85a3057216ac007833b1015003e223837d012a0f0412282bd109a0cbc0de82ad01c6037c1328267094a128c23389c6801b002c19d800b00120004003801b013e0e2c0c882e91106287c1e3800d0192024c02f800f002204dc2b9854506821f643e98245047a041c46780db14e604ba008c0bf0021003e189800f006a04dc09587d6801b12cc3ae874d0ec2092c04b89f10aae0d041a680c70b3e16ec464884910a21d6a000c00b0676002c00680010006001c13e80090eea001c07b838b013e1d2c04b8011919e01145398a368003002c0048a1f000607a40ae872d044605e4000400d8006002c0048007001a09f43ba83bd078e287c424873b0ee60a740548173000100360058009078e21240048a1f03d200fc11181330079002e008800b0dfe1c5c36b8139000e1c3c04a83c109a600242b985450a9617c41e3801b013e20c4164871110921c3417f846d088e2752005c011000e00240058169001a006c04f8097117d003602381c08017001c04f80110036002400588010eca1f7404b82830a9617c4006801302a900363ee87650272006c0038801012e027c00480fd01ae1fe41c488c903221314174883a8017001c04f80110036002400680970016004e2f488e1095e03c41d288df11920a240ee400b8012001c04f801b012e055400a800b002e004c3ad401780ce09144358a73119d002e00a83bd0012001c04f801b012e0f1c424800b00270a0c09c854b0026035a005c00b0ebd005600d8097000e027c004874d01c2229c0a182070a96237c009c8c90be20192006c011001a00640aa400d8022001c3ae87d50272006c049809f0012038450b88a70a8a07e4231860900190046001817f000e08540c28001012e027c00488c8800f2a1c0098009136a0f1400381ab0716146400a813700060fd4174801b012600442a2854b0a660094054802d100d005600180530f2e1e740d281e70035004e0098009000e0f141c581ab0e5e146406380150a561d9200ac4b30aae1d32009ca870012001c4da83c503560e2c28c83f505d2004c00081e90095004e0f4802e800f0f140048007062214641fd81b506ae0942003c009136a001c001801700fa05a4174888306b2004c38687110dd2008c131813709aa02ba009c0070006002400b8169029605541e289b5002602f433e821d006e15fc3c94013802a004a00bc007001226d400b81710047000c011801a802f05c40038003001226d40098067061600540aa88e10036036c0f382d6802b0c2c0338003077e00543eb801b03ce010a00ac30b00060acc15a85a1032a285c09c87dc8027000c3fc87f30fa6006c09c819d0126184c0ca8010800f00244da80070ebe1d6c36b8015056a05c43b24007878a00244da800702d2004c36e86d1116a05d401389708027002400389b5001201f417481690012220c1ac80130cfa087411b82150e621d9c0628892802707a4009860f005d001e00489b5000e1b6436e81e9034a2a1c3714007802e00244da802b02e2001a015c009136a191410a801d09aa042a013c0bd0dc5001e003830b056a004a003c215000e1dca00ec00302d500563ad86d70ebe030c397401380061dac37187730566085433b85a6801f1e5c3cc83bd001500364008a790fa9002e14e847d04ad00262868001002a13ac274800d0006003c02e80410012085400586570ca6009c038806d0026022c13e4013871204341eb83150026089c035400b842a043400180811126089c01385870b160afc2d884630a7e1d4c005847d05f602d41a682d280130004006800902ed00560068003006600240b186d0801b0054019872f001a00660fa82a4801b005428687650e9a134c00d84b309d613a4004800f0ec2003400c875d013e015c04b846d077a0c4c1f7875e80330e2401980150e5e003c02e84eb0a1a006c086804103ce1d943a684d30966138427486430c7e0f5c18a803b0026016408f875f09ea0bec30b853301a202340968248801b1d8400d80190eb60484006875f00a21d74539809708da06ba00ac01503ea0a940244015803a00e402080e10036143427584e909ce0124004800f00ba079c049820f02860ba418585490a7e045c00a83f1005501260198009001e01740b4850d0f3a1e1400d813909a6079c04980110a8a152c2318533033a2a1406880cb0f2e11d417480a5027d00760198009001e017437484e70a1a006c024803911c2036c04981e7003a083c1e0830b0ce9012600d81e700ba0efc00ec6ff00860ba400e40338a1a00cc0a68163001200cc0a68180807b07a401e40338a1a002407d850d003613ac27084e909ce04dc0a68009001e01741eb816900c203e402780390706065c47081f50066)) (q (ReplayFast.packedGroup 5 0x3402d400980021d8c0d9873901ca12743b840058f7e1ce2001c0050aba00040038003000a0cec40483bf06421f6c09c801b101a0f4c26980090ffe0264141846d0a8a152c164859d0a6616ac2f88805053606f43fb838d04d6079c18285df004a0abc02e80a504860a54173844106a90026000800700062034002833b10120efc3ed801b00120a342a285250b62003c3cd800b031a054c46c8804801f000c00d80070002001419d8809077e1f6c146800f0a890026000800700061f6c40684d3000a0cec40483bf0272006c00681e70f8a0a34021854500ba160402d800b02da221c10840058002001c001801b000a1354004879b089a121c01888048013085c002c001000e000c38a87db0036203400487ff050615142a585250a6615d42d5812308da02641e081e7060a0ac406685df038e0abc14e829f009a02ac0318423000a061a004c003000e000440687150fb604e400485cd1012285c12f85450f36003e2318461033a2012004c3cd0006001c00087150006000400387f706fe1f6c00d809303ce019c00487c5077e034410788090a62036c25785a3067e090c528400780220cec007800300261cf43aa81e506f20edc4d482290bb608742f88107000e135425e834b0f8611d44e7898d0e9d001e007800306761d541bc83b7045218ec485800680270044083886300220cec0078013002a006400181e513a21d1a00ac0110676003c00182350b1e15ec4d480230ee9004e008800f0006088400a865700b50046007800300261b5439e837b03ca085400882390796163c4dc801c8027003c00b8013005204ec0104013802e003c11a8233042a004a00bc017001e087c00f8027047200a62c7857b002e13540078003089a121c10b873505ee19e2013c21700060794395401f842a000c10b86d0802f003c00180170daa1cf43ac837b03ca08542598011047216f42c7801d8e9e15ec2e685c30ea1005e007801f002e0074110843c8047003c110885e803b26a400780030dc61dd41bd8a090b86085400e85cd04f9005e00b80130ad2006200fc5d50bc2118c2c8801708a6006600181e50e95005e00182350472088410a86e2802b000c110821f0e75004e00180b08023000c36a8755042a01e2007c00f00221d34009872f040a15743b24013801e0044321805a8023003c36b874d061a00443b284d500261cbc09d80f90cf21754292814f10ba031a009c00f0022085c3b24011801e1b5c1bd80010e9a081439789f50baa118c24e819d0ebd003e00783bb0036075c00f8784801f003c19d80110fb20dbc08183bb0036024c18681e7045e0f8c0cc813507421754052846302ca) (ReplayFast.packedGroup 1 0x242ae8001000e000c3b1874903ca1d5c3708005042e0026001800700021ddc3b1875703661ce43a481e50012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17807 : (runProg 6 (evenMask 217) (s17807,get4 s17807 0) p17807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h56 h60 h64 h72 h78 h84 h87 h90 h91 h94 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u93 := (R u126 (R u94 (R u90 Z1552 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1558 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1563 90) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s17807 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5767 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u90 Z1343 90),(R u49 Z2495 49),Z3860⟩,⟨⟨(R u65 Z226 65),(R Z6777 u16 16),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1863,(R u87 Z2829 87),(R Z4366 u86 86)⟩,⟨⟨(R u107 Z542 107),(R Z7228 u92 92),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u56 Z2063 56),Z3246,(R Z5003 u93 93)⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z7618,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,(R u60 (R u43 Z2252 43) 60),Z3589,(R Z5217 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5968 u16 16),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1576,(R u49 Z2531 49),(R Z4078 u93 93)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z6900 u64 64),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R u109 Z1918 109),Z2946,(R Z4564 u96 96)⟩,⟨⟨(R Z591 u16 16),(R Z7301 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u45 (R u43 Z2103 43) 45),Z3328,Z5037⟩,⟨(R (R u84 (R Z1037 u83 83) 84) u92 92),(R u45 Z2311 45),Z3653,Z5286⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6236 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u113 (R u65 Z1723 65) 113),Z2628,(R (R Z4151 u78 78) u96 96)⟩,⟨⟨(R u8 Z359 8),(R Z6936 u92 92),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1986,(R u60 Z3056 60),Z4652⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z7328 u16 16),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u43 Z2212 43),Z3436,(R (R Z5093 u78 78) u86 86)⟩,⟨Z1111,(R u45 Z2338 45),Z3712,(R (R Z5467 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z6666,(R u8 Z148 8),(R u8 Z148 8)⟩,Z1784,(R u113 Z2720 113),(R Z4214 u96 96)⟩,⟨⟨Z472,Z7047,Z472,Z472⟩,Z2044,(R u126 (R u94 Z3188 94) 126),(R Z4916 u78 78)⟩,⟨⟨Z774,(R Z7379 u16 16),Z774,Z774⟩,(R u107 Z2234 107),Z3495,(R (R Z5151 u78 78) u96 96)⟩,⟨Z1201,(R Z2456 u64 64),Z3764,(R Z5724 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5774 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R u90 Z1357 90) u92 92),(R u113 Z2509 113),Z3866⟩,⟨⟨(R u65 Z237 65),Z6823,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1875,(R Z2834 u120 120),(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R u107 Z551 107),Z7278,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u8 Z2067 8),Z3262,(R Z5007 u93 93)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z7754 u92 92),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,(R u107 Z2273 107),Z3615,(R Z5260 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z6040 u16 16),Z35,Z35⟩,(R u91 (R u87 Z1616 87) 91),(R u113 Z2551 113),Z4104⟩,⟨⟨(R u8 Z309 8),(R Z6917 u16 16),(R u8 Z309 8),(R u8 Z309 8)⟩,(R u109 Z1931 109),(R u126 (R u90 Z2979 90) 126),(R Z4585 u96 96)⟩,⟨⟨(R Z612 u92 92),(R (R Z7306 u16 16) u64 64),(R Z612 u92 92),(R Z612 u92 92)⟩,(R u109 (R u107 Z2141 107) 109),Z3352,Z5050⟩,⟨Z1050,(R u109 Z2317 109),Z3672,Z5302⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6256 u16 16) u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1755,(R u84 Z2664 84),(R Z4160 u78 78)⟩,⟨⟨(R u8 Z372 8),(R (R Z7000 u64 64) u92 92),(R u8 Z372 8),(R u8 Z372 8)⟩,Z1991,(R (R u60 Z3074 60) u64 64),Z4690⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z7336 u16 16),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u43 Z2221 43),Z3454,(R (R Z5097 u78 78) u86 86)⟩,⟨(R u87 Z1176 87),(R u109 Z2360 109),Z3719,(R Z5487 u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6725,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u43 Z1802 43),(R u56 Z2738 56),Z4234⟩,⟨⟨(R u90 Z488 90),(R (R Z7067 u16 16) u64 64),(R u90 Z488 90),(R u90 Z488 90)⟩,Z2049,(R u126 (R u94 Z3199 94) 126),(R Z4927 u96 96)⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z7387 u16 16) u64 64),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,(R u107 Z2239 107),Z3501,(R Z5159 u78 78)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z2460 u16 16) u64 64),Z3823,(R Z5733 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5801,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u91 (R Z1410 u83 83) 91) u92 92),(R u113 Z2521 113),Z3881⟩,⟨⟨(R u8 Z258 8),Z6863,(R u8 Z258 8),(R u8 Z258 8)⟩,Z1885,(R u56 Z2853 56),(R Z4530 u93 93)⟩,⟨⟨Z565,(R Z7282 u64 64),Z565,Z565⟩,Z2077,Z3317,(R Z5014 u96 96)⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z7803,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u45 Z2299 45),Z3619,(R Z5267 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6097 u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1647 u30 30) u64 64),(R u113 Z2558 113),Z4120⟩,⟨⟨(R u87 Z342 87),(R Z6921 u16 16),(R u87 Z342 87),(R u87 Z342 87)⟩,Z1967,Z2999,Z4596⟩,⟨⟨(R Z616 u92 92),(R (R Z7315 u16 16) u83 83),(R Z616 u92 92),(R Z616 u92 92)⟩,Z2177,Z3394,(R Z5064 u78 78)⟩,⟨Z1096,(R u109 Z2326 109),Z3680,(R (R Z5456 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6290 u16 16) u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1770,(R u49 Z2688 49),(R Z4185 u78 78)⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z7022,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,Z1995,Z3105,(R Z4904 u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R Z7342 u16 16) u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u43 Z2225 43),Z3462,(R (R Z5140 u78 78) u93 93)⟩,⟨(R u87 Z1183 87),(R u45 (R u43 Z2393 43) 45),Z3741,(R Z5502 u86 86)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z6748 u16 16),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u107 Z1827 107),(R u126 Z2777 126),(R (R Z4328 u86 86) u93 93)⟩,⟨⟨(R u90 Z505 90),(R (R Z7174 u16 16) u83 83),(R u90 Z505 90),(R u90 Z505 90)⟩,Z2054,(R u126 Z3205 126),(R (R Z4955 u86 86) u93 93)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7391 u16 16) u64 64),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z2244 43),Z3521,(R Z5173 u78 78)⟩,⟨(R (R Z1278 u26 26) u27 27),Z2480,Z3829,(R Z5746 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5827,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1477,(R u49 Z2527 49),Z3885⟩,⟨⟨Z267,Z6872,Z267,Z267⟩,Z1889,(R (R u56 Z2865 56) u64 64),(R Z4550 u93 93)⟩,⟨⟨(R Z587 u16 16),(R Z7295 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R Z2098 u72 72) u120 120),Z3322,Z5022⟩,⟨⟨(R u84 Z1028 84),(R Z7836 u64 64),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u45 Z2307 45),Z3637,(R Z5271 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6172 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2602 113),(R (R Z4132 u78 78) u86 86)⟩,⟨⟨(R u87 Z346 87),(R Z6928 u16 16),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1976,(R u107 (R u91 Z3041 91) 107),Z4628⟩,⟨⟨(R u45 Z628 45),(R (R Z7322 u16 16) u92 92),(R u45 Z628 45),(R u45 Z628 45)⟩,Z2203,Z3418,(R Z5068 u78 78)⟩,⟨Z1102,(R u45 Z2331 45),Z3688,(R (R Z5463 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6470,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1779,(R u113 Z2713 113),(R Z4194 u86 86)⟩,⟨⟨Z455,(R Z7030 u64 64),Z455,Z455⟩,Z2021,(R u126 (R u109 Z3139 109) 126),(R Z4912 u78 78)⟩,⟨⟨Z752,(R (R Z7357 u16 16) u92 92),Z752,Z752⟩,(R u107 Z2229 107),Z3467,(R (R Z5147 u78 78) u93 93)⟩,⟨(R u87 Z1190 87),(R u109 (R u107 Z2419 107) 109),Z3760,(R (R Z5711 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6767 u16 16),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1853,(R u56 Z2792 56),(R (R Z4332 u86 86) u96 96)⟩,⟨⟨(R u43 Z519 43),(R Z7183 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u8 Z2058 8),(R Z3235 u64 64),(R Z4959 u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7474,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u60 (R u43 Z2248 43) 60),Z3555,(R (R Z5211 u86 86) u93 93)⟩,⟨(R u94 (R u90 Z1339 90) 94),Z2484,Z3848,(R Z5760 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5768 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u94 (R u90 Z1350 90) 94),(R u49 Z2496 49),Z3861⟩,⟨⟨(R u65 Z227 65),Z6787,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1864,(R u87 Z2831 87),(R Z4368 u86 86)⟩,⟨⟨(R u107 Z545 107),Z7232,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u8 Z2064 8),Z3258,(R Z5004 u93 93)⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z7667,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,(R u107 Z2269 107),Z3591,(R Z5221 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6006,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1582,(R u49 Z2532 49),(R Z4080 u93 93)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z6901 u16 16),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,(R u109 Z1924 109),(R u60 Z2949 60),(R Z4566 u96 96)⟩,⟨⟨Z592,(R Z7302 u16 16),Z592,Z592⟩,(R u109 (R u107 Z2129 107) 109),Z3335,Z5041⟩,⟨(R (R u84 (R Z1039 u83 83) 84) u92 92),(R u45 Z2312 45),Z3654,Z5287⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6240 u16 16) u83 83),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1731,(R u60 (R u56 Z2633 56) 60),(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u8 Z360 8),(R Z6961 u92 92),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1987,(R u60 Z3061 60),Z4656⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z7330 u16 16),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u43 Z2213 43),Z3437,(R (R Z5094 u78 78) u86 86)⟩,⟨Z1114,(R u109 Z2356 109),Z3715,(R (R Z5468 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z6696,(R u8 Z152 8),(R u8 Z152 8)⟩,(R u43 Z1789 43),(R u113 Z2726 113),(R Z4216 u96 96)⟩,⟨⟨Z477,(R Z7053 u16 16),Z477,Z477⟩,Z2046,(R u126 (R u94 Z3193 94) 126),(R Z4920 u78 78)⟩,⟨⟨Z775,(R Z7381 u16 16),Z775,Z775⟩,(R u107 Z2236 107),Z3496,(R (R Z5152 u78 78) u96 96)⟩,⟨(R u8 Z1215 8),(R Z2457 u16 16),Z3767,(R Z5726 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5778 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u91 (R Z1407 u83 83) 91) u92 92),(R u113 Z2510 113),Z3868⟩,⟨⟨(R u65 Z239 65),Z6833,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1876,(R u56 Z2841 56),(R Z4520 u93 93)⟩,⟨⟨(R u107 Z556 107),Z7279,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u56 (R u8 Z2068 8) 56),Z3263,(R Z5011 u93 93)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z7755 u92 92),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R u107 Z2275 107),Z3616,(R Z5261 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6077,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1617 91),(R u113 Z2554 113),Z4117⟩,⟨⟨(R Z326 u23 23),(R (R Z6918 u16 16) u83 83),(R Z326 u23 23),(R Z326 u23 23)⟩,Z1943,(R u126 Z2989 126),(R Z4587 u96 96)⟩,⟨⟨Z613,(R (R Z7307 u16 16) u83 83),Z613,Z613⟩,Z2155,Z3385,(R (R Z5058 u78 78) u86 86)⟩,⟨(R Z1065 u23 23),(R u109 Z2322 109),Z3675,Z5306⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6264 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1756,(R u84 Z2670 84),(R Z4164 u78 78)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z7016,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,Z1992,(R (R u60 Z3075 60) u64 64),Z4692⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z7338 u16 16),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u43 Z2222 43),Z3455,(R (R Z5101 u78 78) u86 86)⟩,⟨(R u87 Z1177 87),(R u126 (R u109 Z2361 109) 126),Z3721,(R Z5493 u86 86)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z6730 u64 64),(R u84 Z175 84),(R u84 Z175 84)⟩,(R u107 Z1815 107),(R u56 Z2747 56),Z4236⟩,⟨⟨(R u90 Z495 90),Z7158,(R u90 Z495 90),(R u90 Z495 90)⟩,Z2050,(R u126 (R u94 Z3200 94) 126),Z4931⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z7388 u16 16),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,(R u107 Z2240 107),Z3503,(R Z5164 u78 78)⟩,⟨Z1254,Z2476,Z3826,(R Z5737 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5802,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u91 (R Z1411 u83 83) 91) u92 92),Z2522,Z3882⟩,⟨⟨(R u8 Z261 8),Z6869,(R u8 Z261 8),(R u8 Z261 8)⟩,Z1886,(R (R u56 Z2861 56) u64 64),(R Z4532 u93 93)⟩,⟨⟨Z573,(R Z7291 u64 64),Z573,Z573⟩,Z2080,Z3318,(R Z5015 u96 96)⟩,⟨⟨(R (R Z960 u20 20) u27 27),Z7818,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,(R u45 Z2300 45),Z3620,(R Z5268 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6100 u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u49 Z2579 49),(R Z4124 u78 78)⟩,⟨⟨(R u87 Z343 87),(R (R Z6922 u16 16) u92 92),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1969,(R u60 (R u43 Z3005 43) 60),Z4600⟩,⟨⟨(R Z617 u92 92),(R (R Z7318 u16 16) u83 83),(R Z617 u92 92),(R Z617 u92 92)⟩,Z2178,Z3395,(R Z5065 u78 78)⟩,⟨Z1098,(R u109 Z2327 109),Z3682,(R (R Z5457 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6292 u16 16) u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1771,(R u49 Z2694 49),(R Z4186 u78 78)⟩,⟨⟨Z406,Z7023,Z406,Z406⟩,Z2017,(R u45 Z3121 45),(R (R Z4906 u78 78) u86 86)⟩,⟨⟨(R Z748 u16 16),(R Z7348 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2226 107),Z3463,(R (R Z5141 u78 78) u93 93)⟩,⟨(R u87 Z1184 87),(R u45 (R u43 Z2394 43) 45),Z3756,(R (R Z5708 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z6758,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u107 Z1828 107),(R (R Z2783 u86 86) u120 120),(R (R Z4329 u86 86) u96 96)⟩,⟨⟨(R Z507 u78 78),(R Z7175 u16 16),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u56 Z2055 56),Z3211,(R (R Z4956 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7393 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u60 (R u43 Z2245 43) 60),Z3522,(R Z5177 u78 78)⟩,⟨(R u91 (R u90 Z1283 90) 91),Z2481,Z3830,(R Z5754 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5831,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1489 u30 30),(R u49 Z2528 49),Z3886⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z6873 u64 64),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,Z1890,(R (R u56 Z2866 56) u64 64),(R Z4552 u93 93)⟩,⟨⟨(R Z588 u16 16),(R Z7296 u16 16),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z2099 u72 72) u120 120),Z3325,Z5028⟩,⟨⟨(R u84 Z1031 84),(R Z7839 u64 64),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u45 Z2308 45),Z3639,(R Z5272 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6210,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2603 113),(R (R Z4148 u78 78) u93 93)⟩,⟨⟨(R Z348 u72 72),(R Z6929 u16 16),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1981,(R u107 Z3042 107),Z4632⟩,⟨⟨(R u45 Z634 45),(R Z7325 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,Z2204,Z3432,(R Z5072 u78 78)⟩,⟨Z1105,(R u45 Z2333 45),Z3707,(R (R Z5464 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z6546 u92 92),(R Z139 u83 83),(R Z139 u83 83)⟩,Z1780,(R u113 Z2714 113),(R Z4209 u93 93)⟩,⟨⟨Z459,Z7032,Z459,Z459⟩,Z2022,(R u109 Z3143 109),(R Z4913 u78 78)⟩,⟨⟨Z753,(R (R Z7358 u16 16) u92 92),Z753,Z753⟩,(R u107 Z2230 107),Z3488,(R (R Z5148 u78 78) u96 96)⟩,⟨(R u87 Z1194 87),(R u109 (R u107 Z2420 107) 109),Z3761,(R (R Z5712 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6769 u16 16) u92 92),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1858,(R u56 Z2793 56),(R Z4336 u86 86)⟩,⟨⟨(R u43 Z521 43),(R Z7184 u16 16),(R u43 Z521 43),(R u43 Z521 43)⟩,(R u56 (R u8 Z2059 8) 56),(R Z3236 u64 64),(R Z4961 u86 86)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7525 u83 83) u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2249 43),Z3557,(R (R Z5212 u86 86) u96 96)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z2485,Z3854,(R Z5761 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5769 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u94 (R u90 Z1351 90) 94),(R u49 Z2505 49),Z3862⟩,⟨⟨(R u65 Z231 65),(R Z6800 u83 83),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1873,(R u87 Z2832 87),(R (R Z4513 u93 93) u96 96)⟩,⟨⟨(R u107 Z547 107),(R Z7237 u64 64),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u56 (R u8 Z2065 8) 56),Z3260,(R Z5005 u93 93)⟩,⟨⟨(R Z906 u20 20),Z7673,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u107 Z2270 107),Z3613,(R (R Z5258 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6008,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1588,(R u113 Z2549 113),(R Z4084 u96 96)⟩,⟨⟨Z300,Z6911,Z300,Z300⟩,(R u109 Z1925 109),(R u60 Z2960 60),(R Z4568 u96 96)⟩,⟨⟨Z596,(R Z7303 u16 16),Z596,Z596⟩,(R u109 (R u107 Z2139 107) 109),Z3337,Z5042⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u92 92),(R u109 Z2313 109),Z3656,Z5291⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6244 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1742,(R u60 (R u56 Z2639 56) 60),(R Z4154 u78 78)⟩,⟨⟨(R u8 Z365 8),(R Z6995 u92 92),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1988,(R u60 Z3067 60),Z4672⟩,⟨⟨(R Z693 u16 16),(R Z7332 u16 16),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u43 Z2214 43),Z3451,(R (R Z5095 u78 78) u86 86)⟩,⟨(R Z1116 u30 30),(R u109 Z2357 109),Z3716,(R (R Z5472 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z6712 u64 64),(R u8 Z154 8),(R u8 Z154 8)⟩,(R u43 Z1792 43),Z2734,Z4224⟩,⟨⟨(R Z483 u26 26),(R Z7055 u16 16),(R Z483 u26 26),(R Z483 u26 26)⟩,Z2047,(R u126 Z3195 126),(R Z4922 u86 86)⟩,⟨⟨Z776,(R Z7383 u16 16),Z776,Z776⟩,(R u107 Z2237 107),Z3498,(R (R Z5156 u78 78) u96 96)⟩,⟨(R u56 Z1216 56),(R (R Z2458 u16 16) u64 64),Z3773,(R Z5731 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5782 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u91 (R Z1408 u83 83) 91) u92 92),(R u113 Z2513 113),Z3875⟩,⟨⟨Z247,(R Z6842 u92 92),Z247,Z247⟩,Z1879,(R u56 Z2844 56),(R Z4524 u93 93)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z7280,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u56 (R u8 Z2069 8) 56),(R u126 Z3293 126),(R Z5012 u96 96)⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z7756 u92 92),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,(R u107 Z2277 107),Z3617,(R Z5262 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6078,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u87 Z1618 87),(R u113 Z2555 113),Z4118⟩,⟨⟨(R u87 Z340 87),(R Z6919 u16 16),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1965,(R u126 (R u90 Z2990 90) 126),(R Z4588 u96 96)⟩,⟨⟨(R Z614 u92 92),(R (R Z7308 u16 16) u83 83),(R Z614 u92 92),(R Z614 u92 92)⟩,Z2175,Z3392,(R (R Z5062 u78 78) u93 93)⟩,⟨(R Z1068 u23 23),(R u109 Z2324 109),Z3677,(R (R (R Z5454 u86 86) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6280 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1768,(R (R Z2675 u120 120) u124 124),(R Z4168 u78 78)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z7018,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,Z1993,(R (R u60 Z3077 60) u64 64),Z4706⟩,⟨⟨Z724,(R Z7339 u16 16),Z724,Z724⟩,(R u43 Z2223 43),Z3458,(R (R (R Z5138 u78 78) u93 93) u96 96)⟩,⟨(R u87 Z1178 87),(R u126 (R u109 Z2363 109) 126),Z3733,(R Z5494 u86 86)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z6732 u16 16),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u107 Z1818 107),(R u56 Z2750 56),Z4252⟩,⟨⟨(R u90 Z499 90),(R Z7166 u64 64),(R u90 Z499 90),(R u90 Z499 90)⟩,(R u56 Z2052 56),(R u126 (R u94 Z3202 94) 126),Z4932⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z7389 u16 16),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,(R u107 Z2241 107),Z3517,(R Z5166 u78 78)⟩,⟨(R (R Z1275 u26 26) u27 27),Z2477,Z3827,(R Z5738 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5806,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u60 Z1432 60),(R u49 Z2523 49),Z3883⟩,⟨⟨(R u8 Z262 8),Z6870,(R u8 Z262 8),(R u8 Z262 8)⟩,Z1887,(R u56 Z2863 56),(R Z4536 u93 93)⟩,⟨⟨Z579,(R (R Z7293 u16 16) u83 83),Z579,Z579⟩,Z2086,Z3319,(R Z5016 u96 96)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z7822 u64 64),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R u45 Z2301 45),Z3632,(R Z5269 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6108 u16 16),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u49 Z2588 49),(R (R Z4129 u78 78) u86 86)⟩,⟨⟨Z344,(R Z6926 u16 16),Z344,Z344⟩,Z1972,(R u60 (R u43 Z3007 43) 60),Z4604⟩,⟨⟨Z618,(R Z7320 u16 16),Z618,Z618⟩,Z2201,Z3399,(R Z5066 u78 78)⟩,⟨Z1099,(R u109 Z2328 109),Z3683,(R (R Z5458 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6348 u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1772,(R u113 Z2708 113),(R Z4187 u78 78)⟩,⟨⟨(R u1 Z414 1),Z7024,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2018,(R u126 (R u109 Z3134 109) 126),(R (R Z4910 u78 78) u93 93)⟩,⟨⟨(R Z749 u16 16),(R (R Z7355 u16 16) u92 92),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z2227 107),Z3464,(R (R Z5142 u78 78) u93 93)⟩,⟨(R u87 Z1188 87),(R u45 (R u43 Z2395 43) 45),Z3758,(R (R Z5709 u93 93) u96 96)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6764 u16 16),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1837,Z2787,(R (R Z4330 u86 86) u96 96)⟩,⟨⟨Z512,(R Z7176 u16 16),Z512,Z512⟩,(R u8 Z2056 8),(R Z3232 u64 64),(R Z4957 u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7413 u92 92),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z2246 43),Z3531,(R Z5182 u78 78)⟩,⟨(R u91 (R u90 Z1284 90) 91),Z2482,Z3831,(R Z5755 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5842,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1572,(R u49 Z2529 49),(R Z4052 u78 78)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z6877 u64 64),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,(R u45 Z1892 45),(R u49 Z2902 49),(R Z4556 u96 96)⟩,⟨⟨Z589,(R (R Z7297 u16 16) u92 92),Z589,Z589⟩,(R (R Z2100 u72 72) u120 120),Z3326,Z5030⟩,⟨⟨(R u84 Z1034 84),(R Z7841 u64 64),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u45 Z2309 45),Z3641,(R Z5276 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6232 u64 64),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2604 113),(R (R Z4149 u78 78) u96 96)⟩,⟨⟨(R u8 Z354 8),(R Z6930 u16 16),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1982,(R u107 (R u91 Z3044 91) 107),Z4646⟩,⟨⟨(R u109 Z657 109),(R Z7326 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2205,Z3433,(R (R (R Z5091 u78 78) u86 86) u93 93)⟩,⟨Z1107,(R u45 Z2334 45),Z3708,(R (R Z5465 u86 86) u96 96)⟩⟩,⟨⟨⟨Z141,Z6648,Z141,Z141⟩,Z1781,(R u113 Z2718 113),(R Z4210 u93 93)⟩,⟨⟨Z463,(R Z7035 u64 64),Z463,Z463⟩,Z2032,(R u109 Z3145 109),(R Z4914 u78 78)⟩,⟨⟨Z772,(R (R (R Z7361 u16 16) u64 64) u92 92),Z772,Z772⟩,(R u107 Z2232 107),Z3489,(R (R Z5149 u78 78) u96 96)⟩,⟨(R u87 (R Z1199 u83 83) 87),(R u109 (R u107 Z2421 107) 109),Z3762,(R (R Z5716 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6774 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1859,(R u56 Z2795 56),(R Z4344 u86 86)⟩,⟨⟨(R u43 Z525 43),(R Z7185 u16 16),(R u43 Z525 43),(R u43 Z525 43)⟩,(R u56 Z2061 56),Z3237,(R Z4965 u86 86)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7552 u83 83),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u60 (R u43 Z2250 43) 60),Z3559,(R Z5213 u86 86)⟩,⟨(R u90 Z1341 90),(R u49 Z2490 49),Z3858,(R Z5762 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5773 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u94 (R u90 Z1352 90) 94),(R u113 Z2507 113),Z3863⟩,⟨⟨(R u65 Z232 65),Z6812,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1874,(R u87 Z2833 87),(R (R Z4514 u93 93) u96 96)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z7251 u92 92),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u56 Z2066 56),Z3261,(R Z5006 u93 93)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z7676,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,(R u107 Z2272 107),Z3614,(R Z5259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6039 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u91 (R u87 Z1615 87) 91),(R u113 Z2550 113),Z4096⟩,⟨⟨(R u8 Z302 8),(R Z6916 u64 64),(R u8 Z302 8),(R u8 Z302 8)⟩,(R u109 Z1930 109),(R (R Z2971 u26 26) u62 62),(R Z4572 u96 96)⟩,⟨⟨Z602,(R Z7305 u16 16),Z602,Z602⟩,(R u109 (R u107 Z2140 107) 109),Z3351,Z5046⟩,⟨Z1042,(R u109 Z2315 109),Z3660,Z5298⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6248 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1754,(R u60 (R u56 Z2645 56) 60),(R Z4156 u78 78)⟩,⟨⟨(R u8 Z369 8),(R Z6997 u92 92),(R u8 Z369 8),(R u8 Z369 8)⟩,Z1990,(R (R u60 Z3073 60) u64 64),Z4676⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7333 u16 16) u92 92),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u43 Z2216 43),Z3452,(R (R Z5096 u78 78) u86 86)⟩,⟨(R Z1121 u30 30),(R u126 (R u109 Z2358 109) 126),Z3718,(R Z5480 u86 86)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z6715 u16 16),(R u8 Z159 8),(R u8 Z159 8)⟩,(R u43 Z1793 43),(R u56 Z2737 56),Z4228⟩,⟨⟨(R Z484 u26 26),(R Z7056 u16 16),(R Z484 u26 26),(R Z484 u26 26)⟩,Z2048,(R u126 (R u94 Z3197 94) 126),(R Z4926 u93 93)⟩,⟨⟨Z810,(R Z7386 u16 16),Z810,Z810⟩,(R u107 Z2238 107),Z3500,(R Z5158 u78 78)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z2459 u16 16) u64 64),Z3774,(R Z5732 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5795,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u91 Z1409 91) u92 92),(R u113 Z2516 113),Z3880⟩,⟨⟨(R u8 Z249 8),Z6857,(R u8 Z249 8),(R u8 Z249 8)⟩,Z1884,(R u56 Z2852 56),(R Z4528 u93 93)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z7281,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,Z2076,(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z5013 u96 96)⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R (R Z7765 u64 64) u92 92),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,(R Z2294 u124 124),Z3618,(R Z5263 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6089,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1630,(R u113 Z2556 113),Z4119⟩,⟨⟨Z341,(R Z6920 u16 16),Z341,Z341⟩,Z1966,(R u126 (R u90 Z2991 90) 126),Z4592⟩,⟨⟨(R Z615 u92 92),(R (R (R Z7310 u16 16) u83 83) u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,Z2176,Z3393,(R (R Z5063 u78 78) u96 96)⟩,⟨(R (R Z1093 u86 86) u93 93),(R u109 Z2325 109),Z3679,(R (R Z5455 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6284 u16 16),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1769,Z2681,(R Z4172 u78 78)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z7021 u64 64),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,Z1994,(R (R u60 Z3078 60) u64 64),Z4708⟩,⟨⟨(R Z746 u16 16),(R Z7341 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u43 Z2224 43),Z3460,(R (R Z5139 u78 78) u93 93)⟩,⟨(R u87 Z1182 87),(R u45 (R u43 Z2383 43) 45),Z3735,(R Z5498 u86 86)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6742,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u107 Z1819 107),(R u126 Z2768 126),(R (R Z4326 u86 86) u93 93)⟩,⟨⟨(R u90 Z501 90),(R Z7173 u16 16),(R u90 Z501 90),(R u90 Z501 90)⟩,(R u8 Z2053 8),(R u126 (R u94 Z3204 94) 126),Z4936⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z7390 u16 16),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,(R u43 Z2243 43),Z3519,(R Z5171 u78 78)⟩,⟨(R (R Z1276 u26 26) u27 27),Z2479,Z3828,(R Z5742 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5823,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1434 u20 20) u26 26) u27 27),(R u49 Z2525 49),Z3884⟩,⟨⟨(R u8 Z263 8),Z6871,(R u8 Z263 8),(R u8 Z263 8)⟩,Z1888,(R (R u56 Z2864 56) u64 64),(R Z4549 u93 93)⟩,⟨⟨(R Z586 u16 16),(R Z7294 u16 16),(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z2096 u120 120),Z3320,(R Z5020 u96 96)⟩,⟨⟨(R u84 Z1027 84),Z7834,(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u45 Z2306 45),Z3633,(R Z5270 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6170 u16 16),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1650 u16 16) u64 64),(R u49 Z2591 49),(R (R Z4131 u78 78) u86 86)⟩,⟨⟨(R u87 Z345 87),(R Z6927 u16 16),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1975,(R u107 Z3037 107),Z4620⟩,⟨⟨(R u45 Z622 45),(R Z7321 u16 16),(R u45 Z622 45),(R u45 Z622 45)⟩,Z2202,Z3412,(R Z5067 u78 78)⟩,⟨Z1101,(R u45 Z2330 45),Z3684,(R (R Z5459 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6400 u64 64) u83 83),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1778,(R u113 Z2712 113),(R Z4188 u78 78)⟩,⟨⟨(R u65 Z437 65),Z7025,(R u65 Z437 65),(R u65 Z437 65)⟩,Z2020,(R u126 (R u109 Z3137 109) 126),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨Z751,(R (R Z7356 u16 16) u92 92),Z751,Z751⟩,(R u107 Z2228 107),Z3465,(R (R Z5143 u78 78) u93 93)⟩,⟨(R u87 Z1189 87),(R u109 (R u107 Z2409 107) 109),Z3759,(R (R Z5710 u93 93) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z6766 u16 16),Z194,Z194⟩,Z1841,(R u56 Z2789 56),(R (R Z4331 u86 86) u96 96)⟩,⟨⟨(R u43 Z516 43),(R (R Z7178 u16 16) u92 92),(R u43 Z516 43),(R u43 Z516 43)⟩,(R u56 Z2057 56),(R Z3234 u64 64),(R Z4958 u86 86)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7449 u92 92),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u43 Z2247 43),Z3553,(R Z5186 u78 78)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z2483,Z3847,(R Z5756 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5856,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1575,(R u49 Z2530 49),(R Z4064 u86 86)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z6885 u16 16),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,(R u45 Z1899 45),Z2942,(R Z4560 u96 96)⟩,⟨⟨(R Z590 u16 16),(R Z7300 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z2101 u72 72) u120 120),Z3327,Z5035⟩,⟨(R (R u84 (R Z1036 u83 83) 84) u92 92),(R u45 Z2310 45),Z3652,Z5284⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6234 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2613 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u8 Z356 8),(R (R Z6931 u16 16) u64 64),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1984,(R u107 (R u91 Z3045 91) 107),Z4648⟩,⟨⟨(R u109 Z659 109),(R Z7327 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2206,Z3434,(R (R (R Z5092 u78 78) u86 86) u96 96)⟩,⟨Z1108,(R u45 Z2336 45),Z3710,(R (R Z5466 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z6654,(R u8 Z146 8),(R u8 Z146 8)⟩,Z1782,(R u113 Z2719 113),(R Z4212 u93 93)⟩,⟨⟨Z466,(R Z7036 u64 64),Z466,Z466⟩,Z2043,(R u126 Z3186 126),(R Z4915 u78 78)⟩,⟨⟨Z773,(R Z7378 u16 16),Z773,Z773⟩,(R u107 Z2233 107),Z3491,(R (R Z5150 u78 78) u96 96)⟩,⟨(R u87 (R Z1200 u83 83) 87),Z2435,Z3763,(R Z5719 u93 93)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6775 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1862,(R u87 Z2828 87),(R Z4352 u86 86)⟩,⟨⟨(R u43 Z530 43),(R (R Z7187 u16 16) u64 64),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u8 Z2062 8),Z3242,(R (R Z5002 u93 93) u96 96)⟩,⟨⟨Z883,(R Z7593 u92 92),Z883,Z883⟩,(R u43 Z2251 43),Z3581,(R Z5215 u86 86)⟩,⟨(R u90 Z1342 90),(R u49 Z2491 49),Z3859,(R Z5763 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17807 ok17807)

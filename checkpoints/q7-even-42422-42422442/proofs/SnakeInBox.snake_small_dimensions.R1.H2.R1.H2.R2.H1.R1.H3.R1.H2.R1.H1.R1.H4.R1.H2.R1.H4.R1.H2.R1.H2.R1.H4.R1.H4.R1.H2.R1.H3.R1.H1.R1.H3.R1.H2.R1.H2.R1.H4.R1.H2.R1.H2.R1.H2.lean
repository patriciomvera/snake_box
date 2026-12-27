import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s30242 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144003925214478352) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 8265096195010743402526) (lf 15503532199) (lf 15503532199)) (node (lf 1695889) (lf 103363220209672) (lf 1695889) (lf 1695889)) (lf 16443547861)) (node (node (lf 92919001325701) (lf 102265520652346) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362477585) (lf 927853678659469376) (lf 4362477585) (lf 4362477585)) (node (lf 729113) (lf 103364831641620) (lf 729113) (lf 729113)) (lf 14093884496544365527102)) (node (node (lf 1225005488064806924) (lf 6198790635077291409424) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11585104749883086422042) (lf 140752454778892) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441441) (lf 1062939679261065252) (lf 141302345441441) (lf 141302345441441)) (lf 3375405)) (node (node (lf 7969714099905612644488) (lf 8264898033328603856920) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6912860231) (lf 950360687853895722) (lf 6912860231) (lf 6912860231)) (lf 7315742795) (lf 3514795))) (node (node (node (lf 2483101701) (lf 954846689523687448) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 954855485616947240) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728707) (lf 103364831576076) (lf 1728707) (lf 1728707)) (lf 1693418338862694456)) (node (node (lf 11476770955) (lf 109964249595968) (lf 11476770955) (lf 11476770955)) (node (lf 12685041829) (lf 9371864833728054919240) (lf 12685041829) (lf 12685041829)) (node (lf 1827037) (lf 765703206855852070) (lf 1827037) (lf 1827037)) (lf 3252619)) (node (node (lf 1220629) (lf 8264852992934283558928) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 116011094409236) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925315) (lf 882808892466692138) (lf 1925315) (lf 1925315)) (lf 3440961)) (node (node (lf 12550627467) (lf 1134990677303099416) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 116011094655026) (lf 15638012101) (lf 15638012101)) (lf 139104127639757) (lf 3252619))) (node (node (node (lf 13221798021) (lf 107212987432990) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9371954888128416448552) (lf 1400875) (lf 1400875)) (node (lf 680007) (lf 103363488645132) (lf 680007) (lf 680007)) (lf 17114816755)) (node (node (lf 112709673787531) (lf 954873085252239432) (lf 112709673787531) (lf 112709673787531)) (node (lf 846777896962130068) (lf 9298167936022699835476) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8389402717) (lf 107762877497392) (lf 8389402717) (lf 8389402717)) (lf 3522833)) (node (node (lf 2080579607) (lf 9371783738148436525072) (lf 2080579607) (lf 2080579607)) (node (lf 175926223028280) (lf 17181179987) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443580645) (lf 1062952878098710578) (lf 16443580645) (lf 16443580645)) (lf 3539273)) (node (node (lf 8191210140627843072142) (lf 9371900836136794882072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1679437) (lf 129754989428819) (lf 1679437) (lf 1679437)) (lf 2089199) (lf 3539325))) (node (node (node (lf 22541666230281) (lf 92363473551400) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819194023) (lf 9371864826031473524794) (lf 12819194023) (lf 12819194023)) (node (lf 1827015) (lf 1153049057351761932) (lf 1827015) (lf 1827015)) (lf 141304224719069)) (node (node (lf 9731956875) (lf 1144027568137027662) (lf 9731956875) (lf 9731956875)) (node (lf 1107989973884518550) (lf 1062965519663857672) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 778319) (lf 104466222415934) (lf 778319) (lf 778319)) (lf 3522845)) (node (node (lf 31337759301653) (lf 9371900831738748370960) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115941660810297348) (lf 1062965521542905892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1071986466303623276) (lf 15503777959) (lf 15503777959)) (lf 3473749)) (node (node (lf 1368227) (lf 9297996769550045495326) (lf 1368227) (lf 1368227)) (node (lf 8707854107422429315212) (lf 140753864745076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8255332403) (lf 878304191582781456)))) (node (node (node (node (lf 1138821) (lf 756688304778575896) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 9371954882630858309662) (lf 26940786663461) (lf 26940786663461)) (node (lf 1843405) (lf 140750105935880) (lf 1843405) (lf 1843405)) (lf 1040503)) (node (node (lf 110512261177481) (lf 900827140340645946) (lf 110512261177481) (lf 110512261177481)) (node (lf 1378133375235407890) (lf 1144026463994478656) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 15101272217) (lf 846777894947979284) (lf 15101272217) (lf 15101272217)) (lf 9445881521099733975230)) (node (node (lf 9731956877) (lf 7526956208386795044880) (lf 9731956877) (lf 9731956877)) (node (lf 105015911211163) (lf 122605076348942) (lf 105015911211163) (lf 105015911211163)) (node (lf 942183) (lf 882808892064038948) (lf 942183) (lf 942183)) (lf 3195187)) (node (node (lf 7969822190145161560200) (lf 7379535382582227583000) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8486430125394151096454) (lf 1044951123436044330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943787) (lf 3309923))) (node (node (node (lf 4630618117) (lf 1008913529116033048) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 7822320299542938452008) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 6272631652368769122316) (lf 64327135043605) (lf 64327135043605)) (lf 8523849851)) (node (node (lf 11476885643) (lf 116553870213155) (lf 11476885643) (lf 11476885643)) (node (lf 16443138213) (lf 9371954905720602493000) (lf 16443138213) (lf 16443138213)) (node (lf 1827019) (lf 93469226172458) (lf 1827019) (lf 1827019)) (lf 3318163)) (node (node (lf 5704458261) (lf 756683906530738192) (lf 5704458261) (lf 5704458261)) (node (lf 1432213955031851066) (lf 122606687879206) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 8929278100447367282850) (lf 140750106214442) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 156136825372692) (lf 7822320290746845429784) (lf 156136825372692) (lf 156136825372692)) (node (lf 14564270217) (lf 122608164470840) (lf 14564270217) (lf 14564270217)) (lf 139104127590605) (lf 3449251))) (node (node (node (lf 2617368583) (lf 954849988058570782) (lf 2617368583) (lf 2617368583)) (node (lf 1053944578863022218) (lf 927843783054721082) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 974919) (lf 140746883989516) (lf 974919) (lf 974919)) (lf 16846250171)) (node (node (lf 112159850864778) (lf 927853686511222860) (lf 112159850864778) (lf 112159850864778)) (node (lf 1098981675118133396) (lf 950340894362599432) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 761941) (lf 17181179952) (lf 761941) (lf 761941)) (lf 3277079)) (node (node (lf 10256524826167014998022) (lf 954842291477413904) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1597507) (lf 950352990869733412) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1153025970560024632) (lf 15906676933) (lf 15906676933)) (lf 3440973)) (node (node (lf 123705863954577) (lf 6862945487022662680606) (lf 123705863954577) (lf 123705863954577)) (node (lf 12249052438445024641036) (lf 134154580099188) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17114718415) (lf 3441023))) (node (node (node (lf 79790579942186610048679940) (lf 918826688060915747) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040583339) (lf 8265096210403906191418) (lf 16040583339) (lf 16040583339)) (node (lf 1630359) (lf 87970460073998) (lf 1630359) (lf 1630359)) (lf 139104664527069)) (node (node (lf 113810124972175) (lf 1135023667417153620) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362543129) (lf 122606285062156) (lf 4362543129) (lf 4362543129)) (node (lf 1827023) (lf 130854501482606) (lf 1827023) (lf 1827023)) (lf 3473695)) (node (node (lf 10330573011789929414664) (lf 6198817661073102192664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111478853765) (lf 950352991003951142) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274537) (lf 140753864458356) (lf 7047274537) (lf 7047274537)) (lf 3424599)) (node (node (lf 10773348921001831055364) (lf 927828389891932190) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339945998) (lf 720654014831771656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8389566579) (lf 900827137522073616)))) (node (node (node (node (lf 1597575) (lf 878304192119652376) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 7527109343968265453608) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101141137) (lf 846754804666581004) (lf 15101141137) (lf 15101141137)) (lf 2089207)) (node (node (lf 7379454313395251101828) (lf 954865381221621818) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1532083) (lf 1144027563506122816) (lf 1532083) (lf 1532083)) (node (lf 761883) (lf 1153055654958497812) (lf 761883) (lf 761883)) (lf 17249067261)) (node (node (lf 9731940489) (lf 9371630615761105649680) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150620029082) (lf 1004407180038225934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 1153051257985663012) (lf 1925349) (lf 1925349)) (lf 3391803)) (node (node (lf 221195) (lf 8264979098121896673304) (lf 221195) (lf 221195)) (node (lf 12101532535098123534404) (lf 122607894986800) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 1941613) (lf 3309929))) (node (node (node (lf 10000343173) (lf 1135014318682636312) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 8265060171711282511912) (lf 101716168335497) (lf 101716168335497)) (node (lf 9003002018649834406084) (lf 8707601870102859120652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833459)) (node (node (lf 1140957195) (lf 123156241842240) (lf 1140957195) (lf 1140957195)) (node (lf 16443220153) (lf 8265096220299510841420) (lf 16443220153) (lf 16443220153)) (node (lf 1728667) (lf 882798996190953514) (lf 1728667) (lf 1728667)) (lf 3178761)) (node (node (lf 14295408787) (lf 9371702673355143708688) (lf 14295408787) (lf 14295408787)) (node (lf 12819325087) (lf 101165807853624) (lf 12819325087) (lf 12819325087)) (node (lf 7047258181) (lf 107764756545584) (lf 7047258181) (lf 7047258181)) (lf 3260741)) (node (node (lf 1302559) (lf 7822338305145354944536) (lf 1302559) (lf 1302559)) (node (lf 5302231115) (lf 1062965522885083192) (lf 5302231115) (lf 5302231115)) (lf 69826438291535) (lf 3187075))) (node (node (node (lf 13355786375) (lf 1008913529518686238) (lf 13355786375) (lf 13355786375)) (node (lf 2885984269) (lf 1144016568389730362) (lf 2885984269) (lf 2885984269)) (node (lf 1777875) (lf 855787292689154060) (lf 1777875) (lf 1777875)) (lf 1711436586065756252)) (node (node (lf 17043571204107) (lf 1135019269370642508) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416508055) (lf 1004393985495842824) (lf 12416508055) (lf 12416508055)) (node (lf 15101305045) (lf 140749435043890) (lf 15101305045) (lf 15101305045)) (lf 3473689)) (node (node (lf 1253527) (lf 9371846788543219826704) (lf 1253527) (lf 1253527)) (node (lf 1630403) (lf 950360687451242532) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1153049060304551992) (lf 15369543845) (lf 15369543845)) (lf 3359055)) (node (node (lf 123156108132504) (lf 8264898036627138740254) (lf 123156108132504) (lf 123156108132504)) (node (lf 13758980293) (lf 140752455188542) (lf 13758980293) (lf 13758980293)) (lf 2105583) (lf 107214866432035))) (node (node (node (lf 79791760605869320014209028) (lf 954855485616750627) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16040386703) (lf 9371954898024021098554) (lf 16040386703) (lf 16040386703)) (node (lf 5973385289) (lf 846770197963816974) (lf 5973385289) (lf 5973385289)) (lf 9445872513900345131196)) (node (node (lf 7600770206283894702214) (lf 1144037461594194016) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416524441) (lf 122604942131212) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457348696) (lf 140753058922600) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)) (node (node (lf 101715631349911) (lf 8264852997332330070040) (lf 101715631349911) (lf 101715631349911)) (node (lf 7822338331541218279556) (lf 116011094556710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257865) (lf 3440987)) (node (node (lf 1026913085091496068) (lf 1144001175226941470) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15101190349) (lf 87970057420808) (lf 15101190349) (lf 15101190349)) (lf 7852564565) (lf 954852740864573456)))) (node (node (node (node (lf 1597587) (lf 900827138058944536) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 9371783751342576058408) (lf 31339370061861) (lf 31339370061861)) (node (lf 696403) (lf 1153002877862707212) (lf 696403) (lf 696403)) (lf 7852597305)) (node (node (lf 1006739467) (lf 1135014320964337722) (lf 1006739467) (lf 1006739467)) (node (lf 16308986035) (lf 1135030259721961536) (lf 16308986035) (lf 16308986035)) (node (lf 1007691) (lf 103365100175396) (lf 1007691) (lf 1007691)) (lf 141304291885280)) (node (node (lf 3422724115) (lf 7379409277394614468624) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 950349691261059092) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 103365501911082) (lf 1925351) (lf 1925351)) (lf 3244351)) (node (node (lf 10671579283) (lf 918817891968090136) (lf 10671579283) (lf 10671579283)) (node (lf 12101532535098123517960) (lf 127558314950704) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 8389501005) (lf 3342703))) (node (node (node (lf 11074117765) (lf 756694358199435294) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 8265096200508301541416) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9003002017000365523092) (lf 765688905688498188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114833147)) (node (node (lf 139277) (lf 139648916504640) (lf 139277) (lf 139277)) (node (lf 12684927125) (lf 9372081008709192351820) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956932425629850) (lf 140748898172970) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408145)) (node (node (lf 14295408773) (lf 7600896307069098344464) (lf 14295408773) (lf 14295408773)) (node (lf 17114325151) (lf 104464342736958) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 134153036005424) (lf 7852564549) (lf 7852564549)) (lf 3408201)) (node (node (lf 10551960982613777367054) (lf 9298086838244058185752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99740291179273090748661770) (lf 122608298721342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1958123) (lf 3416479))) (node (node (node (lf 22541129293831) (lf 1144021518340046878) (lf 22541129293831) (lf 22541129293831)) (node (lf 7315267621) (lf 9371846811632964010042) (lf 7315267621) (lf 7315267621)) (node (lf 1777815) (lf 1098981672567603212) (lf 1777815) (lf 1777815)) (lf 141304224768245)) (node (node (lf 43432789811215) (lf 1144026468625399884) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974287270054) (lf 1004403881100640264) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980353237) (lf 1044936279357980728) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 1302679) (lf 9298086833846011674640) (lf 1302679) (lf 1302679)) (node (lf 55530505183301) (lf 1004407181514620964) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 1062957276816310340) (lf 7449927719) (lf 7449927719)) (lf 3539279)) (node (node (lf 319523) (lf 7379535385880762466334) (lf 319523) (lf 319523)) (node (lf 13758931085) (lf 140753058463827) (lf 13758931085) (lf 13758931085)) (lf 2105577) (lf 878285499884830736))) (node (node (node (lf 110511187370119) (lf 1008913530189774888) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635782286) (lf 954873077803057216) (lf 130854635782286) (lf 130854635782286)) (node (lf 794713) (lf 1153055654555844622) (lf 794713) (lf 794713)) (lf 9445872510601273245884)) (node (node (lf 26939175854089) (lf 1144052854756982908) (lf 26939175854089) (lf 26939175854089)) (node (lf 11584834533905444192282) (lf 122608164110348) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556818520) (lf 765702099828031524) (lf 193520556818520) (lf 193520556818520)) (lf 3227943)) (node (node (lf 119307817394325) (lf 756688304577249304) (lf 119307817394325) (lf 119307817394325)) (node (lf 1630279) (lf 140752454991910) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 3375457)) (node (node (lf 1384615) (lf 7822338308443889827870) (lf 1384615) (lf 1384615)) (node (lf 1695945) (lf 846766899026231304) (lf 1695945) (lf 1695945)) (lf 16443662549) (lf 1134986279256350736))))) (node (node (node (node (node (lf 155655) (lf 1144021517400522768) (lf 155655) (lf 155655)) (node (lf 1368199) (lf 9298113863140357341214) (lf 1368199) (lf 1368199)) (node (lf 15101173961) (lf 1153022668803866632) (lf 15101173961) (lf 15101173961)) (lf 1135041812513980628)) (node (node (lf 110511187370117) (lf 102259078201402) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416572945) (lf 954875276826345536) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101272277) (lf 140748226986004) (lf 15101272277) (lf 15101272277)) (lf 14093884494345342271550)) (node (node (lf 1225005488064790536) (lf 6862873421732043227152) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 105016045559979) (lf 122606285078542) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248821409) (lf 140748494602276) (lf 17248821409) (lf 17248821409)) (lf 3178801)) (node (node (lf 7969822190145161576596) (lf 9297915701458217795608) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13893181639) (lf 116011094589482) (lf 13893181639) (lf 13893181639)) (lf 8255299691) (lf 3539297))) (node (node (node (lf 4630585349) (lf 954846689523949592) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 1008898681950699560) (lf 57727112224777) (lf 57727112224777)) (node (lf 1990867) (lf 882793497290637324) (lf 1990867) (lf 1990867)) (lf 1693418338057388088)) (node (node (lf 13624254603) (lf 112161125400640) (lf 13624254603) (lf 13624254603)) (node (lf 12685041813) (lf 9371873840927309676616) (lf 12685041813) (lf 12685041813)) (node (lf 1810635) (lf 91270202916902) (lf 1810635) (lf 1810635)) (lf 3260675)) (node (node (lf 1677893651) (lf 9297870661063897497616) (lf 1677893651) (lf 1677893651)) (node (lf 69823350956063) (lf 1062965520469164052) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990851) (lf 1044938479052324906) (lf 1990851) (lf 1990851)) (lf 3473729)) (node (node (lf 837756402512576650) (lf 1143997876692058136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13490495625) (lf 1062965522482430002) (lf 13490495625) (lf 13490495625)) (lf 16980484325) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 900827138461597726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550758539) (lf 9372080988917983051816) (lf 12550758539) (lf 12550758539)) (node (lf 974931) (lf 882782497342357516) (lf 974931) (lf 974931)) (lf 17114816747)) (node (node (lf 79174300680324) (lf 1008916280780783688) (lf 79174300680324) (lf 79174300680324)) (node (lf 1098981675520901284) (lf 9371954912317672259668) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 794717) (lf 127554087092272) (lf 794717) (lf 794717)) (lf 3178773)) (node (node (lf 1677910023) (lf 900799095143661584) (lf 1677910023) (lf 1677910023)) (node (lf 175926223028272) (lf 17181696160) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 882808893406216248) (lf 15638241477) (lf 15638241477)) (lf 3293515)) (node (node (lf 8191210140077751713934) (lf 9298167903037351002136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 59928551710733) (lf 129756533588076) (lf 59928551710733) (lf 59928551710733)) (lf 1958095) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 107213658521640) (lf 40133852274697) (lf 40133852274697)) (node (lf 11476983951) (lf 7822347331036307374138) (lf 11476983951) (lf 11476983951)) (node (lf 2023647) (lf 1153051256375050252) (lf 2023647) (lf 2023647)) (lf 141304224719037)) (node (node (lf 87420906365063) (lf 1008922871206674467) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515577) (lf 140752454746120) (lf 1515577) (lf 1515577)) (node (lf 1040479) (lf 107764757299268) (lf 1040479) (lf 1040479)) (lf 3359007)) (node (node (lf 31337759301641) (lf 9298167898639304491024) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681115943859833552900) (lf 1098994318561935396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 1099008064067895404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490133)) (node (node (lf 1400995) (lf 9371783745845017919518) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 720652915320127496) (lf 61028197556295) (lf 61028197556295)) (lf 16443662515) (lf 89619861864464)))) (node (node (node (node (lf 1335429) (lf 837753097467224088) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 9372080983420424912926) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101173905) (lf 1153049057083326472) (lf 15101173905) (lf 15101173905)) (lf 974951)) (node (node (lf 110512261243017) (lf 918841538850160698) (lf 110512261243017) (lf 110512261243017)) (node (lf 1378164162030886946) (lf 954876376337989696) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 14564270233) (lf 8560117993903508357140) (lf 14564270233) (lf 14564270233)) (lf 9445881521099197104318)) (node (node (lf 88520417992841) (lf 7822104113566684741648) (lf 88520417992841) (lf 88520417992841)) (node (lf 138001528610987) (lf 950360685974847502) (lf 138001528610987) (lf 138001528610987)) (node (lf 942187) (lf 1044938478649671716) (lf 942187) (lf 942187)) (lf 3277107)) (node (node (lf 1269787) (lf 7527109335172172431384) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 1062965521945559082) (lf 1646665) (lf 1646665)) (lf 16846250155) (lf 3342691))) (node (node (node (lf 2483200005) (lf 1134990677302861848) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 8265042157312772997160) (lf 101716168335525) (lf 101716168335525)) (node (lf 102762974726248130400632900) (lf 738667307924226060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389615731)) (node (node (lf 13624500363) (lf 116559171977280) (lf 13624500363) (lf 13624500363)) (node (lf 16443138197) (lf 9372081006510169096264) (lf 16443138197) (lf 16443138197)) (node (lf 2056415) (lf 801734202898137130) (lf 2056415) (lf 2056415)) (lf 3326211)) (node (node (lf 5704425477) (lf 7822176171160722800656) (lf 5704425477) (lf 5704425477)) (node (lf 1564859) (lf 116009886548010) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1153025969620500522) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 156136825372684) (lf 8265042148516679974936) (lf 156136825372684) (lf 156136825372684)) (node (lf 15638012041) (lf 1004407182856798264) (lf 15638012041) (lf 15638012041)) (lf 1135037413930598604) (lf 3473785))) (node (node (node (lf 9597689991) (lf 954849988058832926) (lf 9597689991) (lf 9597689991)) (node (lf 3288686629) (lf 954865381221597242) (lf 3288686629) (lf 3288686629)) (node (lf 581655) (lf 846777894411108364) (lf 581655) (lf 581655)) (lf 2072701)) (node (node (lf 112159649513604) (lf 954875282128011340) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098981675520786580) (lf 122606285029384) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 8389369933) (lf 103366039699506) (lf 8389369933) (lf 8389369933)) (lf 3375385)) (node (node (lf 10268893331) (lf 1008885487811166224) (lf 10268893331) (lf 10268893331)) (node (lf 565315) (lf 1004396186398179364) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 8560172056890246201400) (lf 15906676901) (lf 15906676901)) (lf 3457357)) (node (node (lf 123705863905425) (lf 756691603112132638) (lf 123705863905425) (lf 123705863905425)) (node (lf 12249124504285601153036) (lf 17181597884) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 17248936173) (lf 3473791))) (node (node (node (lf 79791760605864921497911300) (lf 918826688061136936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040419471) (lf 9298113878533520130106) (lf 16040419471) (lf 16040419471)) (node (lf 2023575) (lf 103364831592462) (lf 2023575) (lf 2023575)) (lf 139104664527037)) (node (node (lf 10671480971) (lf 1144030864524427348) (lf 10671480971) (lf 10671480971)) (node (lf 3825541145) (lf 1004392886252634124) (lf 3825541145) (lf 3825541145)) (node (lf 2089183) (lf 17181409440) (lf 2089183) (lf 2089183)) (lf 3490079)) (node (node (lf 10330573028832560988180) (lf 6862900447727854010392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125908377247941) (lf 122606686961702) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258185) (lf 1153049061109858372) (lf 7047258185) (lf 7047258185)) (lf 3490135)) (node (node (lf 11342749829) (lf 954849988058808350) (lf 11342749829) (lf 11342749829)) (node (lf 12322920488879339913230) (lf 846754804398145544) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 7852679253) (lf 918841536031588368)))) (node (node (node (node (lf 1204363) (lf 107212584779800) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 7822257249148155150376) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646737) (lf 1152999579327774732) (lf 1646737) (lf 1646737)) (lf 2023655)) (node (node (lf 7379454317793297612932) (lf 954870335869190202) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466515) (lf 1008922871206674496) (lf 1466515) (lf 1466515)) (node (lf 680011) (lf 765702107344224292) (lf 680011) (lf 680011)) (lf 141304359002337)) (node (node (lf 10805715085) (lf 6198817656675055681552) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150619963546) (lf 1062972117136277518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 103365233475622) (lf 1990885) (lf 1990885)) (lf 3506491)) (node (node (lf 483355) (lf 9297996766251510611992) (lf 483355) (lf 483355)) (node (lf 12101460469257547055112) (lf 14161510448) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 68726792478797) (lf 3342697))) (node (node (node (lf 11074084997) (lf 1143997876691820568) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 9298077839840896450600) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117540287063797563540) (lf 1153011673955860492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523833451)) (node (node (lf 106507) (lf 123158389325888) (lf 106507) (lf 106507)) (node (lf 12416491669) (lf 9298113888429124780108) (lf 12416491669) (lf 12416491669)) (node (lf 2056395) (lf 1044928582776586282) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 10268876933) (lf 837748699823554576) (lf 10268876933) (lf 10268876933)) (node (lf 17114325179) (lf 122607895838776) (lf 17114325179) (lf 17114325179)) (node (lf 7852630117) (lf 127555966140464) (lf 7852630117) (lf 7852630117)) (lf 3293509)) (node (node (lf 10551960965571011592206) (lf 9298077831044803428376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7181279307) (lf 1062972119954849848) (lf 7181279307) (lf 7181279307)) (lf 1648386740300103782) (lf 3219847))) (node (node (node (lf 7305658333200028598407) (lf 1134993975837745182) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315218469) (lf 7822320309438543102010) (lf 7315218469) (lf 7315218469)) (node (lf 1827033) (lf 882808890453426188) (lf 1827033) (lf 1827033)) (lf 1711436586065690716)) (node (node (lf 43431850270731) (lf 1144026463994478627) (lf 43431850270731) (lf 43431850270731)) (node (lf 16577405095) (lf 950352988990685192) (lf 16577405095) (lf 16577405095)) (node (lf 15101305037) (lf 103366442352696) (lf 15101305037) (lf 15101305037)) (lf 3490073)) (node (node (lf 10671546515) (lf 7822338300747308433424) (lf 10671546515) (lf 10671546515)) (node (lf 1663171) (lf 1004403882979688484) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 1153055657374416952) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408207)) (node (node (lf 123156108132496) (lf 9297915704756752678942) (lf 123156108132496) (lf 123156108132496)) (node (lf 15906480331) (lf 1062965523690389572) (lf 15906480331) (lf 15906480331)) (lf 17248919785) (lf 13086752803))) (node (node (node (lf 84122371432583) (lf 954855485616971816) (lf 84122371432583) (lf 84122371432583)) (node (lf 104465014505614) (lf 9372080998813587701818) (lf 104465014505614) (lf 104465014505614)) (node (lf 729173) (lf 103363622862862) (lf 729173) (lf 729173)) (lf 9445872513900345000124)) (node (node (lf 1187857) (lf 1144037459110920259) (lf 1187857) (lf 1187857)) (node (lf 12416524441) (lf 1004403881369075724) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457348696) (lf 1099008062188847212) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309861)) (node (node (lf 101715094462601) (lf 9297870665461944008728) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412634141899923931268) (lf 950367284655325222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257833) (lf 3490139)) (node (node (lf 1368103) (lf 8265042151815214858270) (lf 1368103) (lf 1368103)) (node (lf 1695949) (lf 103364831543304) (lf 1695949) (lf 1695949)) (lf 13724936101522781798484) (lf 954842291477438480)))) (node (node (node (node (lf 7158066364012550996100) (lf 918817891967852568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 900812289283194920) (lf 26940786647049) (lf 26940786647049)) (node (lf 942163) (lf 738678309214519308) (lf 942163) (lf 942163)) (lf 7047159865)) (node (node (lf 2885804043) (lf 1144016570873266234) (lf 2885804043) (lf 2885804043)) (node (lf 16308986035) (lf 1144037459110920256) (lf 16308986035) (lf 16308986035)) (node (lf 614427) (lf 1062939682751217700) (lf 614427) (lf 614427)) (lf 3162371)) (node (node (lf 3422740499) (lf 7526983229984559317008) (lf 3422740499) (lf 3422740499)) (node (lf 16912982202) (lf 950350790772703252) (lf 16912982202) (lf 16912982202)) (node (lf 1990887) (lf 1062942977795948586) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 10671579275) (lf 927825091357048856) (lf 10671579275) (lf 10671579275)) (node (lf 110514274869385) (lf 129757338239024) (lf 110514274869385) (lf 110514274869385)) (lf 13429788191944845590604) (lf 3482023))) (node (node (node (lf 13221601413) (lf 878294296917508126) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 9298113868637915480104) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 729159) (lf 846770197829599244) (lf 729159) (lf 729159)) (lf 16980599027)) (node (node (lf 5167521805) (lf 139651063988288) (lf 5167521805) (lf 5167521805)) (node (lf 16443220133) (lf 9298113889528636407886) (lf 16443220133) (lf 16443220133)) (node (lf 1810525) (lf 97867272699952) (lf 1810525) (lf 1810525)) (lf 3440913)) (node (node (lf 954846693886673028) (lf 7822257235954015617040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325151) (lf 122608298491966) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 17181409328) (lf 7852564517) (lf 7852564517)) (lf 3424585)) (node (node (lf 8191075032088930599054) (lf 9371873814539030609944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15772262603) (lf 107764756668484) (lf 15772262603) (lf 15772262603)) (lf 17114718439) (lf 3441021))) (node (node (node (lf 40133852209159) (lf 878304193193394216) (lf 40133852209159) (lf 40133852209159)) (node (lf 7315267597) (lf 7822338323837052616762) (lf 7315267597) (lf 7315267597)) (node (lf 1728711) (lf 140750105968652) (lf 1728711) (lf 1728711)) (lf 141304224768237)) (node (node (lf 43432789794827) (lf 954876383787122766) (lf 43432789794827) (lf 43432789794827)) (node (lf 1107989974287270038) (lf 116011094310920) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16980353229) (lf 1062950677867495480) (lf 16980353229) (lf 16980353229)) (lf 3440925)) (node (node (lf 1237127) (lf 9371873810140984098832) (lf 1237127) (lf 1237127)) (node (lf 42336097181701) (lf 950367284521107492) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040927463) (lf 140750643232836) (lf 16040927463) (lf 16040927463)) (lf 3375445)) (node (node (lf 352291) (lf 7527109338470707314718) (lf 352291) (lf 352291)) (node (lf 15906611405) (lf 140753059438696) (lf 15906611405) (lf 15906611405)) (lf 140753462198504) (lf 878288798419763216))) (node (node (node (lf 110512261111943) (lf 1135014319756378152) (lf 110512261111943) (lf 110512261111943)) (node (lf 130854635749518) (lf 1008916274136809536) (lf 130854635749518) (lf 130854635749518)) (node (lf 6510288921) (lf 765699907515662356) (lf 6510288921) (lf 6510288921)) (lf 2089087)) (node (node (lf 26939175837705) (lf 1144052852273938499) (lf 26939175837705) (lf 26939175837705)) (node (lf 11585104751532957909034) (lf 1004407179904008204) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101304993) (lf 846770199440212004) (lf 15101304993) (lf 15101304993)) (lf 3260711)) (node (node (lf 101715631349897) (lf 7379454317788934766616) (lf 101715631349897) (lf 101715631349897)) (node (lf 5302198343) (lf 116009885630506) (lf 5302198343) (lf 5302198343)) (lf 128108474212521) (lf 3408225)) (node (node (lf 11342766215) (lf 9298077834343338311710) (lf 11342766215) (lf 11342766215)) (node (lf 13893181585) (lf 1153011673687425032) (lf 13893181585) (lf 13893181585)) (lf 139104664461525) (lf 1134996725959720976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878288798956634136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1892519) (lf 9371900839435329765406) (lf 1892519) (lf 1892519)) (node (lf 1679561) (lf 1044938476770623496) (lf 1679561) (lf 1679561)) (lf 2023543)) (node (node (lf 92919001391241) (lf 107214866481210) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369129474381381648) (lf 1008918473160097856) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14564368585) (lf 828743699055116308) (lf 14564368585) (lf 14564368585)) (lf 141304358985919)) (node (node (lf 79724190736521) (lf 684626312492679184) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648939) (lf 950349690858405902) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746397716005191840) (lf 846777896021721124) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244337)) (node (node (lf 7969822186296669536392) (lf 9371702677753190219800) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15503794375) (lf 122608164356138) (lf 15503794375) (lf 15503794375)) (lf 16040960235) (lf 3162467))) (node (node (node (lf 1409392645) (lf 954870333587488792) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 1134999473396121640) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728659) (lf 1062937482385784844) (lf 1728659) (lf 1728659)) (lf 1693417238545760312)) (node (node (lf 10403045515) (lf 112163272884288) (lf 10403045515) (lf 10403045515)) (node (lf 16443220147) (lf 8265096218100487585864) (lf 16443220147) (lf 16443220147)) (node (lf 2056413) (lf 103365234393126) (lf 2056413) (lf 2056413)) (lf 3285391)) (node (node (lf 5704425491) (lf 9371657637358869921808) (lf 5704425491) (lf 5704425491)) (node (lf 69823216705567) (lf 140752454844436) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 1062952877561839658) (lf 1990819) (lf 1990819)) (lf 3506497)) (node (node (lf 156132396138508) (lf 7527172385566955733016) (lf 156132396138508) (lf 156132396138508)) (node (lf 128106595131529) (lf 140752455090226) (lf 128106595131529) (lf 128106595131529)) (lf 15906676941) (lf 3408249))) (node (node (node (lf 1006706695) (lf 918841536971112478) (lf 1006706695) (lf 1006706695)) (node (lf 15772115115) (lf 900822184887844922) (lf 15772115115) (lf 15772115115)) (node (lf 679959) (lf 1062926485121531916) (lf 679959) (lf 679959)) (lf 17114816699)) (node (node (lf 918813498284261508) (lf 1135017070347386952) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675520901268) (lf 9372081013107238862932) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6241820749) (lf 129753110380592) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 2080563219) (lf 918813493921579024) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047669808) (lf 950350791846445092) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241445) (lf 1062952878501363768) (lf 15638241445) (lf 15638241445)) (lf 3375437)) (node (node (lf 88521357598865) (lf 9371954879332323426328) (lf 88521357598865) (lf 88521357598865)) (node (lf 59928551661581) (lf 129754989428831) (lf 59928551661581) (lf 59928551661581)) (lf 17114718443) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 900812295390167080) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040419495) (lf 9298086856935755857978) (lf 16040419495) (lf 16040419495)) (node (lf 1826967) (lf 1153052355886694412) (lf 1826967) (lf 1826967)) (lf 141304224653533)) (node (node (lf 9731956871) (lf 1008922871206674499) (lf 9731956871) (lf 9731956871)) (node (lf 35737953443865) (lf 1004380791624548364) (lf 35737953443865) (lf 35737953443865)) (node (lf 778271) (lf 127555966599272) (lf 778271) (lf 778271)) (lf 3408159)) (node (node (lf 31337759285257) (lf 9371954874934276915216) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111747322053) (lf 140751649669156) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 140753327587436) (lf 1908841) (lf 1908841)) (lf 3539285)) (node (node (lf 1466531) (lf 900806791725056030) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339946054) (lf 846753704886501384) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 9224480056519836713138) (lf 79169334018064)))) (node (node (node (node (lf 1597573) (lf 837759151089598488) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 837761893963087912) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679505) (lf 1153055654153191432) (lf 1679505) (lf 1679505)) (lf 2023667)) (node (node (lf 6198790635083801870468) (lf 927848738104918074) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1378164161560985618) (lf 1008919572671742016) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 761931) (lf 1062952876085444628) (lf 761931) (lf 761931)) (lf 9445881518900173848766)) (node (node (lf 10805715087) (lf 8264825971336519286800) (lf 10805715087) (lf 10805715087)) (node (lf 7010609527555859234970) (lf 116011094360078) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106994141370981130044981282) (lf 1062952877159186468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309875)) (node (node (lf 253979) (lf 7600896311467144855576) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 1098994318964588586) (lf 57729259986953) (lf 57729259986953)) (lf 15772246187) (lf 3178857))) (node (node (node (lf 4630683653) (lf 1134996726496591896) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 9371846801737359360040) (lf 92919941079177) (lf 92919941079177)) (node (lf 102762089264516544363790356) (lf 6789140486433576091660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615723)) (node (node (lf 7453250302387237781643) (lf 116553870237760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090981) (lf 7822347340931912024140) (lf 12685090981) (lf 12685090981)) (node (lf 1826971) (lf 828755800662409258) (lf 1826971) (lf 1826971)) (lf 3350935)) (node (node (lf 10182981044251920580612) (lf 8264898028930557345808) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819325087) (lf 122606956314666) (lf 12819325087) (lf 12819325087)) (node (lf 7315726437) (lf 103366441500720) (lf 7315726437) (lf 7315726437)) (lf 3195205)) (node (node (lf 1279072873453092876) (lf 9298059816646293913624) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8560262138234951729288) (lf 1044951124375568440) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999) (lf 3506553))) (node (node (node (lf 10134560903) (lf 954870333990141982) (lf 10134560903) (lf 10134560903)) (node (lf 3288686605) (lf 1008908577555349562) (lf 3288686605) (lf 3288686605)) (node (lf 974871) (lf 7231952416195958210572) (lf 974871) (lf 974871)) (lf 14020088513050675347548)) (node (node (lf 112159850864772) (lf 954875284275494988) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416606375) (lf 950349690455752712) (lf 12416606375) (lf 12416606375)) (node (lf 761933) (lf 855781796473192498) (lf 761933) (lf 761933)) (lf 3408153)) (node (node (lf 10671562903) (lf 1134986279256588304) (lf 10671562903) (lf 10671562903)) (node (lf 614467) (lf 122606552743972) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 9002893914660080746552) (lf 16443547845) (lf 16443547845)) (lf 3490125)) (node (node (lf 88521290481808) (lf 7527028273677414498334) (lf 88521290481808) (lf 88521290481808)) (node (lf 100344827939107644646129676) (lf 17181696188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958125) (lf 3506559))) (node (node (node (lf 79791760605869319544422404) (lf 918841537642201128) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819161231) (lf 9371900854828492554298) (lf 12819161231) (lf 12819161231)) (node (lf 9076798002143725928598) (lf 1098966279539032078) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104127525053)) (node (node (lf 10671480967) (lf 1144030866671910996) (lf 10671480967) (lf 10671480967)) (node (lf 1515689) (lf 950352989259120652) (lf 1515689) (lf 1515689)) (node (lf 1826975) (lf 1098982773421408318) (lf 1826975) (lf 1826975)) (lf 3522847)) (node (node (lf 10330573028832560988168) (lf 711652308303462424) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747289221) (lf 950357389050527782) (lf 117111747289221) (lf 117111747289221)) (lf 7047028777) (lf 3359067)) (node (node (lf 15369314469) (lf 1008893184392560670) (lf 15369314469) (lf 15369314469)) (node (lf 8781650092016033906830) (lf 846758102933078024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389566565) (lf 927848735286345744)))) (node (node (node (node (lf 1597579) (lf 900803493189935128) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 8264979106917989695528) (lf 57728185999399) (lf 57728185999399)) (node (lf 1843345) (lf 666609713886167052) (lf 1843345) (lf 1843345)) (lf 7986913385)) (node (node (lf 7379454317793767399558) (lf 1008913531397734458) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1990835) (lf 1135023662652096576) (lf 1990835) (lf 1990835)) (node (lf 1007699) (lf 90170691289124) (lf 1007699) (lf 1007699)) (lf 17249067233)) (node (node (lf 10805715081) (lf 6862900443329807499280) (lf 10805715081) (lf 10805715081)) (node (lf 9224218816401005428890) (lf 140752454795278) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876163) (lf 1062952877293404198) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 2080595987) (lf 9371783742546483036184) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527523827993837576) (lf 14966816816) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 8389501035) (lf 3178861))) (node (node (node (lf 13221568645) (lf 1143997876692082712) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 9371864816135868874792) (lf 128105521160357) (lf 128105521160357)) (node (lf 9003002018649834406036) (lf 846767998806310924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833403)) (node (node (lf 5167489035) (lf 138549404860480) (lf 5167489035) (lf 5167489035)) (node (lf 16443187365) (lf 9371900864724097204300) (lf 16443187365) (lf 16443187365)) (node (lf 1663131) (lf 1062942981286101034) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 117108257235077) (lf 7379535378184181071888) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564831) (lf 14161510560) (lf 1564831) (lf 1564831)) (node (lf 7315693637) (lf 129754989428784) (lf 7315693637) (lf 7315693637)) (lf 3342661)) (node (node (lf 10551960982613777399830) (lf 9371864807339775852568) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5167996939) (lf 1098994319904112696) (lf 5167996939) (lf 5167996939)) (lf 1648378493627318350) (lf 3375485))) (node (node (node (lf 1122313) (lf 1135014319085289502) (lf 1122313) (lf 1122313)) (node (lf 7315218445) (lf 8265042167208377647162) (lf 7315218445) (lf 7315218445)) (node (lf 1777863) (lf 1044938477039058956) (lf 1777863) (lf 1777863)) (lf 14020088513050675347548)) (node (node (lf 17043571204103) (lf 1144026466477916236) (lf 17043571204103) (lf 17043571204103)) (node (lf 12819259559) (lf 122604673695752) (lf 12819259559) (lf 12819259559)) (node (lf 16980386013) (lf 855785095008075832) (lf 16980386013) (lf 16980386013)) (lf 3522841)) (node (node (lf 1237139) (lf 9371864802941729341456) (lf 1237139) (lf 1237139)) (node (lf 1613893) (lf 116011094540324) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1062953978281427006) (lf 7449944167) (lf 7449944167)) (lf 3440975)) (node (node (lf 123156108083344) (lf 9371702681051725103134) (lf 123156108083344) (lf 123156108083344)) (node (lf 14832738501) (lf 1099000917779185732) (lf 14832738501) (lf 14832738501)) (lf 1941737) (lf 123158389325859))) (node (node (node (lf 92918464454791) (lf 954870334661230632) (lf 92918464454791) (lf 92918464454791)) (node (lf 130854635782310) (lf 918844280247222336) (lf 130854635782310) (lf 130854635782310)) (node (lf 5973385241) (lf 1062952875682791438) (lf 5973385241) (lf 5973385241)) (lf 9445872513899808129212)) (node (node (lf 9346855575561) (lf 1144037463741677664) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 103363488931852) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348696) (lf 140753864228980) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162407)) (node (node (lf 88520954912905) (lf 9371657641756916432920) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670170696942895236) (lf 1062965521677123622) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608430249) (lf 3539291)) (node (node (lf 1324080283297005574) (lf 9298059819944828796958) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13893214353) (lf 1044923083607834632) (lf 13893214353) (lf 13893214353)) (lf 139104664576213) (lf 954870333050617872)))) (node (node (node (node (lf 872488965) (lf 918841536568459288) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 918826688061112360) (lf 57727649128485) (lf 57727649128485)) (node (lf 679955) (lf 765699906978791436) (lf 679955) (lf 679955)) (lf 1693418338862825560)) (node (node (lf 9597722763) (lf 1144021520219095098) (lf 9597722763) (lf 9597722763)) (node (lf 12685090995) (lf 1144052852273938496) (lf 12685090995) (lf 12685090995)) (node (lf 1007643) (lf 1098968479770247204) (lf 1007643) (lf 1007643)) (lf 3187075)) (node (node (lf 10403094675) (lf 7600770206279531741200) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 950352989795991572) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 846777896424374314) (lf 1892547) (lf 1892547)) (lf 3375425)) (node (node (lf 12550660251) (lf 954846689523925016) (lf 12550660251) (lf 12550660251)) (node (lf 15638012103) (lf 17181696048) (lf 15638012103) (lf 15638012103)) (lf 16980484331) (lf 3277173))) (node (node (node (lf 11074183301) (lf 837759151492251678) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 9371900844932887904296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 974937) (lf 8707628891700623392780) (lf 974937) (lf 974937)) (lf 16980599019)) (node (node (lf 5167521805) (lf 918844288233209928) (lf 5167521805) (lf 5167521805)) (node (lf 16443220117) (lf 9371900865823608832078) (lf 16443220117) (lf 16443220117)) (node (lf 6510321749) (lf 101165807632432) (lf 6510321749) (lf 6510321749)) (lf 3457297)) (node (node (lf 1237015) (lf 8264979093723850162192) (lf 1237015) (lf 1237015)) (node (lf 35738356228145) (lf 127554087092307) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 7010591508201761865778) (lf 6778560549) (lf 6778560549)) (lf 3457353)) (node (node (lf 8191210140627843104918) (lf 8265096191712208519192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758980235) (lf 116011631607876) (lf 13758980235) (lf 13758980235)) (lf 1958119) (lf 3473789))) (node (node (node (lf 13745036271621) (lf 92363272028195) (lf 13745036271621) (lf 13745036271621)) (node (lf 7315169293) (lf 8265060181606887161914) (lf 7315169293) (lf 7315169293)) (node (lf 2023635) (lf 1153025967607234572) (lf 2023635) (lf 2023635)) (lf 139105067245805)) (node (node (lf 43432789794823) (lf 1008919579315667022) (lf 43432789794823) (lf 43432789794823)) (node (lf 1107986675349635222) (lf 1004407179635572744) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1135030266232471756) (lf 1098979474886524984) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3473693)) (node (node (lf 1253401) (lf 8265096187314162008080) (lf 1253401) (lf 1253401)) (node (lf 46734143692805) (lf 1044951123033391140) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257831) (lf 1062977068025610344) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 417827) (lf 7822257243650597011486) (lf 417827) (lf 417827)) (node (lf 15906480269) (lf 1099008065611399276) (lf 15906480269) (lf 15906480269)) (lf 7852679219) (lf 878294295977984016))) (node (node (node (lf 84122371432581) (lf 1144021519011135528) (lf 84122371432581) (lf 84122371432581)) (node (lf 4362477609) (lf 1135017065582231616) (lf 4362477609) (lf 4362477609)) (node (lf 729161) (lf 87970862727188) (lf 729161) (lf 729161)) (lf 14093884496544902529118)) (node (node (lf 10035244958226898321416) (lf 1144052856904466556) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11585104751532957909018) (lf 882782498349154316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345474209) (lf 8707628904894762926116) (lf 141302345474209) (lf 141302345474209)) (lf 3309863)) (node (node (lf 119309428072601) (lf 7527028270378879615000) (lf 119309428072601) (lf 119309428072601)) (node (lf 6912811079) (lf 122606955397162) (lf 6912811079) (lf 6912811079)) (lf 15638012073) (lf 3440993)) (node (node (lf 15503532199) (lf 9371864810638310735902) (lf 15503532199) (lf 15503532199)) (node (lf 1843407) (lf 846767998537875464) (lf 1843407) (lf 1843407)) (lf 16980549861) (lf 1134986279256612880))))) (node (node (node (node (node (lf 1106053) (lf 756688302966595608) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 9298167906335885885470) (lf 1384489) (lf 1384489)) (node (lf 13758963857) (lf 1062952875280138248) (lf 13758963857) (lf 13758963857)) (lf 974963)) (node (node (lf 110511187435657) (lf 900822184887795747) (lf 110511187435657) (lf 110511187435657)) (node (lf 1466419) (lf 1135019264605519936) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 103364025516052) (lf 14564368537) (lf 14564368537)) (lf 9445881521099734106334)) (node (node (lf 88520417992845) (lf 7379382255796850196496) (lf 88520417992845) (lf 88520417992845)) (node (lf 138001394393259) (lf 1004392886386851854) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1153022670682914852) (lf 942181) (lf 942181)) (lf 3162419)) (node (node (lf 7969822190145161576584) (lf 837753097870065688) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13490512007) (lf 950367284923760682) (lf 13490512007) (lf 13490512007)) (lf 15906726059) (lf 3260771))) (node (node (node (lf 2483134469) (lf 1008895936929988632) (lf 2483134469) (lf 2483134469)) (node (lf 57728186064937) (lf 1144006672785080360) (lf 57728186064937) (lf 57728186064937)) (node (lf 1744981) (lf 140748226920460) (lf 1744981) (lf 1744981)) (lf 2056315)) (node (node (lf 11476787339) (lf 113262784528448) (lf 11476787339) (lf 11476787339)) (node (lf 12013838485) (lf 9371900862525073948744) (lf 12013838485) (lf 12013838485)) (node (lf 1810587) (lf 140748629737510) (lf 1810587) (lf 1810587)) (lf 3293443)) (node (node (lf 1677893637) (lf 6862945479326081286160) (lf 1677893637) (lf 1677893637)) (node (lf 1432179870104240158) (lf 122606553661476) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1597603) (lf 1098981674580869162) (lf 1597603) (lf 1597603)) (lf 3522881)) (node (node (lf 1279072873453092876) (lf 7600959361861928157208) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15638143177) (lf 116011094704184) (lf 15638143177) (lf 15638143177)) (lf 16980484301) (lf 3424633))) (node (node (node (lf 2617319431) (lf 927848736225869854) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 918836583665762362) (lf 15771984011) (lf 15771984011)) (node (lf 778263) (lf 1098955282677366796) (lf 778263) (lf 778263)) (lf 16846315707)) (node (node (lf 918813498284261508) (lf 1144024269602144328) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098979476094877844) (lf 9372081019704308629600) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8389369941) (lf 134151156957232) (lf 8389369941) (lf 8389369941)) (lf 3293461)) (node (node (lf 2080563207) (lf 927820693310537744) (lf 2080563207) (lf 2080563207)) (node (lf 175926222979120) (lf 1004393987374891044) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443613413) (lf 140750106329144) (lf 16443613413) (lf 16443613413)) (lf 3391821)) (node (node (lf 123705863954585) (lf 9372080980121890029592) (lf 123705863954585) (lf 123705863954585)) (node (lf 12249124504285601153092) (lf 129757338894444) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 17114718439) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 900827139132686376) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819193999) (lf 9371873833230728282170) (lf 12819193999) (lf 12819193999)) (node (lf 2023623) (lf 1153055654421626892) (lf 2023623) (lf 2023623)) (lf 141304224653501)) (node (node (lf 10671497359) (lf 1008922877850550356) (lf 10671497359) (lf 10671497359)) (node (lf 4362543145) (lf 87970326142988) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 129754989854828) (lf 1843423) (lf 1843423)) (lf 3440927)) (node (node (lf 10330428896601853558792) (lf 9372080975723843518480) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125908377215173) (lf 140752454975524) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274569) (lf 140753461805166) (lf 7047274569) (lf 7047274569)) (lf 3359063)) (node (node (lf 1351717) (lf 918821190502973470) (lf 1351717) (lf 1351717)) (node (lf 12322848423038629232654) (lf 1152998479547695112) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 2007157) (lf 107212047908880)))) (node (node (node (node (lf 1138823) (lf 837753098071392280) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 7379535391378320605224) (lf 31339370061863) (lf 31339370061863)) (node (lf 1843401) (lf 720654015100207116) (lf 1843401) (lf 1843401)) (lf 17114783975)) (node (node (lf 7379382255801213173892) (lf 954865381221548067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11289920815357025861650) (lf 1135020364117164096) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1007709) (lf 1153029266679037972) (lf 1007709) (lf 1007709)) (lf 9408965512754617893054)) (node (node (lf 88520417976457) (lf 9297843639466133225488) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029098) (lf 122608164126734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 140750106165284) (lf 1892581) (lf 1892581)) (lf 3359035)) (node (node (lf 221203) (lf 7822257240352062128152) (lf 221203) (lf 221203)) (node (lf 57729259970569) (lf 140752455024682) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610) (lf 3211625))) (node (node (node (lf 9463472261) (lf 1134990677303123992) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 7822338313941447966760) (lf 128104447402149) (lf 128104447402149)) (node (lf 102762974726248130400632852) (lf 846766899294666764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389615675)) (node (node (lf 1155085) (lf 116561319460928) (lf 1155085) (lf 1155085)) (node (lf 12685090965) (lf 9371873843126332932172) (lf 12685090965) (lf 12685090965)) (node (lf 2056403) (lf 103365502828586) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 10268876947) (lf 9297915697060171284496) (lf 10268876947) (lf 10268876947)) (node (lf 17114325179) (lf 14966587440) (lf 17114325179) (lf 17114325179)) (node (lf 7852597349) (lf 140749836845104) (lf 7852597349) (lf 7852597349)) (lf 3227973)) (node (node (lf 156136825323532) (lf 9371846792941266337816) (lf 156136825323532) (lf 156136825323532)) (node (lf 1663051) (lf 1044957721445335096) (lf 1663051) (lf 1663051)) (lf 69826438324303) (lf 3539321))) (node (node (node (lf 11208302727) (lf 1008895937332641822) (lf 11208302727) (lf 11208302727)) (node (lf 7315267627) (lf 1135009369000771642) (lf 7315267627) (lf 7315267627)) (node (lf 103367511432038938879508502) (lf 1153022669072302092) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1711436586065756268)) (node (node (lf 1171471) (lf 1008918479804039244) (lf 1171471) (lf 1171471)) (node (lf 12819308711) (lf 1004392885984198664) (lf 12819308711) (lf 12819308711)) (node (lf 1024093) (lf 1062947379332612146) (lf 1024093) (lf 1024093)) (lf 3424537)) (node (node (lf 10268893319) (lf 1143993478645547024) (lf 10268893319) (lf 10268893319)) (node (lf 1614019) (lf 950357388916310052) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1153029269094957112) (lf 16443547813) (lf 16443547813)) (lf 3539277)) (node (node (lf 1008894837821472912) (lf 7822176178857304195102) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124504285601103884) (lf 1062972120357503038) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 17248936169) (lf 3539327))) (node (node (node (lf 79791760605869320014209030) (lf 927848736896958504) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040583335) (lf 9298167921729048674362) (lf 16040583335) (lf 16040583335)) (node (lf 6510288981) (lf 140748226936846) (lf 6510288981) (lf 6510288981)) (lf 9445872513900345131228)) (node (node (lf 13892837519) (lf 1135030264486920288) (lf 13892837519) (lf 13892837519)) (node (lf 1515673) (lf 1004396184787566604) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 140750240350270) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 10330573028832560971784) (lf 7822131139562495524888) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670172896167502018) (lf 950360687585460262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282128667113555558440) (lf 3391835)) (node (node (lf 15369281669) (lf 1134993975837982750) (lf 15369281669) (lf 15369281669)) (node (lf 13893214409) (lf 765699906710355976) (lf 13893214409) (lf 13893214409)) (lf 8389566549) (lf 954842291477176336)))) (node (node (node (node (lf 1335443) (lf 900803493190197272) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 9297996775047603634216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1008919579920498832) (lf 846758103201513484) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 7986815033)) (node (node (lf 7379454317793767399556) (lf 1135009369000722467) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12550824083) (lf 1144030862041055296) (lf 12550824083) (lf 12550824083)) (node (lf 679963) (lf 828752502127525924) (lf 679963) (lf 679963)) (lf 17249050849)) (node (node (lf 720655664502898824) (lf 711647910256951312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227823600260169882) (lf 122606285127700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 140750106181670) (lf 1876131) (lf 1876131)) (lf 3211583)) (node (node (lf 3959676955) (lf 900803493190172696) (lf 3959676955) (lf 3959676955)) (node (lf 12101532535098123534344) (lf 122608297689136) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 8389501029) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1144021517937393688) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 9298086847040151207976) (lf 128104447385737) (lf 128104447385737)) (node (lf 9002984002601856041108) (lf 1153012773467504652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8255332411)) (node (node (lf 1140957189) (lf 138551552344128) (lf 1140957189) (lf 1140957189)) (node (lf 16443187349) (lf 9371954907919625748556) (lf 16443187349) (lf 16443187349)) (node (lf 2056347) (lf 1098971778305130538) (lf 2056347) (lf 2056347)) (lf 3375377)) (node (node (lf 14295441557) (lf 7527109330774125920272) (lf 14295441557) (lf 14295441557)) (node (lf 2089151) (lf 14966816928) (lf 2089151) (lf 2089151)) (node (lf 7315693605) (lf 130854501072944) (lf 7315693605) (lf 7315693605)) (lf 3375433)) (node (node (lf 10551960982613777399822) (lf 7822347312344609701912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302214667) (lf 140752455139384) (lf 5302214667) (lf 5302214667)) (lf 17114718443) (lf 3391869))) (node (node (node (lf 13745036271623) (lf 1144003926154002462) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288637453) (lf 9298059835337991585850) (lf 3288637453) (lf 3288637453)) (node (lf 2023641) (lf 1062952875548573708) (lf 2023641) (lf 2023641)) (lf 1711436585663037532)) (node (node (lf 43431850270727) (lf 1144026463994478659) (lf 43431850270727) (lf 43431850270727)) (node (lf 855785096216887446) (lf 950360685572194312) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14832804045) (lf 882806692772347960) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 10671546503) (lf 7822347307946563190800) (lf 10671546503) (lf 10671546503)) (node (lf 46734412161093) (lf 122608164306980) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 140750240579646) (lf 7047274535) (lf 7047274535)) (lf 3457359)) (node (node (lf 303139) (lf 837756396404949022) (lf 303139) (lf 303139)) (node (lf 15906480325) (lf 1062977069569114216) (lf 15906480325) (lf 15906480325)) (lf 2105581) (lf 139651063988259))) (node (node (node (lf 92919001325703) (lf 1008898686447255592) (lf 92919001325703) (lf 92919001325703)) (node (lf 130853293572238) (lf 927851479636181056) (lf 130853293572238) (lf 130853293572238)) (node (lf 6510288969) (lf 140750105985038) (lf 6510288969) (lf 6510288969)) (lf 9335178535360133824700)) (node (node (lf 26939175854093) (lf 1144052852273938467) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638576115755) (lf 116011094343692) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556818524) (lf 846768000416923684) (lf 193520556818524) (lf 193520556818524)) (lf 3211559)) (node (node (lf 101715631349909) (lf 6862945483724127797272) (lf 101715631349909) (lf 101715631349909)) (node (lf 8412670172895966150788) (lf 1098994318696153126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241481) (lf 3318163)) (node (node (lf 10847144904496058220550) (lf 9371846796239801221150) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15101190345) (lf 140748226887688) (lf 15101190345) (lf 15101190345)) (lf 16980549875) (lf 1008913528579162128)))) (node (node (node (node (lf 1409359877) (lf 927848735823216664) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 927833887450071080) (lf 31338833158153) (lf 31338833158153)) (node (lf 1745107) (lf 87970325856268) (lf 1745107) (lf 1745107)) (lf 1693418338862825528)) (node (node (lf 10403029131) (lf 109962102112320) (lf 10403029131) (lf 10403029131)) (node (lf 12416606373) (lf 7822338331533634011208) (lf 12416606373) (lf 12416606373)) (node (lf 104576584825608356753915930) (lf 140748495519780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 7822131135164449013776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 950360686377500692) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990891) (lf 1153022671085568042) (lf 1990891) (lf 1990891)) (lf 3408193)) (node (node (lf 12550627475) (lf 1008889885857677336) (lf 12550627475) (lf 12550627475)) (node (lf 13490512009) (lf 950360688390766642) (lf 13490512009) (lf 13490512009)) (lf 15906726093) (lf 3309941))) (node (node (node (lf 13221666949) (lf 878304192522305566) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962452104) (lf 9298167911833444024360) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 729111) (lf 801717702841729036) (lf 729111) (lf 729111)) (lf 16980598971)) (node (node (lf 630797) (lf 927851487487967304) (lf 630797) (lf 630797)) (node (lf 16443023509) (lf 9372081009808703979598) (lf 16443023509) (lf 16443023509)) (node (lf 6510321741) (lf 12617777200) (lf 6510321741) (lf 6510321741)) (lf 3490065)) (node (node (lf 1677910035) (lf 9297996761853464100880) (lf 1677910035) (lf 1677910035)) (node (lf 1441187619047669808) (lf 129757338665068) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906709733) (lf 1153022671622438962) (lf 15906709733) (lf 15906709733)) (lf 3490121)) (node (node (lf 8191210140627843104910) (lf 9298113859841822457880) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8634004080183119200394) (lf 127557510332520) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114718415) (lf 3506557))) (node (node (node (lf 40133852209157) (lf 92369916002344) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351139264657915916) (lf 9298077849736501100602) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1728663) (lf 1153029266142167052) (lf 1728663) (lf 1728663)) (lf 141304224719085)) (node (node (lf 87420906365067) (lf 1135020368882270286) (lf 87420906365067) (lf 87420906365067)) (node (lf 1107989974287171734) (lf 1044951121154342920) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 794719) (lf 140749837697080) (lf 794719) (lf 794719)) (lf 3490077)) (node (node (lf 13745439023113) (lf 9298113855443775946768) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 1044957720103157796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 140753059151976) (lf 16577781927) (lf 16577781927)) (lf 3424597)) (node (node (lf 1351843) (lf 8264979101420431556638) (lf 1351843) (lf 1351843)) (node (lf 130305886822541) (lf 1099008066416705644) (lf 130305886822541) (lf 130305886822541)) (lf 7986896947) (lf 837759150552727568))) (node (node (node (lf 92918464454789) (lf 102258876825635) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288670225) (lf 1144024264971190336) (lf 3288670225) (lf 3288670225)) (node (lf 5973286937) (lf 828750302298963988) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902398014)) (node (node (lf 1224988445433233416) (lf 5829855753602429288464) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11585104751532957843482) (lf 140746884276236) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272225) (lf 103365099257892) (lf 15101272225) (lf 15101272225)) (lf 3326247)) (node (node (lf 6789122479188201341064) (lf 7822176175558769311768) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4899528711) (lf 950357389318963242) (lf 4899528711) (lf 4899528711)) (lf 1049465172316979368) (lf 3490145)) (node (node (lf 11342766215) (lf 9371873817837565493278) (lf 11342766215) (lf 11342766215)) (node (lf 15101190289) (lf 846770197561163784) (lf 15101190289) (lf 15101190289)) (lf 16980549845) (lf 1135014318145765392))))))
set_option maxRecDepth 524288 in
private def p30242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x86c6824edf8f8a1c743d186cb068a188c114816c9dbb067431f83310b753b6e31786091d9d3b660a08dda9daf04a40d44ddb89ca376a6eac2ef1ba93b5620f84349da7188416cc2d90f6d376618f8141068237647044ed19c161c7a6e4c4e7065e1a546e44ecf864a35e62718d789d6712047594ecd8902133c20c81290bde10bc765ce910c41383e2718e0e9d931a5c6ab4ea5883204a47524ec7827204c400d4ec589da05640ce81c29d87136433b4ec18176069a75fc6111d3313ac1978e989d7b184475cc4eb0c720cdc75c4ebb89d60cbc3488dc89d731a443444eb782a20bbc16b82db08ae3a3c10181850266006a739c4df098218a47394eb58dc61f0c0da849d0cfd3ace0b58dc30c410b663dc87a485af0b5c23582d89d631b7c3c087be9d5f132409481411be537be6f7861c9af335e40da4ead82a23aae24381829d53129425383109d4f1064752c5ef085d3a8e1978dc89d43133c24085ef1c553a7e30483211c1d3a760da8dd9068938e624084c9025238e274dc6970a09375e6eb83429d33191474c4dc58b8213ac3088dc49d3317043474e97824206a274ac5a707c1388e25384a11c453a4e0438d909d2336343d24e8f80fa01cc00d4e8d8c1237da745c4df08f213046f447118f721c42744c41906ae10aa743c7a50c413a1670d87a28ecf1f143b3844e8e4f1ca43934e838f961d5e3cd87569d0304a42f78df29adf35bc73fc49b035539f6031816c9cf717fc26c86729cf304842f382c49cef04a40b54e7588f2130c27a4e738cfe387427a4e718d2613542824435826e10d2737c291058937be22483969b9f06a46e78dee9cdb373c3e14e6b8986028a734c0e703a938c638e87250f8a1e04371877f1c6206d26dbc41f1b6d399e05181410f0606d4376c7290dd9399619582da9cc712dc3394e61898611ec051816b1cbf1df472ec7a90d9d396e3e28dee9cb3135431f86729caf1c7439287c50f021b8c3bf81b5092213d26edcddb0369375e6eb87c29cab13b41988d749ca70c6c6754e5189da393e1988dcc9c4b38943714e4d8c8619042944e4b883e135c21a4e49883e10d2723c3650861391605781aa9c8706ac720c0af022d38fe20f84309c7b1e043bf4e3b832606a271cc16b1c6f06a471acddf0d9937460c681411ba206d204bcd7d02d5025618e8342800f025400380969c671b8c3e2871d068538c621f84f49c5f09941864e2d8b821a1a715c1291bdb10646f64e2985220c32713c62f0ca116ee14883108b6f16dc2dd85289c43138c7104e258f8a1de26f7c4e31bdd388e0ac81bc9c4313d43bc87c51bdf1b8c3e18dee9be3133c6f84e1f8336037c0dd4df388ea10646f94df586821dfc3c087248ebb37d43ae4e1d8ef2386e3e287c29c3318fc70bc4db0b4e19d2709c32d09da384a70ac2450a51384e0ac8d749be30c8c6f84e11840a0b82701ce030dbd383e33f87c30f8a383638e83409c171ee43db4e0989ca0c7c0cb81b49c0f1dec6b84e058ec6380e3c087bf0ca1380605d806317c537fe1cc8dfd8eba37ee3dc87388ebf1ea43af4df989921064237842f1b1e35c26fbc4e30c52374c33f87b71beb1ee43e34df3885e05ac3ae87b90d9937c627186291ba61edc3dc86e50f8e37be0da844d0cfd37b62178deb8ebe1ea436d81a89bd3194427a8d859b0a1eda6f3c1510305379624e86509bc7179c32846eb8f021baa6f0c31d0369377e3dc86d89bbb1dfc3c087ac9bb70d046ecc6e31baf1f1438e4dd582a2184416d4dd38c5219426e8c1a90dc6373e3e286d69b9b05346ba4dcb89ae0d94219456185d212040b6455f8ac2157c2364dc98c8a371e30886889b8b1a443464dc38f5a37063c086d29b7f02840614dbd8d5e1bba6ddc58701420922335c66b0a8e16aa066c0a9097103260648009019936e6333831a9b6f134421a47338eee1cca1b0c34b08520d826dac48508d936ce0d0819f00351a6e34d80049b6307e411e4daf833e0c4234fc69f00091e7e6d7828486ef0d3c1ef83768f3b0d2c29c842906c51e2e24284348e0f0d2c29c84290d3a02fc1b146af8f621c1a354c6af0da919e6354879e8ce319c425286788e570d3c1bb46f986960d8c2f987310f2e1e7234ec1190bba0774395869d0e0e0a3237ac7b10de91a8635086f88d5b1434356878a9b5f1bd43d887028e17046414446a58d4a1c2a6cac34f008215441b947a1869e01042a883748d8f04b4354c6a90d8d1c2637b82158f661c22001c1dd042a3654001828c8e5f1e843974dad83be01042a881f09b57163405582489b531f143714da78a9219ba6d2c0471b29368e05584b8981b178c2a086029807300c30c8c0c9b4318243118d9f868a1e9c3d487209b3b1eac6cdc79b0e79366632486470a5135de6bb81c31b2f066c00d4d958aae07da6c9c48b0309364624581869b1f1dec6c6c7b90eb9362e264842d034e36263af87a90db513ce26181a709e6361e36c8d858f721dea6c1c3b10791360617981370309111e22684470cfd35fe31f86769afb1b8c3e286ca9af713940cb8635036e35e633f86eb0f021f32187c19305f906262c684b882ff062422c817e861b0c3c25b830c9aef054c0cc81c28b4316842d485289aeb06740de4d7381160eb26b8c4df08de12f427a4d6f897e0f226b6c4bf09e3137c051c47b09e1027e04f80a30971) (ReplayFast.packedGroup 6 0x1a6c3614e618b12092272bc16d1cba395a72fc6390d11395e3be84f89c6336a43bc84f88b7f16fc31c86869c570ec41f24dd1854e08bc16e4da585220b5a6c5ce3f1c9204e41b94d81878e12643294d7b807e0dca6bbc0e71d891f1618e87b983f20b5a1e9c3d309711ece0f681eb0e551ec60188035086501460ad805108d905560aa801a8f53138472f47a789be39823cdc4df1cad1e662728dd08f2f1324715479389be38c237cc5390df11e262768d768f0f10646c544f389be13ca3c2c1971db51e062388f348eef0c946bd477589be39d2385c1dd0e151ca610b8da48d03121c6c041b789ca06da0fac1d903e913e626f84f8851b0774146428b83ba0a2a147c1dd051d0a260ee828886bf0d2c1af436386960d8a1f3c4e107cd10be20c842e8857106421544f789be13da33fc4e30cfd06ce27281b2837313940dc467d89c61a021f5c4e30cf90fa627083ea87cb13841f241e989c20fa20ebc1d703d11c5639487148ed31e043b446ab8f021aaa35fc7810d7d1b7e3c086de8e7f1e0439f469f8f661a7a396c7b30e591bc63d986f08e971e6c3a546bd8f361af2227c7a9089d1dce3d487a68d931ee436447478f721d1a3a1c7c50e851c3e3e2870e8e371c6c3cc47718e361e4a39ac71b0e690ee63bb83b88d671ddc35941498f2e0522362c7970d891dbe3d8876e8d371ec434d450d8f0e14323b7c7850a191db63c4850c893f1dd424f476b8ee2127a3b4c773093d1d0e3b6849e8d931dbc24f444f8ed2113a355c76b089d0ee63a183b882931b240a440058d560012351c6a300093dce3048ecf8c6a065c7674f718aae07de0ec81f6836b13940da4e47890a135c723468389c61a0a772c4d91dc939c62758e708f3b00b43ce436f869e0dba1bac34f06e9179621185e4823f109408f41f183be07c2282c4e70a0910e620f84388867107c2194437883e10da1dfc353077d0dc61a7837086e70d3c1b9438986a20e22124c1e304910fb627483ec8d1f13ac347468789d61a1a345c4eb0d15070627681c0837713b40dd4d7589da35d20dec4ed037906fe27681be8d1313ac344468d89d61a32762c32d1d8936ee0f18dba9b57078c6d54f6f82b20cd40e1c4ed03853db61ab83929cbf06cc24d83e6814711ec26f816d1cbe028a742ce850c413dae10285629ed304540034ee5883e17ec77245f58bf617d42db43958ada0e527b3c4e9070611b270fc4ed1c3d39ae196815905b537ee0a88d929bd3133c39e47ad899e38ea3a6c7bf0f021d323d5c7630f7d1dfe1bd8d83072637ec3a3473d831a06a2369c629099e1942368c4df1bd11b3e26f80a30efe1df43c087a90f5a1b3c7a3443189be39aa1cac41f00ce120417587ab089a11240b686d10da61e6c3c0873d0f5a0e5431283550bce10c2752c481099e3a927a3c48105d6019c2b68f469ecb127c39b87c50ed913d626f84f49ec718bc7454f619c6e059a76dc1411db51eae20f848105d615b46e1862308961eac3d6879b0f021cf4369839502ce0d5409084329b87120417580670ada05b46e186229b9b139c0e38dcc8f6f182431484cf08e617bc31087a50f721edc3284f5f8f4a18727aec2ef026e3ab27adc4e5028206d27acc4c9025238ea7abc77f0f021c947aac2e7068d3d4e0908e489ea304840c14f4f88fa3d362b686228c7b18f431d85289e97129c25b86768e771ea439d4f459cbe059a3a0c5a31e890cfe790833e8dab1b541c987290e811b8639486e09e93132409481671c6a38ea7a3cf2302d93d162ce85289dd718e47754f4385ce3a7e27186351d3d3a6e27384d51d353d0631187a30f871f1427187c30cfd3cfe34b8f2e9e7b130c79dc63503260c94710ce21087e10f46bc4f398c721a446e34e2d8c7213ac3088e2c9e5705340e284ed06723caa798c4ed1e613cde31c8dc69e6b15b40328357073110d624384349b8f13b419c8dc69e6713b42538f31867606f2216c41908593cbe27684d50912071c2824f2d89da0c74795c0e703813bde77b83469e5310540e64f27899204a46f94f2580ca040a74ec4e51d391b8e27283450e3a1c843e287a90dc61e9c0da8f23889a188a790cddf0e3d3c7e17383449e3b132476b4ec1899a3b026f6c4c91bd93c6e0ef82c29e0700f409d4edf85863c0c1624eb58646182417384e50282120476f8eb49e331c34353c0050eee1a9a773c32f1dcd3c5e261818d1ccf13947334f1585220cac77d819f03423ada21ac5ff08693c4e29f85289e2305040b54de189ca3782787c32306813c360d083bd09713786302844d1bc20b6a785c06102d93a8e2758ea29e13129c783c32b1df53c1620c8121085d1b663bd87b90db206aa775c31d1dd53c0e01e81f09e030c7477d4d9182a2364277fc15108d93bf66ef86b89dc71e9c3d48ee28ec71e043b146c18e521b023a8c7c50ea13bee31f83190b7505be01780c282cf05bc21f81669dbb0c6476e4e4f89ce071c7274eeb89d63baa77cc49d091e06a277bc16b1deb39743904e47883e391a779c0bb0201372e20f8dca9de315b423e80651ddf0dec1cb4eed8e4e0d1a775c6911b8d3ba626d85a70cdd3b9e1488dd49dcb0d9c2184ee38e420d1a3c5c41f09b217fc3c54ee1865a05640ce84ed1aea39a40e14e7788ea39da21ac41f09b210d206fc14d09da07140dd81870306037c0978e8e9a0b)) (q (ReplayFast.packedGroup 6 0xe942a1803506e90f3e23883ce823b11dc27a40a5823a029400d50df88ee1ba286ec47709f1436e21d844b09ea38940da50d9898637d427a50d7988233fc12e8d34a1ab00d42a183a506e5434e01c80caa1a315242a68670a19f34ec687825718b543362fe82c2a19700cc864c54b03e1431e36087829b4f02ec0814d11817e02e449b45fb89b217ec6d38e3e9a071b6427a4c339a0630cc12d8d109bbb377431150c580ee006a861c4cd017e06b2860c4d1090614120d7c0b9127906960d28491035d19be26c85a30bf619ba85fc121037d42f625f84f4a177032461350b980763faa6b7c77b0e8e377c2618d6ea16f032462d50b5807a10e2859c03d008210ca374c4c109e9124e37487570dce139406c837b089e124c1f350b186f6113a0b5c48102d542be26b84389b9707f42b14d9788263652307c5c10d1a1a2c22b860f094a10cc724854d1c9906fe2428dca81cb00dc01d843280eb01d4072811682af3e3c0e081bf02ae365a856c0e101ca006a1e3c07f00ea006a05ac4c108f6137c051816b003e0e3402d838f0ece124c20e83c9078e164c05a876ca1570d5c25e8d830e8e3ea2854c63520ed429e0ce81bea14b116423483aca147050483844f19c4a13c27c7c19902a606f27c6c4bd1f1d02de0cc8f8c816302dc05847918d661e42759c5e71d653e9e0ab8fa6a143018c0b3509f88e611f44d4509d81ce070283fc59120fd3b2e2f78ecaa13702ec26681aa9d9b18247664ecb9d9610aa1e7c4c506ae0f3a84cc24904d6190c34750978b32194a848d0912132425c68c50998496095c61d509784a23102848ccff212233ea84ac24b04b23492849c2531a6942461268c2e874f11e41d340978282025c7ad508f891e13d21d3c473090226f21cec3a7073a11b283bd07709e942361ab842ca1171eac6e94e858c523a1433f4ddd9bba13d2844c4810ee63974311844d02d540de1ab9036816b02d43534c698326133c0d54be9981e2fa407d8c688e7b130c39e5059898641643ba4d9181160bc46c8508785ae42161538238a107064c0d5508181760d5c62f507f8b5a176a83ec6091d9f0504767507b9cba39da83cce3702d141de3e18778a0eb0bac03081669c0f377c70350739fa214a2838c1290f4d41be2f78620a0db132482c8d70a0d718a43bd8e0b20d317bc3284f77819e3dda833c009011d419630c8c60a0c7064c75040b1817602c41af80058e6a0012830c0390185417e053801a8d5b03bc1f640578d5a015c002505d85ae098c186505b8252132421890598ef6377c39e5057853214a2785c2eb1e1541561a984b8a0a717bc74550518a9e180a827c5c10d194136121820300353c0e1488efb058a0b0c08e8f02a0971824310504983f208ea2bdc1ed047515d62ba857b0a5116162c28528a08f018417580a2a08b1db4399835e9ffb03647fe81e8a0870914189504181b203fa81fc0d9036540f615482daa0773e8c3d25039831a06d26cecd9d0c390e261c4846c9f5b03647dd43cf88563eb41e75037898a360c7d6842aa06b10ac748861ca06702ec1ab8c22a0631d0c3a2502f8c5e1d0a816c2f3030d40ae36b8da90ea2400680081b29cdf0c64737502981161a0238ac2fd0e2a1f02813c2911cc940961de83e0a0471cf4810cd8709e9407e2d385a306e5407604e80c2a03719143474dfb81160bc46fd4fa39bbe382c7d1501989320f2a80bc3b10e8540562358182a02703640db501186f638aa7d5c4bd08de0d5c7d5500f83860ed607580ed00350ece1da83b31f0937be31f83190ced16062c0874280cb01942b68deea01b07ec029500b810a05fa2f2c29b0bc9402607781c2a00f115423481848e5715443954c0d85823034165500588d6061a801c14d030d400622583e69fff0d541d64ffd893606ca7fdc04f04753cde3498f369ff30d541e44dff86ae13146ff842c9fef03643bb4ff59d9610ba7f9c6091fe316b41f54fef80760dca741c3e51d060faa7f6ce5d0f513fae04e80c69fd3056419a81bc9f8711fc2f3843906aa0e647e183929fcf12cc1f04fe587963f8e3a586dc9fc3012c0474fdf8eae1ba27eec3dd018d3c162f38f049fb711343104fd985da3cd27ebc56507593f5619a82d69fa700dc0614fd18c1a0a542f24fcf893a19fa7e6c243062538b63498e2c9f971f1c7058f7a9c0b18a426785ef1c0a3a927e4c6291f8f18241f54fc5833a070a6fecdfd08551ea637387550f513f0e225861902d93f06007808e9f7f18d47dec6090cfd3ece1ab8fb29ce718247394fbb86f60f9a7dcc03506e13ede1dd84b882ab056c0aa4fb5828206340d9464d8c5219327d9c4bd0bde363e6b88d8f08553ec626184f5031a1de46d481b29f5f387427a4fad8e961d827d5c42d1b1a3ea63bd84f48ed31da43e64fa782a6006a7d2c6090c5219fa25ac4b507d93e8e77c86509c83033c7204fa1815e13ca7cfc05507253e763dd86509f3717fc21c4f998a9a0dca7cbce9108553a1e23a85ef098e10bc6f98d8d089a3a1a7cac37b1f270ec41f34f9189360f9a7c7c4f51b1e10ba7c6c153023d3e2e6fe83929f1317fc71f4f87863a070a7c2c6a70ed93e0e149801a9f0318443444f7f8d263a8a7bec54306e53c8e72e877309023c8c73b4f7b899e389a7bcc2f506353dde2d68f7583f209ea79ac1f905bd3b6e05080ca9ceb) (ReplayFast.packedGroup 6 0xdde0fc82dc843f17841bb821f03e10dde2a5854f06ed087e01e8033176e2cda01bc037043e118c2329026806f087c27584e70bc20c6434c803683b307643944037806e081c10f82f509510866027808c806f1184250821f09d6139c01b821906321a6413e8b9c8433118410f8291095a12ac10c44a1843e12b425582ad053e08661888261062900de10f82f5043213ac27386b30d32128418c803709d2197c14882c888c3087c17a821908c2118c27584e70cc6002c006802f007200dc56886b30d320c64274859d0b96174c32f85a30ac6415c1644acb8222030a331c21f05ea198c25086b3979a12a625482ad055e2d9c0158b248943087c27584e70d320c642508b9509d2087c18c82190b4e2d5c1258edb1709198e10f84eb09ce09f4331869906322e52250c29f05660ad4250466396f22e74104821104262d9c5718b6b17b514de0f182490a42006a250c4ab094219dc16485a303e113a65e38b9504b22d5a10fc21f166e086408990ea86ef2b645e642d58072432210fc219043e1acc16a815d15aa0ae415e813709d22d6488a8af306ee03cc59d810f020e2b7429b8b1089d313b410f846508c6086416a8ad505460b7413082b909ce13a408981d28a6f008433144e995f22c9a16ac6b3043212842298af115f60a8415282a31c92446c59d82d5162e2c9c594802b06ee075c37786f503ea011c0248acb09d22c0a1bbc52b0a7a14ec29b8bd517be00ec1bb4afb8d66087c10c846309ce119427681d115f600e459d82dd03f209840f88b2f165a152c1278b3e95f7139c27681d11676139c27681d108c6119416e826121ea2be6597824b16592bce5d58b9695e3087c27384ed03a20b9c5994aef8a8a2b9601c81f08d67087c10c846309ce1194276831d05be0b6c0fc82a321fe2b5435982e503a22cca56ac4e708ca13b4229911f03051ace27586b30de70c8c18f89948d6713ac276896b064225d210fc2ad043213ac27382ef043e36ec359869916ce2e3c1258b9c8d670bbc27384ed0cce443a10fc2ad09ce13b40e88b27167e0964597421984322b9410f8b09161e096c5898af11629087e572821f0d660864273846509da114c56a8aef15e61bcc5788af9067a2e6c12e8b4d05722c0488d4af99722096c5d94af189d6139c5784af395de13ac2738b9704b62f3c5e88af18cce1a62577cba917712b5656a912115de2eda572c21f0d660864273846509da114c5728af315e22be419e8afb15aa0ae40e88b01a20e074a577c2a72209178627384ed0bc12bae2ee828e95ab2b545758b07169a09341338b4a95d7095c1288b0904ce2df256acae515e22bac125826715dd086610c86b3a246087a254c2ad055e0a741588b67164a2e945f085dd023214ec1478dbd03ad086610f846308ca08642548bcd173a2c04359825722122d9a359cb9d160209345c746638d66075a254c21f09ce13b456a85d903a60744254912716bd12a6067821f04322b542ec84a909ce36c427590ab09ce13b40e881d308ca114c50a89c920b2048489244a989ce13b40e881d31b62118c232845305ea0c6c331912716be12a416e82a3224912a625684a909ce13b40f08b47040609840908133025e02b400d887920b220ea893c46508a60ae4892c115030944261509108a1df065c7ad4b4389ce13b45a14db189ce13b40e981d1010a36c25a1cb4303a542ae18c86989b7311f48554b6b8a8a2daa56ac21f0bae2b525dbc4e708ca13b422990ee95d32be45ab825717292b5657c8ae915a92dae11b8b5295d343ac273846509da114c08a8ae915b12d4e01981f095ab2d5c12e8bc68433086457d8af3067a2bc210cc21917a21bce5ce833d176d086623184e708ca13b43798ba915aa0c640e98b6b05b607e415090ff022a0862379c4eb09ce2ee43798698968702140e846f3972e199c12d8bce8d67011437986b300d12ba615f90ee95b312ac250867715ab13ac2738698843f2ba459b821f165d2b3e15082ad05b5087e12b825b049a2c9c59f8b2d055a2ccc19e8b3b16860c0c6dc421995b208645a6821f15a908661128219159d2b665c88b5304362b621d5c3ab01212eae5d5821916b1448e177911aa243042c875511f83a6043c0c245e185de178288ec9eb06ae27925b5c46308ca0b8414e82de968f0b5416782c695a32b445b58ad504162d32568cad1041208445674ad195a2086c5a3511b89ce13b40e845bb895a12ac2dd4ba997522e5288cc1f90471445e17981d0a22b43ac59d511388ee29e2888c2ed05b5443e0e88b42a21b18a4710510984c20b7287fc4eb09da43fc27584ed2212272c885c325144d442627584ed063e0c844ea510782160612882c46308ca09b416e50f7808e43da0fbc04703ed13a627484ed013a44125d4c33d175144160828b98a20715542b745e183a22cda0cac04921ed046e2f0811b032a35e2880c04903e943fe50689c921fb0c8c50c50fb8dea07d287cc2ef030d43de2ac81f6a1eb139c27681d1164d43ce17690489ee301247b850f1831a130c0d350ef830a0742876c6d909ed43ae27384ed03a52ebe2b787710dfd2e6602580f096bf2d7c5d78b91043a2d4a282c4890a092d7e5af8b9904422d325afc219044e2d7a874cd9506e600d411f50e787463652872c7350d6938c606c8e31036d438e0778ec4a1c300bc0828fea874b))) (q (q (ReplayFast.packedGroup 6 0xf228cccf111c6a37a28cbc479064618240a08be108c2460e3bc91831af1465623c86e8a327131c8464e41831a06ac72081b2a32303e41a3513192aa2a848988aaea31f0cac4c9518d898e389a8c5c2e9012d462609090589b6318bc6d88650a30f06340da81a9027a3d428c2c36b160d163e0908dec877714a42cf83bb048a163a8c1c49109e946068aa8ea2a2ff1704899517d8e421dcc30f5131828244c28bdc611225545e612183169fb710fc7ed5145a28a376a8bbc5c9226545d626587430786194a6c0c4cb1b0145ce75881aaa2770d5489d4af9836606ac57c8560a05703641d8902b03553ffe1bc8ffea28b1c8421f9144a2e33c841a3516f863a446a8b6c33719c145ae1958ceea2d302ec3c3516781763f9484d51659c6e13a28b1c609064618a4707516185ce0a0c1a250578c220cbc82b515f86ae457a6cfc3231b3d1b8e2b686e2a2bf11cc262842aa2bb2e3c51c515b86563dd26cfc609188e10fc6cf5159886a2b0a8abc7b10309455634c85d120371844197901aa2a715241b7515182a20bc40c250978996425a8a7c5fd0bee14a28a6c47d098a0d5c2158619072140d62399034a29718448a4c3372255367e6cf86208b1b16341df514786463e928a2c7731fb5450e3a683cca24f449c1e64fad87623eb257cc0cf015e2be26dbc4831b6d0e361c6844ea283288489fc2ed03f22f4289ec35505f544ee09082faa27318246b9513787fa2a4289ac35714d544ce30883370d1d44c603180d906f63fb42b0504f8c220cdc82750c985d212043048323219144be0fc912d85da08e2895c695209d2ede0fc8bb6a2531844343512786aa179c58351258496343a891c6290c5e2942890c27d068d447e16585470bc5446e2e0868ea22f1a9c37e4bdf9b52386c5ef51158c6a1da459650fb8002011c87d86b0a21f3dcc54d510987621d443a184411c55441e8838a4d064629c2883c31f064a2a6a882ca93063e29a287fc99f063e264287cc2e91bb11c5638a8e269feb11cc7fa472b80821caa87ac37106de365401a8543047d43be1ab898ea1d7018c5fb50d3800e2fda868d0d106dd3d063048635064a3d02864c6210f4636a470d8fcf1eb542ae15f8676a153120c6db8f9905f5429e1d187b106e542962c38248a13f386c7de509984ea0b5c849c241050e0c027bec3a11ef942362398ea6a0af172480d504d8c1205046e1502f88ae116416d502d81b20f9a814c04b011940664e08357135d4056288851f0c05404e0a0903e88a7114c25c500d83f209ca7fdc5470a9210e25cac4e517293a3e5cd8e8e818f02840634fb383c621ec8264f978a8e180a79ac4a10c392e5e2b684c506ae2e5a1e7c591079d3cc63048dc29e17029c13d4eff927e2d3450b4e9d9d3a08fa772cd851c4d3b463b9904a9d9707e40678bb69d3b3fec0474e95864a3efa740c6750b2235aa326c5ef0b321932733c599017a0f2a6c7c3571b1d397e2cc84a89c4b07e48434e0d8ada0e626ffc1df058137f6240816d0c4601542b2823c9be307b48794dbd864a42a26dac7b103010b6616c861e9b633b441a14da18646311c21f8da09a0f0c8c6838be19b52386c5f04d7d85020d1a6b9c3231bb612747074d6b891e4062683c2e91c19311e3048323068a3a7438e849d0f852f861918bdf9f7a12747ad4bdb863e05048778d7d0ac12f566d48e1b036e12747de4bd1865636925e7c48105d2188a5e6c6931cbd2ee62b985791c992ede2e0833704f52ece1a8842108d91ece85287b3047d2e5e2398b969757341c6978257189d047e14b811e8297311c2148c14823f052c08f4ba988ae40525d2c14f00a50e1e1c3900c973b0d5c2b68d6a973707940f082dc961f05445878186961334c469c8429190d2bce0438b0915e501c623e84cb06ae17bc6fe839080df17c42f5828f0d4a1432000c06f000201c2312c15121f1187e30f843d0c492e5e7cb8624972b065c8174b9182a202148164b8f866e18440a882f11e692e16179900a96fb0cc48534b798c120c8c6fb4b6789960d5c7654b5f82b20cd40e04b59898a42325abc0a721312d362408f0a969711dc7d94b4788e237fa5a1c24b21250ee61a683b8967f06346f84b3b8142434a59bc481213d2cce0ac8f3085f7120c17d4b2f890a3b92596c63506423ef2594c63f063239ea593c4cf1d012bc631483231c411c4e17e87130e221bac3e38af0964b38cc0db4b17883e36d21f2c37b07c92c560a890288bc70b2c16085e30c052c4e0ce84ed0c7e136c25c4b11838a05340c38e1f1d1d2c3e22b82dc9613147428a84130afd2c1e24184d11c7d2c0e05f87ea96030d3c243813708652bee0678af980aa045a579c34f06a2122c1d64af1832e2b8e192867f15bb11340da4ad9801a0054061840d01952b5618484b895a3122c1a783510afa35ca3cbc4eb08420d44394c6111dfd1ace31f84b88cc70c948094657869e0d4c26d8e948c9f12f436c8d708bc302fc0d245bd82b20b7a2ddc8a506ae22ba2dcc8d9118e0d5c47644e985d205aa17dc4d108650be617d849d05f112ae23a87968953193c247865689431594879446589ee38940db4461891e1274733421f972a087c5ab821f15d2092c2748b851b760cac2dd421f89ce13b410f8b37222e1182231c5bd0b7214a2230c21f166e11845a18bb688c3087c153846308ca) (ReplayFast.packedGroup 6 0x6aa37ec081026605fa34dc6fd05d20b9c1a6869b14e644fc521469b869a1a6c4c988fba27e260a37ec18d07f60d3437e88fb14e6102455c913f148626ce13e83471e421f1247dc2ef0d2a337a37ec6fd031a0fec1a68dc9138e44fc521827d068e1c7c3908ddf0ee639743e28f471572100c55547c5899a42ca37ec18d069a264c0a08ddb069a29cc30883fb063a44aa1fdc34d07f62b1c37e82e705d228fc5c789c28dfb0d341fd8ac71d7e29bc18f81971bb20d044e1871d0e1e31fa1fdc34d07f63d7417789b30d3223ec47b8ac519be12f46b882e70ef21dec5218da91bbe1f140cb831f1c1206dc0a2814703f2329c0fa86fd1c7606ac09580990d4d1f161778a7305221f148b549b3831a1dd43bc870f13660c7c63f46378d4e0bfc17c870d0c6e0a3263fc33722fe3754313828705f926ce3ba877d0ee63b9c1a68b8f142e0b9c8c48f5d14d60bbc6f38c7f02fe122c52b856d19b2187c1d2842919ad1a6e7738b8f142d0fee1a687750f061c9c1fd8699138e0ba466f82ed2242290a1fdc7750f061c9c3be873b0ef636346ef87791b52130c1a6861107f60ba477f834d05d220bc41582e71306063418f8e091c7606dc1a181ab089605140a380cf015e009407b8099121e1a6c08b86c3011204b44d6914d081a26ca1fdc61108f20d341fd8e751dff3a644c94e75863e43621fdc6110eea1df472e87730ef236a43bd84c3031a11e40a090711e2e1e9c70481b30242033c74c81410ac218441a684e514d645bc2528627176e285c77f806714ae06fc24283fb14be392453285e70762188422186c89c8312dc8bf434d869a37a68a387cf0e4e1f1c7058ddf0c520c8c0c684cf03560d0c676c25b0ca523ce0cb871291cb131c2f78e2691c745141a046eb8ee6179c7ed434d91e60d343758f5d05de054447186991586337c23985ef05ce33d4520818d1bda33ac09082a517520dda471c34d1eba23cc3758ee7099e238c0908de90db646bc3af908d14d1238e47182e721fe17bc7738b8f066e28546ea831f19d9238e267818d05de3d740ae8c7f19a6390418e8ddb068205140a3871d0e3e1c846d48ddf0ee606dc0d58fdb013200942f7812d11ca238c73a4e419dce0bbc7ae8dd519aa0a947209104a1ff3d748ae4cb98e161b1e08c86c691e711e437487830e4e1dec6ef84c1069a1bac177815111e63b9c1488699031a41640d58ceb02422ea416d831d06060d0c1268cb891e743fc1a6815105de3d74375905902422ea4479869914da337c67585ef05ce33d450c82a506ed23ce82c812105de2ea426084790dd21dec87f8f5d1c1623cc1738b8f066e446c509862720d123ce87f84790dd21e0c39388f29c8317bc66e48f385de3d741a0834719a60c746ea82a519ba17bc13e8b8f14250d361a682e91bb212040a086eb031a133c5939199024223cc7298699235a1ba43bc877b0efa1e0c6d48ddf1cba1c9c0d981ab02da0d1c07b80551c8224ec3ef87e1234e34428d6c6eb05d2376418d8cd305da28548bac27d197d23ce375915505220ba46ec8ea311e633428b6c60106d610e21a6d175069a394a87fc4790dd21e0c393877b1c161de438784c123590d363758699069a17bc87f8e8b0c4e45fa87fc5ef031a133c4c890ff0c5e46bc7bd81ab0f6a1f04387872705fe09341a1434d899e0634375869922da11e437487790ef61c3c6ef8e0b03560d348d8831f0c5e0bfc12a8652a3634164090880d1022263c8d3c4d70c2217048bf86270c82190c74585e71c9610e422a836b0bb23dac294434d88f21ba43bc8da90ef6469c18f862f0699469e267818d08f21ba43bd8ddf035602fc4c5516d8dd643fc18d916ca2eb1bac8ba8ea3138a11e4374877b1bbe13040c681ab017e02e44da840d122145d637591549e9f048484448f399d6133c0c681dd05d205042408cdf23320ac4156812702461c2c67a8c9f0e1a1abc2f686ef03ae09f41a3871d0e3e1c843928da91bbe397471e81b3035605b48ca8045013223cc353481b8ef21dec70591748dd7206c3758f4ea30f131c898908c8dd7122430491470f8e377c3e686eb0c520c8c267918705c6383a7d6c2e719a93d3e40d8489031a469c7a7881b09123d746f381211bd21b5c3a88415235e103c1fe84091f5946be37087c11bbe1c7c36b870f099e46b60c6831f0c5e0bfc1a1824f0ca53eb652d8a6314a63eb449d51a788e617bc8d351ab85ce46a61418cbc9e9f3d3c2f78473103612240c691a79bda44c60908de785de379a7a7c4092262206c244818d1b922ad431282ef02a20a4402a8183024237a436b86db0dba36a43b986bd1bc23d3c4b080bb20820ff455e4f4f9722021c51e8aa705ce3d3a898cf5d10351b1e363870c8cc7065c331481ba262206c17491629037102440d4b7985020d0a40dd13116f2451c3e686eb0f8e18a4191834d9c16377c272818d099e06ac6f481b5036e194c04c8025088a05140a386c9025a0d341e186c310361a6a5bcc4c70bde2de2898c409226133b667082a519d9469605c81aaa3430dec1c84db1863e36c2898d1a1234626d420a83fd081e44c28d1c4cb031a166405f81ab0dba1b843a587c11ad6194a859c0bf0355039607280c486d30da43d880e52166010a719ce330369468634a8ceb1b920c6a8cfc5b7226546760fc8611066e0b7a8cdc3b11fc6)) (q (ReplayFast.packedGroup 6 0x206e148831905911dae20a81f510361dac4d08ea7152a2a646b8877d0e760bbc0a88e9314fa3a8c2398fab06ae04845c2817f144a01547064ea7903607d43b58f5d1341206e206881a9c870dec1c9481b882a206c0fa8e4315262a140fa876b133e3a9c53d8f65810e122c3124ea788e617bc26781f50ed6267c1ab842b0ebe1eec7bd8a4d1dce193454d4e439c86130423c881b03ea05448d18a83031a17bc3748f630ef21dec3be8a4705de36a46c6877305223a4c7538de114ea048430e900b0ada2872765c12117093916057906e9c87206c3b581f5133226745a58413132d370e2a485471c7d2cf634c8cde90371dac40d818d03ea3d744cc899f167a261c75f89a31b2318a45ca4b3d88f22cf4374481b90361a6466f8f5d0ed607d4721899e90373afc7ae876b03ea26644cf898708f2390c3748b3110351d663ac86ed03651dae3b581f51b22105454c435b86b63e125cac4cf17291dae206876a99b3370c8a0476b882a36440fa8a8503ea36443b584cf031a3afc54d8629172b16643e287859d62194a3b5c4cf031a120452687850c5e2a6c3b582eb14462e5437286e71bbe382c39d8c690f5a3dec3298413078a059430c839914f52e560a08ecb03651dae526862f099e0634240814109ca104c2008a7b151a0ec41bd8e4514460bb466f8b310bb22e543b58cd90f6a113c30a8f7a9c8b12046e1856d00ce110c7b28eee9b2307d46c88e451d4710345434e459b2207d47518a4f1b22050427781f51d7e1a6454e8609199243fc218877d1cba1dcc277848102da3914311822905da28926c8c40d09de05746c850ff85d642c689f8a249d4735b43be8e5d0ee61de46d484bf028207d40cb8f3b03662a740678bb7144a3d1c2098a7c9b23104c6c88e430282391417584790dd21df40fa84e522aa2d047518ff3080244fc5138a1f0c1242c27f9d13f143539168aa8cde9b2311e4374877b1b1a3a946ef81f51c8a291c54187ad024243fc22c84851b2229d2722c1f5031a11e437487791b5205040d98f171c8a0bac7f98b3d9ec6206c30c8b410bb22cf27f9c0cf063a11e437487791c3628340fc8bb704f6448c7f98a509c87104c72150ff9bfa291c7b185e71c924366252917e9c8b11e4374877d1cba1dec6ef87791b52130472250b38bce10da40dc77b1bbe0634272862f103631a2722c18d1c8a42ca7fcc3b11ff1428e4cb90a314f1390e0fa8e4305c6130423c82ed09ea1de43bd877d1b52377c3b9873b1cba0634722818d216625e42b68623089a11240d98afb072d42ce0c6814102da2bec0d94e4385c6130423c8997031a050421887790ef61df46d48ddf1cba06cc0b680cf00aa390a6c8c9991b2237f2846ca0d0d9e261a837c1170802033c7ca8a8a9d1f0bbc0a8817f17523a3a3aecfa50eba464a7d9d0ad022d3bfe2f78f629d2317e47e84dfd8282291c7b98a889b232a1426086cf143a329e176919c96cf3a443114a578096006a34dc47320dd0fee23e8b66869b090413b428986863c840d541f585120fec1a6869b1eba36440fa84891bce2e440908409227e295a52fc0bb06ae1e1a52bc323194e295c59687cf0e4e0d0c3048a570eee2cb407b87c71bbe069252bca5714d637f452f847d031a45a2653c93f12be2cb42648e6d1c7507d6144913f07f619ec34c8cc907f619ec34c8289064607e4653869b02a23d741768207069a33ac6eb8eff032e3dcc31a8145028e1c4c0fa82870dee0b7410a8ba9051a0af42ee8cf49dff0c8c3048a6f127e29ac23c8d71097a41dc3bc877b093a2f546ef80f70355375e1768b85010a0ae411c4cd7864626e66eb8b2c8d371a6c1748289069a26e489f899293731a6c66b82e905120fec1918609069a065c3bb8635165a033c3e3871105fe09040fc8277082a243c06c85c31371335e1a6869b05d2270c1fd8289227e3cf44c9469b8d360fec33d828905da337c34c834d1eba1bf46c8840906e2335c74f913f1bfb295c89a8a5e8d370a2489f83fb05120bb41a681f90d3626b674f89928d3718240a08be10f461b2c6fe4345a11e3ef208fc19f023d0a261fd8323069a0a241a282e705d2260c7ae869b0912379c090818d21651a6e1a6834505ce0ba44c18f5d14760fec191867b0d3228fc67784bd1e761a6a1a2c28907f60c8c1a68345188e368438e8725087e050470d8e3d1f7a123c27a89ad19ab0bbc65e49ad9386260c2b6840f13590a261fd83230c120d341448cd505c60b9c174898309123d746f38a3b024204cc09784c9031a06a436b8e1b17aa2cb434180cf142e16b41958bd11f6609e266ac3fb1d3e0fec84682ef064633541a68efea11b0a241fd834d1e82050424090c91d6a2f842f386cb1e22048473b8db714753d0613e898285130fec191867b069a1a64677828905ce28fc8468f5d147612f479d8efe85130fec191867b0d3233bc1a68cdf05de0b3c653908d1d6a084c14489c308f23d02846ca3f232e260a144ceb5231d046e144811b05153bfe13e869b8656285a1fdc69b032e0fec1a6908d05ce0ba477f8a43138e36442448f5d1556379c3128ac508fa048402a84c9035237b436b86db0c3236a439d8e0908960e5a859ca3b099206a47908342a11b1a6c18f83fb069a3bfc84684891eba379c5628121099238ec7908340a11b37644e34eff8c2245241fd4c7f891a) (ReplayFast.packedGroup 6 0x1a4431c866f0c221a24343831d1e2e22cc45885f51fa216da439ce49087212146ca48719cba3c42435c75114a229245ef90111f2a0c747bb4835952e3dcc525482794fe3dcc522480f8e220bfa405c5ad22511bce5448a75143a41344cc450d82820bac5138f73141901be70789a7068100de01b850d082a3ba401b886b05c60ba4379806f138a269430488271052063459686351ee61ddc3e38713027a033c388828705fe09040fc827705ba183423185791be101be03780371dd221ac17486f3227e202c0c687750ef236a40da8145028e112c1748e0d0efa1cec3bd8d8d1bbe130c79e8e3b106620d40d580250132103435188711369202e3ba87791c1a0ba4407880b031a1dd43bc8da9036a05140a3844b0efa1cec3bd8d8d1bbe130c82c81ab004a026420686a3131621c6362914d02591bce89f86f290d73ba401b806f10d621c443989c51d3e269689f899090e7063476c4871a27e441a435c7750f061c9c1a087750f061c9c23e8e7506462be4666899490d3097466247958bce136c738476f83f212522cdc55106e9143604282f31349125611e8dd104710d1638d86fe851f0c7c87e411b824238ea01bc18d068a046c037847d0ed6105424a863f051e21e45f08037086a0a4418c8a390a1a136c2d386770bce047c59a8ded02423c34747450d882a28e4171838b14620d5c671836f9b2a43341b7428f881a06343ba87791b521dac037847d02360d1424a84c317c20b8c3bd8d8d0efa1cec75d8cd5064606d40a2844b1c4218c4319860905ea192c21a829106322ca42b585670c3221c44358869145e1dbc2868df90f2a1a94090859b051e0b14667865f19a121c68a6887110e61434352828f1995335651a843505220c6451e8fab1cf2363a5f0c11b0ed61254177831919a528462198f991c9112563b58415068a046c0378495142a284421a8a391d7a29045968f730f8e1f242258d8d0e7610348a68a309423285474f8ebd148112561a2811b00de1dac3ba87790ef61df46d48d8d0e7612547748a111e7a38242258435147a10348a68a3494233ba43b5806f068a12543ba877d0e761dec6c687791b52063408d8a19086a0c8c50981b508964534404c40d1421201e0908ba8892b1dd43c1872708fa39d475e8f0f14310d761ae8f84871b0dec86e87790ea238aa1a2c2e7023609f466a411b882a0e340c68ee900de1dac24a89811012261440384c30c120c8c79e83451c4225dc319863106320a441a08b290ad6159c28686a50236332a594c2e30eea1df43b9806f08fa18742f39189058912561c68ee900de15b417384951d4e271224ac2e700de15b41c6818d1dd211f43ba87790efa1e0c6d487730e4e188c2268b29199a06d21c6c06f031a0e34774876b1d863ad4520438d85d2050423e84e50c122f841918d790f461b2c7ad84950c4615841c686e69d6b1dac0378ee91d860ba46ec8141031a11f475a806714e205b418c86cb1b523bac0da4ec385d237640a084c3232e41c43678a3d22562862753c27d1b4139c62d38dee95f31dd43be8e5d0ef6377c3bc8da9098606340a08af88b433f442d086769ccb43bc4c54a2b80ce2f6a037c41500dd0cce38f8346823f04bc08f406f86663d94037434588f20d12432ce971c910cce3b5833300de28ac03e8073010a0c641778cd305ce21944338dd79b663c1a1a2c71d0e4a386c71e8344961f123c7074a2b80de0544199862505de0a44507c4571cc926be0f281e105c1269e38f8ddf1df10cce0378f6500de1dac75e833305c60b9c4d389af145602140ae80f303f2375c76149af9e7a28b47659058934f283c04289a5970a07e48428b0e86671dac0378ebd0666269474f8aa8934b11e473a4333866610d452a8a53097a06343c9834086670c7c1918a5880df01bc3b58e710822269418c8333135e0c8c83949a58822262487d81971c5a26bc3048e9f0c6a2cb47b987771d4e1f1c3e5844b019e07e4388875705fe09042058277134a0ffc2d68e2b134d39c60378e71226945160c68dda979b17fc6db433386662f32738c76b06321a5c6754bcd9ce2115c5e6513585d21204037876b082243ec89a818d1bb2025c52c81210252432452991398bce36da89ac76b1c5a01ba87dc31f064638b452c50f782563e12839c32b19c1402e10890f69dd70c8c89f917514813ba675e876a9d872fcc87d8ca49c1b36a46e2c18d036d3336191913f068e09f44c24b2f867a32fa2bac2950ae9171e31c85c722652ca670d8da91c1226541918fbd093a06d2552c1e503c60c32037c41300dd26ae0a0878b02421e9a4d4d17714c5205e2ff8ec28b8f17142e385ff165e41ca40acee90562385a037d00b0ed626a403789ab05d205040c68e7702521b2c04b8be1063a3714554406f897a1dac5528b2900de44fc753406f85ea2a9440b88151ae21df43b987791c3636a40c682911d7626bc30483231f7a1a0c3108623036a18cc2aa814500de0cac6664b2993123cec75e89ae954b35c43be8e5d02820ba473b49a98ed626a44d58aa502820ba46ec8a5516521a4489c8aa893531dac70689a9232e2a9c7758f169c1b402c3b5840d09f21dec6ef912b1c1a39d4174906f134944ae26c85ff223737bc2eb8b28a20b1a4431c8ee8a0df06343e2500b88f212044d54ea785ce0ba44bd4e0d9312465c78b8eeb14b1)))) (q (q (q (ReplayFast.packedGroup 6 0x58c1cb4ed5890e3b521b4c48506d13c0e2c582489c3b1dd470e8b2c9bff1de43c1870f0e4e0bf41a082871bfd1a0e3148323031a38cc1a1844d0d053c0624082e90c413bae2678ddf1c161eb476c8e269dd31b5c3da8ee58f5a3dec76cc12122713b2e76590d704ae315a765c25d04b23102617cd0d185e435a1c4c55f07113b0e140827d12553ad63a88da90dcd3ace25f84f69d4f138425f9016888340644da43e388820f8c3644e8f8c221a3a3acc4310f061c9c3bd8ddf0ef21c3c26186350642064c17f8343087709340d541e988761de43ac81e8962305340e381c081bf037c0cc8b109cf304a404b4d859b0a0b1272dc197063e06da6e8c32317a91cde39b8325063e2a4239bca490646299a21dc7511b521cda0f4c4f709f212340f441b983721de421d438780f60e1a507c46f141d179630685e496b311c45ac470780521c1a032c47d00c92bc62608af095c70bb48434add846a37423cdc4c11dca1ba2224c37908923fc41f64491832e386c6d4863515c510ee06c879b09f21244246843b036e3f7c81641e9887e07a23acc49109ed07a606c875903d11f0e1918e5a8f3713dc0dc87788d071f0c38e467d9b52386c33e8683093a2b72392c3230e3a1c943cd8e1b1c7a423c2234c2f84b630ba516c063145939c631486529caf090c05641b98ea236a406c81b9036e112c7c8446188c2050423c860917be460a4bec2e905ce25f26a7cd4f071e35424d3c2f3134d15de06d85b11f0915c62bb85709c8b00e40634e438c7e385e6f785d70ce5384613e8f1e981b303411f4e0d85da08f26ffc2e305b515c62b885289bfb16641e54df185d20d1a2fec5a10bee14a42fe85a09baf108482a4dbd8ba63daa6cdcdad0aa237ec1ba4d85a0a20b02679cd631a4e093c69c4cd582a20bc41bb4ccf80ee4542666c4c11ba532765128ef107e62a3a5f0c20317a12e960f28dfe96af253421a8948968f020c6c94b2980f2364a57dc2eb22812be60a084e8946318bc26086e90e63361432946c58d8a1cc2507c4bd085526ae0fd8ba4934f022c6c949a5a27e28ba407c1f9101e0b5a435c0d90ea236a424e8499200120d61b68432904f42fc555480f8bce0aa479a47b380c6395a3b5c1bf1c8e04847594761840a09ea39bc0d91ffa112c1f446fd96ae09d2379c3b10dcf036480046a989660fb2344c80f0f8d1a1e261902121e119be1018ba48c4b0bcc37e4037881a00da0f9c1f30b5a09da01bc415006d0e662619022806f00dc3128ee90d0e2a14337803700fe0214511856d00aa1dac21a8a93073204845a3439980fe0bbc01b876b086a2a4c2628357153618240428a230ada40d42f3805508fa0e6439b8e1b1cde2a6c8838fbf149919be01b86870c4a2a1403f876b086a2a4c1ab847d02a20bbc0bf866f02422d643b08d9b0d121dbc511468988fa15b41c8837b08022a32343cee90c4a01fc3b580370d0e01f40398689114a228c5448f3d1bae291a344c07f0ed610d4343807d010a01cc02a847d006e12fc27a877d0e76063435483570d111aa623e83991c8615b42008a1e8d1311f427a877d0e7622bc54b88ab144218246de856d14960e5c6d98f0121b51a1e03f80370d0e2a240a882ef0cde3cf48138a468d0f11f425f84f50ef6377c3bc875100fe1dac21a80370d0e3eac09082ef02fd1a1e177817f02423914878466f88ae4012312c07f1eca3ba403f876b006e29ec53f88a1113e3cf4522862500fa01cc6eb462585de3cf4522829102a2283c31245b79b663f3400d457586563842286c6390d22385a0d9c129085d01fe206807e81130c742ba407f882a00dc03f8999006e267c23c84cd09ea1dec6ef906e80ff00dc0a0850d011201fc2db913f036517d618c8f028b6f2a6c7b9913f149906ce0a084310ef6377c01b873d025220d203fc141006e1dac2fa876b09b217fc88d876b0bfe06340a084310ef236a40d980cf0efa397439d877b1bbe16dc1c584d9006e37f439e812108720d546ca866f00aa01fc7e1901f198e327412c8cf28cdf10c43bd87470ef2130c01b8117015e10046c1886b1e7a2a422dbc141006e1dac2db85f595363dcc8958a4c8b6f1dac26c85ff22360504218877b1bbe00dc3b5866f104d02262408141031a00dc04485b70bea2a14549812906ae2d643c3875b0eca02bc6d486a903662bec0b445f5806e1dac31c84310ef6377c39e8129150644cc2d685c9071a2a2a2dbc76b006e16da2e3d0d521e5171672484570aeb1a4434440898a1a1dac31c80370b8e17d45428a7b152613340948799011222c4459831d05da44cc8ce81f90b8a1ecc2ba82d68beb10c43bd8ddf082617d22e3c0370ed6171c01b8141031a1dac2188f170ef21dec18e8da91bbe06cc06785f5011226ac17181f9201a045c59d82388cdf130c0c68e970f1517d60c687c514e914360a080370bea14341c586f3099a19bc4d286cf0dce1a1a4d2ca231e622a6a337c1410cde443c526466fa11a1b3c79e8a268a1b00dc28689a5006e104c337450d8ed600dc2fa86e70a1926962098a7a8dcf44ac3b5450d8902050428688270dce0484094878b10691b9e0a0818d0f4e441c04b4687944204a47d545f58ed618e401b86910b6e3e0418e85f48cdf428c1758a1a8b8f22cc45885c714f517d60a0818d1eb63c5c3738a23152639741758e768b6f) (ReplayFast.packedGroup 6 0x434c0fa50d58c96000459389b5031a133c0fa869921a7072c4aa8c03817206ac6ef871f1af9000659389b5157207d400081cb12aa02e41738a35031a44fc530831f099e2fee140828880030b9c51a82e3089a10fc55c8b27136a05440c684cf03ea06c455b869903a61dd482c80f3010a1dec3be81211b261a046ef8d8d1c161dcc5508ab5035617bc215812b095218741aa800104ba300c78782bb17f53bd60c684cf0eea1dec6ef81ab0efa1dcc3bc8da920b238245308cb91a7f0b9c89f8a349973009453089b502a20bbc1488de11a7e1a6c65c4b27957243e4530814105d205740fa81b11dea25540e88b27156a120c268913f146a0e542088aa09deb43e4530814105d244fc51a8d7d1dea2d32866cab502422f3233ec3230cf9431e26190bf832602e48764d79888a110c6bc44478f8e1b9431a84471c1101761718e9e80af017402b50b5808242d285cc0e716bd42a60ea81d3029a3f123ccc4c902520c7c3cc50a380c603fa1f4c37b07d1399e1d88e669d0b11cc2f786091d0942560c68e330686113438e871f1c36377c77c867e8c7718ec7e8508f898602e41408fb6a11b04a4216508783a201fa842c5ef1f1941560a0818d064635e23a6c74d0ca5414636e86e10e961f0432984a90932449a826c7c5093a425a0d9c4c9036513a61748fdb09d13e763af849d1f39411624e81aa8dab04841aa86d49f8704e47e1504181761b1435b904086d304e41b45037831a426a81ac02f011e003c062502d824206920d3c4c90252069a7e1c13107691b5636a816682d3133405d8d8282c73f0c090816702d218640b14eb19d621b4a815c14d06623f12813d1731ba5406623e85ef206d3c9613f8f249f9f02040c24f579eae1dd27dbc50909ed025606780f7012a070a7d7c18d017640aa7a6c6c50dad3d161738f4c9e3302140c24ec3845e09da623c14105d2311a739c3d9217139660a68fce8d1f07940f082d688d30b9c2b686091bb90fb619d80ef0d1e12cc25b83ed08d2070a6ffc4c70bde3a32280c501006d1bf60fc8bb70b821bf26facf4509e903366d58587019a09220fdc23f047a07ac0fd85b69ad337d42184cfb81ea05a267cc1211b6d303618c8e58968707940f183169667307c07a8bf08e5313ac394496192c23252578c25519f125866548251183d257e0f081e304ed257618d8cbe92af0c6c6a349538912072c5c84949929242545a18d18929333fc686824f19f51eae2f78f7b0f56464a49dcd690c32357a0b8c17d02e211b230bc47d0e76397477786171cf924ae040813303d6303248fc75912910c3e317830e8eb31d6448f8ebd12c1247e495849f12ba3ebc3ac849f1dba0c64195891f03a60c8c670492b893e130c4ae47ef88f239ca3acc49f0fde25844af895d0eb2247c485c18d15e11d663f78961093e2574495890b02b21d640ea8fb69257257c3f78961093e257426082ef1f5e1fbc24f913f0d323b0c80c8d2e8fe71de46d48197063e382409e8dfe8fdf1fbc48f895f093e1fcc0ea892b1d7e24ea495c49f12ba1dd43bd8e0b1bbe1de438784c10c5e064c63483390ca63754143825506011fce3f7891f0fe3390459947ef893e06c4389c1d303e9127e3f8891f093e255c4af449f8e26258424f892b0fde2e3c48547efa04e1fc487c891e893f409c31787f1123e0c7c0cb84e505ce0d046ed871f0e4e111426784091bbe382c0d58653093e0f0c4a94713a04e18bc3f8891f063e065c3f787f30c12451c6bc87c70e261ddc0a281471bbe382c3d68c691ef6009404c8f191ed5409e49d902712be40b44b087f1123e18a419186092032383a816cdc9127540661739018a04f1fc44ab891e9f6f395449d4f33838e053434a8f330a091fd67db85288fe3409c0ac87f50fe20cd41778fcf838e12247e78b10a04f242c174902712763a7c4b0833922f5409e48582e91b92258476e895f0c5244fc495827d068e1c7c70590970812254a811c0cf16bd3f3e05281bc8e2b18bc38a4faf92761c9623c8faf165910f638e87250f26386c21e8fcea03344fc49550058c120ba47074e8185d23a7a4abc40907fa255c4a983b1099a063427286971d0224ec3e286d70dc236a47048445209e127c31a89609d03254c34b84d50632032405f8af5017e13343e286d70dba1d0c3a586271d0140066ef87c48b4b16942944a118f6228427fec4d10f6242a27fdc1591cd13a9e85e8ea70ef139a60de8e6903853fc61a59044965f33845978cd29fbf3fec21c8e4907be12147f742f799c20bdc6574fcd801e00240484f91999231bc07b8c269f03003c004808c9eef04640964f6b8bba0a327b2c53b0056075a7adc00903e13cd60ac8e8f1e6312dc0e14f1f8a8615fa73ec47f1cf91bce079806321a51b163a88da9031a1bca33cc4cd1b6e2c1c090835523360692071c14f038a038c0dd45f3823210a42ee812d0cf217ca1b1c12d0d8a0d8a37cc4290bba1be2787cc09071e356a1c2c3850759377623c8ddc9e1b11e47d84465831a11926f1ceb30a13431c08041f79bc636da0c3c6f50d5e07dc284828c800314c41c7800121ca0d7a0c1cd870f5902960c38183009600c40524db5890e04d46da4f0b899602ec8108c688e5b14c40ec835f0e5a1bda783c17b01193b2e29e86f103ad3b1e7638db6985f3b2c61743979e1609220b1c47f0896)) (q (ReplayFast.packedGroup 6 0x3640c680b90502040435b86b91d6a377c63f400181d226d407189fd031a000455c88d311ae057c55a847309920e2455b87750ef21dec3be87831b521c3c6ef87730e4e0544177905903560484092812b0c6e298418c82911bc20b142f38d3f0c4118de059818d063e38241a18147049a18da1c4c38905ce28d407189fd01d226d40bb8955031a0ff455780d9227e298418f8aa185022c921c4c0e313fa03a44da817712aa000455c869705de032405c8c4e82ef072c01b416b84060e220afc0e9136a000421a8ab881d3038c4fe818d05d212040748af92316397418f872114c244fc8908a3481d303a455080e313fa050424082e902ba000455c8177156e07443d9803712a903a60008ab901d204840948c8881d3038c4fe8af91cba1df43ba840f156d038e07480e3136a2e1455b816b146a04a40af40e981c626d45c28ab70eea2cf44aa877b1bbe1de43a884c305d21e9c71d81a90896298424d8ec5019e03a41f38aae970b2e1420a8954970b000455c80e3136a05dc1748281017245c40d248d5839242e20bbc1292199038e0bb8ab70eea1e0c39380e312aa2de418e80e312aa05dc55b87750f061c9c3bd8ddf098605340008ab911b223541408f57068e28d41718edd03f2298416b82df1c760a4c22b8121164f454466780810b8f0ed43c440e382ee2adc3ba87830e4e1dec6ef84c3029a236446a81c501c628d41738f2d0681038e0a681c51c3e18945c28121025e06a400d818b01c505de0008f3f15710006325800102ee26d417486d5156a171c55b86991c7a337c1768a348dab04a474345c782ee26d424082e9082a103c1fe895515422abc2e3806306f628d459385e71b6e1b545834b2782ee26d4174864b000207d44fe8e131aa629820bbc64b000207d44fe8177156e384c7ae8a611dfe2ad20bbc64b000207d44fe84891c263d746f38a61156a04843d54001964e26d40bb871f0ef600043ba8a35156e0b9c0e5834705062552593c64b164e2adc71e87751ea628d43bd8a611bbe3d640afcab502be3702593c64b164e27f417481c912aa35d438f8001068e0a0c51a4d758c962c9c4fe815905d2377c6c68ea5156a3bac530832d0522171c51a82ed1aea0b6c390860519731dcc05c87af9e023b640d245c785d20a0c03083470e421dcc72e8b4d02ce3b647ed41778c96171c51a8e3d05ce2adc3d785e70bde05dc55a45c79bbe192c2e389fd038e071455b895521aa298405c8c688b8f382c6ef84cf1972063424481a9024237ec8a88ffd227e2ad44728a6080031b9438f877b0eea2adc17685c7136a071c4fe80011c123bd22e3c64b05d22c9c1a085c713f943565448f53136a07144aa8ec521a7033c8474f53951205741748d6915122ae47a989fd2077067418e84ef1ff53d4e2778cb89c7b2ae454484ef1c7a32e44fe4e3d9c7a25546a7816b136938f65448e0d85063d5a6a7c1c5217105ae3ba8b3d12aa353c55c815909861b3c55087750ef63634752816b1b822ad26a7c4c30d9e2a843ba877b1bbe353c6bb8a609a9f38ec7ac812119131e2c55a416b95120b9c3ba87830e4e0d1c114877d1e462ad4242815d15121dd43c187270efa1dcc27782e706820d1c18e82292112187c09085e71cd2129c724415f95121dd459e895505d21e0c393816b02be129c26c8b27191227f41a08159063a04340e1416b8eea2cf4209895482bf0bb402a8a890eea0ba43be8e5d0ee613bc550815f02d6048470685e70bfe180430f86990aca43a46a74e0d85da10e46ca911882bf2a84176805515120ba43ba877d0ee61dec6ef84c309de11340a0815f179e27f471d856514c208fc76e8d950d32353a6e0ca890eea0ba43be8e5d0e761dcc23c816d02ce112c7ed81210bce37047248439090a0d541c98aa09b832a243ba877d1cba0ba423c816d028227f40ae87830e4e13bc253834119bb0c747fd4b3d8efa397439d8773151213bc24082e902ba03cc0ea8cdd156a2cf455080631cfa05047ed89fd02c60cd47114cdd8efa39743bd8ddf151213bc0ae81d51eb204a45308af91c2627f259ec0f30efa39743b98a8909de0ba40ae81d519ba179c7ed84e9169a048451a878b05da2cf266ec4850efa397466e89fd164e2be426c8f5299bb130c242877b1bbe0cd47098e2314c2046c7244c8983ea42e44fe4ae38392384a2e3c31d02b2370455c8cdd063a29840fc82d715c601542e38f490bfe2ad2571c2d715c608e45e682a1156a04a464445c780aa3d2455a8bcd160e0a9c2e34dc1863a133c6ba8a610326354c75085e7156a07e46db8ae3024201547b04d7582b233766ba81c919b9354e46c88d51ef61ed43df87bb0f8236a471e8dc10ee61c9c3ba8fdb0c3e2adc2b283411c120c744fe81f91aa626d4240816d00aa38326a9c2f11cb11ebe6a981c713fa072c4aa818d00021ebc51a9145063e3bd689f8a608f5f0a0c1a3871d0e4e36a481f8aaf0f5e187c2b683f91541354e55b8cb90eea27f43c181c50e4e33766be895482ef134477a8db70242133c81d8a8909a23bd430f8db702ee27f40e3840f154215b466e82f1146905de32581f502ee140c6a94ef58bce3b5265cc0010c962c9c55b86991de900063258b27031a133c21f800121aa434c55b877520b239d43bc877b0efa36a46ef8773197206aa869c64b00022c9c4da818d099e) (ReplayFast.packedGroup 6 0x1fb446f8d43233122fe71b8f108fdb06c436588e10f4e139c26a863903461b2c4708f7f0f4d1b2e3d3811b103e229c46486cb0fda211c6a18af88fdb22fc46f87a709aa374c44688c90dae1e8c08d881f114e0d3c1748609090218842f38b070fd923263d388bf11be13544538e1b1192211c6e98b2d1119374e31f8dd6919336a408d881f114e05041919038917f046c40f88a71192236c6e987bb0ee622fa6e9c8c911b6237626385ef1ba523261a787a7160e179c464811b103e1b4c30484811da5232608d881f05d2229a45fc2e90c121a6a3d3c7a711c2046c40f88a711ba10c48cb8779108e386c45f8ee1111922fe59688a68f4f046c64988dd0236229c42387a710df07440fa47a78236207c0a0811b103e229c174834f20e21e9c46d812109b23e6a3f6cf5911b5046e6f088db0236237c43788dd1c32072c3f6834f001a005434b840f081222fc46480c52101378608d843511bd046e43788dd1c32072c3f6811b108e378447088a705021a0a70ccde111c2229c08d8847064621bc46e84891eba379c46d81210eba3a6c46f411b90de23742448e1911b6378447088a7038e384c4468b2d0f8e377c264811b1bcd386643788dd1c2b071c7ae4de190de2374244879690df229c21083510eea11e43bc877b0efa36a470d8d8d0e7621bc4468b2d11c213ac39484870916236c45f8eff11be18e479c88470346382473a84db08964534464486f8eea1de470d8de11c2a211c4538e13038a1fb489f8e0d10dd385646f88a7228e3afc4704de18eea1de46d4863f1c32375c423818d02a20c6414882ef1bc24164453877505221df43b9847902420b142f3862105ce38526ebc4ed033a375a70cc7750ef6377c26d88c920de3b744234e15a27e21ba6e0c4792109361e2688b009aeb179c63dc48718f5354e27681591765350e1a7812102520bec46d4d3f9bbe40da67bc4771ddd234e2f788d28a13142427a4cf189b238fa663c1130191331605f80b912a9330e800877a998303dc63b4cbb81ee2f8a3c3c19308fe0d5c05d81290f0d32de7d285ef1f9532d609b8eaa99673c6c76f4cb197f2084467b4cad83363982655c635200932a618c8e188c771a5c03645f78bee18ea651c63511e5328684d8e6d1659324e19c81591c8239a2644c2e71a5d31fe306829b05b51a7634e8eb298fb02ec7598d87034931ee09b8436983b04cc5d44c0f9c5e36925f8c14d038a39525f7c4f5087e38225d7cdff123d2e1619089b8967b0ba436a4497899211fc7c5908c8927124c2278497207d2bae0c68f4d1d812abe06c837b02823fb473e497b81764062484c0bb181d08ee0f081df047508d6174823491a70634255469d9b0e426a31bc3571a8506260c483168b37385413c451b848a0c5a1b8ce351ced0d8604281d2846f0d5c3bf403f807e0dc211ac18d08ea39e20d1c0150032068c6eb415f8a82180c28d857e825b13347d7406d9e524302001c90900060d8411a8003049e33040af86370006093c0208dad05720aec10382a1197a331c63e8cbb023218646618237045e2fc46518165003e061c02386b10d8601b4096838b084e166a31bc003049e242434e8cbe8be70b4c23640e98aaa03a211ac003049e24240af869d0006242411a836086c710a429a8362846b08d40af8003049e0ae4011853505760a8465e8c7d198e32ec0b2842906c704642f9859906c508d611a8003049e18dc5f88b6b19851a761568c948c6f24240018361849e325211ac15f0006093c4848c9505760ab465e8619198d057e001824f197d03a65d781d8800732bc0018cb10a6a03a41c5890902be324a0b9c02d06c1057e0af82b9005a31ea001c0e9071624246498dad040e08d4656817317de2dac1168cb3194214b42ab856f195e1e3415d82a10dea1abc65b8cab0bba000a0b9c235195a24246498173196e0aec65742359212324c1568cae82e724246498dad0d3a24246498dad040e03a41c5804702e631ec00f816500da1ac40c38cab054232ba0c3c119030d05ce48481731925057e15c82bb18f632dc0af836082e70ae4657415f857618dc65b40e982e62fbc4848c930b22057c65480e9195e08d45778dad196632c415c82ad071e08a463d8cad02fe05944bd42359212324c65782b9040e2424649859102be03a401c8caf057632dc0b98bef18f6007c11a8cb10b36109c15082ad195632b408c8165025a1b0c0c3869d994208bc46942359212324c65782bb196e08d431bc69d054232aa11ac01f1212324c65782bb196e14cc1b0879d071e16646598235195a0a840b285f3195505ce4848c93195e0aec65b8b6b19660ab431b404d809a05cc04649b582322baa484c25304b232a23c7cecb0f1d235e0648c208cdb02fc05c89088c6f1864656451999ea33c430c8cde87130e24064863713fa29842a588d70572010401989b5049a31ec6588bef01f60aec65b8429123e42d421b866d090a16ac28c81eb055a15fc4698cac936b03244da838894c3298460e824b1835298612b824d192527f6610824d195d235e1c480c911ae26d62eb8c2691af0e242a582bb03e20ab431b824d195a0a8465582b918f632dc46b8d950e0e32c246bc57d11a7186465946378712175c664451f8a3e16aa1c4c15f019203a20afc15f04b60954654415f996a093466240e9983e30941278c1c81c7))) (q (q (ReplayFast.packedGroup 6 0x1b3422b848509861c943e48837104a3bfc75c80d28f931dd43bd8ddf09861c9427782e91bb23d644268c9311d91b361a781930eea130c3bc877b0efa1c946d48ddf0ee606a409087c905d21b346ec87cb1aa618143088f01216623b23e5c34f10b2213486c84328f9320dc27586111766354c09e8e091009035e3e486110326103c41487cb090a239c3cc8ea101ae21423e5c2e91aa6376442847c9881e23d474088288f3b10841a8848b0e522b44209879d0f922cb43e38ddf03263a7c17388790fba426c204886c8f932b44209879d081e23d23cec4c30e4a200c706887c8eaf04f470447558916021c8a88af28d9b0d3c1a882e91eb204a47a486db211201547eb40d388420d4447e80d310611b2e26787ad0dc21f0471345b9838a4272038c34f0bfe2c1a002c07f0236001403884152296102436684cd076210240c984e10b72200c31a8321165a3a0436587c70fb21f6c36481c7066a2ce22dcc4cd03260d3c84d86d70dba386c3a58b2d02d216e417d81210eaa361c41b475585d2018c7b046cd8fd616ec46c4657876213343e280bf1fc901c6002807f023610543f48071118e16ee1908281137101c620a87e90326138400680150d2a102445e80c50762133484d80bb1f5e1b5c42180711e722312038c62f15fe1d0a002c07f000a230c23c819309861dd43928779118e36a40388843063e39d40db82e7019e2edc43340719186130c39288c7069e3ce44628f631dfe179c4608c7b19250016002807108ee42f420ec77b07d3377c1dbc1930f8901c608d800500fe01c41db87eb21ba1df439d8ef110da01fc70e8001002a004419b917f171e2edc25b8ffb01e10ede03f800500e211dc0c984c309f21dec6ef8e3b03560484057865701720d3c3ff8f631dfe179c857891e86b334a469d824f1ac901c62068477069e0d64468862f0982437c3bc877b1c36382c59686510002179c2f788cd00e231ec73a8c9310890d6670e8ebd000101c626087250bde0004466850105d22072002c071119e1034467811b00fe1fdc002835902361fdc1db83e910a20c7c0cb81b722c21bb443c87cf165a2e3c47a43e987d223d479c88ef0822133c47385ef1c4e1efc5c7873f1de221e21f4c3b706f618d459687c70f921f2c388873b0eae3bc41f383e910f2126c2d6833503f20bc484c43b7819e0364428814d06b20cd40e184b722fe23d41908b7886b31c743908e1b0e762cb477888f5171e21e2002c7d5069220a40318bdb10a20d6438e8721000a386c39d80cf165a3bc447a8bb710f10d6641482e906820c841ac400580c60ba423e837b0e3a1c843a887730e7639741f383931cfa059c1db8143027e3f6c3ce802d0009104626b8b0080e3046c03f83c1082e147428a84110afe21e42b6847d06f610841a880710eaa1d5c3b9873b1cba1f2c1c88f47165a0d5c41488f5083a239a038c3b106f640441f385ad019e0b9c74f88f500e2239c280882914561f4c428450188420d4420ec4870e5101c62b6834f173a01c434888ee88230ec41bd84e1032613342088851083a0f9c0678bb711ea18d4365441d832640043a94411a17207144148e8106b3324c47a40d79e7223ba049c48709b210ca03fc07f0fce024c06b40d389161ca2049c42106a2024c20e809305ea204c2dd88e1116d024e03f87e70236034c45d407f86b201fc459880b11aa210404984111141024e0bb88130282218c1758481001a147428a8011071615b4033857f012605b460586cd0a021a4c6ef8e0b108e22da405c07f116622ec46a8609108205dc767881280ff01fc45d880b1e7a2102405c4c31176182431a847905ea148400a907709ea0c743bc8e1b01ce0fac2d6824904f101fe1ac811b069e147428a8af900fe22842bf8afd101622dc46f8f6290170dec23c840d0d2218e445290bd0ef21d444058e2a95fb218c450856d001a0044409809311b6019c5fa407f95f22104579807e95f32be420988a095f3218c2b68f39116e437c3bd877d1c161cec67b8067102607147ae8f7b0bde22ba1acc3590fce2be4409895311662bf46a7884095fb3cf45c788ba80ff236c03f4af986b21f9c57c84131142235445990dd0ef2386c073833503f22edc13d88bb0b5a18d47e34af982ba0d643f38841028200dc46d8f731166452c45d490985f60afc58348db89de07423e9c3391e6916ee317834f0326133c75088af05f62c1c09085e71c061eb220ec4890e51106e3288e0b1ebd0d6e0ac8ca686b3046c46d88bb01a6035e86388b281a7064c31a840f11420dec07987d309c20d3c1a4800d002a102445280c5076202ec26685bb05f6048476086d70ea244243a183e70b6216bc20d841d15fa034c06b835906b516ee45284cd0762138445785bb083240c40b448e189d618e426a8f390345237e77f85e718f622ba46dc0f3002a0044176919d02b203c45db48c98326130c21886d981721b62453c46f1b1d223641880631189211e1a787ad1ef6048409485e7086e22ba40fc0d912111fb656c86568f4f1b743a581688d970c842238d790d91046e3f688470d9623843d3811b1e6e237a08dc11b103e1e9c6a188a711922234174834f0f5a1b5436d88db0ee6397458385e709d123263f688470236207c45382e90d9623843d386451bae135426888df0daa236a3f6c11b103e120445382e90f4e) (ReplayFast.packedGroup 6 0x22642c98893167a22122c9c005092e1f2c05a805b112a164c44e881109020d3c58385e71456001424b80b510220ba4442459390220d3c44282e91e6e226436a889305f62c1c15e82b70d2a351a24bc7cb1aee1f2c7098497016a075224bc7cb033a02d41a786b31c260cb476281c9092e0bec58382bd05560adc82e456b84c6369224bc11b0812103c24b85030ad5125e41887ff11d22344462888d06f60d5c24b456b801a004404780190276148c28a86030ad61f64412881d12f620622b5c00d002a03142b588af0eb2233446080bb00c62f9a2b5c5ef025232422b3c00d0022023c00a80c5102622943f38e011141058e17d82b7160d02d63e580b51c9e1f2c05a8e5100b61f2c05a81631dba23ba0b1c05b0f9607140b1864b0d321fdc459800d002a030c290c281017231220b1cebf016b1f2c02d8005112a001424481c702363a6c20488991b0e222c4498415081e1f844448847203102661718f5080ff38fc15f843280bf11e40948f8c80b71f2c23c800502360d3c1a8807f110a148440882e900b6017c02a84c309ea1df404c85e7016a224c24283ad086e15947a740b580fe0014442881108f20ba426184f50efa39743bd8ddf1cee04f440884ef066a39a40c587da813311e400282e9098613d43be877309da0d447808fdb0c0a056458b8f271125017e1748479069e130c3ba8df50efa048409487731cba224c2b0848521663f6a02dc889110a204434d856505d243743be8e5d0ee63d1c42d834f02c601541c7805b1e021814304889d02b20bb419c823f207a353202dc4c3102243743bd8d8d08f2058c1c7908d11261df472e87731e8e216c02a834f0bce016c71f843908ae1164176876e80b7185426190dd0ef6363423c838f211a224c02d805f0ad6159c3be8e5d1c161d1c3bc875105d21f441a484d909ae226444585e91b020ec47ca83c9016a164c04c813f1f091a6e17490dd0efa39743b98f4710b611e4311860906b622720b1d0dd0efa39743b9873b0ef6382c6ef82e908f215840b38fdb0252224c0b184d909ae2264826888a8a4314843e545b9829a16e2290c07f000a046c4428521113a1a6c173884c8d3701fc002811b110a148444e87750efa1dcc0a6847909da1a6c310861f0c0a2ecc24588890ada21365c7885a8d3701fc002811b110a148444e87750efa1dcc0a6847909da1a6c31186051766121c44985ef10991a6e2f386150eea1df43b9834f18f6224c34d884d9e722262290c7750f061c9c29083470502353c3f045218eea1dec705811d1126237444c87790ea2148400a82e710b60cd40fc824915a21fb413988891116033c7ca44dd8eea1dec70584790efa1dcc08e889311ba22646c68609141e37e4310812105ce216c6fd888906ae1fb4445411d909a10d444c407f88f2046c75f807f023a137445b88bb0982216420888a51c2642f40e2877b0fce1d1c7334859823a22dc0ce84ef19ba1fba26ecebf00fe137442c87750f061c9c41b82e920760d0242cc7750ef6382c6ef811d11fa104482688d889bb01fc08e847909ba210c2088b010976384c76281c5019e13d4568877b0f06382c360884d0ffe234443d82831de521361a78d750da5210e6bb84ef0fad1376277807f1aee13743ebc1d51c2513762778411082d047626c8dd280ff01fc6eb86271ba604744579053116d047642190531d8a35dc069d0d30eb10256314905280ff01fc2778edd09b901fe25d8ebf033a046c1a9842107822c4c202809500fe22bc45b80d3114101fe30484ef033a11e4270807f11d223143ba841906f60cc43bc876708d204f443d8e6903f20bbc5e840d3a0d6047203fc6291d1601fc2f78469227e21d204ac5230a2a180c277869911761f5c47688fd01a621140a68cf5012a07144014845917623b447e8b3d106d210e7628d77019e210a03fc07f1181210e84787fe900b17bc25447cb8f96230c4288005107e2be442c884310aa20141a7862915e63a2a421c805063218fc7848e16900b21044028ebb10b218242f384790eea1df43b988e10c4120162f385230a2a2154301850110b218a474547cb9186214423c8005107e0d3c40287cb10aa130427a877b1bbe36347058ea5109a210c4228e3f0bce33348c08858908b215426b904d1089210e42a88050ef63634752884d090a237c4214af9800a3afc41f47cb900a21443ba800d0032074446f88430f96213409d81290632320246fc8050efa1dcc72e8f4711bd2bce2f78c7b1099230e002883f1186215418c86b3031618fc26a811b08121a5c42286750b22195a461c841069e230c17d8b071b0e0af42f38805056e12041748d4714561a5442c4a2b8c123b4c36948c39082001441f88c311c30b9c46fd13f1075230e420884d167a201424487b70f2e2162433c88906ae222a359c4e706a6108426a86b2908f02ec4454829810e364a405d0dd0cfa1de2327c74b0f7a425a315c7830d8203fa1c0d0a916f9025623784f70f061c9c3bd8e0b1b1a1de43a8842b1bf21944254802d093a1264316862b0a6a193c04a8fbb07ce0e047f847e98c521cc23eec41908de3a9a3edc4c31dad1f5609085e70d951f4e2f788e68f97121426c834f1f111f2609687f68f3b20942f7883081a723b42f788fc80ff17bc4624005800a034c03f46cd898e11cc31780d78bde106a069c79d01ae)) (q (ReplayFast.packedGroup 6 0xe3c2d045858846108429f858480d72cac2da8b7b04b21acc5c54045808a03e403546b387ba331a229c619171900c620f84250062114a2dacaed04ae2dea2acc02f0842109404e8a5688a705d409d434588a2114a0cac559032a0d142da42559a6a310412a8d188d371a6c12b825b049a33f234dc69b1862092c61e469b849e0964614465784ae096c5b0464d80022a22318c4711d1118563b98e5d1e8d17f653e835715290c2e1858ad48297052c62145e594c225822dfc5ef22bd10f6191843c8b43008c396459388fe1eca2c6c4cb1ccd160e2678e708aef01dc4d5447588ea423229cc4831ff912fe25f88a6836711d40d941738a7205ca2bac6910b7d147632581f489fb02ac2c644f988020012279c5af0aed13a6176880e89bb136c2fe44b589b6168224ac2ed092902c61a580b0893f0bb4712449789961932234c0411b3511962658dfc889f0c6472144118c2615d21f6c4cd07da126c24c878521350fb626680bb0796459c3a5849d0f7a194a1f1c0bb0996377c705909b034a127409081f6871b06348d2435d840a0b7a1a4c02f20390cbe32385e4856f00bc0508aca8557096412d8c1a836f135c41a417989da12e422f81bc82c728042f78a06823727bc078c5ef13d502d62618464812717241f6405b8b92053419d80ef07da070c23384b4800b046c02d80050126063405a84ef08f21dd43bc8da901e2058c45b832b1d7e1a6447e83231ba219f47188cef019e16b43ff82ef0226003428a915b036e21ea0b1c163088a046c02d8093031a02d43ba87791b5203c43bd8ddf098613bc002800d0a2a3afc34c8179121606ac05782ef227e21f40dbc1f105ce2eaa0bccebf0eea1dec7058479117618a475388a5082222bc2f78ccc82c702d402d811b000a024c0bc9059024213bc0d8818d0eea1de46d4903f02c6074c078875512163c340678ebf118e06dc2d6838d0373103400041b7a2b621f40d1c27d1ead05f61798f1882f313bc0d8818d0eea1de46d4903f02c6074c78680cf01e21df470d877b098611e4270851d0a2a3b9c34c88bb0c1218a47e485ad07c6104c8ad844f114215fc431856d17b1058e01b81f50fcd03c60d888db006e07d440990130fcd02d602d8093031a001405a80f102fa22dc418814105d2058c71c88e882c720c4240834f05f62c1c0b18121057a179c155918b21920c740bc88fc82fb016c04980b501e20d3c0be881303460bec583816302420af415f805b099e0634002913f10c60bac6968d051ec1068e40988d3115d05f602d8093016a03c4002817d1b9221148b18b3f05d21e720bec05b099e024c05a80f1031a00141a782fb160e048415e85e7056e0aac0d48b3f0db61dcc72e84e9106e0cbc0bccc0f203503c60d8886f116502d602d8093000a0d3c07888b311de3b9c47a8b3f0bce31ec05a40f18236016c04980050362148c00a85150022361c301817701e205e445b88af0fce17bc06c8c6d0a0631e20bcc1771b0e05e424f87ff0bde2cfc773880282f305dc6c3848902f2133c7d78409119a17bc3cb8b3f000105e620480d9001a0054062817911a202ec2818c1282f3003400a80c50ffe207c468411da27e07c206dc5e70bde31ec48f40b58fa623ba049c0db016a016c08d80930fda04743e488ce823b04740c6817188f2130c6814093881a229420980bf031a06c41a78037116622840e884791b7213cc45781210125036e20a805b036202d408d8015002203c456c84090d2e04743f380d9182502d6002863f00b6046c05a84d50d2e1acc204818b01b6038c3f586570b220c6433a411d81722c0a06dc415016b016c0c6811b00b6001405a80db023a0c8c18c81b102e2074c8394171800a046c02d80b501b6047423c87ed0826130c27c877b1bbe1f1445e913f08d221b208ec47909f21dec6ef906f0fda000206dc8f50646063406d81b701b20cac3fb840d119e0c6456c80bf18a1036e3728ddf0fda06343e288ce816b3aec002c0b500b606c4002811b110a05f401b80db09ce05dc27e88110346189c08e869511390476304905481b700dc44287d103620d2444a88db031a1dd43bc877b1b52382c0b8889d06461f0c6e884dd0cfa04742068413036a160c31880dd01b616c4449888b111205142f890f71f5505c63ba877d0ee60d3c21083510a3a145427586110e5214040b8848b02f2224c4448b8f10b615fc173856d1a96322c214861e82fb001444280b500b606c408d87e102fa22540dc81e9064616b444e91330c721c4a0bec7e1110a05f440882e9155e103c444417d88420d44244818d02fa1ca444e417d81b20c8c0db86ed0d2e1f3c7d28898816b001405a8895082a016c00280b5112a06c408d8015002203c43f080d908121f840068015018a211c60940b5800a221402d81b1023602d401b88db0eea1de46d4877d0e761dec70584c3031a11e43e88349082622241bd817d05e2021482781f9113a08f4191880b023a1f0c6e886310c6613742d885652072224c06e80db0be20e440a2835c82fb222421083510a3a145442d857f05ce11a42b6889d1aa205f439440b580b613bc0d881d300b606c4002811b002a004407887e101b231ba02dc615016a001424b881100b622542c98071112604a4006801902760d3c6478409081e219a30ac005092e016c44a86970b27125c00280b51022) (ReplayFast.packedGroup 6 0x72c48f87ad13f2203c0698a5a901f1eb44fc83231016072c48f832b0d2e032405c8c5c901712244058e9b1565202e3d6851d13f11eb65418f3f15663ccc341c05d156900961878f7b0f5a009463440d387fa18247fb8aac80bb1a0c52d83211956017440789b1123e27e4069817715611a0e34180d315611a0e34189b10ffe27e434189b11016458a341c0d31562393c4fc86830a3a072c48f82831349034e069890b13f1034e19a8159101e296c6bb80d31f89203e19a8321195601744d885b9123d017602e87ef1561017665589b100ba18d446688cb070a27e466b844711e60a0c6ef8287145e3354302877701ee31a2405c2e513491ffe3ff88d5123d1ffe3ff8e8114b51ffe140833502b23f1406782e9068e1c8c89f86bd145e018405c80fc8c9f3f241748eed0f9d1636327858c8fd73e4c7ff8d828fb30a046f847d39cfa2a9a3e8c4fd06151f2e6ca807e830312240e3814d03011f2622a84570ac5128e25184a701591d6669d87591a511ef63a0867484eb1dbc13a47b3993232bc1258cbe8f3b34a48928d3a8f2f34b4625825b1a890a5e14b8dae8f0b02846dd8f030ce918c64c5898f0c6226223b7c5c3000a118a1b8c18d02820dc40d34759849a316a12ac2550eb21dbc1268c568edf34943acc25b049e30ea34dcd892185055e1da815685571a6c1558c9b04ae309234dcc9510d2307a128c69b04a11d5607780048873136421c425382a2061422b82da84a30944129825d15e1094e615825318711d3624886d68e6730cc12c825718c51ca602a8da68e2b1e143d6471383261c52384c14f16510b5e148820305ad1c1e31f83190b6d1be66ca82c68dab02e479246c7898646945bc908f03161b1a316c77d0ee61dec6c68477141e0e3c30e45818c5a160432946c7819e3e1a315c62b1ae11b0e267916484a31a6c6808d1b04a2311219fc33f23491ace17982c48d630bcc7e7465782b20cd480745b5899e3e8a2d5cb071af636da2c4cd8916b1157e24d849d0e9a0f2a2adc6011c91150e0c984cf22e63dea17bc2f7199515060f081e304e90b6616c8f7a8403080416f42e18abe0b8228ccdc30bb6143e2a185411c7d14160e38504804b046401286c71ed510860e88cea874b05340e381bc87471c7c1a14385866a3962134c331201d083e1778184830f117422f911082cb05ec003406b87463ee2013c0270cae095c2eb8b64808f012488b402780d6011c0138269049a007425884af083e116c22e845102ca1cb46d68b21177e152c3848bbd03e2158c0048033214a2b6c1c28261071e0c4451484290d610596035872d03da01ac0238269049a0074211841f08b61174384856304560594301865f179505960358047177e2e9c30c8bc880d7011c134824d003a116c22e82bb055a096c03587091b960592035c06b17ad059615682bb0962116c22e845f08a2161c2a5870903e2158c004803304c642940c282610632070c2d5840d039a175c28c406b97ba18645d84047804e175402382a105760ab45b5825b08a2117c0c28713083e2c8c5708bd317462f745d88025085205947bb897f0d8608bc0c38b74808f17543964027808e083c12d80270cae2f0c1568bb0804f09fc02382110412083c103824d003a107c0358027163216d45a88acd0daa0a741588b4f16c60e9429f8587083e2d6c35986f90852192c48f826b881a16aa035d0cb00d5011e1358207163610840f38dad16e2011c5b982a10e0e2db2210c58904d7093400e850f04d6157432b81e3084610842ad46b3878a17545b0426b8e52143c135875504ae195c5ae822716a21acc1588b4f16c604647b5870d0e661dbc5ad85490eb11dbe2b681728eb3107c01a83a306e91d563aa821d04362b7a3aacacd04522d72394c6d50a1f093400e850f0e120984394872d84b62f0a394c45d08be2b3a389c41f07421e82384c1e3084610842c3854b0a51143e2ae850f044a08a45d682ad177d143e2ae850f15be089c035450f8a1e081c5a9426b849a007413582070e122b241128b1f055a2c82384c1e308421094019804f00363d6c2a5825b1645156e2c38f1284d3156c134826b84ae2c62134c24d003a09ac13445b5841216d2376c2131ee109a62ad824d003a09a4132858984ae2d12134c55b049a007413481e30b12095c5ae85850cad162636a829d0562162412b8b048b13095c5a7870916c5156e37682ad056a0a7c126801d03c616242ad826b04ca2e845e48b21177e2c343848b708ddb093400e81e30b12156c3768b1f175a2e9c15082bb04d609945cf8bb516162dbc384c11904263dc43848f6a8ab7108c210855b0a8a14a2376c2e3049a09a400e46d584ae2d52134c45d08be099413482de8d670a8414e8b50804f009c0128b188d630aa41508bc88b6b084c5ae445388ba117c16e406b95ae0ab456d404796e22ddc15d8b44803b01ac5a4801d16d6011a034c03304663c1a023c06b16922e0c15d8b8d17120ab430c8b80803b01ac5a48b83003a0ab45c0401d803a2e240358b4917060aec229401d95a601ac5a48b8305c60ae458e816508a2117c0c28b7b044a107c2da8aed003a08bc4bf82bb171a10a46d68b86803b2da4023801d16f603ec112816500d21ac45bd8225170601ac5a482a1030e2dfa2dac06b16920b8c5c1845d08be2bbc11782a105b916162ad85848b43))))) (q (q (q (q (ReplayFast.packedGroup 6 0x208c00f913f12fd007e14080b9099e0b9c6be871d0e3e1c8c70d8ddf1c161af47e491a5034a39c436980fd0b6216bc0c781910b2e17a400f80591f0917b622180a30b062b8c48f8ec5019e17b2327c5030bb517b617485b99afa02e414087230d7a04022c1c4430b06270443389be8b07110c2c18a6b1d022b122c1c44305d2028c46a891f0b0629b42678d7d1e421ffa2c1c8d5123e3a04447889100af0ba42408a2b0bda17a430484cf1afa02e4140871f0e42193c6ef8e0b0ee639740d581a51ce22f3c0c78191024e16542aa8056888b18fc2fb8291063210443de44438146452c54b8445133a235448f844321c63b1454580cf0b063b7454a458395f6120445688a9099e18a489f8a210172018413f80fd0d6e1ae435d8e1b1bbe382c72e8fc9234a0694328816d0b5e16c40c78191024e17a42f681431f09110e52584430d2e235448f833502b222bc455899d0172160c17182eb144217dc0fc87b905be115c3098e9b08121d046638c5b18920a84399458391aa247c05c899d081e29e403186970812032441a8c4f17ce0bb47b44443952a18d40c98442888b2a5c4ce89eb20fa292c0a08609081e336453c4443972a02d6204805c8147110c05180b5088a1dd43bd8ddf01a60cd47fd818b0f8914ee7e4907f0b0511164de8ee110d5110e0518a93098613dc3bd8ddf01a6056419a8e69033a0edc52540b59926028e0e880a3016a110c222853b101e280229dc51d006e247c29d89bf0b72270229dc1410a76130c823919710d914ee6838ac2816b110c05a881d12dd02d601b80b5123d11164c7853b14d102d605a90f91379110e4ce8a93103e1a4c52540a3888a110c2e081d120363af4329896f1402028c069465390c626fc87c8a6a888b110c48f899d152627ac06988591ad9110e43481d1006e25bc50080d31d7e028e50084310f061c9c3bd8e0b1bbe1de426184df05d227744129083068e3af48bf8a030c4e194c1e18743088a110c59880a31bba0bb411489ce81bf0bbc06f4889831a0c7c144487d83f20bc4042823c90f7090c0d0487587e20172436d13f147921ae5348e81158521a684389ea90cf263c1908b2d0f8e1eb66ef87110f59218e0d881cd0a39216e30682da90b334fc3bd484d80ba211e05d90ba8a37366428d8528908b06345ca4837831a364241ac05d123e02ec0318c27206a2fda412c18d0326277227ec0bb1bc505e627e81789033382c6ef904c883b107421847939d2a12443e386d70f6a1c44012471582421c522f1c293076907067c783b50381153605c8bfa81a7034c3c9805c88d30bbc23482cb0a9a178a3c9c4c30eea1dec6ef8818816b064c261831f0f260d0c41281ab01ee02d2412c6d71bbe36a43bd8bee903f27ac79e8a969033103440c481d940a3a044f54819923e1ffe0c991a48db31b648ca47ad9c1600923c4c0cf0f11034e3ff80d30f5a2e3c50981a314951eb606987ff00ba05442618a6d14961eb44ee840d123e13dc3bd87831bbe1c9c36347ad9496130c0c683231c421dd43bc83f314c621ac3d647ff81a61ffc02e881921c60014762819d065605442778ebf023e44fc17782911dba369434c868f1cd640bc208827104c6195c306859f0bb60c5c09984051e3e12942598185005e0f8240cc9eb101f44fc0d189ce877b03040d0c32b023e0a4475b40c181820ef40d080e11cad169617981eb101d167e2cf85a4901f020411c480b893646923ffc05d09861dd43bd8ddf071a1eb6206891e89bb18fc195829106321044186824509b910f60e98cea81a70174069843d0a761dd43bd8ddf098613bc19a8ffb031610343d6453b94961dd43bc8da909de07444ee91970282063428e803714da29ac48f8639207e26a221ec0d309de10f477084ef03a23afc218869305221e0c39384ef0d3233441958cef1be20cf466f8ceb055a0abc1588c9f190633d429d802b0e161abc377827d03ad10f62778ee101a613bc02e81d108791a4e218877d1cba27ac0a08037123e2d348a0443d89b6130c2d38ebb1bde179c218877b0efa377c3b98693087a063401b87ada34a247a21ec43d14091a4e218877d0ee611ec54b8afb20951a0e89f89ce81a713bc4c780d3137e3b844ce84ef03a214744b740d389de3b844ce84ef03a225bc2dc89c1203616b42e4803701a6247a2dcc32b06460c64670443d8c123c020f4c0b90349034e4b781e9136d0176541805d14b616e455a80d31c3a2ac202eca83087a27e42dc8ab51dba01722dcc5b913f2203c54145b981a62ac454183390d0626c40a682ef233a16e45178e0d123d1a0e0ae8c9301a7034c34a868280af3e1402b81430ac11a0e54186930d062aca069c0d30c2f105448f40d381a627e430b81c7150626c43ff904f1569185e2078a9f01e6185c4d8806317ee40d405c8c268f533f847c8461781a61eb44fc449381b20504272847f00c60dec3d486170925034e0698a828d271a4c55a880b15051a4e31c8693150610f46e389f8887b034c558880f156a130c21e8f3d14b60c8c89f8e11145d203e0698ab10c223af4559919522fe3a6419b86270fe6296a069c0d322962ad202ec05d1565034e68380d29017203c48f880b103226c2405c1cb10152066407891f1a0e23544fc480f903227e4140880e90331eb44d88e811dba296a407cc4701a726c402e8ab31016) (ReplayFast.packedGroup 6 0xd9c1fe884c83ff04c407189c703fe25cc13d82e711f509ee19186091ae601bc1a081210e421bac6db41ff826220c441681fe8263038c267859b061e0ba4240827b039a0d94314888f1d0228ac802883f107a179c18e8b071b6e0d540988139215a173c13789da8b9f20f441f84d10906229c72389d9072a27241768f750f720a54231436585d20d940c9862f21f23bac460871f11860d042b2831d0b9e215c2688483114e1f544fb839513aa0bb40fc823d0f72042c14a88d886cb0ba426884831136278c0c6814110e21b0c09082fb1b6e156c2fc876f06ca222c3264365863a227444d84d1090606dc1b28a59072a0a3c1768f750f720a4c856427b89020ba42678483039209d43148e81145640142f3831d160e36dc1a78131027205642f187df0cae0ed42e3882304061b5c70d8fc90b5a09ea2f1c2e911990f8e2d6864e84eb0ba41f181590b1a064c31782750b9f2e5432642759dd21c3c317819305d20d0418e84d10906229c3ea87d9100225441ca893105da3f640fc87b90c1a424c13a458d9afa25021f1c2e90e3e1c8477587731cba25041f180010b1a179c6db8e47024216d68508a588b1b0ba42da8fdb024239f40df8a58861f166c071858d061e223c44c896a861f01b44ca897505c2064c3178ee9103e36a438782e305ce396c81c82ff061e2614067813d04820a1c1bb81f90f7208ee30682770b9e08ea2c6c59b03921d84314889912060ff44c685e30b1a262a2f1c899066a05644068811090606dc45385e31b6e04c432b83b50b8e12dc1018fd111b31dbc13d45e3914e120c0db862911320cd440688110bf21dbc44882e305ce25dc7ba85e30f711d86071859b0392265448883fd13761d84433c40900011d8605d88668b3722f4281806c82ab1dbc3b0859a81830cac3078291090606dc45380c102aa10446cc8e910777366423183ba9117166444548d38aca193e2c8864e917b0cc41fe8005117923460ce84d10906139c20f829102b20cb430781890c8f191c7484871831a133c1a08ddb0e3e1c8421f844d1bbe1dcc4388620919f44fc4c248cd8c5222466be80b91121232e24e91a4918f26b44e342e1932a0c7c4ba40978902063486483230bce33e404b41898312184c17040e3881e120c20484d101c604dc508820e81c71a54036869507fa001407185c106761502107c151041d2316774831f0746150c6d480f71b89226644c8b2c903f3bac18f881e91871dcc8448ed90c3d23063dd86db1dc922f630781fe915b44fc4e6460f8d1e224c55240e3867617043078fc301c522a67d38834854b0a8c1528db6914f18048c248999c363ba2449c2af112506de09c81b691270ac46db486790ce150a049c611012517ee26884830bfe2f346c581390262145c2fd84b70cad2246436871e83ff3b1407680eb033a0cd40ac84d1083e139c1488ec70bf218040ff488f899e06341918b3f0c52179c6db81211b9d2236143860506ed222e26780bf20a21f12438c5e719f206a21d1c31f1dd60e8a436c4cf1bbe382c81681f68af7156c29444a3826e121c08f81511eba0bbc1de81a1030a15ec4148a110486043c2514523866a039c7ba8e6120190d4e28a852306a51c4e325831a83ff10440c4415b82b607fc16e451b899e1c4a0c4cd99031214a20f0c29117a20cac0f0851a90d7247c34e80d28b371dbc2cd457b821642b409a818484df166405f8b95212e126c8a1423b84761dbc137857a90d304d40db48678bce19e2432d13b034921666ef8e0b1bca426a426cab915562afc26680bb00c611fc3bf4835833a0cc441a484b9d6631f434e88490ef6048424e83551c1642cc3284849817635bc75948359686403a3facd990fe9208e253818b10c9208617e8711103f1c7c1a0433384fa2064199481d86ce10da3eac1bf0faa391a139c1e103c609ca2c1c4c90b050296244814d038e0bbc19a8fe916be1a3c077800501490e161778384901f0b0c3da44e185220cac8bc81a08587138480b42c185820b0a3e9c31920e51ef6102827486c30d848a846ad817616221a9c76f06a61ab400247339a9e25922c4c58903491aee13e8a408d633d240308a2c8d270634191854c8d1b0534345c33505b60b7c14982030b8d194e191909485833c1416044ab899212ac7ce81b28bdb03bc81545e991aa282a2dec18b0b630cd47fd459783c2077c11c42e5831a44fc52182e50351160e6f58b5888d7422c21742e58db60b94438444395c6282a21dc47114bd05f622b846b02f90e966769082867310ec17f41bb9aae0cf46a3419182661ac20c7c611067216f2071c68d0d1611ac79840a3894e06ea02cc505094e0e9202bc3190bee453c3a08d7e803f028c8a5801f0886028c02c891f00ae25bc1fe80e3136d015e00f8059039a028c02b891f0d2e1024426405780b2007c2218057140a218c56240578886007c02c891f0502311c424884b00ae280a02cc4150145007e22180a3003e01644e0818f1dba263a0c7c4150b76247a02cc44305d2028c00f8415123e103c59b805905020d1c39087731cba063c2f3904b1fb61f4a0c7c6971819016622180a3082a247c207818f154e018c3ec80b9050201620c7c44305d2028c20a891f081e3a04529806301720a041a380598e461af4081401f8146160c571891f0bda27048718ec5136e033c4df84431042)) (q (ReplayFast.packedGroup 6 0xb921a9c0df027e0d4a170c0df027e3724221896681bf04fc2da80df070e0b840bb818d0bde13248a589410c5e0c7c1d142e1870e037c17085b48a6b06342f7831f11ca146c47187b5050e0b8c6d4875705b50b868a5818d0bde06c459e84c9132a0b8431783a391ca36c42a1858d0f690e1e06f85b50bde04fc239838702ee3724177913f05220544195893105b60b9c13e860505050e1e06f818d09ca16d46e48b3d106644fc4c282e704fa0ccc29a40dfa29616d42f7813f0bc60e1c0a883a30816072c4a980df000227541738b9705de16022f1c5b5167a04fc48888d50bc5037e0e584890b6a0ffc00280df0bf71efc3b1918681bf17bc8c6889b01bd0e8e24489251282071c89887aa870f16d459e85ef027e0e8c2448e4f02a2249420581cb070e0bbc00082e7172e160674989f6874704fc2da891115c6178a09fc281229617ec2c0813f031a16d42648a73063e222459280bb01b20e8c00045fb9b9204fc2c0818d0b6a132489f8a4305ce45c48d24581a2960a042da813f031a03cc431848902a2219c23985ef1bda048426488590e3e1ae41a382e30e52061229ac5ef05ce17ec23985ef1bda04ac2648419068e0a0c38e871f0c16181c6c68e0b085620142c085351fe117ee173856d22fa0d1a2fcc055041d113609482e9028504fe8a5813e828737cc2268ff4827f04fc0a18a0b11fa23e41c24377824201540c04143827e16d42f7814306ee11cc2f7814302a20bbc148832b227e0b6c4ea82810c0a0b9c141cee30c41050e20480010176150c727889b113a0e1209fc5b50bc616d40a1813f0bde2cf41b28994828716d476280cf050604fe47b89c701630a041748129099211cc77b8347089a04fc0a1871f0e423fd46ef8d8d1cba3c8c2f881a508ea059c1c780b0850713242f78b3d0bf21ae405c81010506233a2fccddf1c16232c32845e392ea2cf450545b580e2185c8a585b5031a01c456284cf0bc629b418f854c8bc7133c89f8a3d05ce300a2dad14b00e2007c47588ed070a28121c3cb9113a9028e051850486a737244b3435180e21a5c7978ebb1409025e2da899480e3025c21a8070869b36d413ac14d066a0702071cff905f503061c385c680e3025c0388697081e10242fd863a812f03047ae82750182430404b80e3082a1a54487893f1d02259a13ac0c11eba105413a80c10a3a430404b80e305ae24547408695124909d620a80c12182025c071848309a210248a585d9081e09d41a6434986a20d4a082c105069111d6264847489e7121c43441fb8b2e07ea06ec0dd09e5132e26590508b9f0cdc37e45b785e624aa274caa50b6d118e1c586f2805700ac3c74447864a111a1b9c4cf07190d364818935072a249c3e590f284eb226413a8910812f03047ae80c11c26038c04b82e9082a0b5e487851d11fd025e20a80c11c26025c0608e1301c6147447f84d10906103c48c8395227e244a04bc0e30182430420a86951246243c04b896684f72fa459980f9197508ee5398dd91415062676a82b11969039605080e481c7030420480f3017203241408c1e818313440608d87082a071c071860903123b542f386010bf209ec3fd8923031a0c8c11d893f11c618d43bb844705ce033c388892f08c60bfc0fc834c84f7030409b82fb09a23b54300818901c6120c16b823b04f60b9c10787b109d22c541b98281064606344dc8b2501b20fcc53244e9831a182450b84911fee1b5c51b909b07e628ca13dc2d704f6038a16bc0c10312038c0e3823b0b7627820c4c0e30c1203040e3841509a2133c314888f1132062448a8ed50bce37dc369831d0f761dcc44882e713922c54274847d13b1062626780e30c1203046c384d11daa179c6fb831d09a23b542fc8601026e120c273841f02a20bbc148860f041e36940c487b1009e36ca071c0c1038e105407184d109060b5c4b38a0b031a3b5409b85e705f608ec539831f041e1ec447182e714862c547cc8aa101b20e8e1f98abe85af03040e3841501c6134411d8ed50bce0b5c4a08925032618bc774831f0a860e8c2c6c70f049a0bfa16bc0e30182361c20a81c7047604dc2688ed50bce18042fc82d705ce133c241858d031a231450c820f0502226c231831b01721534620831d06923dd22c6c4d11daa179c1bbc9e306cb02e42a142d785ae0d9440f889b08c6163438f87211c161dcc25488d30c3d0d964f1862f11210b5e4a0881f124908ee0608d8703ff134424181511daa04dc17786010bf2083c3d8813185220cac16b841103c2183c6d940c1826203040ff836500da08ec17480971d02278211dc609132625cc0c986351d3e0c847b9844719461ddc17182e7027a1c4414380cf13060bfc1bb87b903f2090411d436583fe182406081310392166c740893f05020d922cdc9930b76243a0ffc0c10262038c4e38a7303fe43e450541ff8262038c0e48967018229cc0c989c705d20a041a3871f0e42377c0ff909b0c9907fe4b382e91cba07fc52182ed06360a04696430f837e0af472341ff89a2120c1ca882720e9030609881ff05d20c3c3048097117a073442a913f0182274c4fd80bf04fa0d1c38f87211bbe1dcc3d7436585d20d1c38f87211bbe32e2187c1ff05d204c407188fd061e0734505818d227e030452189b30c990c3e09880e30392259c47e81ff11a218044538b0706aa) (ReplayFast.packedGroup 6 0x4fe03880b10eea1de404b813f11fe19f46e881a30b5a033c8ad8900827f0bd43ba87830e4e1dec6ef84c3050246941a3818d06a502c604b8029121a25c405c8281031a0c8c1448b79091e051a04bc029012e130c3ba87250ef6377c05889030b7a4692058c0290fad025e01481d5121a0a045c28e13132101c601481d5012e04fc26187750ef6377c0f4807112223af416b407181623af403887ff12d507a609f87750ef6377c2618097005207540f48ebf071a25d20f4c9111d760b5a09fc097005227144b886111d7201c204bc02903aa025c26187750ef6377c09f87f1122104fe01481d51c261fc4058c7ff1329025e0ea8e13138a243479c828112b901c601481b103a214744e189c70eea3afc8bf83370c22264c31387f2805310540148071027e247c26480b1012e06340b3840f08120ff449a8d11126e24e41ab919b0355059e191818d05c100a60148319012e02c4191832b1d9104fe0388409027e051626484cd00b904fe04b8693016102d605a8b84816300a47168071027e247c26484730162025c0c68941081e1e644a8891107fa1024244895b12aa160c1ab8121041e0154662877e827f00a471680b1012e0634038840f07fa1024000909b025a1b5c36d8abd14ce2a8c39b8da90e7611cc3cc8357087640e44dd8121089612247cf820e816300a409f82e701623dfc89f8930827f00a403881450162247c7bf8697081e102418c82ef21a2254431b8954816300a405c813e812f025c0588167081210541fe807103d21064264823b09c6247448d8915076208d211dc0c900521a5c29041e9923e27744128ca100b9059e04b80b10052102420a813f017202fc48d40b180523cfc0584147a13e1c72058c41503d2103c038801f099202c40c98e810642153448340b18052103c34b8071003e059c0a385e7181a24d444380b082cf00a42078697131232a40b34235832644520f4c071003e13240f481930c6a2cb41908b8505161f1a0f4c0290d2e1054038801f081207a409482e9028e179c60680c91a22316c60c82af189d07a6038801f099211cc0b389031316399405d83fd131a0dec1d8877f1b061d143a4874f0ea21cec3af87271f7645348c84167805219b409f40df9f7200fc0c04097882a00a4716809701be249440088030709037e04b80df02cd072e58887551cb1059e03880290396132434b840f08123cbc00089e313ee0ff405d835713fe1e9c841409781be01c400f8097128224440948193081e25442c1840912a9025e06f828100e2007c264840f012e064c3ff86db0dba39743a581e902520ba40b3833f0d62015418e82ed093e32120f4c40f00e21024000844102d20ff44dd409780e2007c4ca812905d207a471a809683973cfc50241478992113206fc0291efe051472780df0052249405c83190c7e135434b840f0812303433a89f70002179c1e741458052372434b83191dba32a466281cd11ad04fe18c8697195242da06fc02900e20d4400f402980e2037c014818d1bd20c8c09f8177003e132411a814505c2264a0a2c0df005237a409f8177064601c400f8235105620bc264818d0c1244fc4c18f411c66194c14482e7028a051c09580b31b3e368470786a70bd617c42b486330ed904fe06f8029064637a40c6813f0992072c11d893f05c318d42238b850517377c38883388477037c0148de903960c8c09f8235121e0bbc3fe87f90992063417a832b052244fc497827d1c66194c14482e7028a051c09580b31b3e34f435185eb0d4a0a2a0e5c0df00520c8c09f84c9028706342a640b58c1202d4223413f81be00a46f4818d0c1201c448f813f05ce28ec89f8a6b088e3fdc6ef8abb213621d209fc0df00520c8c3048b0f0d2502d63bb8ddf01ee420a014c0df0c1201c405a8029091204fc501847302a20bbc0a1840b0396254c4fd8de71d26274c09089f505ce08ea0a1c0b5027e01c450184c901be248c0a189e103260e8a0a1c0b5027e248c0388a0308e6037c3048281227e274c17383470e421dcc311856d081e27d209fc0a5005302d4014813f082a248a09fc029016a25cc42980710162007a014c8d5016a037c01482e705d2260c89f859a805301c400f80b501be00a433d88c71d02225c058893e80533b1487180cf00e2007c2648473016a037c304913f0b72243c3fc892f12b204a40a1827d0bd617c41a3871d0e3e1c8470d8ddf1b1a1dcc72e90891df206942168f470ad20fac01480bf0b5e3fc205ac41505c2122406f84cf014a054405a82e30666110c2f78dff070e1b4c190833d02421efc48a81850d7e015409f4443899e01c448f89dd104a0e8e190854c8667037c17080a5016a0b9c17181510912133c03886830bde37fc1c386d3067a04843df81850d7e015489f813f122502d603887b71d3e277489f89cf066602d21c3c4730bde11aa170c0df00e2007c3db8b3d1bfe0c841a988d505c10d4e17382e592d244fc4b542e181be01c400f85ef0da61efc3b186bf099e1edc6ff833d06422cf4204807105c2103c31842e185ce3b1489f80cf12023bcc4be423b8ada2d9c5ac413f8172040a06fc13f01be08ec172914b070d08ee17281b105c2037c1a982e9229608ea1a9c0df2296271a172d14b01be04fc2f4896685c30b94170817706a50e1e0bb896685cb372417080df0b6a132423989c70252))) (q (q (ReplayFast.packedGroup 6 0x5f409082bf0b0612d452e428b810a44bc0f682f303f208f42cb81510d0208e42fb802911ce29a416c81670ae61d040be84bb0c7a42aa13ac07100de058c042912f05420ae40be8cd4847337a40148a6f04722b020b1c071004a03f401a802903a602d47ae8163127a247c11cc4c902cd058e191818d0052153414084c919ae29a205ad13f00df009407e80710052058c21a806f05ce28e426480b502ce285205ac035004a03f4038816300de0b9c01484351472132405a887710f23c5205ac3230052074c49680b50fa62852037c071004a03f40b18323031a182401a80291d3e0d046b9806f11c61c8409e843f0242179c3b982ef0472074c4148e6f035d08e61778de719a6122c18c81ae82c70c8c6f4867b005228fc34c82e705de3a7c6a4832b14dd03f6012803500e200a407e816313be064c31a8b2d06421f1c6ef871105fa0a1c11c8275140e10d450084c919aa3a5c0be427581fa00a401a816313be009431a832103262cb43e3871105fa0a1c0388609099e32dc6fb8a010bce04dc38986b2847300a401a816313be00941908b2d0f9e1c9c5bc892082c744fc07ec029006a2144427802500e2274417382ef02c628043db8a0704723c5407e423985ce00a449081d32351058e014803513a20b9c428884f004a01c47ae81d31d3e128c4ef40fd9d3e277a012c0251d7a058c01280fd00e200a44b28275010a0bc40fc823d0472151401488f511e206340a885730afa18f4554828b15860b640be8121057e0ae42c184b500010b662b985f70e8207e416e82a105521764338428b884e456213ac02912ca00a435d802914820b9c47a88f1031a05441a3871f1bbe10d45618473099206a409082ef1e2a20a488386e31551058e012803500523af4504414383da15e42a9402580e200a40b1818d004a2b1c7738b8f066e45fc5378a3f1baa189c18f82e7050e2082012c02902c601c4177815102863b9c5c783370c2245fc4d782df0c4e190410280b1004a09d4145831f0a6a0d041738a38851709f450a427586860d1c18f82e71429009626780290e3e382c8348a69063e00920a1c029006a03f40b1814300e20bbc0a88275227e07e4042823d220e29c41728565158617bc366888d0a3509d613a80290d7509d6014816300e209d41738a41227e441c1458a7084eb00a434c82ef1a5d058e03882ef02a203f401a8029109e28244908a071dce2e3c19b861122fe277c4e882df0c820b9c10280b11402058c3d582d9024215b413a42e5863e01c42138681027a38243d686e485170d0c012c71d0e3e1c3c6ef8e0b004909d641489f2804b239401241af94aa3d1450a414383a614744b140fd84ea3af413a802900e2456426480fd035e441c0a14275806a00a407981d3035e147407e8071158e29bc18f82ef171e0cdc7d68a3e835f00d401480f303a601c450482ef171e46ac4e840fd806a00a407981d300e2047c0a882ef05223b9c19580fd17c20b6c47a863f0632307427440fd9d7e282428e8ac6806b01c414580fd09861c9401a82e5035e0b9401a84c30e4a353c0d18926835f353c3f0824a81b70bcc19a824b0d1e0d2201acedd05ca2fc43ba877b1c16130c01a913f02e900d608f85ed000a2fc40a68629199a036c83485e7123e121c09b8ed5094a20d401a820e82eb068c49740fd851619ec03880291a9e03f41738175035e092c3fb85bb1129092e0a683351fb2115c0c882ef0d1e0b5c13a41af805224b42dd8a1482eb0cd4177868f1a9e00a42f6902b1dba0a4489f80050d3240bc4968175041e02e41408105189103f619a82ef0d1e0b5c33d814d0052092c0d7817501fa0bfc7ec41af80523a7c44a40fd805219ec177824b05c210d419a868f1a9e05d401486091d3e285449e81af14d209f46be84730e421c8c3b986bd0c4603f42b68a5485c31a644ab424b866a0bbc34782d70bda40ac76e82911b4a001434c902f04c60ed40ba820f1a5e347c019802f04960934616427582ea09d216bc12f052602da07acc0101ea31ca145c07105160b840d182e5029a0cd46a782ef0d1e200c49887b902ea0b5c7ec42ff88ae2c9a172c7750f061c9c3bd8ddf029a1b1a145c07105160b8679c833b05de1a3c02d8005029a1844345800902ea063c1028dd5052a3b9c8bf831b0162393478181ef223e2522145c0290e6600a447a88f1029a0a0419a82ef05163b748ac8a7109921ffc6ef871f02ea3d545208fd90f720b5e22b8293164d09d666785c682eb0bbc19a814d026604bc3468275076a171c23381750cdd03f60a687091b260154041878901f90a2e14080290d320a2c18d8d3a85170bbc89f8c8914810a260ce826884770d242e34235805a0d8a0f4c6191a65051e26b8ed4827f0a1c17c40b18c8612942808487026e15ea038c02900e202c40e8813f006e25c426181a30e4a0b9209fc02901620744038813f006e25d40d189690c22173c03880290162074401b8ebf12e904fe01480b103a201c401b8970816301c4014813f01ce02c40a384c303461c944bb85b1066a40346568f74828f02c403880e7027e00a44c881930c6a2cb419087c70e220bfc1208335201a3d0c4c0413f80e200a409f81a30b6212dc0cd917f1aee148c4c2413f99262712058cd7700e1025e31c917680e301c404b80b109861dd43bd8ddf027e1c94481838d12d5) (ReplayFast.packedGroup 6 0x63424082e9006e376c191910712ca02e414083711dee007c09084d9063217fc6f78fdf184101c60128029000205740d8886e804b009475e8025005200040ae807103a20ba405684c30eea1dec3c18ddf1c161c9c1a3917f1d7e189c18d8cd305da068c4e483a513a502b601280290002057403881d105d23afc18d813e804b02b40d187750f061c9c261810b005200040ae807103a20ba46b48347063a009407e82ed0f72337c59782a10cce325c12c8cda804b02b400082e91ad20c740d187750ef6377c085802500e20c6477d818b1e961f142d388ac815b042c014800102ba01c40e882e9015a0c6409fccd305da45d44e8410b805200040ae807103a20ba434c8cdf19d60ac4157831b053a0ab467a8c8305ea334464f89b50d5e1bbc7b2827d199101c6000815d0052324c03887750f061c9c3be87730ef6377c014800102ba16c40c58ee105d2042c6be81a30f8a08e474081b91261042e0ae85b103360cd40ac8ee105da148c7ec868f03aa18141a481c1179e07ac2504071805200040ae8c93000201c4740802902ba3b842d8819b02161aec140813e821700a4000815d05d23b840388e81021616c40cd818b068e1c7c3908ddf0ee639743e28f59156e007c2ff8e4715523d1c0b18a4082170c6c170869905da1aec69d4071805200040ae8ee114e21824014800102ba3b842d8819b03161204174810b068e0a0c38f85e71bbe059c038410b850209f40854167805200040ae8ee10b62066c0c5848105d20d1c38f87211bbe1dcc3e28a5d1c8e06bc0b1c2ed0a46075465e41538c260802056c001005202b209fc52312c9042e50a8523127902b65048e8113bd01c678e801e80870824687403582a606647344025800205742f385ff00be007a000c00100e200943ba80ad006a04fc0c9877b1bbe130c84180af1c76048475e82ef02a20cdc30882df040a375414a8293050e2e6c3bc870f063645fc313864301620c0423482410b8213e413c8b2f0a52042c85681ef008504fe0008071171e000405680250eea1dec70584c300e2068c75e82ef02a20cdc30882df040a375414a8b9b142e45fc31380b120d2284a09ec56d234101be2528ed4806b00040388b8f004a04f401a802903a60004863806f0a3a3af40ba413d800201c45c78025034604f40c680ad004a1dd43bd8ddf09864694493413d815a00d448a89c91c1a0092000c0250eea1e0c393877b1bbe1de438784c300e2058c0b38001063e420c71d8343024204fc0be813c827f00943ba877902ce00043bd8ddf098638ec09087830e4e0c7c1a1908300e2058c179870f006a00a40e98ba9027b093409f8cd4800301c40b1802502ce06343ba87791b52000419181b5027a06ec0568bd5019e19f42d6895f03f209dc3e186270c121df43b9847910fa159430e85e71fa2021489781ed03f2169443e84f90ae614a41238253025e125429b84670aed094e0fc85a5010a0bcc0be900719aa15dc7c141bb815a00940b387750ef2000433e85ad06462f54067816303f200d401481d304ee36ac4af81bb00e218940c687c30c4e0bcc3bd8ddf098641640d581211a22379c5d4817f0fda136c66a8077068a0a4c054801a837702b401486991ca50006012877502ce0634056877b1bbe130c3e291a5000210344a0416780e2058c05680250eea1df43b984c3006a059c304872503760544042868113ba20fc41e82f308f221f489785650afa15cc2bc861d13b2179c2f789e105b218f40be812105723eac25a89da837701c40a882f3015a00943ba87830e4e1dec6ef80350052074c48a8b7901720c740d288071fb1059e0b180ad004a1dd43c187270ef6377c3bc870f098600d403889e3210638ec3ff8151024224940be8fd919aa0c741438343049a0be20b1c0ad004a1dd43c187270ef6377c2618163031a059c173828f16f21f140dd87250473202449341bb9262103451a416782c602b401287750f061c9c0d1828f0681058e0568025098600d40d180fd93aa1c944e440ada27e059c0c6807105de05440b1831d05220b6c3478be1023e00943ba877b1bbe130c01a802920b206ac07e8121015e074c129810b00fa13e46d9801b09c2090c25980ac82cf058c18e80250eea1dec6ef84c3006a01c411c82e70376274c77d8167031646920ddc03504720b9c41d81631d7e06ec03882ef02a20c7414882db0c1a104434780250eea1dec7058ddf199a41342f785e7115a273c1dd836b18f508e603882ef02a2058c18e829105b6181475f80250eea1df43b984790c4618842b285e704720c647548d7f0b4632ca11cc1bb004a1dd43bd8e0b0ef2386c01a80290d3214ec0d189d280df009401a806e8377009401a81a313a9058e89f8071004a1dd43c187270ef6377c261803502c60c640d18b7906820d0c1718167031a41640d5812104b60a4419582c50376197c6aa4167907620e478a891282c700943ba87830e4e1dec6ef87791b52130c01a807100520d041a182e70502059c0c68dc502c606ac067824d09f23afc195869904e621ec695416785ce274c75f87ef13a9058e0e9851d125d03f6012807123122ea205ac2f1090e0d84756406f8346244a012c0710052009407e818d00de058c04280b502a21a0411c8275051613240b38895010a44bc0f682f303f208f42cb81510ae615f416c863d14aa)) (q (ReplayFast.packedGroup 6 0x5da0a1c189003e08040b186970312268445b81428403058c34b818913421a5454e836106b906260b18697031222d445b8384831310240c441318c8e04c20c4c1630d2e0dc209fc2a509a2120c09f87b1061e001c047804f05da3f520b1c1630d2a062438980d7082a10240d640d7899e007c23985ef06a20d4c36981290f7e1d8c06b842b13320d5c207899681af0f0400f85ef08e6133c0d8835301ae00a4369812902561ed43df86df0ec610ac29883f313362b8c48280b9040206aa0d6c4d10506120c09f87b1081e17640d641898d2a0624727912303fe22ac457838483ff071c24485fb067d059e7d288190f8d058e34a84150c9604fc0b1815d02ce27c41af801f090613443d88409081e176414181ad8a72001c1578e9c82cf12040ae84cf00aa06340a08ea120f2007c090848309a20bec2ad8409214d058e0b1891712da27c40b3813705f60d54137416782c627c44b68489074a0eec1a941638e26058c4d188bb02ce07fc54b41678912059c0d683bb8242140c6f341638c521c4c0c68b95077610240b188a503fd0eee0c6864b081205f412985ef038109be05c8629099e04fc02a886d0e7209bc4f383f3061e27a41c6837b08fa0e4a1d5c35b144905e652389e702f22a221d4c94306e627920c4c14d038e13440c443a5800227aa1d1c00112650e7e0008916871b00044f243878002250a197c9e720fa291a183c03712d90c0e0c689d684a3272c8858a0c830f18d434441798e9a1ffa0b1c96d1332063444541579f1e055a0a9c3351fb104fe00086950d2e04fc2048153153a2a242678181134605e400f8415129e02ec0b1888b034a1274090913d04dd05e634b869506762a720a9c13f0302061c204813f00020cbc20a84d10506054c0ce80c90a060ff42eb825106060c1c0bc4363882a241405d84cf0c520e1a197c629003e0d4c19f840f02521efc4cc89970ec616fa0c3c409027e06040c3801f082a134414180c90a06175c155418788121a5c0008a87134202fc094869702ef16242078a7c82a71a5c18d414382b213240948481116a134c273831b033a0cb45718291129a02e40d286db1cba1d7c83a842f08ea28942f3835505da054c0c3832f0fea167c0a1413f80021a5434b8409027e0d8c54e89f1151206340bb894f025a426c54886db0ebe0e344458a96871b17bc8af83f714fd0d8e09f838d09120d8a1c6c3710912083c090835304a50dc64f78a8702ee253409683fd151d04fe09f8a9d13e2268c544818d0676222c00f413f86ba18a41b8813f13ce133c05f838784de058c432413f86ba0dc426882830c52133c0c68b95133212048978a1d05d604fc09088be86e318a400f841906be131c19f896d13321ed40c6836b85860ff44cd435d8c1222dc45a89a113de2a1c1ae8481031a007c1a0848309a21f1432386d70db636a45ef8e5d1f6a0c7406790ff02aa3c44090855a86c704dc107436186be007c241860909a627bc1a0814121fe44fc3b58a25072a29f21afc6091c0a0d764f7818d099204a40a0834103521b6c87f907a846f131411b435388e617bc263846a86a30cec4d1434d925224141a3c39512850d16267826e86872ebc4a6434193de3b3c5274181838e12240c082af200506662f78198867f131c834433b8bde12aa19cc38b0afd0cce1ee80c8864f050423d8fb086470b442f94321800224a218fc00111610bfe007906684af2d545c9825715ed0b7e04e8fdc858b0b7c5c9420b982e314c2148c588413082c1048d1284470b1467f8c01044634ca16ec1d319cd03d616e80f485fb31d41278c7085f31e7c80542f181424182105c209041633fa172c4a51fcd082e1058c0081eb03d462042e18e6e27a210cc0330431028e0e380a285bf009c57b42dd85ba2f9407b8bea85bb03e407d8c1085b72f245de842916410b6612c8d5c809b013c017811100990b161628bf90452342a162c21d04363012104ccb1043608245fe4023871e008a15dc1e31b323c0a15cc11319cd0ab649d8d4684bb097462d42a198b6359412d8d3a8047008c29880450f22440a026c04d01220e7c1d485f2853b00bc08883aa853715247f74293950a2a4c1ab8a7a85173c3c6af40a3829a028a0f5c3b103d50a0e15d82b910e5035e304862901ad0a0601b89d684eb000426684cf150d094e0008a9500ba20dc4f5424d806e27ba123d11d13cd08e63dc8a1c84031d44000896d05ea126c1938ec50e32033c3978fbb06bd06b626491930eca1d7c37087bb035a127483441f7949617bc52741eb89ca1b2437287530dcd070626790268377000c67341b9997e308412b8c98836b00bc7e080c2835f144c28f41a38c260d720cdcefd01fd0666758837282fb000405c80bf128905d637087c11cbd059e00080b9017e253c2058a8882c71664265413f8c5236dc0fb85e71da21eea085c12d143d03f60318061143502b609486ac8113183414d8e6a80e30cd40a68e23069900a62678e8c804b02ec50e40018002057401282e900e202246b4905b20b20c7400f812109b200a431c85ff0b8900a60008025028202243ba877d1cba158417487830e4e0d1c0c684c30ef6377c0d580fb005205740d881d1006e120473a9197128244fc0d18930811302b430880710c7200040128141031a0ba40448dda815b01c4014800102ba00940d881d10282) (ReplayFast.packedGroup 6 0x5d4000814713da05e44a581d30d3218a44cf835f20fa2a4c52680b3227e0c3c2318a7a82f300fc000831f011218a40b3815d04a629341de80b2828f000c18d803f02ea1a643148001099e0ac44a580b9036a07045498179028e2a120e0c11f029a000401f894b0172067418f80890c520cfc1a987b70bde1ed409082e300521d4418e8381019e070424d85ed04d22a347dd8b4714f506d6000803f129607544cf833b184e2a4c064830f14f606d48754179829a00fc0bc811b87e62a3206ec283054902ce4228a84811300044594003800205d40448003016606348ca81450ef6253c40c840d151102ce00089f080070224001831b016618a4260818d1c422e5418e818d007e0bbc148902f01ba074c6f38f5d024241b443540dd852205441778e8b0bce17bc069813718f6392c41486f88167000400186290112130409f8e8b0b32046a001c00106360784044803f039e18a47bc84c109be05d434c8b4103de11ec218800303fe1de43bd83051b52386c6ef8e0b1032334473881dd0bba14cc2ca8271031a0dcc39e8fb50e1606ac3a187e50246049c38680b31f9203741dc427186360784044803f03de10c43bd88191bbe073c15581750d32245c4f3830f075244fc23141ef920a25b40c6814483c30224260803f03a20c1c23d86e90ef6382c7388599081a059c4f3415f83a20a02044c175007e0c6c1578699023e05340ce82ef1d8a0cb414880891cd640bc3478da50c2644fc1a4900f04e2098c0f0813301ae0c5c0f784a5058e156c0af85470bb50ac66bb831a855f00fc770831a855718a401f801f074e0a8a0abc36d02ad0a962f290a505550a8e2f781fe8007130421880030fd1094e192800104a6109c3c9426f800227b2129ccb7152508e60008a9c8307060c374418988f207fc2f3818903ed08de5f8894e840311bc88941ff89821b420d6c0d303261f6a0c4c137090e31ec72583551092291a0c2c001153105e609b8487007e135c0df8e4b086629ec2f382b106aa11f41bd8651030a1efc02a873f072505a609b848718f6392c1aa8169148d046e08d89e6825b179c09641478172133c2cc855f02f1046e2f38147023506062cc80bf099e13d43bd87471c1635ac84b4179899e000401f80bf0b321f145ca86dd0dc212643a587c1079a12a41aa85e70bde31ec54941759d7e0c6a0b3c1b1210d051626786d8827f1cc48ca412d890a2072078c4d722d9037e36b875b0f6a10ac32a83c518d1035e17781510266020c0c2403fa29600fa051c0bf034a3f8c232405988e208da01fc0a300b2105418c8001081204fc4a283a3019205f40c9840f070e035c48f8357017a317c482803f1f72017206bc409027e080205ec35702521a6c23a40a3882a000402c840904ea253c4a2894d0146247c26884830c521824204894507fa103c4a3838707620dec23e8e830b5a02f41a689291daa15b42f3841a817b04fc207889309a2120c20485191b16179c15e841b05f6159487440a38002253431487e70fc61064213835320d21edc2f7834302521ed43df82e3063a24143b18e5922be0e7c4a1818d07ee0b0c4a34059817a04fc204800100b22a240518f2f01ad028e09f84091512028c54b90c1038e035e4f8812d226d028e54e85ef08122a2405d8a9d08122a2405189f1031a05d43e24059817a016421a80bd027e016400080f308120c6406484891e5e03cc0a2817d02f2103c06b818d21361b5c2488a4b148a0d5c2c4815105de317c0908fb90309035e12380d680b302f40a1805880bb1224107405986361024079800102fa04fc05e80c90312017402c80f1031a094c84d86db0dc21cec3e0849714fa1e04858405980b2037c18e8c5f02ce17f202eca8700ba18a40ff81ac814704fc20480a3038e06048708c268313000405e840901e605f409f80c9184e071c12981ad01e204b40c6909b0dc21f0424b83f7151d03c6204813f13de03c40c441ad950e06644f341898b32319c63190150cd5050e2048489081e04dc29c820e81af317c01f8fb9041d02f600080bd01ae261c4d181930812266405d84cd0c6a03cc09f909b0dae032457f836a817b000406b80f3081204fc05e81cd028603cc4234143865e193205ec40901e6032400080d7031204fc0a18a89017a06b4100801e835b29442048a890f0e103c53f4143881203cc064800101ae062409f8143017a06b4100cbcd0bfe224c09c8b0718ce313c7be9064835b04fc20480f3019202f457f801f098a06b431a840f04020edc0c986d705860ff453b420180c60d5c5f38fb918bd06b609486ad081e29120a1c40901e60324000813f02fa050c00f8893054a313c19a82eb0471050e000840901ae291c0c980f302fa032409f81291e3a306436b86db055e0a8c70d8e5d028641d40d641898636035e00080f3081204fc0c48999134602ec18c89a10192309c0e6836301ad06260c48001081208041378a88840300040c4820104df16641f642018c52102407980c9027e0cec0be801f10da224c15287c7189e3e9417581ad863a08e20c4c481000203cc2048319019206241fe8176831304fc2048a870176309c27d84ff081e29f4031823717ce007c50882bd0cf105de0008a8e82c700044f7414395123efc523413f800206241008143082a04fc0d6414382c61a5c0c4801f02862a1c05f89a10252)))) (q (q (q (ReplayFast.packedGroup 6 0x167c3ff80011dfe130c27a877d0e761dcc3bc84190326137c1c3894f128e24a44a686350c120dec2b684db0e8618741c883af06aa10a47d083e08127024c0b541259a9e018603084ef192501864218060817f130c7d58357097e0df41bf8125079217ac2f883b280c302fc0ba816d0002061400f85ff08621dec6ef84c300c229143678a0d098613bc0a94185800222040de80dd09da13bc02f85e7066a16c42fb84a7096212dc7a58741019a168c3de416d82ea02fc218877b1bbe130c277819302da06a42ff84d90242392422a845708b206f406e83350b6217dc4d78f4b04e21d042e58dbc82eb02fc218877b00020374277869919d607540ba8a4f1032103452341759a7610c43bd8ddf0986064c0d580af04b61d648678d650b0e152c13540bf8002261c0008175030901866ef8001017e007c72380610f1502fe6ef80010252069405f8405148d09c62538e6284d307842b58ec484a70a5442d423198c2313c30c8c66827f130409f404d8462013210fc10905bd008e1148022843314b488141ff81ba1aca0fdc22d043107be06e881683c3037471441dd81ba39ea0e7c0dd0591070e06e82ca83830f7c14d41bd8a4e0d220dac0dd174906b606e821e82f303740fd415584e605520afc2ef0d19055e06e82c08007000c6c24147800616da09ec0dd06dd04be7a5900881df03bc00283b48207192482140dd8206000c01f800101ba3af454d40dd807e000c18c81030002037421a812f129604f40648a851526132452687ff0dba1af436d875f0e761b5c70d80b90832064c27186350e860b0c1d78a8d07f229ec14986d514460bcc87a8c23189a074c8a680ef089104f609780dd0002040c001803f027a2a6c79c81d302ad04f6000803f02060fcc546813d080a29ea09ec1030002000c01f812f01ba0c645268435152613244a587ff0db61cec36b8da90112198c77889ed0496288a097c0030002040c01f80dd086a2a4c2648419063229340c9840d150a0edc36b8401151a0b0c313863522fe2a6a06ec0031d7a000c18c8103007e00045268193153618d406e812f1296075405c813d150a032426683b715ce1b5c16183f9151904f620280dc825f104c06ec0010006040c01f8a9b133e0c645268a7b025e252c0ea80dd027a41f44f640dd807e040c0018001133e29ec4a580630172075418c8a4d03262a1406480bd17c62a4c17f84d901b904f601f8103000600044cf8319149a0fcc546902306f602e485186b70d721d446ef83e7091a1ffa097c001020600fc097816713d904be01f81030002103454280030002040c01f899f063229341db86d70ea21b6c073833508022a3480886150b5a3dd451141038002040a06bc48b01ad03060a689a7025e04cc1da80c08207000c18c84c3020604f44eb818d028e0e8c05c81ab0dae377c6d4877b02be261c21a8d711495057e86e8a45031a35b48098a4707de29220a3c13d00060c640a38435149611bc08189d7031a130c2068a4720421f120a3c147027b000c75e813c82af000c3488639220a205415e8ba91d7104f60018157086a04f40c98103098621ac6b8877b1bbe1ffc1cf8f3d129d055e0018ebd020604f40ab8f3d030a23244a74157922e23244b6413d8206000c2068157086a057c79e8ebd152e04f4544415f93ce04f41d24157881a040c01f816713ce10744b641478206000c18c803f02bd04f670383b68207000c09e831902ae0e8c05c8147086a292c0a684c31ae21dec3c18ddf0d8206ac0d2818b093612740908179148e21241ab8a450916269c506827f0bf2040a0bcc00306320e8c0bc8003086a0c645258d710ef2386c3a8814d1f7a0c740e180cf035a0fcc52441ad800610d418c8a4b08de3eec2848a4504fe269c506413d82ae064c0018147086a130c4358d710ef6377c3ff813d1e72253a09ec1570006130c0c98147086a21ac6b8877b1bbe1ffc1db89450b4e136c0d580af07e6251c3f3877d0e761de4237841909be18d43a183af04960f84494840506aa04f44a141579a9e051e001831902ae051c0bccf3914a1051e001831902ae261c218877b1bbe130c01f8609035a07541d180b9035606940a3818b024204a418e8a4b02f206f20d6c0030632055c4c3860908621dec6ef84c3007e103452380bf0f8a06940a3818b024204a418e8a4b1cd205e62ff84d908b239220a9c1590b62054c22b882282af064c2618003007e05e40ea818508621dec6ef87ff076e06a43f187e7128a06b409083350bfe055c21c4185898642fc48241798326130c001817508621dec3be8ddf076e06a40d681210bfe13643c58e4908ae11640bc8153081a185450e4179881a29d20bac7750ef6377c1db840d133105b61db81ac80c304842f08a46800700fc0018185000205d4030800315390186000800300c227bc261818d09ee1dec6ef81ab0f8a02e4543840d129901860308003029a0c6c0ce8bf1023e17b48158331116e22d4807894d02ee033c2618133017213dc7db87790ef609fc3a88ddf144a06ac4d3849b1f7629f20a3c7790ef6386c6ef90450cfd01860008003007e268423d84c30c1213dc3be8e5d055e27bc1a0814102ce44fc87f816d129a018451240b3a0421ffa001c0010166000c0ba803f153502ce0a3803f000600044f681791296074c0598f5d03322a4a059c03f0006) (ReplayFast.packedGroup 6 0x14a200dc0050035006668582d91a65005606e8d228023078c0ef9090801b00140f1905e800b001420080dd001a0054044808f00320044062912b0a6d0316006801501121fb4062811d0bae1d6208ec00d002a02243f680c504a902260448001116d0226000811d0276022423c84f902d2057c4528f0b1109047600290570276001434c811d0bda04ec27c8169001a00540af80c503a6309c00080bb1149047609d84f902be00140ea83f90002159a047c13b011e0014044815f000222dc45788a50bde12fc1fc88a0811f000409d808f02ea003428a8089108222ec45784c30eea3cf423c877b02da22146c6829105de04740ab413b87fa0012047c00b0112061400283ff02d2003400c8001115e060409d808f02d506161fb8004811f04a4000803f001a0044450808f00c62fb20c0c001000a0ffc0b4834f001a00540e383f107ee03144529033114105d631c9177000905b6000808900162104239816b02ce024c0b4416b8002204a0b4c0010fcd057e1f98004820f041c04e8fd320c2073a0a9c32b03c1051e19281871f7d04d612188a8825f093c6918d270c323472095c00b1161040e000885e820300044e540c1890e0302077cc2f1b7e252206bcd6504ba343a060c13522ad02fe3208e9081670bac7ed8b4c812b0acc43940938efa39743bd8ddf0ef236a40c6812902823ed467d81a680c3037414b401781ba33aa005c00b00c210d40608ee7002d016e24386810322431200bc0b30002002c03084350182005c02d8a48802f02cc000800b00c210d452780c1002e46543be873b0ee61dec3a381690bce02fa00bc0170125002e04a8f39012a0004059800b1dba294204ac09500c23b9c060c00b000222e40774095816600045278095126646543be873b0ee607dc0058a5100c202fe442888101ae2e3c5228065141902560598001001629447958060802f104c499400b8016005c21a80608017018405f85ed0016018404a848b017e130c00080c11516034c75980bb20561de43bd8783019e1d443a386c109fa03fc13f805502062882060c00b1ae202fc080863f0256018404a819d098600048158331019e2d0c05c812f09fa18ac13f80550181040e2be87ea818306741988b432056033c3bd87470ef21d44002848b01ba03041888103143e0a642b887ea825f00140608fb704fe2872080c67b000203bc4558d710ef63634080412b880a0252080c46f0cf6018426180ef03ca077c0974095817e01842f68061002e10d40058017098613dc3bd8ddf0ef21d4400280bf00c240ac067815f0256054c04a84c309ee1e0c36080b900c240ac067810104fe03b4198819d028d054e0008a7715020d5c424412b801602fc00b84c309ee1e0c36080b900c240ac067810104fe1de43a880ed06621dec6ef8005033a04ac0a38e7f1f75051e31f8b430002286c06e811f0e0e0c4c13185a48257002c00080bf002e130c27b80b900c240ac06787790ea2057c3158a770c121e54316409590163eea00bc0bf0cf603bc19880dd1549002e05f80610bda02fc030814d000a005c31f800b02a5005e05f867b00c2000404a8bf10fc5002e0058017106902fe0598001017e220444280d700c102fe0598001110219ec0a38061086a05ac0598001148a130c27b877d0e761dec6c6874701e6220c43f8061149605b41f98a470f0202ec25f8fab06ae28342f3812102560bcc05f81c3019245343958c4c82db02cc0008061098605ac27b88850efa1cec5228a491de2092c506416b8166000444081538cf6054c76e80ef82da000407780b314a205ac04a416d800203bc54e80b314a2018454b8dc10242053419682ef0522094c00140ef812a03bc0a3816b81e601842f68005029a047c14484f301ae13bc20b4147812a02cc0308001149e448c0c440ef812a018407785ed000a035c03085ed000a05342618001040213d43be873b02d629f45478ef1144a047c0a3828882d701842f6902b019e0004261820109ea1de43a8815f0c520a8a0afc0011516034c7ca8a7881df02cc0008a4f03ee448c745409580c20254243814d0002054c2f68bf1000a253423c811f051206dc0c08944812b02cc030800101de0184000815317e2253404a891e82a702cc0308d4f07450496261884a81df08dc52840b382a602cc092819300c2000409b81bf01de1f8c34e88a282a711e403084c3000203bc0f281df11561dd43bd8d8d025f0bbc0ab40ef80c202cc0de80d781ae0b5c0a6833502be03bc2e3846700f219ba059c0610986000405981e503be227c23b90dd0ef6363417781b502ae04dc45540b3825e02ca049c487083e053427682ef0c22024c0c7412f80c204dc24382ef02a6179c63d8e4b025d054e0928061086a1dd43be873b0ee600040de84271ec62d5c53e824b00ca2892097cd95038502ce05981530002080409284c31e7204bc27a877d0e7605ac7858a9514fa1e041d5416b8002034c77f8a86825f00041c3891f128a2d2c4a640b38002130c10080b300c20bbc00081bd02a6080406e8125032605341c3891f129e251425f84190c6a179c2f78ea7066a068c4a6894704a61d040974153800208041e080d302a6037428684c309ea1df439d812500023bfc53e894d06b632720a9c00104020f0406983f3098606f403082ef09ea1dec6ef8125029a092c19a81a304a6)) (q (ReplayFast.packedGroup 6 0x30ba09ac0dd026908de06e82a0808f00bc04e8046845f10340ea40c787b200ec06340bf8172315a047c23d03fa08fc0f6808f017d082e1198b5283f70c2c14441e39a72096c62c41b3929209545728aef0a9e04ba0d2c9fd197d06166738cbf04b63082044c45b084602220b6c00b133d05560c98302825b037462d4025804a24a2002c0dd033a0cc40308005062504a60548da281af338c6748bf319ca32fc0118c6a81830004511405f83be078c4a440318062247c001802903a63d7401f4053830a19da018c03f0006252c25e894f006224cc79d8029122d00c6001894b05de047c3f1800b03a600c40998be104ba054a018c29105de379c195902e800700a448b818d0062253402f893300a6247c01f8151081e250c23882ef000500c60188053123d00c60188409128900c601f8151129e132420c84d50052245c27187e307fa1a5c4a383b10062069449940038bde000a029c03f086a134401f848901be04dc060403f807e00a611b80290fc606a2014c0531266035c11b802900bd014e76e8237025a247c06b894f129a0a0402981291d9a1d74171831d04d104b609680d7129d04b611b812d1266393c029848309a206ac300913f160e24a41b38346825b19ec11b81fb00bd035e8a5823680bf25340c9894f0c6a10245ca894480531a5c0b6894d00a600a4176892920c6247c2688483072a103c1c3402981ba25340149063055a247c2418b070742017c268850e80bf10242d5402981ba351c4a6894f0bce3dec3df87630366247c17580290a861b2c494831d015e04843dc82fb0552035c1eb817c807f245c4a7860900a63b3c4998481007e252c10584c3064e1df406787731cba44fc02f8929123e0bac36786471e22412c1c38155024204b201fc18d129e10244a2803f1b22253202fc1290282109c230805f20e2370418e85e705c617d487f41fb81ba120c2ff8bcd19e204e40fd416d80a60bd40a1803f8d2e00fa0a1c053129608dc48b814320b6247a0a1c9331296014c11b891709863cec4a781430c72064c3f181ef08621dec6ef85f702da1f142d489448287252c499823703a6014c240894d01ba4654518877b1bbe31a412d8cbe81bf24cc4a6819301be252c11b81d31dfe3d7443540df8286037a038c1c700e1037e4a68933123e11cc2f7891f083218bc267819308120ff44a289470586037a10fc0e5218107ee207901f03f5082e3ba894a81c7133405d8aeb0d8a04843a280e283f71a5c338410184a20a3c08041db80723faa0cbc63f1e0505ce54080d913cd056e0e981318016288a05ecd31180234cc2d08d128137000445a405380022412023c04b003500fe02385a3081205f4064840f007e014c8a9820b18a5014e20784090261011e2048945081e0e1c26a803f0ce219d431f83a3032602f42ff891e8063065c31a87691d29009e03b801a803b037400e8027083e1cac6d682f3080e2cd420181d4804f009c018801d083e1cac153840704e20bc414c403d84c20952013c01d0082077c212845d1b5a00c4138803d004e2bda018c01d083e0f5c39540278142056c00d401d804e007406e80310506011601e8af68063114400e82b30062116c1d682a7045a114a01ec72d172500c600e803d08ba117c2a28add03e1009e00e803d01ba10140ef845b08a2009c1388e45014204240888053075a00b61178aee804f0074202845b08a2009c1d68031022239141c44027803a15f4141401d82e6011415480dd004e07ec00e829904d6077c2ac81db05aa2dac1168b21177a2efc5d08b0d16e200b41a581190136011c3764027804e07ee14d8298804f0114228845b075a009c2a780dd03be2bdc1388ae50b0a087c7614045808a03745e44045808a05ce06e8b92808b03745de829901ba0e2c59082db02e600b439a86b5008a044c59a4045883e247c14d803901ba10141c5845f04e23fac13f82d50b9a2c3402289a704ee07ec56d429b880a2cea14cc0dd05890a5e0fe8396852b037486741b981ba06e2144cf030971014e22f845b084a014a141c54b007a07c20d7c1af1f2d00160f1800482ff0ad40bf421f8072087a0bcc6390d22077205fc06102f102c605f80b082ab0cac0aa418b83163dba098c5ff0b5503062ad815105de030409842818912071c0a68dcd063a0262072c48309a2102401f84150bae103c3e5894901ca30ba139c00114ed09c600e826b9726093c5e1400386560a4463f858f00050976121801a80a7014c00d40999d0a02643ae4253980e300412c8bf88497057c18a42378016252a105c91f12860d5c4a240d38002034c549420187b60f4a0fbc279059e09da0f4c0011499078606e86768113158c04441c38002002c54c41bd8d321d620b4c1690bb504be0de8cf3025e06fe6a286191ab906f667981e91a5905fe15f854f16a605fa0dbcb090416096c6468d590852358a0a3c197028d04d66738c9904b232fa002c0050269016e002805a836b001415d4071800a01c20aac00502a906ae00288d08263001409841a9800a0e1202bc00500ad069600284448343001478a4191800a13720c7c005034106260028706830f00141444185800a1d020c0c005078d05e6002817882eb00148a7416d800a467a0b5c0051f6505a60028bb882bf00146d9413b800a18f208ec0051d6d03160028e4c811f00146cc4089800a) (ReplayFast.packedGroup 6 0x5443ba877b1b1a11e42618f3b141a040c31f809314420bbc14885f702ae0cac0d08411054e056c0bf80528127009421a8978804b001c09889cb0182057423d84311e2e059c3bd89291bbe024c5108025020202e41b990f1144a04842ff84391b5a206a012c47b12520c9c06c8a1f10ba218433d8097144a0fcc50e80251e16034204cc14109e240fa003c001000e0ff450f4007800210542048025143a24a404c815d081e286c07e800700b2288407281488133000420a892912f2102450e8099144a135434b850507fa042c4e540998002102450e82c90c520b2c0008979038e103c50d8409143a0b24081821f144205340e384890c1202641fd831d05c6072a165c84513950b26000914b144d0b1e1c782a0858b00bc019823e833b129c0ce80cc858703c407d812c84bf000412f825b01e2176410a823f082636541448a75071e06fc08a818484bf08fc1e08d9704bd0b06204817c84bf0f1412d82888087010c0788127824e097a0dbcdad05660ad40db40dd85aa06ea05fc0dd017d06ce06e81b2834b03740d2418581ba061215ec0dd0841035e06e80d680bf037402f40bd81ba02f2029c0dd00a509c606e827084a70374129424b81ba092a15dc0dd0f0904be06e812e8517037414541b781ba06da0dec0dd0379006606e80188023037400842ad81ba0ab212bc0dd04ad088e06e822281eb037407a42b981ba1d62158c0dd0f2d095606e8254855f037417b42ab81ba2ba2153c0dd1d510a9606e8af48547037461a42a181ba315214ec0dd18b10a6e06e867285330374629428f81ba2eea146c0dd1a410a2606e8d3085070374671426781ba19d2130c0dd1a6d097e06e8d0e84530374684422181ba326210dc0dd190d085606e8d32841b0374689420981ba33fa0fbc0dd17c907ce06e8c2083cf037465241e581ba2ff20f1c0dd197d075e06e8bf2839f037462041bf81ba30020dac0dd0619065606e8bfe82f70374635416981ba34b20b2c0dd1abd058606e8d1682930374604414781ba31da09dc25b0019049e12c800c808b0374022412381ba351a08cc619021b037462a825b1a6503de06e8d3b1982316a078c0dd1a7503be0058a7a818b0374286409d83ca073a044c001141901a606e843c809f0374669404781ba2cd2021c0dd219e010c064810901ba433c021879d0142032c01d8046809b022425c404785060322021c0dd07ba433a001d14b000500fe09d80c50d3100f606e80431a75009e06e82088047037402f868502d1008608f802680070004001400d81ba00346b085d11ac9003606e800d180e34d401180fb18ae03e463a80210072043480e4023807e0434190810d0046048c018402381ba35942ec80dd1a6a011c6a2833d1aaa0034603810d1aba08f41368c750046356401e804987b2032201ec0dd0079011e06e800d180e34d401f8021008e08ac68a800105f1011e01f810d0641003606e8021001a0954023810d00664072023c0dd001a09540108bc3178e07cc68a822d009a06ca006c0dd004234d45b58d5d001a08cc6a280470c32358a023c0dd004209045b58d5d046635141168d15008e31d415482670f71011e06e8555007e00840f38bc1178a1bb402486f70df61bfc37a82150ee21c6c38186191ac60afc64682a91a820464385828d0a0e142c2ef9103032a16cc30d837b028e011c3b386ab0e021f3412f8b2d01ee0a12023c1610291003606e85ad00422dac6ae80331a6a00fc08681f10a2214ac2a78d6303c6003463a80471a2a1bb437f81bf0ee205941c59102808f0374086802116d600cc0f8854f1ac6013c03481be801b012c006902904c6099c08f8396807f008401f810d05e2037404e8d45008e16b40fb409d81ba008401f8d35040e089c0eb403f81ba34d4010803f180e02746a2822701dd027606e8021007e301c0238c751a6a315c07b80dd056a315c103810d16a60acc6d681b7123e03c40be403f81ba011c63a8d3518ae03dc12a8207004216b40868225045208446a28d5d1a2a15142ae82611eb609f40da8e8f05de00fa023c0dd0042011c60380dd1a6a03741038bc3178e089411482111a8a357468a85450aba0b4c168839d0afd011e06e8021040e049c69a809d03be011c0bd81d795de35720bdc0dd021a081c0199029009602442458bc3178e089c1098d451a2a09b40bd8f8f06460e0c5cc41278042037469a825504c6345410980ef96d63572010c0dd1a1a03bc01081d7180e012c61780dd040e2f0c5e3829d1aba083411081271a29075e06e821b1a69008606e8949185e008415b8c06804303741448d1501de30bc69a8d0d021a008480586f71ce61bc46ac853d03ad0a2606e80ef04c62522077c0dd1a6a31d40778c07047e04344a480c71ab2008c14440ef81ba08fc017810d01dd049e0268d44821b037414c8d59051e301c0938d651aba174469a8d61004631d40868ce68533037415c80dd081a104c6ca8c2e851f037408a8ce68513049c6ae41e381ba339a093c0dd0bb23592091c0dd00520b7406e84090d2a05f485b40d581ba078c6b140d188f6000434383271e2e048c09380d101aa1a7c38b832881131174044428381ba175c2e685d50222356c69d8c771abe359c0118c088503037417e8c7284ef037467241bb81ba06ea135c0dd0f6509a606e835884a303744a4423f81ba))) (q (q (ReplayFast.packedGroup 6 0x2661d887a30f4a1d443a3901107c60f2a044cd9d1ddd020602d84ef0d32002c034800100b608e4277800b02c6130c27b87790c12020470d87511e76293c04d8167011216b42e183eb02ee12641f2803081130224070818e811309e4121818e8103000402d82390016058c2618f3b0656293a02dc00101020bbc308833702a2026c0d1805b0916452c0e18163031a2a648bf84af0c4e02c47b38a9502ee1f742028a868103000402d914b038607444d0824d0006452c00081c302c6063454c84c301320fe40bb405b8002452c54c84c3004a11dc27a877b1bbe016c0018ebf0ffe293a024c137016900b613e8006805705040d8815d02ce000c2c9849305d60ba400383271e2e033c5db913f05c1009e2458024804308fc128802704a60284010816e804f015400a4021821e04d200cc081004100560778015004e07041ef84130031009e0138015011200c2013c015066603ba00cc5d70215005600a802b01de0064013802d013a035c012402b80760124077401581de0064013802d0076000c00a8e7307b2031c14080f90181009e0778019007200ec06482f1203a003407783d901f600ec001828101f20f0407a80ef002a02f200cc03b000603bc12880c7003200542ec812680330944077802704ca098401d80c705120824050800d1fa6086c07a809d0032088c015821881eb17640784027804e44b400340d781de00ec20280c8817f05b44b6403b881a104c077803b01ae010c59d8268807700ec6ca80be81af176407781090226174406b40ef81de03d40068101020603f40128237081a097c2ec82c70531040e077841301ea08fc00e8d9481fb104c07740f581de175c2098103004a010c6ca808881df000c07a811d04aa0464161826301fa003408c85d901de085c086411d800604642eb82c2823302e40fb410387ae17542eb810281830034129824f1c8a065200ac0f301920ccc202800d004a096412780150181045e07980c88217000c0788149008603e40ed8146820710141458024813b06fc04e8214802b00541788194802b0bc400a838f051903ee0df824f032903be2eb823f001a0434081802502020e3c077840d04be365414c40ef8006175c006810d071e042c07d81850532140c077410b839e0a2416080ee82070034086852d0716104c00180fd0aae15bc3c686f503b204060df825b03ed03f60f2820d01f60a8a077c23f1b5a08f417980e583aa061206fc2ab0971025615a809481bb045c13d8002818b037413540c184a600641c78228817f3b6c128409d871e0a22047c221043a09da044c5d5011100c6209802480530e0c0124003800600a40008030805300040148ebf028500a60148ebd1d7e037a014c02903a60e7c75e81f480530004014405b9d7e023c02d840102ed016e047914b0c2215d404e805b1519023e2e0917f066e452c75e85410c4e2a640e189ef02ce05540a8808f05de1f740d180b115290276308809d018a0fd40bb409d950215d4543408f9d7a3a8a02dc4c308f205dc75d809307d23ea201fc3690049008e54380ad13410076204805b013a0f7c2d3801d0d320a5200ec0411b5a02742d383df007e016c00e84b7095a12c425384090d3206f4054819d019a067c0af8309057a01dc1798023011e15f43d0409d80b6007425b840907b208fc202855100820dd40f78699046d016e720801c807f017c1ef80108047053c02d401d87ae0304202840907b202fc20683d5003a06b41e884b9046e1e842a885d90ba209540ef803f00461a6404e8435032e07f417f823d0f920acc72440238b16008c322829681a3074c0c240c187b208fa05fc3d91b5a0f5c11f409d8cb21a6200ec41f003a1e82043c0870049025e28b81df0a4a180c04e409380022922045c08b004902262eb828a80df003408c82b080af329c003405380160a4a012c0010126250c044838d00de014c44f843514f20094522811f086a44fc148815306560bbc0a881910172001c09e824503462f84064827f02ea0624099814a804b02241c680931286015c53f8609004a3fdc1fe82728113009444f81a900a6022476e8a448113015c0448a7e812710540124057804a38b4029c025082a29f401289430172102453a80c90b3204b42eb80be804b009426180ef071a015c5228f3b14fe184444f80531d7245fc19b815105de29f40d18eff016229e202bc053004a03bc1c684c309ee1dec6ef889f00ae29f41b981530486063c1c3405782a20a4444f81530656091420882a700ad0226029840914ea10541fe84cd128609cc05d83b10c6a138c0c987ff01921b5c152874280df014c0378a450112024c75f8a7e812729f40c6862908122e5453a408980a61a5c029806f148a18fc26a89970536179c04481dd14f1022675782eb1fe501be4cb907d14fe452c029c02501de130c1c6805300de291479d8ebd14fd01be4cb80ef071a05040e8802508621df472e8037128644fc5a6800680a703bc0e8899714fa03bc1c6802508621dec6ef803706e6250a012c00114f5001e0008053004a25e400380c10eea1dec7058093144a025c0448eff1ef645fc51085e700dd025e75f805281273af4029c0070262272c06084c3144e3cec506802512f2063408187750ef6377c0298a25221a0c740a9811f0522090c1b9811d1251014e0128979000e04c44e580c1144e) (ReplayFast.packedGroup 6 0x78a012c1d7044a013a004c26d00110046027822704ed002615781b500070004008800903d2002c01d8003004a01f40154025801200440f4800b00760c9c06c809302aa0fcc0294003802207a4004800b00760c9c001802501b2024a00ec07500d50046016914b0d2e008c0198409008a004400e83550689007600e83fd01261024022802d0d2e008c1d882fb0242028a016c009003a016423f807b00c6057403683fd0126102402284cd01761dfc1aa82fb024200b435b86d701fe3b04067818a805b007424184d1001201ec02c806308fe102402284cd07fa024c05d877f06aa38fc2f3914b006600443a88e1b1f2a404406785ad005a15b47de8007063a3dd2016c06308fe1824044401d8812011403d8009010e02b402c4009801207a400e914b0065007600481e9000210241fe8011008a024c00e80870832013402184cd005a00ec0aa81ea803b010c00481e9003a00b4071807113ad0136021800903d200740d440098086002400a4029809a08ea004c00b08f20154016803b011a00240228051010e3acc3be873b0ef21b1405d80930c5645dc2e48029019e1aa2028c009008a023401684871d7a04940114009807611e4004812107310026046861109d613bc016808302a201440438d710efa1dcc39d80091bce009c032805680a3054420f8487016a135c279805108650236277803b005a020c0198f5d010e00140cc802280a71a74022405180a211b402d8052810f0004525406b80ee2d7a016c01500f200b40408f5d149601fc022806b06ae0a0a016c013005a0bbc00382e702d100a61bc8f6d0051016e079805a810b03cc046408381e6074a018c0f303a9000e01880028103021c001407f881a000a03ec401000501ee20a800280f30454001407781ce000a03ac1c9000501ce039800280df0714001406980fa000a030c1b7047d017e06281a480bb00140d7401b8016006a02dc38b012100961fc802480a70e6c012404d80f20092023c083004901160008a46808700044c3403b8002275a01bc001133500ce0008a50803b0004440401b800a13bc00a8ebf0d32005c08a80688027021400140118c52003e00280228013179c2f791050045001600a8009002208fc5b5806f000a154410582b1001e1cac2ff861901a9003e00e80058012004412a823f002a0b1402f8013006e003c17283e1204a07846d5854f000a07c400c81cd0309003e0048011047e005400d820b05620b140d681f116d601bc0228255001e017c00980370d2e039403b861901aa196415f82a90252006429b80b701a1006e004801104aa00dc11f854f03c2065c03f801516d601bc009800303da001c7c0827f02ba03540be8c450c3200ec15840118022028400a801302dd0046007801500120b14009803704a209c45b581ad0192030c202809f1f9a1964119812e801f002401b82670c7e003c15d8268801f08dc004c0130006011c007801b0b0e092405380f70036003c2c38249015236ac02180470022005401b865b0066152c004403384ae037a004c0a9001207c411681ad0099006e02385d70571003e0238011002a00dc31f805b0066006c007824304960aa4227401b802a016c019863f008e00442a581f10032014c0028013000607342eb801b0f51014e023801300a61a5c15c401b8b3a169c00a805b0a9600cc0f8863f008e004401b807b0036090c1fc83be80b7011c2eb8294808f169c023405383aa0692023c0130191010e2e9805d0085006e1218047003501362a585870156172c02640138026045400a4047835a10940cf81fb00c1004e0298185035a011c0d28013037200dc31f80150486152c008803316a601d40c0815f00c2080420087d0802706e42a58011006e0334852865b0cba0024009805b02d501fe14c813b051101be10a813b054101765b58014806f136c01b805d002a05f408a80af0309017601b80af0cca19a400a82950a96016e5b5820b055900de26d80370192014e0888014806f017426d84d9047e1cac14c84d509b2016c209800109b6014c01b824680bb016c26c84db0cca19a414a85d50e56152c6308c5f08260094118838f04162f9a02dc4d909b6000c02d8c49046e0a5413f86690baa1cac0038c6718c2317c2e6852f18ca08c4119822b17ce30dc1c780e880b7000c332866101aa176411f81cf04fe001c00a823300dd00ee14f82b3187e08d460a4037806e04b433281150075008e00080811532105400080811532000c02e80231c2a000c00080811532102454383fd02ee02ec13a809900b60d546c1874f0dc2426a02dc05b047218240008081153210245438003004602644d0848109a2120c17d8b070242179c76086db0ee6397430e904b01661594171800700fe412204cc00101022a64001805d0132064c52785031c25008e001805d000202040118a9880bb00040408a9908122a1c05d83fd02ee058c0c686c515d6410407186d70242015454a81a700ba268204cc00101022a64001809909a2008e54a802300b3103c01240238002020454c8409150e0ff40bb80bb00b2008c1bb86ac813300040408a9908122a1c0018505081e268401280ad152a430400080811532016c2048a87004a000c4d080ad152a09d405d83fd02ee1204031877f06aa2c1c2f382fb090608e43048395000e02242b2809920960b8c3e581391d39)) (q (ReplayFast.packedGroup 5 0x74004800b0022007c2f780130006384c76282910172041c14e40138bde1064267800708120ff4000819320c618bc7bd8037101e2662008c591099e001c000848309a2370c0d58db70006448c38a400b800e102402e85470bce001c00e81ab06ca000a004c0a5000f002400b8007002a020404580830021002600b8007000204ac0a6800b0006047c0c381330011002e00b8005000e0004095802300161eac0908009829a009c10782d7066a011c0144007800a008c00a800b0bde005c000802b1162004c05c85430006001c00c800901d6041404181f28013005c815826f0106006a003c013017200140118015001617bc003800904fe020c01281ce8027005400b8013000e01e4004402b800a008c00a800b0bde005c2138d711b823bfc745877b0242000c24e8e0b012e05140b884a900e6004c03480af0b22047c030825d036500960028023002e02bc017854300b6000c025902a8037000405c817b03e6036408d8116802f001400b800102da074400480070016267c0118eff227e000a005c0170002002c4cf80bf02da06340e8801b00060094011862f03c604fc12d8170804b002c0008017133e02fc4ce801b00063cf40bc89a2801700040058a93004a036c02440258002002c549802504de0004458802b086a001c004806f0d3209fc0784025800e00240d880830002002c5498487026e0092015c15122fe0cdc05882ef0345002e0158487004e000400589eb031a034c66190dc8057002c00084790eea1de43bd870f1bbe0014011801b000605543cd81830c5e31a451885e7024202bc2c8802b086e095411f824100821544180828703fe07c2015c591015e130c26f80d307820f141e1823f0e861cac1474025841e01e46f34017802e057400581d1004a006c0014025800a008c218877b1bbe11ec6348a3104b6078a00bc02b002e00b4012826f01e2081c00082850e0a1a8403b814703f244040b0402d805600941378077000a2edc34c401780560014012826f02ba00c400b835b0d3100ae0ae8007005600c4004402b800e0bac0028023004a09bc00088b102ba01ac19d8a93066a324c2d880350d32129c091802b02c200f411780948057056419a8203040a08ec01f856d00ce05940a483390a7e0b12012c01502ba06c40e8801703c6175c09d81bb056e07ca008c007001300440eb800903ce08440f1401180562dac0084009802200ac5b581e3005a098c00482cd004900b60158011040e2bbc06e402b8022175409a401183c6023c0088207005600b416a854b00be098c10580dc805b078c103827f00be0614050803900fe032a015c1e303ce084c13b40118022) (ReplayFast.packedGroup 2 0xe102400481170172001401180010b3200342eb812c8003001c1fe801500aa001401180090172000c00089e702e6066c1b9400980f6001a001c00f0012002c00880030026007c0038409002a008487389088023001c00e80091d8a44fc0768015058a0212005c0072296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30242 : (runProg 6 (evenMask 217) (s30242,get4 s30242 0) p30242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h60 h64 h78 h87 h88 h90 h91 h96 h104 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30242 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),Z5298,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u120 (R u104 Z2085 104) 120),(R (R Z6820 u30 30) u88 88),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R u90 Z2992 90)⟩,⟨⟨Z181,(R Z4514 u96 96),Z181,Z181⟩,⟨(R u22 Z1215 22),(R Z5761 u96 96),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7179 u16 16) u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z4735,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1491 u30 30),(R Z6100 u64 64),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2480,(R Z7430 u88 88),Z2480,Z2480⟩,Z3527⟩,⟨⟨Z613,Z4947,Z613,Z613⟩,⟨(R u43 Z1801 43),Z6410,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2687 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4097,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R Z5376 u96 96),Z1004,Z1004⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6923 u16 16) u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z226 65),(R Z4556 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1338 90),Z5795,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 Z2313 109),(R Z7307 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3322⟩,⟨⟨Z459,Z4779,Z459,Z459⟩,⟨Z1576,(R Z6198 u30 30),Z1576,Z1576⟩,⟨(R u113 Z2516 113),(R Z7598 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩,⟨⟨(R u109 Z664 109),(R Z5019 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u104 Z1875 104),(R Z6498 u30 30),(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2768,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4216 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z5411,Z1042,Z1042⟩,⟨(R u43 Z2216 43),(R (R Z6973 u30 30) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z277,Z4600,Z277,Z277⟩,⟨(R u90 Z1354 90),Z5855,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u45 Z2332 45),(R (R Z7336 u16 16) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3399⟩,⟨⟨(R u43 Z519 43),Z4858,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6289 u16 16) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7701 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3660⟩,⟨⟨Z775,Z5046,Z775,Z775⟩,⟨Z1943,(R Z6585 u30 30),Z1943,Z1943⟩,(R u120 (R u87 Z2822 87) 120),Z3879⟩⟩,⟨⟨⟨Z158,(R Z4275 u96 96),Z158,Z158⟩,⟨(R u87 Z1185 87),Z5731,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2235 107),(R Z7030 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3196⟩,⟨⟨(R u87 Z329 87),Z4672,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1412 91),Z6014,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7362 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3458⟩,⟨⟨Z568,Z4893,Z568,Z568⟩,⟨Z1755,Z6334,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7791 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3712⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5266,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1994,(R Z6712 u64 64),Z1994,Z1994⟩,(R u49 Z2911 49),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4059,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z5306,Z990,Z990⟩,⟨(R u120 (R u104 Z2089 104) 120),(R (R Z6855 u30 30) u64 64),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z186,Z4520,Z186,Z186⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z5767 u96 96),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u107 Z2275 107),(R Z7248 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3260⟩,⟨⟨(R u104 Z383 104),Z4743,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1506,(R Z6124 u88 88),Z1506,Z1506⟩,⟨(R u49 Z2496 49),(R Z7454 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3555⟩,⟨⟨Z617,Z5003,Z617,Z617⟩,⟨Z1833,Z6430,Z1833,Z1833⟩,(R u113 Z2720 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4104,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1008,Z5384,Z1008,Z1008⟩,⟨Z2175,Z6933,Z2175,Z2175⟩,(R u45 Z3108 45)⟩,⟨⟨(R u65 Z237 65),(R Z4565 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1342 90),Z5810,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2319 109),(R (R Z7320 u16 16) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3326⟩,⟨⟨(R u14 Z472 14),(R Z4789 u96 96),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z6240 u16 16),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2521 113),(R (R Z7604 u30 30) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3620⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z5023,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R u104 Z1881 104),(R Z6536 u30 30),(R u104 Z1881 104),(R u104 Z1881 104)⟩,Z2777,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4229,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1093 u86 86),(R Z5710 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z2222 43),(R (R Z6981 u64 64) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4624,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u90 Z1358 90),Z5962,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3427⟩,⟨⟨(R Z533 u27 27),(R Z4862 u96 96),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1678,Z6298,Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R Z7747 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3674⟩,⟨⟨Z812,Z5197,Z812,Z812⟩,⟨(R Z1965 u40 40),(R Z6594 u30 30),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u87 Z2833 87),Z3883⟩⟩,⟨⟨⟨Z162,Z4281,Z162,Z162⟩,⟨(R u87 Z1189 87),Z5738,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2239 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3201⟩,⟨⟨Z335,Z4688,Z335,Z335⟩,⟨(R u60 Z1432 60),(R Z6040 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7367 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3464⟩,⟨⟨(R Z587 u16 16),Z4921,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1772,Z6350,Z1772,Z1772⟩,⟨(R u60 Z2637 60),(R (R Z7796 u30 30) u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3719⟩,⟨⟨(R Z907 u26 26),(R Z5270 u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z2020 u40 40),(R Z6732 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u60 Z2947 60),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z5365,Z995,Z995⟩,⟨(R u104 Z2093 104),(R Z6892 u30 30),(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z190,Z4531,Z190,Z190⟩,⟨(R u91 (R u90 Z1281 90) 91),(R Z5773 u96 96),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨(R u45 Z2301 45),(R Z7292 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u104 Z392 104),Z4750,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1515,Z6140,Z1515,Z1515⟩,⟨(R u113 Z2507 113),(R Z7485 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3591⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5007,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1858 u40 40),(R Z6456 u88 88),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2734,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5392,Z1023,Z1023⟩,⟨Z2202,Z6942,Z2202,Z2202⟩,(R u45 Z3117 45)⟩,⟨⟨(R u14 Z249 14),(R Z4570 u96 96),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u90 Z1346 90),Z5823,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u109 Z2324 109),(R Z7325 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3351⟩,⟨⟨(R u90 Z495 90),Z4798,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u87 Z1612 87),(R Z6253 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2525 49),(R (R Z7653 u30 30) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3637⟩,⟨⟨Z724,Z5030,Z724,Z724⟩,⟨(R u45 Z1892 45),Z6554,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2804,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4236,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1101 22),(R Z5716 u96 96),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u107 Z2226 107),(R Z7001 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z302,Z4644,Z302,Z302⟩,⟨(R u91 Z1394 91),Z5976,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u109 Z2356 109),(R (R Z7352 u16 16) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3436⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4875,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6310,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7762 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z5203,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u104 Z1970 104),(R Z6628 u64 64),(R u104 Z1970 104),(R u104 Z1970 104)⟩,(R u120 (R u104 Z2874 104) 120),Z3930⟩⟩,⟨⟨⟨Z167,Z4289,Z167,Z167⟩,⟨(R u87 Z1193 87),Z5746,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2244 43),(R Z7098 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3206⟩,⟨⟨Z348,Z4706,Z348,Z348⟩,⟨(R u91 Z1447 91),(R Z6056 u88 88),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7391 u16 16) u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3489⟩,⟨⟨Z597,Z4932,Z597,Z597⟩,⟨Z1779,(R Z6366 u30 30),Z1779,Z1779⟩,(R u120 Z2660 120),Z3737⟩,⟨⟨(R Z932 u86 86),(R Z5276 u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u104 Z2077 104),(R (R Z6767 u16 16) u88 88),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u60 Z2960 60),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4088,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,Z5372,Z1000,Z1000⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6916 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u1 Z195 1),Z4548,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1287 90),(R Z5781 u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2309 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u1 Z414 1),Z4775,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1552 90),Z6174,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u113 Z2511 113),(R (R Z7569 u30 30) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3609⟩,⟨⟨(R u109 Z657 109),(R Z5013 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1863 u40 40),(R Z6476 u88 88),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u22 Z2754 22),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4190,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z5403,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2206,(R Z6959 u88 88),Z2206,Z2206⟩,(R u109 Z3134 109)⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R Z4586 u96 96),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u90 Z1350 90),Z5837,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2328 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3393⟩,⟨⟨(R u90 Z505 90),Z4852,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u91 Z1617 91),(R Z6261 u16 16),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u49 Z2530 49),(R (R Z7658 u30 30) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3653⟩,⟨⟨(R Z749 u16 16),Z5040,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1913,(R Z6572 u30 30),Z1913,Z1913⟩,(R u120 (R u87 Z2817 87) 120),Z3875⟩⟩,⟨⟨⟨Z147,Z4252,Z147,Z147⟩,⟨(R u22 Z1108 22),Z5724,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u107 Z2230 107),(R Z7007 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3185⟩,⟨⟨Z309,Z4648,Z309,Z309⟩,⟨(R u91 Z1408 91),Z5992,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2361 109),(R Z7357 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3452⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4887,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1743,Z6320,Z1743,Z1743⟩,⟨(R u49 Z2588 49),(R Z7778 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5259,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u104 Z1982 104),(R Z6685 u64 64),(R u104 Z1982 104),(R u104 Z1982 104)⟩,(R u120 (R u104 Z2883 104) 120),Z3976⟩⟩,⟨⟨⟨Z176,Z4296,Z176,Z176⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5755 u96 96),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7172 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3210⟩,⟨⟨Z359,Z4730,Z359,Z359⟩,⟨(R Z1487 u30 30),(R Z6068 u30 30),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7411 u88 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3501⟩,⟨⟨Z604,(R Z4942 u96 96),Z604,Z604⟩,⟨Z1784,(R Z6400 u64 64),Z1784,Z1784⟩,(R u120 Z2667 120),Z3758⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z5286,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z6784 u30 30),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R u90 Z2982 90),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 (R u87 Z979 87) 91),Z5301,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u104 Z2086 104),(R Z6847 u64 64),(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R Z2993 u124 124)⟩,⟨⟨Z182,(R Z4515 u96 96),Z182,Z182⟩,⟨Z1218,(R Z5762 u96 96),Z1218,Z1218⟩,⟨(R u107 Z2269 107),(R (R Z7187 u16 16) u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4740,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1494,(R Z6108 u16 16),Z1494,Z1494⟩,⟨(R u104 Z2481 104),(R (R Z7433 u64 64) u88 88),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3545⟩,⟨⟨Z614,Z4950,Z614,Z614⟩,⟨(R u107 Z1815 107),(R Z6414 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2692 49),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4099,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R Z5377 u96 96),Z1005,Z1005⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4558 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1339 90),Z5801,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 Z2315 109),(R (R Z7308 u16 16) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3323⟩,⟨⟨(R u14 Z460 14),Z4782,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1582,Z6218,Z1582,Z1582⟩,⟨(R u113 Z2518 113),(R Z7600 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3617⟩,⟨⟨(R Z665 u78 78),(R Z5020 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u104 Z1876 104),Z6518,(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 Z2771 120),Z3858⟩⟩,⟨⟨⟨Z87,Z4220,Z87,Z87⟩,⟨(R u87 Z1082 87),Z5417,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u43 Z2217 43),(R Z6975 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4604,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u90 Z1355 90),Z5856,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7338 u16 16) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3412⟩,⟨⟨(R u43 Z521 43),(R Z4859 u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6292 u16 16) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7734 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3668⟩,⟨⟨Z776,Z5049,Z776,Z776⟩,⟨Z1953,(R Z6586 u30 30),Z1953,Z1953⟩,(R u120 (R u87 Z2823 87) 120),Z3880⟩⟩,⟨⟨⟨Z159,(R Z4276 u96 96),Z159,Z159⟩,⟨(R u87 Z1186 87),Z5732,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2236 107),(R Z7033 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3197⟩,⟨⟨Z331,Z4673,Z331,Z331⟩,⟨Z1413,(R Z6028 u64 64),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7363 u16 16) u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3460⟩,⟨⟨Z573,Z4896,Z573,Z573⟩,⟨Z1756,Z6342,Z1756,Z1756⟩,⟨Z2626,(R Z7792 u30 30),Z2626,Z2626⟩,Z3713⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5267,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2008,(R Z6715 u16 16),Z2008,Z2008⟩,(R u113 Z2928 113),(R Z4010 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4077,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z5312,Z992,Z992⟩,⟨(R u104 Z2090 104),(R Z6877 u64 64),(R u104 Z2090 104),(R u104 Z2090 104)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z187,Z4524,Z187,Z187⟩,⟨(R (R Z1276 u26 26) u27 27),(R Z5768 u96 96),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u107 Z2277 107),Z7252,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3261⟩,⟨⟨Z384,Z4745,Z384,Z384⟩,⟨Z1507,Z6130,Z1507,Z1507⟩,⟨(R u49 Z2499 49),(R Z7456 u30 30),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3559⟩,⟨⟨Z618,Z5004,Z618,Z618⟩,⟨Z1837,Z6434,Z1837,Z1837⟩,(R u113 Z2725 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1017,Z5385,Z1017,Z1017⟩,⟨Z2176,(R Z6934 u88 88),Z2176,Z2176⟩,(R u45 Z3111 45)⟩,⟨⟨(R u65 Z239 65),(R Z4566 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1343 90),Z5816,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 Z2320 109),(R Z7321 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3327⟩,⟨⟨(R u14 Z477 14),Z4793,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6242 u16 16),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨Z2522,(R Z7611 u64 64),Z2522,Z2522⟩,Z3632⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z5024,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u104 Z1882 104),Z6540,(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R Z2785 u86 86),Z3862⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4231,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1096 22),(R Z5711 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u43 Z2223 43),(R Z6992 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3158⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4626,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u90 Z1359 90),(R Z5968 u16 16),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2337 45),(R (R Z7344 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3432⟩,⟨⟨(R u107 Z542 107),(R Z4863 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6300,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),Z7749,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩,⟨⟨Z821,(R Z5198 u96 96),Z821,Z821⟩,⟨(R Z1967 u40 40),(R (R Z6598 u30 30) u64 64),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u120 Z2868 120),Z3884⟩⟩,⟨⟨⟨Z164,Z4283,Z164,Z164⟩,⟨(R u87 Z1190 87),Z5741,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2240 107),(R (R Z7059 u16 16) u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3202⟩,⟨⟨(R u87 Z340 87),Z4690,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u60 Z1433 60),Z6044,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3465⟩,⟨⟨(R Z588 u16 16),Z4926,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1774,(R Z6356 u88 88),Z1774,Z1774⟩,⟨(R u60 Z2642 60),(R Z7826 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3722⟩,⟨⟨(R u90 Z923 90),(R Z5271 u96 96),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z2021 u40 40),(R Z6739 u30 30),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u60 Z2949 60),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4084 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,Z5367,Z996,Z996⟩,⟨(R u120 (R u104 Z2094 104) 120),(R Z6900 u64 64),(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z191,Z4532,Z191,Z191⟩,⟨(R u91 (R u90 Z1283 90) 91),(R Z5774 u96 96),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨(R u45 Z2306 45),(R Z7294 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3293⟩,⟨⟨(R u104 Z394 104),Z4768,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1516,Z6156,Z1516,Z1516⟩,⟨(R u113 Z2508 113),(R (R Z7503 u30 30) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3595⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5010,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1859 u40 40),(R (R Z6458 u30 30) u88 88),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2742,Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z5395,Z1029,Z1029⟩,⟨Z2203,(R Z6945 u64 64),Z2203,Z2203⟩,(R u45 Z3119 45)⟩,⟨⟨(R u22 (R u14 Z255 14) 22),(R Z4572 u96 96),(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨(R u90 Z1347 90),Z5826,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u109 Z2325 109),(R Z7327 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R u90 Z499 90),(R Z4849 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u87 Z1613 87),(R Z6256 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2527 49),(R (R Z7655 u30 30) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3639⟩,⟨⟨(R Z746 u16 16),Z5034,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 Z1898 45),Z6556,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R (R Z2809 u23 23) u56 56),Z3868⟩⟩,⟨⟨⟨Z139,Z4245,Z139,Z139⟩,⟨(R u22 Z1102 22),Z5719,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u107 Z2227 107),(R Z7002 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z304,Z4645,Z304,Z304⟩,⟨(R u91 Z1395 91),Z5978,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u109 Z2357 109),(R (R Z7353 u16 16) u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3437⟩,⟨⟨(R u107 Z551 107),Z4877,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6312,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,(R Z7768 u64 64),Z2574,Z2574⟩,Z3682⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z5206,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u104 Z1972 104),Z6638,(R u104 Z1972 104),(R u104 Z1972 104)⟩,(R u120 Z2877 120),(R Z3934 u96 96)⟩⟩,⟨⟨⟨Z172,Z4291,Z172,Z172⟩,⟨(R (R u87 Z1195 87) u88 88),Z5752,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7109 u30 30) u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3207⟩,⟨⟨Z353,Z4707,Z353,Z353⟩,⟨(R u90 Z1453 90),Z6064,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7393 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3495⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨Z1780,Z6374,Z1780,Z1780⟩,(R u120 Z2661 120),Z3739⟩,⟨⟨Z936,Z5280,Z936,Z936⟩,⟨(R u120 (R u104 Z2078 104) 120),(R (R Z6770 u16 16) u30 30),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R Z2971 u26 26),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4089,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(R Z5373 u96 96),Z1001,Z1001⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u1 Z206 1),Z4550,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u91 Z1293 91),(R Z5782 u96 96),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 Z2310 45),(R Z7303 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3317⟩,⟨⟨(R u1 Z420 1),Z4776,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),Z6178,(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2512 113),(R Z7574 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩,⟨⟨(R u109 Z659 109),(R Z5014 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1867,(R Z6480 u88 88),Z1867,Z1867⟩,(R Z2755 u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4192,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z5406,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u43 Z2212 43),(R Z6962 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u14 Z262 14),(R Z4588 u96 96),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u90 Z1351 90),Z5841,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2329,(R (R Z7332 u16 16) u88 88),Z2329,Z2329⟩,Z3394⟩,⟨⟨(R Z507 u78 78),Z4853,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1618 87),(R Z6264 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2531 49),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩,⟨⟨Z772,Z5041,Z772,Z772⟩,⟨(R u109 Z1924 109),(R Z6573 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2818 120),Z3876⟩⟩,⟨⟨⟨Z150,Z4272,Z150,Z150⟩,⟨(R u22 Z1111 22),Z5726,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u107 Z2232 107),(R (R Z7008 u30 30) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3186⟩,⟨⟨Z315,Z4652,Z315,Z315⟩,⟨(R u91 Z1409 91),(R Z5994 u30 30),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2363 109),(R Z7358 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3454⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4888,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1744,Z6322,Z1744,Z1744⟩,⟨(R u113 Z2602 113),(R (R Z7781 u30 30) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5260,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1983 104),(R Z6688 u64 64),(R u104 Z1983 104),(R u104 Z1983 104)⟩,(R u120 (R Z2888 u88 88) 120),Z3984⟩⟩,⟨⟨⟨Z177,Z4308,Z177,Z177⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5756 u96 96),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2249 43),(R Z7175 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3211⟩,⟨⟨Z365,Z4731,Z365,Z365⟩,⟨(R Z1488 u30 30),Z6072,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u104 Z2476 104),(R Z7414 u30 30),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3503⟩,⟨⟨Z608,Z4943,Z608,Z608⟩,⟨(R u43 Z1789 43),(R Z6402 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2670,Z3759⟩,⟨⟨(R u87 Z968 87),Z5290,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u104 Z2082 104),(R Z6792 u64 64),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2989,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 (R u87 Z980 87) 91),Z5302,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u120 (R u104 Z2087 104) 120),(R Z6851 u30 30),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,Z2999⟩,⟨⟨Z184,(R Z4516 u96 96),Z184,Z184⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5763 u96 96),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2270 107),(R Z7228 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3241⟩,⟨⟨Z380,(R Z4741 u96 96),Z380,Z380⟩,⟨Z1497,Z6110,Z1497,Z1497⟩,⟨Z2484,(R Z7444 u30 30),Z2484,Z2484⟩,Z3547⟩,⟨⟨Z615,Z4951,Z615,Z615⟩,⟨(R u107 Z1818 107),(R Z6416 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2708 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,(R Z5380 u96 96),Z1006,Z1006⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z231 65),(R Z4560 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1340 90),Z5802,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2316 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3324⟩,⟨⟨(R u14 Z466 14),Z4783,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1588,(R Z6232 u64 64),Z1588,Z1588⟩,⟨(R u113 Z2519 113),(R Z7601 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3618⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z5021,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1879,(R Z6532 u64 64),Z1879,Z1879⟩,(R u120 Z2772 120),Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4224,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),(R Z5708 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u43 Z2218 43),(R Z6978 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z295 u78 78),Z4616,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1356 90),Z5862,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u45 Z2334 45),(R (R Z7339 u16 16) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3417⟩,⟨⟨(R u43 Z525 43),(R Z4860 u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6294,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7737 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3671⟩,⟨⟨Z808,Z5050,Z808,Z808⟩,⟨Z1962,(R Z6587 u30 30),Z1962,Z1962⟩,(R u87 Z2828 87),Z3881⟩⟩,⟨⟨⟨Z160,Z4278,Z160,Z160⟩,⟨(R u87 Z1187 87),Z5736,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2237 107),(R Z7035 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3198⟩,⟨⟨(R u87 Z332 87),Z4675,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1430,Z6032,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7365 u16 16) u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3462⟩,⟨⟨Z579,Z4897,Z579,Z579⟩,⟨Z1768,(R Z6346 u64 64),Z1768,Z1768⟩,⟨Z2628,(R (R Z7793 u30 30) u64 64),Z2628,Z2628⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5268 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z2017 u40 40),(R Z6722 u30 30),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2942,(R Z4011 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,(R Z5363 u96 96),Z993,Z993⟩,⟨(R u120 (R u104 Z2091 104) 120),(R Z6883 u64 64),(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z188,Z4528,Z188,Z188⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5769 u96 96),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2299 45),(R Z7261 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3262⟩,⟨⟨(R u104 Z388 104),Z4746,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1513,(R Z6134 u30 30),Z1513,Z1513⟩,⟨(R u49 Z2505 49),(R Z7457 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3560⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5005,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1847,Z6442,Z1847,Z1847⟩,(R u113 Z2726 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z5389,Z1018,Z1018⟩,⟨Z2177,Z6936,Z2177,Z2177⟩,(R u45 Z3113 45)⟩,⟨⟨Z244,(R Z4567 u96 96),Z244,Z244⟩,⟨(R u90 Z1344 90),Z5817,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 Z2321 109),(R Z7322 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3328⟩,⟨⟨(R Z483 u26 26),Z4794,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u91 Z1610 91),(R Z6244 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u49 Z2523 49),(R (R Z7643 u30 30) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z5027,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1887,Z6550,Z1887,Z1887⟩,Z2787,Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4232,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1098 22),(R Z5712 u96 96),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u43 Z2224 43),Z6994,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4628,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u91 Z1388 91),Z5970,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7345 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3433⟩,⟨⟨(R u107 Z545 107),(R Z4866 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6304 u88 88),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2556 113),Z7752,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3677⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z5200,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1968,(R (R Z6600 u30 30) u64 64),Z1968,Z1968⟩,(R u120 (R u104 Z2869 104) 120),Z3885⟩⟩,⟨⟨⟨Z165,Z4284,Z165,Z165⟩,⟨(R u87 Z1191 87),Z5742,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2241 107),(R Z7066 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3204⟩,⟨⟨(R u87 Z343 87),Z4692,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 (R u90 Z1441 90) 91),Z6050,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7375 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3467⟩,⟨⟨(R Z590 u16 16),(R Z4927 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1775,Z6358,Z1775,Z1775⟩,(R u60 Z2648 60),Z3733⟩,⟨⟨(R u90 Z924 90),(R Z5272 u96 96),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2048,(R Z6755 u30 30),Z2048,Z2048⟩,(R u60 Z2957 60),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4085,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,Z5368,Z998,Z998⟩,⟨(R u120 (R u104 Z2095 104) 120),(R Z6905 u88 88),(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,(R u60 Z3054 60)⟩,⟨⟨Z192,Z4536,Z192,Z192⟩,⟨(R u91 (R u90 Z1284 90) 91),(R Z5777 u96 96),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u45 Z2307 45),(R (R Z7295 u16 16) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u104 Z397 104),Z4773,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1517,(R Z6168 u64 64),Z1517,Z1517⟩,⟨(R u113 Z2509 113),(R Z7535 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3596⟩,⟨⟨(R u45 Z631 45),Z5011,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1861,(R (R Z6460 u30 30) u88 88),Z1861,Z1861⟩,(R u22 Z2743 22),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,Z5396,Z1030,Z1030⟩,⟨Z2204,(R Z6950 u30 30),Z2204,Z2204⟩,(R u45 Z3121 45)⟩,⟨⟨(R u14 Z256 14),(R Z4582 u96 96),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u90 Z1348 90),Z5827,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u109 Z2326 109),(R Z7328 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨Z500,Z4850,Z500,Z500⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z6258 u16 16) u30 30),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u49 Z2528 49),(R (R Z7656 u30 30) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3641⟩,⟨⟨(R Z747 u16 16),Z5035,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1899 45),Z6562,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R (R Z2810 u23 23) u56 56),Z3873⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R u22 Z1105 22),Z5720,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u107 Z2228 107),(R Z7004 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3183 u30 30)⟩,⟨⟨Z305,Z4646,Z305,Z305⟩,⟨(R u91 Z1397 91),(R Z5984 u88 88),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2358 109),(R Z7354 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3439⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4882,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1731,(R Z6314 u30 30),Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R Z7772 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3683⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z5207,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u104 Z1980 104),Z6648,(R u104 Z1980 104),(R u104 Z1980 104)⟩,(R u120 (R u104 Z2878 104) 120),Z3954⟩⟩,⟨⟨⟨Z173,Z4292,Z173,Z173⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5753 u96 96),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2246 43),(R Z7141 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3208⟩,⟨⟨Z354,Z4708,Z354,Z354⟩,⟨Z1466,(R Z6065 u30 30),Z1466,Z1466⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7397 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3498⟩,⟨⟨Z602,Z4936,Z602,Z602⟩,⟨Z1781,Z6386,Z1781,Z1781⟩,Z2664,Z3741⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5283,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u104 Z2079 104),(R Z6774 u16 16),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2978,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R Z5374 u96 96),Z1002,Z1002⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u65 Z221 65),Z4552,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1334 90),(R Z5788 u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u45 Z2311 45),(R Z7305 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3318⟩,⟨⟨(R u65 Z437 65),Z4777,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1572,Z6182,Z1572,Z1572⟩,⟨(R u113 Z2513 113),(R Z7588 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3614⟩,⟨⟨(R u109 Z660 109),(R Z5015 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u104 Z1869 104),(R (R Z6492 u64 64) u88 88),(R u104 Z1869 104),(R u104 Z1869 104)⟩,(R u120 Z2762 120),Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4210,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1040 u88 88),Z5407,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u43 Z2213 43),Z6967,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u22 Z263 22),Z4592,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 Z1352 90),Z5842,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2330 45),(R (R Z7333 u16 16) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3395⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨Z1630,(R Z6273 u16 16),Z1630,Z1630⟩,⟨(R u49 Z2532 49),Z7689,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩,⟨⟨Z773,Z5042,Z773,Z773⟩,⟨(R u109 Z1925 109),(R Z6574 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 (R u87 Z2820 87) 120),Z3877⟩⟩,⟨⟨⟨Z152,(R Z4273 u96 96),Z152,Z152⟩,⟨(R u22 Z1114 22),Z5727,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z2233 107),(R Z7015 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3189⟩,⟨⟨Z318,Z4656,Z318,Z318⟩,⟨(R u91 Z1410 91),Z6000,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R Z2381 u78 78),(R Z7360 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3455⟩,⟨⟨Z565,Z4889,Z565,Z565⟩,⟨Z1746,Z6330,Z1746,Z1746⟩,⟨(R u113 Z2605 113),(R Z7787 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5262,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1985 104),Z6694,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R u49 Z2902 49),Z3988⟩⟩,⟨⟨⟨Z178,Z4312,Z178,Z178⟩,⟨(R u22 Z1212 22),(R Z5759 u96 96),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7176 u16 16) u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z374 u16 16),Z4732,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1489 u30 30),Z6073,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨Z2477,Z7419,Z2477,Z2477⟩,Z3505⟩,⟨⟨Z610,Z4944,Z610,Z610⟩,⟨(R u43 Z1792 43),(R Z6404 u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u120 Z2673 120),Z3760⟩,⟨⟨(R u87 Z969 87),Z5291,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u120 (R u104 Z2083 104) 120),(R Z6797 u30 30),(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,(R u90 Z2990 90),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5305,Z989,Z989⟩,⟨(R u104 Z2088 104),(R Z6852 u30 30),(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z185,Z4517,Z185,Z185⟩,⟨Z1254,(R Z5766 u96 96),Z1254,Z1254⟩,⟨(R u107 Z2272 107),(R (R Z7229 u30 30) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3258⟩,⟨⟨Z381,Z4742,Z381,Z381⟩,⟨Z1501,Z6112,Z1501,Z1501⟩,⟨(R u49 Z2492 49),(R Z7452 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3553⟩,⟨⟨Z616,(R Z5002 u96 96),Z616,Z616⟩,⟨(R u107 Z1819 107),Z6422,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2714 113),Z3771⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1007,(R Z5381 u96 96),Z1007,Z1007⟩,⟨Z2155,(R (R Z6931 u16 16) u64 64),Z2155,Z2155⟩,Z3105⟩,⟨⟨(R u65 Z232 65),(R Z4564 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1341 90),Z5806,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2317 109),(R (R Z7319 u16 16) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3325⟩,⟨⟨(R u14 Z470 14),Z4788,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z6236 u16 16),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u113 Z2520 113),(R Z7603 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3619⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5022,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u104 Z1880 104),(R Z6534 u30 30),(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 Z2774 120),Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4228,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1084 87),(R Z5709 u96 96),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u43 Z2221 43),(R Z6980 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z296 u86 86),Z4620,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u90 Z1357 90),Z5868,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2335 45),(R (R Z7341 u16 16) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3418⟩,⟨⟨(R u43 Z530 43),(R Z4861 u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6296,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z7740 u30 30) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3672⟩,⟨⟨Z810,Z5056,Z810,Z810⟩,⟨(R Z1964 u40 40),(R Z6588 u30 30),(R Z1964 u40 40),(R Z1964 u40 40)⟩,(R u87 Z2831 87),Z3882⟩⟩,⟨⟨⟨Z161,Z4280,Z161,Z161⟩,⟨(R u87 Z1188 87),Z5737,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2238 107),(R Z7036 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3199⟩,⟨⟨(R u87 Z334 87),Z4676,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u60 Z1431 60),(R Z6037 u16 16),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7366 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3463⟩,⟨⟨(R Z586 u16 16),Z4903,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1771,(R Z6348 u64 64),Z1771,Z1771⟩,⟨(R u60 Z2636 60),(R (R Z7795 u30 30) u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3716⟩,⟨⟨Z883,(R Z5269 u96 96),Z883,Z883⟩,⟨(R Z2018 u40 40),(R Z6730 u64 64),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2946,(R Z4012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4079,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,Z5364,Z994,Z994⟩,⟨(R u120 (R u104 Z2092 104) 120),(R Z6885 u16 16),(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,(R u107 Z3042 107)⟩,⟨⟨Z189,Z4529,Z189,Z189⟩,⟨(R Z1279 u26 26),(R Z5772 u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z2300 45),(R Z7277 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3263⟩,⟨⟨Z390,Z4749,Z390,Z390⟩,⟨Z1514,(R Z6136 u30 30),Z1514,Z1514⟩,⟨(R u113 Z2506 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3589⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5006,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1853,(R Z6448 u64 64),Z1853,Z1853⟩,Z2731,Z3794⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,Z5391,Z1019,Z1019⟩,⟨Z2178,(R Z6937 u30 30),Z2178,Z2178⟩,(R u45 Z3115 45)⟩,⟨⟨Z247,(R Z4568 u96 96),Z247,Z247⟩,⟨(R u90 Z1345 90),Z5822,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u109 Z2323 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R u90 Z488 90),Z4797,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u91 Z1611 91),(R (R Z6248 u16 16) u88 88),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u49 Z2524 49),(R (R Z7651 u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3635⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z5028,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1890,Z6552,Z1890,Z1890⟩,Z2801,Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4234,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1099 22),(R Z5715 u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u43 Z2225 43),(R Z7000 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z300,Z4632,Z300,Z300⟩,⟨(R u91 Z1391 91),Z5972,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7349 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3434⟩,⟨⟨(R u107 Z547 107),(R Z4867 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6306,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7753 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3679⟩,⟨⟨(R Z825 u78 78),Z5202,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1969 u40 40),Z6616,(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u120 Z2871 120),Z3886⟩⟩,⟨⟨⟨Z166,Z4288,Z166,Z166⟩,⟨(R u87 Z1192 87),Z5745,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2243 43),(R (R Z7067 u16 16) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3205⟩,⟨⟨(R u87 Z346 87),Z4704,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 (R u90 Z1442 90) 91),Z6052,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨Z2435,(R (R Z7376 u16 16) u64 64),Z2435,Z2435⟩,Z3488⟩,⟨⟨(R Z591 u16 16),Z4931,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1778,Z6362,Z1778,Z1778⟩,(R Z2651 u56 56),Z3735⟩,⟨⟨(R u90 Z929 90),(R Z5275 u96 96),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R u104 Z2076 104),(R Z6766 u16 16),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u60 Z2958 60),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4087,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z5371,Z999,Z999⟩,⟨(R u104 Z2097 104),(R Z6908 u30 30),(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u60 Z3061 60)⟩,⟨⟨Z193,Z4545,Z193,Z193⟩,⟨(R u90 Z1286 90),(R Z5778 u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2308 45),(R Z7297 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z400 u88 88),(R Z4774 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1518,(R Z6172 u16 16),Z1518,Z1518⟩,⟨(R u113 Z2510 113),(R (R Z7538 u30 30) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3608⟩,⟨⟨(R u45 Z634 45),(R Z5012 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1862 u40 40),(R Z6464 u88 88),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u22 Z2752 22),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,Z5401,Z1031,Z1031⟩,⟨Z2205,(R Z6958 u64 64),Z2205,Z2205⟩,(R u45 Z3124 45)⟩,⟨⟨(R u14 Z258 14),(R Z4584 u96 96),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u90 Z1349 90),Z5831,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 Z2327 109),(R Z7330 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3392⟩,⟨⟨(R u90 Z501 90),Z4851,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z6260 u16 16) u30 30),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u49 Z2529 49),(R (R Z7657 u30 30) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3652⟩,⟨⟨(R Z748 u16 16),Z5036,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1905 45),(R Z6568 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u120 Z2815 120),Z3874⟩⟩,⟨⟨⟨Z146,Z4250,Z146,Z146⟩,⟨(R u22 Z1107 22),Z5723,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u107 Z2229 107),(R Z7005 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z307,Z4647,Z307,Z307⟩,⟨(R u91 Z1407 91),Z5990,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2360 109),(R Z7355 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3451⟩,⟨⟨(R u107 Z556 107),Z4883,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1742,(R Z6316 u30 30),Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R (R Z7775 u30 30) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5258 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z1981 104),Z6674,(R u104 Z1981 104),(R u104 Z1981 104)⟩,(R u120 (R u104 Z2880 104) 120),Z3970⟩⟩,⟨⟨⟨Z175,Z4294,Z175,Z175⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5754 u96 96),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2247 43),(R (R Z7144 u30 30) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3209⟩,⟨⟨Z356,Z4729,Z356,Z356⟩,⟨Z1477,(R Z6066 u30 30),Z1477,Z1477⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7402 u30 30),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3500⟩,⟨⟨Z603,Z4941,Z603,Z603⟩,⟨Z1782,Z6394,Z1782,Z1782⟩,(R u120 Z2666 120),Z3756⟩,⟨⟨(R Z960 u27 27),Z5284,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u104 Z2080 104),(R (R Z6778 u16 16) u64 64),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u90 Z2979 90),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4096,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R Z5375 u96 96),Z1003,Z1003⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6920 u16 16) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u65 Z225 65),(R Z4554 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1335 90),Z5790,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2312 45),(R (R Z7306 u16 16) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3319⟩,⟨⟨Z455,Z4778,Z455,Z455⟩,⟨Z1575,Z6194,Z1575,Z1575⟩,⟨(R u113 Z2515 113),(R Z7596 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩,⟨⟨(R u109 Z663 109),(R Z5016 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u104 Z1870 104),Z6494,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R u120 Z2763 120),Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4212,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1041 u88 88),Z5410,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u43 Z2214 43),(R Z6971 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z4596,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u90 Z1353 90),Z5852,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2331 45),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3397⟩,⟨⟨(R u43 Z516 43),Z4857,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z6280 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2549 113),(R Z7696 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3658⟩,⟨⟨Z774,Z5045,Z774,Z774⟩,⟨Z1939,(R Z6582 u30 30),Z1939,Z1939⟩,(R u120 Z2821 120),Z3878⟩⟩,⟨⟨⟨Z156,(R Z4274 u96 96),Z156,Z156⟩,⟨(R (R u22 Z1120 22) u30 30),Z5730,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨(R u107 Z2234 107),(R Z7021 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3195⟩,⟨⟨Z328,Z4668,Z328,Z328⟩,⟨(R u91 Z1411 91),Z6010,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7361 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3456⟩,⟨⟨Z567,Z4892,Z567,Z567⟩,⟨Z1754,Z6332,Z1754,Z1754⟩,⟨(R u113 Z2616 113),(R (R Z7790 u30 30) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1988,Z6696,Z1988,Z1988⟩,(R u49 Z2908 49),Z4006⟩⟩,⟨⟨⟨Z179,(R Z4513 u96 96),Z179,Z179⟩,⟨(R u22 Z1213 22),(R Z5760 u96 96),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u43 Z2251 43),(R Z7178 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4734,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1490 u30 30),(R Z6097 u64 64),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u104 Z2479 104),(R (R Z7425 u30 30) u88 88),(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3506⟩,⟨⟨Z612,Z4946,Z612,Z612⟩,⟨(R u43 Z1793 43),Z6406,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R Z2678 u124 124),Z3762⟩,⟨⟨(R u91 Z970 91),Z5297,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z2084 104),(R Z6809 u30 30),(R u104 Z2084 104),(R u104 Z2084 104)⟩,(R u90 Z2991 90),Z4044⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30242 ok30242)

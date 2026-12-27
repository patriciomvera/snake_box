import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s19236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102258876825624) (lf 57349) (lf 57349)) (node (lf 26941189349415) (lf 950352989393338382) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120967257) (lf 1062950678941237296) (lf 8120967257) (lf 8120967257)) (lf 3178765)) (node (node (lf 11476787339) (lf 1116994970222805022) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 8707493781512778776584) (lf 1531963) (lf 1531963)) (lf 16443580645) (lf 3490145)) (node (node (lf 12282159251) (lf 7600977387255553949740) (lf 12282159251) (lf 12282159251)) (node (lf 8412670170696942895236) (lf 8707601870102859120652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726061) (lf 112163272884254)) (node (node (lf 92919941079177) (lf 9371864826031473524794) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644899552838074382) (lf 7010528450110397169700) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16712130803) (lf 136350381572160))) (node (node (node (lf 7158066364012550996100) (lf 927851479636181016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622121) (lf 1004407181648838694) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826971) (lf 101167015624754) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 1155205) (lf 116554675683358) (lf 1155205) (lf 1155205)) (node (lf 1423172670715281452) (lf 765686707470549000) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 16577798375) (lf 3252619)) (node (node (lf 1269909) (lf 1144014369366392878) (lf 1269909) (lf 1269909)) (node (lf 57729259970569) (lf 8560081960708442816524) (lf 57729259970569) (lf 57729259970569)) (lf 17114718439) (lf 94562295316515)) (node (node (lf 90067113590792198824411146) (lf 1144026463994478656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448525) (lf 1044936279626416164) (lf 14027448525) (lf 14027448525)) (lf 141303956283577) (lf 954875284275494988))) (node (node (node (lf 13221666949) (lf 139646433230872) (lf 13221666949) (lf 13221666949)) (node (lf 1089973376418857106) (lf 122607358148656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2089183) (lf 1062963873617641552) (lf 2089183) (lf 2089183)) (lf 3424567)) (node (node (lf 113259295359110) (lf 1144006672785080360) (lf 113259295359110) (lf 113259295359110)) (node (lf 69823216705567) (lf 936849886690279432) (lf 69823216705567) (lf 69823216705567)) (lf 15638257833) (lf 3539327)) (node (node (lf 1351717) (lf 1117004865827602478) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 8560172032700990390284) (lf 13893214411) (lf 13893214411)) (lf 15906709681) (lf 13086752814)) (node (node (lf 59926672416811) (lf 9371900862525073948744) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400632900) (lf 1153055656032239652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140754267570412) (lf 109955994861592))) (node (node (node (lf 40134926082057) (lf 1144008871808172062) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107957927) (lf 129757338239036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 1071986461069115452) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 1712305) (lf 837764092986343468) (lf 1712305) (lf 1712305)) (node (lf 1614019) (lf 8707800026287440527368) (lf 1614019) (lf 1614019)) (lf 15906726091) (lf 116561319460888)) (node (node (lf 1035927981128999074) (lf 9371846809433940754486) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306155323589) (lf 738671706776043540) (lf 130306155323589) (lf 130306155323589)) (lf 7852679253) (lf 927848738104918074)) (node (node (lf 59927477723149) (lf 1144050653250650208) (lf 59927477723149) (lf 59927477723149)) (node (lf 974871) (lf 882798990016872490) (lf 974871) (lf 974871)) (lf 17249067257) (lf 94564442800152)))) (node (node (node (node (lf 1106053) (lf 954865381221548056) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 950352989795991572) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120901657) (lf 1044931877553012784) (lf 8120901657) (lf 8120901657)) (lf 3326223)) (node (node (lf 1155085) (lf 6442975262) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550600218) (lf 7674485120582419595272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15906676933) (lf 3195235)) (node (node (lf 1261056275853262868) (lf 9371864818334892130348) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 6912811079) (lf 828755799320117260) (lf 6912811079) (lf 6912811079)) (lf 1941677) (lf 13087014942)) (node (node (lf 128105521160359) (lf 1116994970223116346) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191291231262545068174) (lf 792723698397610020) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114783987) (lf 139648916504640))) (node (node (node (lf 2483101701) (lf 927853678659469336) (lf 2483101701) (lf 2483101701)) (node (lf 11879686313) (lf 116010826154026) (lf 11879686313) (lf 11879686313)) (node (lf 2056395) (lf 1153055656971763762) (lf 2056395) (lf 2056395)) (lf 3162407)) (node (node (lf 13758734477) (lf 774711497971826728) (lf 13758734477) (lf 13758734477)) (node (lf 35738356244511) (lf 828759097586614280) (lf 35738356244511) (lf 35738356244511)) (lf 16577781927) (lf 3449251)) (node (node (lf 10551960965571011592206) (lf 109955995140142) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455614661) (lf 882806691430170636) (lf 114912455614661) (lf 114912455614661)) (lf 16040960233) (lf 918828892922937388)) (node (node (lf 90068884532267569981440010) (lf 1144030862041055296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432137) (lf 882795691481989156) (lf 14027432137) (lf 14027432137)) (lf 8523833403) (lf 954876383787122766))) (node (node (node (lf 2617319431) (lf 900812289282998302) (lf 2617319431) (lf 2617319431)) (node (lf 7852236851) (lf 1071979318672736304) (lf 7852236851) (lf 7852236851)) (node (lf 1585320401457348688) (lf 936856480001851452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)) (node (node (lf 11879440521) (lf 1116985074618466344) (lf 11879440521) (lf 11879440521)) (node (lf 140200551866551) (lf 1098979473275912200) (lf 140200551866551) (lf 140200551866551)) (lf 128108474212521) (lf 13086474264)) (node (node (lf 774711505958748292) (lf 139646433230894) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893197963) (lf 8707800028486463782924) (lf 13893197963) (lf 13893197963)) (lf 17248886993) (lf 10939531310)) (node (node (lf 33538124898317) (lf 7822347340931912024140) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704738771093) (lf 1044926379994873894) (lf 134704738771093) (lf 134704738771093)) (lf 17181868268) (lf 774711497837576216))) (node (node (node (lf 11342520455) (lf 112155286683678) (lf 11342520455) (lf 11342520455)) (node (lf 105015777091735) (lf 950373883738456132) (lf 105015777091735) (lf 105015777091735)) (node (lf 8929278100447367282850) (lf 8707800059272789360708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539279)) (node (node (lf 1220629) (lf 9150422824656682041388) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 8707908112678497615880) (lf 46734412161093) (lf 46734412161093)) (lf 16040943787) (lf 136352529055768)) (node (node (lf 26940786663461) (lf 927843783054721082) (lf 26940786663461) (lf 26940786663461)) (node (lf 936861435992506508) (lf 828760197903564820) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712114405) (lf 1116994973108994106)) (node (node (lf 95119232770189) (lf 950373879711924232) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777863) (lf 140748897353770) (lf 1777863) (lf 1777863)) (lf 3187075) (lf 4295344152)))) (node (node (node (node (lf 1597573) (lf 109955995140120) (lf 1597573) (lf 1597573)) (node (lf 61026184060943) (lf 1004399484933111844) (lf 61026184060943) (lf 61026184060943)) (node (lf 136354006204616) (lf 8560172052492199690288) (lf 136354006204616) (lf 136354006204616)) (lf 3473689)) (node (node (lf 1207006484530044938) (lf 927851479636181022) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 102816351084699) (lf 738665109706276872) (lf 102816351084699) (lf 102816351084699)) (lf 15369543845) (lf 3309929)) (node (node (lf 1269787) (lf 954857685445673004) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 7674611223571009454092) (lf 15503843527) (lf 15503843527)) (lf 1957999) (lf 774711505823563816)) (node (node (lf 128105521160357) (lf 927851479636181056) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 8707655926492527198244) (lf 1712209) (lf 1712209)) (lf 16577781943) (lf 927851487487967304))) (node (node (node (lf 4630814725) (lf 1144026463994478616) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 950367284923760682) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 129754720993340) (lf 6510321749) (lf 6510321749)) (lf 3162411)) (node (node (lf 1171471) (lf 7527046293573482151976) (lf 1171471) (lf 1171471)) (node (lf 69823350956087) (lf 8560081958509419560968) (lf 69823350956087) (lf 69823350956087)) (lf 66527500509225) (lf 3187075)) (node (node (lf 86441664369572064459407374) (lf 136347495432238) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769540) (lf 882782497342455820) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 17248936169) (lf 107213927219244)) (node (node (lf 1053944578930204834) (lf 7822338331533634011208) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1728595) (lf 1071946878650122276) (lf 1728595) (lf 1728595)) (lf 2056379) (lf 116559172075604))) (node (node (node (lf 11208351879) (lf 837764092583575582) (lf 11208351879) (lf 11208351879)) (node (lf 4093943829) (lf 114361557999696) (lf 4093943829) (lf 4093943829)) (node (lf 106994141370981130044981282) (lf 140750642249788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497)) (node (node (lf 11879424137) (lf 954857684640055340) (lf 11879424137) (lf 11879424137)) (node (lf 17047216310) (lf 1044909887320457224) (lf 17047216310) (lf 17047216310)) (lf 136904835670185) (lf 107213926793240)) (node (node (lf 1026915284114751620) (lf 7822257256844736544822) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 738668408241160206) (lf 44535388872717) (lf 44535388872717)) (lf 1071986469257216176) (lf 139651063988270)) (node (node (lf 26941055082509) (lf 1117004865827766348) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098997070630109332) (lf 7674728331454972461094) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 14093884496544365527102) (lf 94561087356952))) (node (node (node (lf 13490266249) (lf 837769590141796382) (lf 13490266249) (lf 13490266249)) (node (lf 105015642841255) (lf 140753327775852) (lf 105015642841255) (lf 105015642841255)) (lf 7047258181) (lf 3391829)) (node (node (lf 14295408787) (lf 927836086473326636) (lf 14295408787) (lf 14295408787)) (node (lf 117111747322053) (lf 6125057699778824273932) (lf 117111747322053) (lf 117111747322053)) (lf 1639370194860933164) (lf 107213926793246)) (node (node (lf 57727649128487) (lf 1144016568389730362) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 101165002358804) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 112161125400640)) (node (node (lf 130304007577765) (lf 950352989259120652) (lf 130304007577765) (lf 130304007577765)) (node (lf 2023623) (lf 8560226092389193351210) (lf 2023623) (lf 2023623)) (lf 3252619) (lf 6442827800)))) (node (node (node (node (lf 1204363) (lf 6442975256) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 1062972118612672548) (lf 61026049777679) (lf 61026049777679)) (node (lf 1007691) (lf 8707800048277673082928) (lf 1007691) (lf 1007691)) (lf 3473695)) (node (node (lf 13758472331) (lf 1144024264971190302) (lf 13758472331) (lf 13758472331)) (node (lf 1126002723126591642) (lf 747672308961034248) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7047274567) (lf 3309933)) (node (node (lf 1269907) (lf 1144008871808598060) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 828759097855049740) (lf 1646665) (lf 1646665)) (lf 69826438094895) (lf 1144021519011135528)) (node (node (lf 8560081976655523119240) (lf 1144024264971190336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750395977) (lf 9002812838871671652388) (lf 53331750395977) (lf 53331750395977)) (lf 13872496543863466164312) (lf 1117002671837872200))) (node (node (node (lf 13221568645) (lf 116554675683352) (lf 13221568645) (lf 13221568645)) (node (lf 133603213631667) (lf 1071972721200316458) (lf 133603213631667) (lf 133603213631667)) (node (lf 778319) (lf 936856486981271620) (lf 778319) (lf 778319)) (lf 3178801)) (node (node (lf 43433863667727) (lf 9371720700947792756776) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638576148511) (lf 7674647250169005228040) (lf 34638576148511) (lf 34638576148511)) (lf 13282196222757367775272) (lf 3383707)) (node (node (lf 1351843) (lf 1117002666804314158) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 1071933684510588940) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17248936113) (lf 1144008874291871788)) (node (node (lf 1417261) (lf 927851480844189768) (lf 1417261) (lf 1417261)) (node (lf 1990867) (lf 8707745998485074772004) (lf 1990867) (lf 1990867)) (lf 16846315707) (lf 139648916504672))) (node (node (node (lf 7305658333200028598407) (lf 927836086473162782) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 17181696184) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 140751447654460) (lf 1876163) (lf 1876163)) (lf 3227973)) (node (node (lf 14027202701) (lf 7822239236948668891180) (lf 14027202701) (lf 14027202701)) (node (lf 1441187619047702576) (lf 7674701293364533772296) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7315742763) (lf 109964249595928)) (node (node (lf 100616656707719) (lf 918834384642506806) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344237589254090412032012) (lf 1062927584633257998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515) (lf 107214598045750)) (node (node (lf 59926672416781) (lf 1144027563506270286) (lf 59926672416781) (lf 59926672416781)) (node (lf 729111) (lf 8707655929791062081578) (lf 729111) (lf 729111)) (lf 9445881521099734106334) (lf 900814488306286616))) (node (node (node (lf 2885804043) (lf 900822184887795742) (lf 2885804043) (lf 2885804043)) (node (lf 136901614297257) (lf 630578718649188360) (lf 136901614297257) (lf 136901614297257)) (lf 7315693605) (lf 3375457)) (node (node (lf 2080579607) (lf 1144008871808335916) (lf 2080579607) (lf 2080579607)) (node (lf 117111747289221) (lf 738667308729532428) (lf 117111747289221) (lf 117111747289221)) (lf 1639370194458083372) (lf 107214866432030)) (node (node (lf 57727112224777) (lf 9371846811632964010042) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 8707610890496253411364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8121147447) (lf 116561319460928)) (node (node (lf 8707655931444491223180) (lf 116007872462860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973385289) (lf 828760199782613040) (lf 5973385289) (lf 5973385289)) (lf 3211529) (lf 900819985864507416))))) (node (node (node (node (node (lf 90117) (lf 900822184887795736) (lf 90117) (lf 90117)) (node (lf 34637904994347) (lf 1004399483456716814) (lf 34637904994347) (lf 34637904994347)) (node (lf 6510288921) (lf 140749837828144) (lf 6510288921) (lf 6510288921)) (lf 3195149)) (node (node (lf 13624270987) (lf 1144016568389681182) (lf 13624270987) (lf 13624270987)) (node (lf 34638710399019) (lf 1152998479547695112) (lf 34638710399019) (lf 34638710399019)) (lf 15638241477) (lf 3514795)) (node (node (lf 12282159239) (lf 7822338316140471222316) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172895966150788) (lf 1153011673955860492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1941733) (lf 113262784528414)) (node (node (lf 128104447402149) (lf 954865382027067450) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 8707628904894762926116) (lf 131405532717199) (lf 131405532717199)) (lf 17114800375) (lf 136347495456832))) (node (node (node (lf 1089541) (lf 109957605818392) (lf 1089541) (lf 1089541)) (node (lf 11215908654132681343016) (lf 950356289807319082) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728715) (lf 140749837844530) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 11610988677) (lf 1117009263874179102) (lf 11610988677) (lf 11610988677)) (node (lf 1564735) (lf 7231889363602151653384) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 3375481)) (node (node (lf 1269901) (lf 102258876825646) (lf 1269901) (lf 1269901)) (node (lf 57729796874249) (lf 8707655913298387664908) (lf 57729796874249) (lf 57729796874249)) (lf 16040911055) (lf 94568939257900)) (node (node (lf 90068884532267570048622626) (lf 113256140750912) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 14027448525) (lf 1062950678135930916) (lf 14027448525) (lf 14027448525)) (lf 136905641238713) (lf 112163273048140))) (node (node (node (lf 13221798021) (lf 1144050653250650136) (lf 13221798021) (lf 13221798021)) (node (lf 8929061901273685835922) (lf 1004407182319927344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12986944728738600517712) (lf 1098992670636671056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506487)) (node (node (lf 1171597) (lf 7600959370658021179432) (lf 1171597) (lf 1171597)) (node (lf 34638307647519) (lf 1044936277747367944) (lf 34638307647519) (lf 34638307647519)) (lf 128108608430249) (lf 107213658325027)) (node (node (lf 88255274378863047984037892) (lf 1144026463994478638) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 8707745985290935238668) (lf 15772262603) (lf 15772262603)) (lf 17248919761) (lf 109964249595950)) (node (node (lf 33538124898341) (lf 1117002666804510792) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762089264516544363790356) (lf 765703200144965670) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17181917428) (lf 112155286552600))) (node (node (node (lf 9740205152082650513412) (lf 102258474074142) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107957911) (lf 17181597756) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925315) (lf 140753326932028) (lf 1925315) (lf 1925315)) (lf 3359055)) (node (node (lf 936845489046913160) (lf 7600896322462261133356) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1630403) (lf 8781587002582412951560) (lf 1630403) (lf 1630403)) (lf 15906726059) (lf 10939531288)) (node (node (lf 1035920284480454790) (lf 1144014369366736950) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 9002749779680795328532) (lf 114912724033677) (lf 114912724033677)) (lf 8121131093) (lf 954865386523361338)) (node (node (lf 90673421238059478307602444) (lf 116009886015530) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038938879508502) (lf 936842186350624810) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2105599) (lf 1116987273641295896)))) (node (node (node (node (lf 1138821) (lf 102261024309272) (lf 1138821) (lf 1138821)) (node (lf 61026184060967) (lf 950352990869733412) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564368585) (lf 1062946276330930224) (lf 14564368585) (lf 14564368585)) (lf 3375385)) (node (node (lf 1206988890263601156) (lf 136347495432222) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015911276715) (lf 7674512142180183867400) (lf 105015911276715) (lf 105015911276715)) (lf 15906676901) (lf 3309923)) (node (node (lf 10330573011789929414664) (lf 7822347323339725979692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893181639) (lf 765688906493804556) (lf 13893181639) (lf 13893181639)) (lf 15906480301) (lf 136352529055774)) (node (node (lf 101716705222821) (lf 1144016568389992506) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092566125297806) (lf 7231916400593078714404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577880247) (lf 139646432993344))) (node (node (node (lf 4630585349) (lf 954875276826345496) (lf 4630585349) (lf 4630585349)) (node (lf 11879686313) (lf 116009885728810) (lf 11879686313) (lf 11879686313)) (node (lf 1663131) (lf 104465953177660) (lf 1663131) (lf 1663131)) (lf 3211559)) (node (node (lf 11610988677) (lf 6715389554328785485864) (lf 11610988677) (lf 11610988677)) (node (lf 69823350956091) (lf 792708305234821128) (lf 69823350956091) (lf 69823350956091)) (lf 15503777959) (lf 3473785)) (node (node (lf 10551960982613777399830) (lf 112155286831150) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147973) (lf 936849886958714892) (lf 128106595147973) (lf 128106595147973)) (lf 17248936173) (lf 927848737165393964)) (node (node (lf 102815948431499) (lf 136347495694400) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027432137) (lf 936838887815741476) (lf 14027432137) (lf 14027432137)) (lf 2089211) (lf 113262784675918))) (node (node (node (lf 4764803079) (lf 92365419511838) (lf 4764803079) (lf 4764803079)) (node (lf 3422855189) (lf 140752455073840) (lf 3422855189) (lf 3422855189)) (node (lf 1585320401457315920) (lf 1044942872669356092) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375425)) (node (node (lf 1450127) (lf 837764092583591980) (lf 1450127) (lf 1450127)) (node (lf 12819316918) (lf 140749837500424) (lf 12819316918) (lf 12819316918)) (lf 16712016073) (lf 94560953065496)) (node (node (lf 1026915284316102818) (lf 1144050653250650158) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8634004080183119200394) (lf 8707908114877520871436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17248886961) (lf 13087014958)) (node (node (lf 59927477723179) (lf 954875277631717452) (lf 59927477723179) (lf 59927477723179)) (node (lf 134704470204565) (lf 1062940778772791334) (lf 134704470204565) (lf 134704470204565)) (lf 2089087) (lf 92363272028184))) (node (node (node (lf 13490004103) (lf 6442827806) (lf 13490004103) (lf 13490004103)) (node (lf 135802505339063) (lf 1004417079266902084) (lf 135802505339063) (lf 135802505339063)) (node (lf 1876069) (lf 1153035866970128452) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 1677893651) (lf 9371783753541599313964) (lf 1677893651) (lf 1677893651)) (node (lf 55530505183301) (lf 6051171644292049518604) (lf 55530505183301) (lf 55530505183301)) (lf 16846250155) (lf 139651063988248)) (node (node (lf 22542605918217) (lf 954865381221597242) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 801722101559345172) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16712114389) (lf 1116999922454822970)) (node (node (lf 130303739125925) (lf 1004417075240370184) (lf 130303739125925) (lf 130303739125925)) (node (lf 2023641) (lf 8707718980185845383210) (lf 2023641) (lf 2023641)) (lf 3195139) (lf 109955994992664)))) (node (node (node (node (lf 1138823) (lf 112155286831128) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 116009483075620) (lf 61026049810471) (lf 61026049810471)) (node (lf 761931) (lf 8707746005082144538672) (lf 761931) (lf 761931)) (lf 3490073)) (node (node (lf 9887797121270128132100) (lf 954873077803057182) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 138001260109995) (lf 7674584199774221926408) (lf 138001260109995) (lf 138001260109995)) (lf 1892455) (lf 3342697)) (node (node (lf 2080595987) (lf 9150539918246993887276) (lf 2080595987) (lf 2080595987)) (node (lf 13893165191) (lf 8560054939110678544396) (lf 13893165191) (lf 13893165191)) (lf 69826438324303) (lf 878296496611885096)) (node (node (lf 128104447385737) (lf 954873077803057216) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523156041) (lf 1153018272636338212) (lf 44535523156041) (lf 44535523156041)) (lf 2039929) (lf 954873085252239432))) (node (node (node (lf 9463472261) (lf 954876376337989656) (lf 9463472261) (lf 9463472261)) (node (lf 3959873587) (lf 950373881993625642) (lf 3959873587) (lf 3959873587)) (node (lf 6510321741) (lf 130854232637500) (lf 6510321741) (lf 6510321741)) (lf 3195179)) (node (node (lf 43432789794827) (lf 7822194198753371848744) (lf 43432789794827) (lf 43432789794827)) (node (lf 35738356146207) (lf 8707655911099364409352) (lf 35738356146207) (lf 35738356146207)) (lf 13282196222757368004680) (lf 3219847)) (node (node (lf 303139) (lf 139646432968750) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 936825693676208140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040927441) (lf 1116987276527599660)) (node (node (lf 1053936882281627786) (lf 918844281589432392) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 696403) (lf 1098968476816998436) (lf 696403) (lf 696403)) (lf 17114816755) (lf 116561319559252))) (node (node (node (lf 13355835527) (lf 94562295316510) (lf 13355835527) (lf 13355835527)) (node (lf 7852236837) (lf 122609506648144) (lf 7852236837) (lf 7852236837)) (node (lf 1892581) (lf 1044949469739221052) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 14026907785) (lf 94564442816556) (lf 14026907785) (lf 14026907785)) (node (lf 35738356260913) (lf 1062924286098374664) (lf 35738356260913) (lf 35738356260913)) (lf 9150634525732254580904) (lf 13086605336)) (node (node (lf 88859811120685952419553314) (lf 837769592691966006) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928820162573) (lf 8707601871202370748430) (lf 59928820162573) (lf 59928820162573)) (lf 1153052362329948336) (lf 837769597188259894)) (node (node (lf 59926672416805) (lf 1144026463994642508) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098995421161226388) (lf 792726996932493354) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14093884494345342271550) (lf 819749693805658136))) (node (node (node (lf 900812293645844612) (lf 100059853537310) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505322675) (lf 6051162634893771505672) (lf 135802505322675) (lf 135802505322675)) (lf 7047258149) (lf 3359063)) (node (node (lf 14295408773) (lf 954857684640202796) (lf 14295408773) (lf 14295408773)) (node (lf 125907840344261) (lf 6272631652368769122316) (lf 125907840344261) (lf 125907840344261)) (lf 13429720636300764741676) (lf 10939121694)) (node (node (lf 57727112241161) (lf 7822320309438543102010) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806735) (lf 1098959680723976212) (lf 61028331806735) (lf 61028331806735)) (lf 8121147507) (lf 112163272884288)) (node (node (lf 130303739076749) (lf 950356287794053132) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630359) (lf 8707800044979138199594) (lf 1630359) (lf 1630359)) (lf 3293443) (lf 139646432821272)))) (node (node (node (node (lf 1335435) (lf 136347495432216) (lf 1335435) (lf 1335435)) (node (lf 61027123585039) (lf 140751649669156) (lf 61027123585039) (lf 61027123585039)) (node (lf 614427) (lf 8707908134668730171440) (lf 614427) (lf 614427)) (lf 3490079)) (node (node (lf 11610988683) (lf 954875276826345502) (lf 11610988683) (lf 11610988683)) (node (lf 4362575931) (lf 7674593206973476683784) (lf 4362575931) (lf 4362575931)) (lf 7047274535) (lf 3342701)) (node (node (lf 1269899) (lf 9372062976718496792620) (lf 1269899) (lf 1269899)) (node (lf 57729259986953) (lf 792710504258076684) (lf 57729259986953) (lf 57729259986953)) (lf 13503516619794991923246) (lf 107213926809644)) (node (node (lf 8560118009301034107016) (lf 954875276826345536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1513254010252525640) (lf 1153019372147982372) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 1693419988264484952) (lf 1144024269602144328))) (node (node (node (lf 11074117765) (lf 1117009263874179096) (lf 11074117765) (lf 11074117765)) (node (lf 837769598262853778) (lf 1098994318964588586) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1040479) (lf 1044942878038360132) (lf 1040479) (lf 1040479)) (lf 3211569)) (node (node (lf 9961593105863866925062) (lf 918826688060964904) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 69823216705591) (lf 101164197052424) (lf 69823216705591) (lf 69823216705591)) (lf 13282196222757233557544) (lf 3441023)) (node (node (lf 1368227) (lf 1144024264971190318) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 140746884087820) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040730801) (lf 1144008871808360492)) (node (node (lf 26941055131685) (lf 9150512912042392404040) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 8707800041680603316260) (lf 1728659) (lf 1728659)) (lf 16846250171) (lf 139651063988320))) (node (node (node (lf 1122313) (lf 954857684640038942) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 116012436029500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925351) (lf 1062977062656868412) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 1450121) (lf 819749696624312364) (lf 1450121) (lf 1450121)) (node (lf 175926223028272) (lf 7674728314962298044424) (lf 175926223028272) (lf 175926223028272)) (lf 7449960491) (lf 112163272884248)) (node (node (lf 127005875314855) (lf 954863182198341686) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 140747018305550) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846315699) (lf 102265520652346)) (node (node (lf 33538124849165) (lf 1117009263874277460) (lf 33538124849165) (lf 33538124849165)) (node (lf 778263) (lf 1153018273038991402) (lf 778263) (lf 778263)) (lf 9445881521099733975230) (lf 918828887084204056))) (node (node (node (lf 10403029131) (lf 918836583665713182) (lf 10403029131) (lf 10403029131)) (node (lf 16644513974) (lf 7231754255613330292744) (lf 16644513974) (lf 16644513974)) (lf 7852564549) (lf 3408225)) (node (node (lf 1677910023) (lf 7527172396562072010796) (lf 1677910023) (lf 1677910023)) (node (lf 8412670172896167502018) (lf 7010501415318493364236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1941739) (lf 10939269150)) (node (node (lf 57727649128457) (lf 7822338323837052616762) (lf 57727649128457) (lf 57727649128457)) (node (lf 100948774286038799349235726) (lf 6494019616045590200356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8523800691) (lf 10939531328)) (node (node (lf 1062946280693907596) (lf 122604942229516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8120901717) (lf 101166881407024) (lf 8120901717) (lf 8120901717)) (lf 3227913) (lf 918834384642424856))))) (node (node (node (node (node (lf 90119) (lf 918836583665713176) (lf 90119) (lf 90119)) (node (lf 61026184060971) (lf 1004407180038225934) (lf 61026184060971) (lf 61026184060971)) (node (lf 8120901705) (lf 882802288551755824) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 11476885643) (lf 109955995140126) (lf 11476885643) (lf 11476885643)) (node (lf 33539064487979) (lf 828740405888663560) (lf 33539064487979) (lf 33539064487979)) (lf 15638241445) (lf 3539297)) (node (node (lf 1261021641035644936) (lf 918828888426643500) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1630279) (lf 747674507984289804) (lf 1630279) (lf 1630279)) (lf 15906676941) (lf 116561319460894)) (node (node (lf 101716705222823) (lf 9150539925943575281722) (lf 101716705222823) (lf 101716705222823)) (node (lf 131405532684431) (lf 1153014974101405732) (lf 131405532684431) (lf 131405532684431)) (lf 16712130791) (lf 136352529055808))) (node (node (node (lf 872488965) (lf 1117002666804314136) (lf 872488965) (lf 872488965)) (node (lf 1369121227842879528) (lf 1004399485335765034) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 2056403) (lf 1098976173398392882) (lf 2056403) (lf 2056403)) (lf 3309861)) (node (node (lf 1417357) (lf 136347495694366) (lf 1417357) (lf 1417357)) (node (lf 35738356244535) (lf 7674611221371986198536) (lf 35738356244535) (lf 35738356244535)) (lf 16040911047) (lf 3408249)) (node (node (lf 1220749) (lf 102261024309294) (lf 1220749) (lf 1220749)) (node (lf 99135754527527676485877828) (lf 1153018271025725452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 17114718415) (lf 94562496806956)) (node (node (lf 90068884478223274941366282) (lf 116554675683392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448521) (lf 140749837729828) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812360920) (lf 1117004870861127756))) (node (node (node (lf 1105927) (lf 774711497837576222) (lf 1105927) (lf 1105927)) (node (lf 4094058533) (lf 1062965522348212272) (lf 4094058533) (lf 4094058533)) (node (lf 12986944728738600517712) (lf 882809985133166652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 14026924173) (lf 7600977385056530694184) (lf 14026924173) (lf 14026924173)) (node (lf 69823216672799) (lf 1062950676256882696) (lf 69823216672799) (lf 69823216672799)) (lf 15638241481) (lf 13086605347)) (node (node (lf 95119098552453) (lf 1144030862041055278) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980235) (lf 1153029266142167052) (lf 13758980235) (lf 13758980235)) (lf 17248919729) (lf 112163272884270)) (node (node (lf 24741897609229) (lf 1144024264971386952) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 882796790993616934) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17181917420) (lf 116553869934616))) (node (node (node (lf 9740205152083657170950) (lf 4295344158) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 135802102669491) (lf 17181696060) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925283) (lf 140753461166140) (lf 1925283) (lf 1925283)) (lf 3440975)) (node (node (lf 12013707411) (lf 7822257251347178405932) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 9002947931467330224136) (lf 1663171) (lf 1663171)) (lf 16846282987) (lf 13087014936)) (node (node (lf 1035927981061849222) (lf 900822184887844922) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 1153011674492731412) (lf 130305886822541) (lf 130305886822541)) (lf 16712114419) (lf 102265520914490)) (node (node (lf 97318390292645) (lf 950352988990685192) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777875) (lf 1044928579018129450) (lf 1777875) (lf 1777875)) (lf 17249067257) (lf 1144008871808172056)))) (node (node (node (node (lf 1204357) (lf 1116994970222805016) (lf 1204357) (lf 1204357)) (node (lf 34637904994319) (lf 1004396186398179364) (lf 34637904994319) (lf 34637904994319)) (node (lf 16711885013) (lf 140749300006960) (lf 16711885013) (lf 16711885013)) (lf 3408153)) (node (node (lf 1207006482449645572) (lf 139646432968734) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015911211163) (lf 6493992579054663139336) (lf 105015911211163) (lf 105015911211163)) (lf 16443547845) (lf 3178857)) (node (node (lf 1261056275853262856) (lf 927836087681400876) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15503794375) (lf 7010528436916257636364) (lf 15503794375) (lf 15503794375)) (lf 15906676909) (lf 139648916504606)) (node (node (lf 128104984289445) (lf 9372062984415078187066) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125265038) (lf 7674638258362913259556) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114783975) (lf 139651063988288))) (node (node (node (lf 2483134469) (lf 112156629106712) (lf 2483134469) (lf 2483134469)) (node (lf 1450157) (lf 122606955495466) (lf 1450157) (lf 1450157)) (node (lf 2056347) (lf 114361557975100) (lf 2056347) (lf 2056347)) (lf 3227943)) (node (node (lf 112711552835717) (lf 6862963506918730334248) (lf 112711552835717) (lf 112711552835717)) (node (lf 35738356211759) (lf 7231916385199915925512) (lf 35738356211759) (lf 35738356211759)) (lf 9076870068535266164902) (lf 3506553)) (node (node (lf 10551960982613777399822) (lf 116553870213166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107668906181) (lf 1062950676525318156) (lf 128107668906181) (lf 128107668906181)) (lf 16040960209) (lf 954857689941966892)) (node (node (lf 129205167038635) (lf 139646433230912) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712333) (lf 1044925280483246116) (lf 1712333) (lf 1712333)) (lf 2056435) (lf 1117005970372755534))) (node (node (node (lf 2617368583) (lf 94561087356958) (lf 2617368583) (lf 2617368583)) (node (lf 7852154917) (lf 122608298688574) (lf 7852154917) (lf 7852154917)) (node (lf 843877) (lf 1062957271447273532) (lf 843877) (lf 843877)) (lf 3440961)) (node (node (lf 1712271) (lf 94562295332908) (lf 1712271) (lf 1712271)) (node (lf 139650796044470) (lf 882780298319200264) (lf 139650796044470) (lf 139650796044470)) (lf 16712016041) (lf 94568939094040)) (node (node (lf 8412490009117514285188) (lf 837769590544482358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 1153049057351761932) (lf 1679437) (lf 1679437)) (lf 15638077617) (lf 136350381572142)) (node (node (lf 59926403964941) (lf 9150539935839179931724) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098997070630109380) (lf 1071947978161750054) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 14093884496544902529118) (lf 92365419511832))) (node (node (node (lf 110512261111943) (lf 136347495284766) (lf 110512261111943) (lf 110512261111943)) (node (lf 101717107859607) (lf 1062972121565462608) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315726437) (lf 8707908145663846449220) (lf 7315726437) (lf 7315726437)) (lf 3293521)) (node (node (lf 1677893637) (lf 900814488306450476) (lf 1677893637) (lf 1677893637)) (node (lf 97926681079912863791333380) (lf 639588116927201292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772246187) (lf 107213658325022)) (node (node (lf 57727112241189) (lf 102261024358458) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062962225558880396) (lf 9002812830075578630164) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16443547861) (lf 109962102112320)) (node (node (lf 130303739125901) (lf 950349690724188172) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728711) (lf 7674728333653995716650) (lf 1728711) (lf 1728711)) (lf 3219847) (lf 112155286683672)))) (node (node (node (node (lf 1204359) (lf 113254932676632) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 122606552842276) (lf 61026049810447) (lf 61026049810447)) (node (lf 1007709) (lf 1153029268558086192) (lf 1007709) (lf 1007709)) (lf 3359007)) (node (node (lf 1207006484530044932) (lf 109957605818398) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1126004372998078618) (lf 8707601867903835865096) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449944167) (lf 3178861)) (node (node (lf 2080595979) (lf 9371900847131911159852) (lf 2080595979) (lf 2080595979)) (node (lf 15503777927) (lf 8707628891700623392780) (lf 15503777927) (lf 15503777927)) (lf 69826438324271) (lf 900827139132686376)) (node (node (lf 101716705222793) (lf 109957605818432) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750412365) (lf 828760198977306660) (lf 53331750412365) (lf 53331750412365)) (lf 1693419988264583272) (lf 109962102308936))) (node (node (node (lf 10000343173) (lf 113256140750872) (lf 10000343173) (lf 10000343173)) (node (lf 7718002739) (lf 1044951123436044330) (lf 7718002739) (lf 7718002739)) (node (lf 6241820749) (lf 17181376572) (lf 6241820749) (lf 6241820749)) (lf 3309867)) (node (node (lf 25840603750407) (lf 774711501327269928) (lf 25840603750407) (lf 25840603750407)) (node (lf 69823350956079) (lf 1153018270757289992) (lf 69823350956079) (lf 69823350956079)) (lf 13282196222757368004648) (lf 3416479)) (node (node (lf 319523) (lf 927851479636181038) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 1044912086343712780) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040927409) (lf 1116999921515298860)) (node (node (lf 8633913990596238000266) (lf 9150503904843137646664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1745107) (lf 140748494700580) (lf 1745107) (lf 1745107)) (lf 17114816747) (lf 136350381572192))) (node (node (node (lf 11208417415) (lf 900814488306286622) (lf 11208417415) (lf 11208417415)) (node (lf 7852236821) (lf 17181376595) (lf 7852236821) (lf 7852236821)) (node (lf 1925349) (lf 1062963868517138492) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 1450125) (lf 1116987273641312300) (lf 1450125) (lf 1450125)) (node (lf 1441187619047702576) (lf 1071931485487333384) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1925227) (lf 10939269144)) (node (node (lf 88859811084653856798556166) (lf 9371783759039157452854) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 792711603769704462) (lf 59928551661581) (lf 59928551661581)) (lf 1153052362061512880) (lf 878304194132918326)) (node (node (lf 33538393350157) (lf 9371900865823608832078) (lf 33538393350157) (lf 33538393350157)) (node (lf 729159) (lf 7231916403891613597738) (lf 729159) (lf 729159)) (lf 115457101795695841518534718) (lf 837764092583575576))) (node (node (node (lf 1006739467) (lf 1144014369366392862) (lf 1006739467) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 6493884492663606050824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7852630117) (lf 3424599)) (node (node (lf 116558232961156) (lf 94564442964012) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377215173) (lf 6493992581253686394892) (lf 125908377215173) (lf 125908377215173)) (lf 1639370194860736556) (lf 13086605342)) (node (node (lf 26940786647049) (lf 900822186498523194) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028197556239) (lf 140747420958740) (lf 61028197556239) (lf 61028197556239)) (lf 8523817079) (lf 113262784528448)) (node (node (lf 792728653582860428) (lf 1004399483322499084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002143725928598) (lf 8707908131370195288106) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3350935) (lf 837769590141796376)))) (node (node (node (node (lf 1597579) (lf 139646432968728) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 950352991003951142) (lf 1450033) (lf 1450033)) (node (lf 1007643) (lf 1153049059767681072) (lf 1007643) (lf 1007643)) (lf 3522847)) (node (node (lf 13758472331) (lf 112156629106718) (lf 13758472331) (lf 13758472331)) (node (lf 35738222026797) (lf 8707610875103090622472) (lf 35738222026797) (lf 35738222026797)) (lf 7449927719) (lf 3342703)) (node (node (lf 1532059) (lf 100059853537326) (lf 1532059) (lf 1532059)) (node (lf 57729796874309) (lf 7231916387398939181068) (lf 57729796874309) (lf 57729796874309)) (lf 17114718443) (lf 837764099630121004)) (node (node (lf 1400875) (lf 112156629106752) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076936) (lf 101166076100644) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1693419988130267224) (lf 927853686511222860))) (node (node (node (lf 13221601413) (lf 1144030862041055256) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376620322978) (lf 140751649718314) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778271) (lf 1062957276547874884) (lf 778271) (lf 778271)) (lf 3244337)) (node (node (lf 13892706443) (lf 927833887449923624) (lf 13892706443) (lf 13892706443)) (node (lf 34638576082975) (lf 855785093397463048) (lf 34638576082975) (lf 34638576082975)) (lf 16712016103) (lf 3473791)) (node (node (lf 1400995) (lf 954875276826345518) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 8707718963693170966540) (lf 1663051) (lf 1663051)) (lf 17248919785) (lf 1144021519279570988)) (node (node (lf 33538393350187) (lf 9371873840927309676616) (lf 33538393350187) (lf 33538393350187)) (node (lf 1744981) (lf 8707908128071660404772) (lf 1744981) (lf 1744981)) (lf 17249034477) (lf 94560953024536))) (node (node (node (lf 40133852209159) (lf 94564442800158) (lf 40133852209159) (lf 40133852209159)) (node (lf 11437512784544503480342) (lf 122609505796156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990887) (lf 1071984262045827132) (lf 1990887) (lf 1990887)) (lf 3424585)) (node (node (lf 1712265) (lf 9150404810258172526636) (lf 1712265) (lf 1712265)) (node (lf 1597507) (lf 8707745983091911983112) (lf 1597507) (lf 1597507)) (lf 16040960235) (lf 113262784528408)) (node (node (lf 127005875298439) (lf 100062001102902) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827939107644646129676) (lf 6567779561946705330196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 9224480056519836713138) (lf 900827140340645946)) (node (node (lf 59927477723173) (lf 1144030862041153620) (lf 59927477723173) (lf 59927477723173)) (node (lf 974919) (lf 101166478753834) (lf 974919) (lf 974919)) (lf 9445881521099197104318) (lf 927836086473162776))) (node (node (node (lf 11476770955) (lf 954865381221548062) (lf 11476770955) (lf 11476770955)) (node (lf 136351858475176) (lf 7674476113383164837896) (lf 136351858475176) (lf 136351858475176)) (lf 7852564517) (lf 3440993)) (node (node (lf 3691192343) (lf 7600959372857044434988) (lf 3691192343) (lf 3691192343)) (node (lf 7822338331541218279556) (lf 7674584201973245181964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906726093) (lf 13086752798)) (node (node (lf 97318121824421) (lf 918836585008037946) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465358) (lf 828755800930730020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800679) (lf 13087014976)) (node (node (lf 1062944631225090188) (lf 1062965519932293132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973385241) (lf 936849889374634032) (lf 5973385241) (lf 5973385241)) (lf 3293449) (lf 100062001020952))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927843783054671896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 1071979316391034894) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973286937) (lf 936845484885508144) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 13624500363) (lf 112155286831134) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665754) (lf 639585917903945736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16443613413) (lf 3162467)) (node (node (lf 10330573011789929414664) (lf 9150503889449974857772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302198343) (lf 6494019602851450667020) (lf 5302198343) (lf 5302198343)) (lf 1941709) (lf 10939531294)) (node (node (lf 128104984289447) (lf 9371900854828492554298) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125297862) (lf 828759099465662500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130743) (lf 139646432968739))) (node (node (node (lf 1409359877) (lf 1144024264971190296) (lf 1409359877) (lf 1409359877)) (node (lf 1369129474381414440) (lf 950357389318963242) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1728667) (lf 140749434224690) (lf 1728667) (lf 1728667)) (lf 3326245)) (node (node (lf 1679501) (lf 139646433230878) (lf 1679501) (lf 1679501)) (node (lf 35738356244527) (lf 8560054936911655288840) (lf 35738356244527) (lf 35738356244527)) (lf 16040911015) (lf 3424633)) (node (node (lf 10335977612) (lf 1144016568389681198) (lf 10335977612) (lf 10335977612)) (node (lf 99135754527523827993837576) (lf 101164465487884) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1144045712696983758) (lf 107213926957100)) (node (node (lf 90068884532266470469812234) (lf 1117009263874179136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712335) (lf 855774093315112996) (lf 1712335) (lf 1712335)) (lf 2056315) (lf 1144026468625399884))) (node (node (node (lf 1006706695) (lf 837761893560287262) (lf 1006706695) (lf 1006706695)) (node (lf 4094058517) (lf 1062972119417978928) (lf 4094058517) (lf 4094058517)) (node (lf 1585320401457348696) (lf 1062953972912341052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195197)) (node (node (lf 1171593) (lf 918826689403387944) (lf 1171593) (lf 1171593)) (node (lf 69823216607263) (lf 1071957875511640072) (lf 69823216607263) (lf 69823216607263)) (lf 15638241449) (lf 10938990616)) (node (node (lf 125905692598437) (lf 136347495694382) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772278987) (lf 8560226075896518934540) (lf 15772278987) (lf 15772278987)) (lf 15906513073) (lf 116561319460910)) (node (node (lf 59926403964965) (lf 9372062992111659581512) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307415701) (lf 936839987327369254) (lf 119311307415701) (lf 119311307415701)) (lf 16779215084) (lf 6442696728))) (node (node (node (lf 9740205152083657170948) (lf 109955994992670) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015777091751) (lf 1071979319612260414) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990851) (lf 140753863868476) (lf 1990851) (lf 1990851)) (lf 3457359)) (node (node (lf 12013756563) (lf 837764095133827116) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 1153035862943596552) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 136350381572120)) (node (node (lf 1384489) (lf 918836583665762362) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697860) (lf 828759098391920660) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16443662549) (lf 107214866743354)) (node (node (lf 97318390292621) (lf 1004410478170505224) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827033) (lf 1062942977796046890) (lf 1827033) (lf 1827033)) (lf 2105593) (lf 102258474074136)))) (node (node (node (node (lf 1335429) (lf 1144016568389681176) (lf 1335429) (lf 1335429)) (node (lf 61027123601455) (lf 950356289404665892) (lf 61027123601455) (lf 61027123601455)) (node (lf 16711885001) (lf 7674728336952530599984) (lf 16711885001) (lf 16711885001)) (lf 3424537)) (node (node (lf 9887797121270128132100) (lf 918844280247222302) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 138001528610987) (lf 828752500516749320) (lf 138001528610987) (lf 138001528610987)) (lf 16443547813) (lf 3211625)) (node (node (lf 1261056275853246472) (lf 9371873825534146887724) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13490512007) (lf 7231889365801174908940) (lf 13490512007) (lf 13490512007)) (lf 15906480301) (lf 139651063988254)) (node (node (lf 101716168319113) (lf 918844280247222336) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 8560081973902582349860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114783927) (lf 918844288233209928))) (node (node (node (lf 4630618117) (lf 1117004865827602456) (lf 4630618117) (lf 4630618117)) (node (lf 1450153) (lf 950363986388828202) (lf 1450153) (lf 1450153)) (node (lf 1126021966727823514) (lf 127555697705020) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3326247)) (node (node (lf 13758734477) (lf 774711499179786280) (lf 13758734477) (lf 13758734477)) (node (lf 35738356211743) (lf 7674638242969750470664) (lf 35738356211743) (lf 35738356211743)) (lf 1908841) (lf 3539321)) (node (node (lf 10551960982613777367054) (lf 6442975278) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595131529) (lf 855760899175579660) (lf 128106595131529) (lf 128106595131529)) (lf 16040960177) (lf 94568939520044)) (node (node (lf 837764100167843978) (lf 1144050653250650176) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712329) (lf 1062939679261163556) (lf 1712329) (lf 1712329)) (lf 2056427) (lf 1144027568137027662))) (node (node (node (lf 11208302727) (lf 819749693805658142) (lf 11208302727) (lf 11208302727)) (node (lf 7852154901) (lf 122608701341764) (lf 7852154901) (lf 7852154901)) (node (lf 876645) (lf 1071964470836232252) (lf 876645) (lf 876645)) (lf 3473729)) (node (node (lf 1155209) (lf 918828887084220460) (lf 1155209) (lf 1155209)) (node (lf 17047216314) (lf 936823494652952584) (lf 17047216314) (lf 17047216314)) (lf 15638012073) (lf 94562496643096)) (node (node (lf 1026913085091496068) (lf 7527109351664846848054) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928820162629) (lf 1153051256375050252) (lf 59928820162629) (lf 59928820162629)) (lf 17248690353) (lf 136352529055790)) (node (node (lf 33538393350181) (lf 9371900864724097204300) (lf 33538393350181) (lf 33538393350181)) (node (lf 972894631594852500) (lf 140748628918310) (lf 972894631594852500) (lf 972894631594852500)) (lf 14093884496544902398014) (lf 1144006672784883736))) (node (node (node (lf 11342520453) (lf 139646432821278) (lf 11342520453) (lf 11342520453)) (node (lf 135802102669479) (lf 140752455336016) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852597349) (lf 8707908152260916215888) (lf 7852597349) (lf 7852597349)) (lf 3375445)) (node (node (lf 5704458261) (lf 918828887084367916) (lf 5704458261) (lf 5704458261)) (node (lf 97926681115943859833552900) (lf 8707502790911056789516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1941613) (lf 94568939094046)) (node (node (lf 26940786663433) (lf 1116994970222854202) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027648652) (lf 1153019371074240532) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1117027414004498644) (lf 109964249595968)) (node (node (lf 97318390243469) (lf 1004392886252634124) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827015) (lf 8560172049193664806954) (lf 1827015) (lf 1827015)) (lf 3227907) (lf 116553870065688)))) (node (node (node (node (lf 1597575) (lf 116553870213144) (lf 1597575) (lf 1597575)) (node (lf 61027123585063) (lf 1062965521542905892) (lf 61027123585063) (lf 61027123585063)) (node (lf 761883) (lf 8560226095687728234544) (lf 761883) (lf 761883)) (lf 3440927)) (node (node (lf 1155211) (lf 1117002666804314142) (lf 1155211) (lf 1155211)) (node (lf 1126004372998013082) (lf 828753600028393480) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7986815079) (lf 3244397)) (node (node (lf 3959676955) (lf 1116987273641721900) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 1153014972490792972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826438291535) (lf 918841537642201128)) (node (node (lf 128105521160329) (lf 1117002666804314176) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412361) (lf 801730897652367396) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583256) (lf 109964249792584))) (node (node (node (lf 11074084997) (lf 1144027563506122776) (lf 11074084997) (lf 11074084997)) (node (lf 102816619585683) (lf 1062965521945559082) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 140750240546878) (lf 794719) (lf 794719)) (lf 3457325)) (node (node (lf 43432789794823) (lf 9150359772062875484200) (lf 43432789794823) (lf 43432789794823)) (node (lf 69823350956063) (lf 828760197098258440) (lf 69823350956063) (lf 69823350956063)) (lf 13282128667113555558440) (lf 3359103)) (node (node (lf 352291) (lf 109957605818414) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 1062926485121630220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 17248936145) (lf 1144008871808172067)) (node (node (lf 1053944578863022218) (lf 7822347338732888768584) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728707) (lf 8707718976887310499876) (lf 1728707) (lf 1728707)) (lf 17114816699) (lf 136352529055840))) (node (node (node (lf 13356032135) (lf 918828887084204062) (lf 13356032135) (lf 13356032135)) (node (lf 7852040213) (lf 17181597880) (lf 7852040213) (lf 7852040213)) (node (lf 1990885) (lf 1071971067906097212) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 1712269) (lf 6863008545114027376684) (lf 1712269) (lf 1712269)) (node (lf 175926223028284) (lf 140746615652360) (lf 175926223028284) (lf 175926223028284)) (lf 7449976939) (lf 13086752792)) (node (node (lf 88859811120682653817520134) (lf 900819985864589366) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939109294114947140) (lf 101164599705614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1153051262549885104) (lf 100066497396790)) (node (node (lf 59927477755949) (lf 1117005965339394126) (lf 59927477755949) (lf 59927477755949)) (node (lf 974937) (lf 8560081977201117233194) (lf 974937) (lf 974937)) (lf 141304358887615) (lf 94562295316504))) (node (node (node (lf 2885787659) (lf 102258876825630) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 828739306377019400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315693637) (lf 3318163)) (node (node (lf 1237015) (lf 1116987273641459756) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 828752500785184780) (lf 117111478853765) (lf 117111478853765)) (lf 13429720636300764741676) (lf 102265520603166)) (node (node (lf 57727649128485) (lf 9150485882748046737466) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197523471) (lf 747687702123823140) (lf 61028197523471) (lf 61028197523471)) (lf 8121147495) (lf 116559171977280)) (node (node (lf 1062946280693907620) (lf 122607895674892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288981) (lf 1153051258388316202) (lf 6510288981) (lf 6510288981)) (lf 3178761) (lf 100059853537304)))) (node (node (node (node (lf 1335443) (lf 918844280247222296) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 1004399485067329574) (lf 35737416622125) (lf 35737416622125)) (node (lf 2056415) (lf 1153051258790969392) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 112711552835723) (lf 113256140750878) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362575917) (lf 828755799051681800) (lf 4362575917) (lf 4362575917)) (lf 16040927463) (lf 3482023)) (node (node (lf 12550627467) (lf 100062001020974) (lf 12550627467) (lf 12550627467)) (node (lf 44535120437257) (lf 7674638245168773726220) (lf 44535120437257) (lf 44535120437257)) (lf 16040943823) (lf 878304193461829676)) (node (node (lf 32438747504683) (lf 1117004865827602496) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513262256791060552) (lf 936849888569327652) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 141303956283625) (lf 954875282128011340))) (node (node (node (lf 11074183301) (lf 136347495694360) (lf 11074183301) (lf 11074183301)) (node (lf 1089971177395601554) (lf 116010288382000) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827023) (lf 1044949475108126800) (lf 1827023) (lf 1827023)) (lf 3359031)) (node (node (lf 13892706439) (lf 918826688061112360) (lf 13892706439) (lf 13892706439)) (node (lf 69823216705583) (lf 882806691161735176) (lf 69823216705583) (lf 69823216705583)) (lf 15638257865) (lf 3506559)) (node (node (lf 1466531) (lf 112156629106734) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 7674728317161321299980) (lf 5302231115) (lf 5302231115)) (lf 15906709713) (lf 107214866432046)) (node (node (lf 26941055131661) (lf 954873078608461896) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135043605) (lf 1153051257985663012) (lf 64327135043605) (lf 64327135043605)) (lf 17248985325) (lf 102258473943064))) (node (node (node (lf 40133852209157) (lf 1116987273641295902) (lf 40133852209157) (lf 40133852209157)) (node (lf 105015777091763) (lf 129756532932668) (lf 105015777091763) (lf 105015777091763)) (node (lf 1892547) (lf 140753058463804) (lf 1892547) (lf 1892547)) (lf 3457353)) (node (node (lf 14027202697) (lf 9371765739143089799212) (lf 14027202697) (lf 14027202697)) (node (lf 565315) (lf 8560226073697495678984) (lf 565315) (lf 565315)) (lf 16846266603) (lf 116559171977240)) (node (node (lf 819747502366670982) (lf 1144014369366474806) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 112713566560397) (lf 828752501322055700) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 918841538850160698)) (node (node (lf 59926403915789) (lf 9372062998708729348180) (lf 59926403915789) (lf 59926403915789)) (node (lf 581655) (lf 855777391849996330) (lf 581655) (lf 581655)) (lf 9408965512754617893054) (lf 954857684640038936))) (node (node (node (lf 13624254603) (lf 102261024309278) (lf 13624254603) (lf 13624254603)) (node (lf 16644513960) (lf 8559919828922833928200) (lf 16644513960) (lf 16644513960)) (lf 15906709733) (lf 3473761)) (node (node (lf 3691241495) (lf 900814489917128748) (lf 3691241495) (lf 3691241495)) (node (lf 8412634141899923931268) (lf 8560027917512914272268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726061) (lf 109964249595934)) (node (node (lf 101716168335525) (lf 9150503897146556252218) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929432590) (lf 765702100633337892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523800631) (lf 136347495432227)) (node (node (lf 1062946280693858444) (lf 1062972117002059788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510288969) (lf 1044936280431722544) (lf 6510288969) (lf 6510288969)) (lf 3326217) (lf 1144014369366392856))))))
set_option maxRecDepth 524288 in
private def p19236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec01f8a7d06de2a2c1aa824f119e2ae4560826102c90a861348ae515c204e426a84d9154a09e463e814884f32b840498aaf027207a45678a7d049209545608ab9151600fc0a78457090a12440a18adf15b60dbc130825f06aa2a6c13c8ad884d32b840498aaf0272123c0a7800d0022008c01d8043007e29f456d836f15160d5413484d509ae13645718aa5159e091c5608ab90ab232e411f84690516098424f8ad915362b7c13cc171040e22ea134cae108ee0d5416f848f012613cc34b85f10cb20bbc1de8acf048e2b0455c8ca10b4616842ab40e7958209e40738ab905422b3c1248ae501262abc0c88adf02fe2a6c24d816704d2054c26fcccd0c5109a612c8268894b091c56744678c7a054c1c2c5f10c590c5e09c815109222b6c2458ae101262abc53e836f06aa1ca465242a18372024c557813919660544245846715c10a460dc8093155e04e4005807d02a229f424581d915c109e60738ab90126014c0d1820084d70d341aa8c9515b5014e0498aaf02722b040bf8a9b041608245718a8909d202040db8acf04922b94029826995ce168413d4053891e0a4456c8093155e04e44f489eb051a0b241478acf048e2b04545817f032209e4134826b007e2a6c0a8820b041206b45718a8900a615bc22e8527070610ba029c3c907960fd419a82e300a60e1425283168523024c55782071536068e0bf8ac081cf024c557813901ce2a2c01f80e5034611940a884570916050c570829108ce0a8410181b31932020456c820d1511119e0eb8ace8543059c111863b0bda191c1508ace8523039c5458139007e068c0a884570286024c5578acf05a62b0412f8ad88347039c5458167012604e40d18aa5158205fc0c882911536080456f82590342126c0a186310ab217a4572868d08de12d42c9827a8527137c270842e834306e404981a1155d080e5528aaf0402080c1388ad885232a940dc8167012618cc55741a381ce2a2c072813903d6068c65c82410ab6171a0d1c1eb159e051c0dc80e5007e059c0498aaf02720a2c1498291035606b456c82d30346119c0108045158205fc0c88a9b15be081c24d8155044609de31486b10c71068e0498aaf159e2b6416985c70272050c56c80e5007e27a44f581a304c60996172842e84c711a4010815d08d200842c8810304ed068e09c814301ca00fc0498aaf13d227ac0bf826304ca2a6c07a820707921d041fa8469062a0082073c16701262abc07481a3154a32d40dc81e9159e09545608ae502fe2a6c073828b15b2081c16982230c7617b432382a081cf04e465c80e7024d32d665a813902a2002c0068cc9048211840da4cc98272054401d80e90522049a659c03b14fa024c55781d5159d068e6648259034632ca666c5e90c720892659ccb30272123c2ac8151001a08fa0d1c19d012606e4560817f0322080456f8ccd15c2136423681a30c6217a434a8c7e999b2b3c665c25515ca16fc5734cc9833a059c0498aaf199206e4560863382fe064454d820115be126c0a9862b0bda18cc0d0c1a1034629f426c81f315c13326560819d02ce024c557813902fe064454d820115be126c0a9862b0bda18cc0d08a7d007605442458ae109b207040d141a180ee06fc0d04cc78d6618ca662c0090016058c22d81b288d732bc56d8139029611ac0a44cc389c606ca660c1390016054265fc11d052932f609c815099770b84021849105fd32b6170804309220c02114c139090a052a0c5c6b10c61024e04981390315024e09c81f103de07945708acf14fa2a94049822915b61244656814e99570d141b54ca99926049a34cc6990c0319dc30344f788160f420d3c1a70c0218c21dfc6050d421962114c1ef14fa00bc0f88ae106aa11dc16f8acf03ca2a94049807709b204dc0dc81390452053c22b848f15ca13dc34a86970bd217c43188659034e0bbc1408285077e2ae46558a8a8c0317a4654409380ee136409b81b9027200340118043007e2b6c54582df08ee0d5404986010c0a17a42f886310cb2069c1778281050a0efc55c8ae519731564120446b807e2a2c01d8a7d0046002c16f813908aa11ac245848f15c22b941aa83bf05de19642f8860503662a9403b81cd012532de09c8148995f04e402184910299188e34b86a10c45062e6578a8b1582062c0a58cb5891e32ce5728cb184aa2b3a657c03f029232b60c58ac099570394120472981021ca40a88455036532a63008092919f2a6c394821d119e0804104820b15122b8c0408ca789d206ca652c21d01c5328e35c8614994315642b74c9f8092126c0aa4c9d810e10ba64dc08109c606da100ca9b155e08045524c8f887e323a64cc13f0516090423081b0992f0a6419dc5bb0b7211a219ac33b07d20cd264ac2e10796123418144e7827212440a844e589ce13942174c938232046c01044bb8cf612e635a8670889b12ec22684b899230cfc1ac43db87c20f6c2e74c8f86160e32646c5b10b8d322e1a08366991313a40db4c878c2a1ae43054c858b9e320e30d86830d7d32060d781b3023a13ac276842e8cd7195c359866a98ff13642784c7d801606ca63dc29b05ad1436280850d08d131e6119825a98ef10242cb4c75855e110a639c43707ee10c4223444381fe04aa03fc403088501ee03d807f085d1196232845518e300fc0a8414381ca08fa099c1330285) (ReplayFast.packedGroup 6 0x10bc0438c8098fb31f42cb4ccd8802333230ac8b5115e0b34151861511720b2442288ad0f931c4c45b8401086e1f2407c8c7f18f518561518713116e22d445784370aea185445685a9116333442e74615916a211438988b70aea0a8c20084370b621f2407c86150d721a8c33c88b10b2d185630a86b7025610742e74cd5821211d42cb4c85990a04aa669c2c90941334635b86b90c9631ea571c575055618c2455c12b0bd60b6a352c4b90d4913de1da84f6847708ec12d463f8d7218fa11dc23b0c7d19ce35c867307c5196e2c4858d08d10b3645588b50f920b3442285e3115e0abc45a843711722b8c45685b119a21ae430a86b70886107432d4cd18e2622dc20084370af21a8c33c8c771163111c2af84330b8e141c4584c7d84aa0422166c8ab0f921c4c13e88b7080210dc4578579108a0abc61b82cd0abe31dc35186a70d721aa430a867d18fa110a166cc950b8616ac1664647883a191a667c55f0b2d195635384330d5219f422346538caa194a666cc730d021a0c3568ccb8ac6165a664c6bd0ccf1a7c3334cb9814e141c1d6836a98f315e463c47138bce1c4a65ac3b9085d0e361d3838c996713ec2d785c0919f192c32886b90d06185434088cf025532c631980f90d0a04ac30ec6550c3932961298b9a8c831aa43204ca18212326633e8ad98d52183a2c0c5850b0211a2389c8af108a2b6445c82b70e26325464c88ad05ae16a408b864b0c071ae43014ae38b522b8c641864699330a6c2e185b1115917b62f6812a992b16c42e14c8784620a5263fc64b0ca21ae434186150d0204ac63ec417088d2a2612486b90c7e096a316c2b10c5a196a2f4c5e90d6d27ae21b8117088a19e435c80f9057a27aa338ca890c2916d62018437022e2ae409545b38b6a16cc234461b8c3619c416c4c71876a0f4256cc5e115b12b9e17883cc95cb029c1d1834106d12b8e07f862a95bf0ed41e64adb8d061a0256cc7130b56170a55ccc8702112a6e07c862a919f0f6422348a9854e22a2389c8cf11721c4438985658bca160c22085650ad216ac2ec8a8b8a3a148423449e9887627a2544c6b90cf1180e21d860293d7185409549e9888e19e435c86038c2a1adc30148cf8f9215ac45988af108a0adc21d855f0c19181e1fe83b30c0d22ee63982d70e531a04338c6830ca118361d983fd01f203bc084860b0c1a1ae435a86150ce204ac20b83c48d6319e434dc6b90d6d1a562d886878a0e171232dc43b0afe0ac42e746598cf231ca323c43b0afe0b142e74639856a22a2319c403088d18c62e7862d8d6e1ae432582d68c5710f41548117025518a61d983f7078a12ec6394607878a042433886b50c19180e09583e10b9d17d62b2856908d117c6341861a8bdb0b5c2f5c6150bd31ae4325455b88160f3a278c2f1079d1366204810c895701f465344a980c618a435885f6894b12ac25483f4894316dc2c785da88eb1ab4341861288df138c03e81ed0369039e0738620810b0214217446b89c606c2233c0810365119633b860701150c5e09f8559047d0c0e33b865a85df0c3419c42a1894211a2148c30f00410a1609f8015047d090e09f845b08c2059400a8242850704fc009801902ca1174121427989ae13c2135c075011509a620583f4847b010464a423b8d721a8a11ac5eb000d08ce275842e84470b841b28302840f04e4638420388520daa100c4d7092a08020a7c139029d080627884510d2a1ac4343414f890a053a0d1c48b034304e40a7415385c20c0a0a8c05102c5052e30180e78d6618ea049c48f00a704e40a5400d8272068c073828100a6024c0dc8151029e00340a98ae504d232e40f58ab904062a920a9c053027205440a7803f19622a2a0a8c0930372014c0d180e70272122c0d08aa5159e0a1455c82231581024e23580539582014c0d180e7050204e4049848f02a2003401f8cb91516129455c409380a6068c073813915ca024c55c8acf0446095455282071515024e0c88adf08de05fc54d849b00a6059c0d180e7012604e411a8233049e2a2c01f8151091612445708adb05be081c552820109b2054c228862b0d661a22103c465007e068c0738281027206d403e8291062d014e0d180e70272014c552820715722b04567822385020a0c56c825f047a08ec2ac80e515ca0954545420780a62a940d180e704070a145674053828a06e40b381a301ce07ac0f48ae1159e29f41018ab9048e014c124823315162b04572817f032209ac54d8adf0936054c236862f09f217d434d42038346039c14d81670502024c5578139040e0394545825515ca2b042ac817f032208f454d8adf04b2097c10142078346039c14d81670502024c557813904760964560817f0322097c54d8adf04072b6424d820708ce088a0d3c6b10c51068e09a8a9b034604dc5528139034e068424581eb0295069e09c81b9196605220d0c26905de09e457240e781262abc09c80e7034206e40a58149091600ec57081d914f9068607381390342122c0a7803f159e332c54541a181ce0ef456d813915c209a457282a105de09e455281a1029e008c01d8a7d00ee0d540d341a181ce09a457282ef04f22a945708475012604e422b8acf0492095455c8a8b18fe050c34a82030bd218c40d043bd8272010c248814e85df09a45728ae101262abc09c8caf0296052456d84530012)) (q (ReplayFast.packedGroup 6 0x166a467c40903491ae62d585d887a323d43eb860711ee10243918727081631c41e888f904f6163c35ac5ab0bc61ace67985d88d530cfc1bc460f8fae23d430388f7081223cc21884450cf612e430786a78ac60eca307c60f11e51a86190859c8d3b0c6c2cd460790a623d4303869c8d3f15ac56f469d91e61f5c2188c750cfa2b6420180f90c1e0422303c8f50fae100c0d288f5081a1f5c201885301f219f456c860702111a2e3318ca3060e1a2a349c0ef07851a2e57384388c1f03bc3eb423580c608d42fc41018202008221cc4390c1d10de21b8c7e8d1310dc4674629827a3202309c40313d5183621886288b9f10f4306446b84aa184a1c6c43f0719112e09e846a878b05cc64f42ed827a3312096c43d0259069621b844a82ab04d40aa4137826e06920d4c13703510b7e16f82ec86f710e41bd43b387660f121e0c3b30781112621b8448887710ec2e74131887a04c2094c43d025104be21e812e8ba310ec2e845cd887617322eac43b0ba90e0621c838086ff10e41bf437988720de21bec43906f9001e35080068bf71a842fd45ef8d6617ba11ac6b30469195e35986568c431acc31046378d3e18da1f1c6a907c519de35486a68cc31ad433046458d721912324c6490d3919d632486928cdb19dc33645fd8cee17f2228c68b08a117be344845087c719d41f140078bde001a66fc5750e2716a408b87129937126c0abc13502ad322607f812b887a04aa63ac403088b10dc22248b9881622e22e9c43b0ba5308e2bc8c76952710f463a455b876a156a233c13d08cd054609d8150895704f42554a59827a326a458c13d19110bee17082fa86030b84180455d877215720a6c1390299059609d8164835f04f40d741638276058a0b0c13b02c1057e09d815e87a70ed41e943cf876a0f3a1a5c2e506950bf617082fc85ff0b8417f4389887e0e220dbc13d036d06c609e81b0836b04f40da41b3827a06ca1c5c43f07150e1e21f8386871f10fc1c745df8882177a2ecc4410bb1177622085dc801b00345494241827e090211fc13f047d050e09f81428bb711042ed48af8b5622c2237c13d08dd0f360778108829323d41e681488cab03a432a460f8252106c1bd444786160e9419c407f880610dc0868c9900fd104667588b505fd0f361e687d7059a104447680610c0e100c21b81050c1e1aa433e8447089610cc1c8839711de22cc47846ab86820daa1e6c40d11e60f343eb45b581f216d2303c0e901de337a294c40f0bce13c626585a48823103c3eb8403086e0f34479856b115e22e407488ef08661aac22343cd880631cc07786aa864f16ac2f085c2829309fc47a814907ce0fac27884110fae0b3447688f709620c9c29483cd11f114a639187270b5617642928cf311e217041cb85290a5a30fa193c7d7059a23b447b8327079b15d41e6847489e323dc47a840b11e610c430387d6864f178c47c41498fae23d4193814911ee13c452c88f2974b16fc1b74a598bc623e4201843707a203a43558447089610cc1c888ef0a0e0bc4053836e8d5719f4354860f0cab0f3408444f18fae23d4193814911ee178c47c8575199a23d20a4c14911ed0bd61da856d05e9052635588f308061c8c52c88f90aea0f4407980f1029230d467b8ba50b6216b4122824118450f462ba83b5086e13c432a83d099ef10dc2e186870cab157c47786550b2d296652c87230e4e16ac67b85d90b56170c2e2856d0d0133de2d587230e4e33d62e18cf38ada159c5454cdb81de336a355c4310c0d1a0e2ba8ccc8c0f03bc2b18607079b03e44294327859a1f5c47b88f511da12c41e6832711e50f3647688f70fae0b341e68c728d0313ec32d465f812e0082319c43f06160fd2309c2571739184621b8633079b1a0433e86830d521ab43078cd8864f0ed403084090d560f841ee810d0c22184c34f86830cbe1ab4193859d05ce157c1e64cd9881201842588cd899e310dc22346ab876a102425884750b360f7c35586ad0d3e1a0c32f8613064e041417380e9079d11d620480610962043423a859a99df10f407c812a8bd317a416d4ced81d231c2675c5af0b5a11a232ec6a90cb933a664c810499cf140c6734cd999b20432673c4fb08d1339611088ca95c710ec571490587262412571c5a915c5338e2cd86a30d6f1ae421d86b70b9d27a64f48ce187b20f5c3524cdf915e23ca66ec4410a4a17642ee858f05950f0e1d983c299b7158c30348ab887a22aa66cc3e10b35335e0748cd5881a22ba669c4410bc2334a2f9c0070cee17ca658c43d1961329e09e8ca699a303e40844cc3843a0ebc2a84443887a0b142214c858882334a573c0b91199198e35c8662821f04f46614105821e0f640824a4d82122b6432648af876a22ba45cc3b515cd22de1da84f0916b141c2e045858b0a12f42d242f585ea0f32458c4410bc2160c2ed48af8ad60f42456c5e70d0d22a615a884c908b141c2e345ed887a17b23e4c2a901f217ae16b85eb0c551c4e16086a58876321231cc40919a918c635285968c2b10ec31844a1868210ba166c8b5059a22b445788a90f922112166c2cd0c72185422085e309410cf619e842e8c731c4c45b88b5115e10dc45c85750c7222b42d482ab116122ce05383410e23141c1b546399172185445a88af0c72047438988b70aea1c442d88297199a22cc1da827f149a) (ReplayFast.packedGroup 6 0x1ce0398b21039e2bfa039c1db03aa2e3a01ac03500e535266a48b85162e076c5f44d499a9207240e18b029a9335245da4d479aa2351c58581c715f1351e0e68d469aa32cdc5d781c517cd353e6a781c903b62e0a6a7cb1503862c026a6c1cd18a9352e2d585c49a932cec0e28be89a8f077c5bf4d4589d206c26a1c48b040d3506245805282cb129c0b24d3f880233c269ec6b30b8934ee281856d0b81104e1be8413088934e621984449a6f0bc46884cf781fe15e420082c519ee191e3238cf09a6b171435985c289cb19dc56c84e486b70d6c33d4d3388120422272c4091846139408448b7881622da270c4e1069534c620583388d6716ac34086b28237046c08c806f80de01a401041f3807607ca697c5250aa934b61e881989a57100c6784d29896e19d43134d2788520d9a12ec21904b93496230856e9a2301c46884d238ce231d2273c43109cd197e050865e9a43143c2e24d1f896e018c68ec5fd0d21346e1ca8d19867e0df268bc5090b8934563eb8d1510a52a26544860a8faf03fc3eb4d158be2190a689c1f514b207fa688c4cf075e0cd2687c50903fd34266848d111a1e2f4c0ed8b069a2306ec0e881cf1615343e0e181c5163534266848b8915ea07245bd4d099a122bcc0ea8b7e9a1b06ec0e981cf17cd342e0e181c7181534260df81bd15f1341e22e856e9a0b00fc2478cbc9a07002c00c80f4957303e455c8cee994b01040a94c67882a33c21d9c43107650d6e330835a9853070c0e78bda97832f046148ca5184d30a6124824d17692f065e08c2918cd07ce24581f31979340607e810899ff158c21a863099fb0ba41e141438ab2050a67dc00b036507b60f6810e99f316c414c4cf7882e10543524c29848a30a2663ccc70c75156e15780ff086e0b5a17bc2f701e6156a676c50706cd132e20784cb066133161d680e2993f01f40d946478c8e19e264dc25b0c7e182a645c4310889322629283869903320c2e94c7f885e0a5c320c4ed010e06ca221c6430c8217c435d844298f3045c16085a913d1310e01d8cbc899315d42cb44c3898613242344bfd890e15ba26ec4dd08d10276005809d195100260a6800902c52f4624482fe974b328c0964b9f891a0bea573c61d0d5d294635688f995b633c247bc5b70bbd23d6391812691e70fc419c46818a061a02476c3ad11d90bf601e82fc91e310ac1b546a9860e1aa21e6c43107ee0e6417483cc91df02fc01044e789ce0eca476c0a706d50596028816491c30e8464548cf8bc216ac2c185d8919b08e42ae48b98922054a33fc6670cfd22ce1ca86a890a70ae408b8c888faf0ae463c47278852171a318c6310765173628885cc8e4b0f3c391c03d05fd1c860ad859109591ad633386188097100c077804a8d4f0424350c3e10b2d0de6331869b06f11a5e1a1836686f30de4349c4190b991a3e20e843a8c8f328c34d84438c8e110a2ccc09d0b311a2e0408ca68cab16a4307c575087513962af8cec870713941c1834a8bdf161467585c28b330d141b444b5896a17bc347410182060402223c5f1025d052645c82f11749001e00388f50b3223bc1cc88ed0722052403884cf072a23c43eb8403066a0b9c223840b11e623bc2198cf10cf612e43494599800e23d42cc88ed072e23c41c888b28b330524117859911ee23d400383910fae01c4267833505ce0bc447984310806141c2a885570a22178c63988f90cf219ec2ba869b097217341e085a70c0f157c2e344bb89760f022ccc8f5000e0e440a484cd045e179c2ab850711de0e641ca88ed11e201c4207844689cf12e433d8cf0809710c4025443986fe33242e843cd878612e433d84448637100c0d24309891a0bfa13cc341070d017623981328097111433d84b90d4d009e2f98450800f1f5c30388f70812214c47a80f9119e19f456c810d0fae181c47b88f50096233c42980f908121c9439086790cf619f465186630cc22b64084802701d60ebc1d383ad11da23c4477805d060e0cfc219843906f202cc00386970c0a022c648835b05d609e217cc0f90799012e02587d710a603e447a860711ee1024184810c80970be430788f50fae181c47b840909ce06942af8a510fae214c07c843d0c0e23dc204814902ce1c8c39386790cfa19dc56c8109004e08bc5fe82270c7a17ec02585710aea1ad447c404b8b3219cc025831b00c5139e3eb885301f223d430388f708120c24621865502120f4c12b8b9f07a3010c27342f98fae214c07c88f50c0e23dc20483d1021a0be408443d18fae23dc204830995b231fa17cc05b0c1e23d430381490e461c9c074827b11c20c2421988ef0ada159c053822f0a0e0dac1b7834305f211a465e815b09820662184c8e10abe09643eb805b07a223b402e885301f223d430388f7081205240b384450cf219f433b865d045e233434586a1181e2f44113863d070a326c0ab830906491a2e47682e70d1612bc2cc83dd0649238602d83d10fae214c07c88f50c0e23dc204814907a6238420b843311de029c5734c7f8cfa0692573c22f01c602c40948ca313d719e40d248e185ce23b402d87d710a603e447a860711ee10240a484450cf219f433b865d119a1a2c25789ea8d1708bc476868b19760662466c7d704c2099c466861311c204742d882948d1708bc05385070d16038c1b58551070623c24f5c32507ba))) (q (q (ReplayFast.packedGroup 6 0x34544ae410b8216202c492896d1156262c35a8305130515761d28c8e860b163c2d587650ece178c2ec85db1a7633cc54585c10aba1424297825f11ce087c60141318b56178c68b410b82162dc46d681170fe22b8c42085ab0b1e178c66e85d9106a144419f80b9060a20e4334838107be0f740988ae700c919a633286690cee18746f48064860b16ac2c785e30bb21b8c3728cf4817f04040ac8069017e0c4c02c410b96e2206449780f90812045c6ea80e90e2626b42d5858f0bc61764288852513460cfc05c81310c2e186433b8ad90cce042c68c838100b60e441c9830507ba26542cd8cfd095e34c44d24dd581f2045c38989ad0b56163c2f185d90a2214944d1833f017204c430c86671a320e041c983dd132a33f46ea89a50abe13da6f4c3e102613086216812696e32dc415982a912492dc64b682bd125d2d7e01d8dcc8c632d7c5ce8c2104962dc21fdc3fb0c6108ee123823a9173010c45c4de79aa60bea221c443058a096a47ac2e11b160f9c56f448787a613dc24388f49bcb073c5df4de3827204f40fa4263827e08dc1314de185c2362c1f383ce9bbf202c68a87fc97f32fec1238bf89bbb04742db82969bb700fc07a44758aea03e423a4dd981f218e26ebc0f90aea18e26bfc48f03de35fa6eac40901f2165c5738130890f121c24483d29ba70c3c19c4dd1872a34e26e7c48b197923be07f8638817b02f44774dcd891e06826e5cbe917b6073c5c24dc984aa165a389c5750e25371e0ac83e900b1371621f830b04d132461ca8c909b8710cc6784dbd880210cc6de4dc1857a35da6dfc2390add195616086549b7b158c25d4dbb880233c433e867715b21a9a652c489194928b61858a2c9b7315e42cb44bb87320ba425d84449b6f11042db8c9d052d36d60cf82889b67284421d4db1886634aa64ccc991a5536be20e812c95c70a6c571471381f21c4a50fc2af05522552152ca1f054a220a35accfd07c2336a1bdc6b506f536b614d87c8915703e42ba82b71156369e651869b1b4d36ae15b85ed083a18526d4c29d0f9122ae32588ab05ad336e21a8cda98fb03c4079802091571024351860b18f91ade2ba82b705b622ac325841d0d6d369e15b8da58c1e107467745e9855617a42d94da399461a6c096841d0c1d3686204859a9b3f2e446858bd89a4b15e42ba895e999706d422a8cbc983b0ed46814b8b9716307429f8c1e971715242a18c1a89a7115422d84d28b3b30145c581dd18250a9615482a480cf0ce4199848302a501961fd8cca8003019400080668b2b16541eb859c99ff11546924cfd881203bc67f4875886a33f2152c2a5055621d2279c1df09e5052e0b8814a85770ac415d4d0b8376342a512c48d1449186e04081ae85eb102c17a45b38b520aac307458d8c3604b22c4c58d0b1216cc54585dc84d30ed41344383885e020c1c14d63867e358a6cec0a503f5366e21f8d8a9b330eac1b44d978582365621d8d9387c204aa6c8c3ad1961363e0a08d4703ba353a146c28d085d36362d885c49b170b941db8d87823a16c42174ced874232c23cec391099632c43c8c79d072a0e643c8479d8f3a0e5c3c74cb185c20b946764a67874e291e17282e31911132e17082e30995290620683ce945b02f41a48388944b0f2c1804a198ad6325250ac0b90259284620a841d196128365088a15145a073c5064a15837a2852508ca411422070c5124a079b0e281c0e781dd148d281e50881d71431088e01e8489044505f61b08cba8013128c0be8485001127fe256846893f702e428c8a0693df299c4fd89ef03ba27fa1e2c13f027a0a620f6c07d03d909de0268276826b04d41e24d8988b606ca4f3c323063a279a50ac1bb1429361e5308a4103a628526c2c43318f1360e22a814c9b0312146bfc03b029935f625181609af30b4414a49f59af227d44fd81cf13dd35e66bc8a1103aa28526bdc013036535e60e881db1481099e251826702c135de08b8cee9aeb0e5c6af4d73890a064c694c0370299299e53381df03b629825b4c0630bfa1892533ca1503c22862529c1bf16d1292628485c693ef27dc1a88a5285730ae44464a4385822532510c2c712e128162518162842f107c68b420d841a28141078216940b2814521420d940e299c1068a48943f0adc15882ab10e11196232862482bb057413a42bb858a0aec43b4a03809235a215cc2b912e1085e10d8217140634a450f4a058422082c5028d29144135c625381629adf0c8c25b413789b604da6b6c495096d35ae02682191ad312740aa48b1810222c2645c3f71915359e25381509a5310fc311c08100a203021dfc17702f22aa2046c02f05be0efc04644f388f22e5431184f2998f12546634b6980ee2da2663c4731a522e56016813296d3136c1028225198e04da0a5c04d16d1023e112814b011d2da624d82778412089413b815496bf2d7c5b4825117292d7e123824516bd359628c85d09ac70c1c1cb837a8d3f103434f4d618a460c441c34d5f87fe0692100c46d040135761d3822d0aa10de61ff8307072e14640d283790cf119c61ea83df088a19c40954d5b815e049a6accb1b1712077c6054d57836206dc03e81fe865f00e4241832f05fd35560f58d409aa7122424685c89aa335446068b9303b62c926a8cd51176a074459d4d51839e0754581407380e62eb459a81d11811) (ReplayFast.packedGroup 6 0x1d5c05383ad19721fdc1b78429068603e4273894d19be257c45a8841091a196a273c8350b8e03a41e5855f09ce256a611c50b184536ae64c80e9024d128621f84a09307373c2e348098b62157c4c146559012195441e4d6188023342470c50706820e844708d610d0e354c6754da78586156414c433b887e358419d4cb58bb2176c28882a3082604b420b841b088a19fc1be433b88d20cec65a4c758cf231d2209c6191946199c33c841299130e9c644496792b234544b34da59a2a25c26c1cc951b160f1409885c517fa140c22e83b90ab233d61618c9697fb17145fe85c28ee30c441c643698b561dcc3b88cf48217042c1b44d3b83e620d225fc3af081612fc1868331067208f40678834923b12c42cd412b87c215e448e812a9a7316ac2f186869267205405c87e8923f360c095491d929a0af448e46338b56247a07bc7e9057a04ac09680f7017218cc40a45898b56178c69d85890bb51ad607c8c030d6a34e2309c613126534e64d48cdf12d533764cc8cdf12c91f5e21880ef0ac636ea31fc6d50dae10042f185ab073236f469c88170cf20c4c31f866319ba200440a87d70d521fdc28884049b3b12240a948bf823a0f1223ac9a1131e22fc23a88129b070af43f44d3d903a33dc3fb4d1999a22b6433e8d1918e6266a34ec69d07c528960208a2482b3056402c4d199b6201924eec9dd101d345e21b87cc96e331ec3fa46ad8d462dc43564c999572334420b8c988e3f192431746b38e3e1c743594309879e0c2463848b3860e357c33c86631165231e03288c699c723e43284a518aea338c2cd841514a1338e2ba8ce28abb02c42ae4cf3880233ca67ec72918e533ce325865116e31a6c56d8b70943f0adc50f48cd8ace2332661c16f1405326e200864b0ca21a6c56d8cf1082a10cc3078830990f1f9467b87d2990b31f427b49dd8d0a194c4ae425b88020abc2ad89dd0492096a61bc03f1b9922d62f185ab116930d6285822d03fd30ce4cc82c7125130ae1ca80b91a31308e21588ec92af0ef41b6485392ae214c4b24c0381f2259c66f89a0835308540d44b7198ce183a5abc36305f92b9e2af84af0b2907a601d807d03d2360c0d94a8b875a0dba1d1c34107460daa1a5c07b06951aa61c986a89487100415b857501f2369c50889a38cf2268c35249a5896216524a1c2b31285190e1f6842e80d70bc4205829100d60cca12dc57901fe096c3218adb0be226923fec2d70c9a1ff421b49dd9b721a8c3568ca315b6269654989a3882e33c2350c50b015e0daa1ecc3d90d41258e1d785568ffb0f643fe495d855231ea4a4c4010ab525161628a42925f163c16488f685f7122417d491f8bc63372420c5ab0bc60b2c2ed4231846235e241ac11d024d17b608b82a9053620d41ec85ec906b0aa408b829b18f617b43fe864c9033200468a87f68fe30adc3f844ed89da0d2a3fec6770d411fc615987f28c9f0b1c3f446378c6e193a148c2e305211f36159821f05b51c9635a89448d6f06ac0fd46af856e0acc493409b813604022c6c3491aed10162c785d886930af44994315858e248a182c1bb17690b0e64e8628826b04d402484a884bb0adc54540bf817e008211dc09701420402085c42b024d019608585b100ca08ec3fe88190af2164c13d811d0fe209743f081310ffa03fc42082d1190e110a12ec0ff055e0a7c10f8dab05ae30ac61a8bfb1082192c2eb80cb0c7e30cc12e8b56847701942c9827b058622ac18283150bc604c461a829f0476236a18ac96305a208ec61542c380ca25742bc8cfd134a1df43bd810b069a0c4c161423b8af203e411d82550492326c699423b8af203e4611823b1bb10c4e2d885e31a7a3252161c95d125e0b0c2d8811d134626b2182c2b3055e247a032c10b124a0c14420830502161fc440c85750b6204741a6831506921014032850910720c4c3f04405869215d42e3855f0b2e16541ec8405095e1adc661882286930adc2ba86a30d5e328c34d86530ba6183c16d82111b5d0c4e15b85750dc61b9414f821f0c2a36ac16b841d07b219342c68677016202e42cb88350abe0e9c1c6838b0b8e0c4c1a48c7d090d0c5615b85750a221aec2e983d9080a1afc6d586b7104617c414f821d04420ebc09787e10f9a02c4052807101c50c1608585b1060a1ad4455892513ba19a43dc87bb081204741a6894915ce1c9448c85090b8e159c11680a513b2049c0ff81ab035a03cc63e81a108d205642608591062a12b24ecc22d1b391c9615980f9053e0b5c325864d19462b640978109016202e407489d9024e0e9c1c68c8f07d21c92573c925115625242d886b513ba19a42048b710a1217142e385390ace2b9c6ce4b7192920acc3dc87bb01f2047448c829f05ae192c3268ca315b204bc08480b901d2276409385230a3e12ac234823905312b9e15988ab0f721eec07c84090a2213a4234852313b20cfc05c812f0c2e1864651867715b2199c325810907020b5c1ee8dc895170acc4a44305821604741a685b1124a26b42ba830519fa26944d1c57501f210244a986a30c16165c084855f01d2260e24385c692a7328c34d8da48d7715d42d885110ba61aec33b85970abe325429585c6924b178c64246698ada140c2e34305858e24ba085c593021609ec182896d1016254c15788ab1316178c1658c36860b042c6ef810b1b5a)) (q (ReplayFast.packedGroup 6 0x2b643eb83c101d224b448a87cd0e4902fe200843319e21a1432986790d36290c2ba82b71b46174c16d82110fde36f43f5407392c20bd402cc7d7106100d620082fd086633c434286530cfa2b6433b8679194616c410680e50cd20d6401a805901d2049407880f307820bfc41380bf03421f3c25889a50abe32542e385090a8a14f403987e4817f1bac2d88669023a0f1405f855f192a171c56f84fb0a5614f41f483eb0e42134a05fc6eb0b6204741e283d90fe21fcc09787cd01721f9441b850913b206ac05f40598b6219a41da811d078a164c41a892d1bc2028406180d5019e1c8c11d8cbd06120f4c1f383e90abe1654257815b04fe0cf43188271046e016432f415b823a0f140cc819b02b6098467a40358b6219a4200843319e21a14329867d0cee19e408e83c501ca15d415b8da30162165c16d855f043a32542e388f5090e13ec2a1812501e6038c17f8adf07d20fac466896b08d2013c0ad803486b310042198cf10cfa2b64106825b0b62164c13d87f907320d643ff83c101d220d449680d711be0a7c61643598d0a194c33e86770802290c2ba82b70b2e0b5c2af829f0b8e142464342fd81ca083420082f510620bf4074894319310bf610680e50b6219a42008835125a1c8c48483d3053e157c4a187fc85eb10045218575056e207c64d82d714a21aec14f84af0fb614246ae87ed06f220a2106c0e5041a0bd44ac843305fa200463c881c85fb10042198cf10cf219f456c867719461ad46b0840b01d231c42af85970aea16344b842f5841a039420083af05ea204c40e84330aea33c433c869b0c9e368c2e980b10a22323c49942f5823a16c41e2820d01ca100407c82fd08ea26843c587870f1a1f5c2198db11352326433c867b0cfa0bd420580e901d603b465186610cee2b641e78c71106a04bc677810d05ce157c25f85670112011c20d81150b2e1654234835d0be615dc2b984d508da114217ec20d075e04742d883c501ca10041518295052e0d6411b83f11a3203a441a892d012e0284067829100ce0f9417e43f18b620474151829506b208dc14b80f9078a10044958db10cfa19dc56c810d19a20c5602d80e9062a2b9c27b435981f216c42008d25085236c433e867715b2166c2cb810d19a212bc2af805b01d2171c19a883509ee088a18ac3b505ee102c19c83ef193a0a42106c0e5041a2564460843307320c5463c861310390c564b88801062a11d2106c11d0b620f140728401041a0d6436b8813103a34f44088dbd086615d440b8cf10cd219e434d8da30ba602c428883f1102a0de43f443f18b620e9c1c6838b07e20c441a384d3919a11a21acc5b1080203e423a89a113321f5c2198db1073226a464c86790cf619f403f866901d2328c3308677106a33bc044872308360f4c1ac855f0642165223aca1101f210042ba89531345083607284010546083423a843319e219f433b8ad909a6207440887cb0aea2472269c11d0b620a5c2c98cd101d220d449680d7012e03540f681b30956134c2a8433d8b62047414b83b506120bf61f382c2841b0834327881c841b08bc08e85b105460a5c072840101f227046d8867b0cfa198433b8ad913aa27fc66880e9106a24b404480d701860bf441984ab058e08344cc833d135127fe2d8811d05460a5411b80f9078a334408680e900b620d46f080a1018608ec32f8dc70611275607c85b10b2609ec69285970b363344086855f095e03a402d85c71a76066a4e0c0e512572684163892a930f02cc28b802692d7171c33484fb0a5614f44ff49619056290c4e7433d88660cf23fcc96114861fe24b4c3a5145925666018812867b0e64174835914d20cf24aac2b3025d24b605288349067336c4964655924630ac4b44429934233dc4ac40e59a720392179c50f03f9087e14e821e84cb0edc13242d983922f6a10fc21f05b104a62af83b281cb029c09480e50802164c1d6865518e6255465c8507085210ac1a0836f106620f44ea8d7513820bcc4b58987055236a42da891501d2356a4b5c83501d2171c64c82a31b7e0a52419c40119e2105420b8c7314860adc419860f0d7e17c44b5812c8cab0eb405381290cf219ec33e8ca30d3612e456c89551972141c214834106de0b9c5b8865513ba03e431587d7130d19562008a430caa158c1a14b71880220d407485c70782157c1d9883d10660adc6d1896b81721fba4aac3ad014e139e65c85070856139c09348b5856e0b5a094cd39014e100409481a518e622d2460c81101f2337245ac3910a0e32e4214842b0b8e049c2af80e909ce205c6eb89a88eb30ee42b741299a72029c33e8ad90cee19e46518401116a20743eb80f91352334408680e900b622dc41a899912e2336408b88c1025208bc1d6875891df0eb4283836f144a171a45ac5750cfa19dc2008507197210a466785c68eb302c407147578a1e171a2f6c5ed102d196e4b587d7100117b62b18db889cf0dbc1b583cb0e4d0f0607c8d32868710c41e040e58686096c1a18cb9085203942f685071a72171c2af84e68bdb290c15b8cf316e1039665c842b0852029c28383ad06de20d469c85c70796010407a80e51af1139e2f689548687141c2738cf7014e0eb465c8d9106de10a41a187571b4a22d4420848d0cb634543ad47578af2141c41a8d390b8e03a440e855f11dd139e28384010eb2) (ReplayFast.packedGroup 6 0x9441268253048a2db2124c24904ae2ecc1278b9684af091c12a8b9884932d745b0824916c509361288b6b049a2dca128c25704a2092c61242f79a8e353c0f081cb15e501ae1d582f7116e0bc42cc80f100d631f21bdc0b9056604b4338837a882715fc22143f987f2104c5b282471735104e128824516dd0fe65da8b750496309a1f8cad7064231421f3c30d066d0f7e246872287b70ef40d08485066d0f660d181fb196d0e861a083a10d410f16012806284f30f1413c41b589d606d21eac40103490df6331869b06f90f4e29288ce8797329c0098162841300dc0a7417782ee2e520aac04d041205521e2c3c50796073c0e88b3687970f1459181db1ab10f160ee81df03a62c6a13cc3c504f22bd40f08d5884f3075c13c43c597222c040ea8bae876713ac0d8437f984217121bec37f06fa0f743494379825e04b41ef83e1083610741c08cc90ba90db62db85d886d30c8416f435d83d6373a1acc4e308cd0d0e2d88c7e84730adc11c433d99da238218ac2cb115d0c4e08b85a919c2069211cc69b194608e2184c6190826199c1ea837e854b287c152428387f221d2121c27105160a0c12181b685fb102435342f5822e1a6c65185a91b2d0b16285836c852b0adc3014239825a04bc20e83da829302e465a40b59a7202d2084cca30d3617442e9841d1b2502d605a8109014e00d40a4883501d204ac41d860d0b62141c3034149814e052411c427b856e192c32884370d362b6c63383da82130474053827b056e100c07c8035047203a40848ad90cfa31cc14a812b13bd0a56053814884f7100c6d540b5816a00d4095881a84f3076457c42638cf2112211dc0ef194108e60538834846f08e413140b5814e047401a812701d2052409589af12620b1c05a4149875a16c434a814911dd08d620182af1931083605c895482b7056c6b2419b8806156a0adc6bf0172111a083c60b15b2328c33e8106825716c4456412985ce2b9208acadb0be2041e695841719dd03de20180f9058a15fc3238a11082e1a9205aca11080603e43bf87831262269c2188c7313d219e433d867d022a044c651869b09722b64097843b0ba20ecc1e18107016a15f42bd851508f600ac01340ed87ee04a2075c2c71ac902862dd851f0141039607c812e814310fc1a083a10c8609e2039c11d0b560f142208d8b0bc60c4c6c14035814200d407280eb0b1e03b407b85ab0802178c31985d90bb614441518073086633c433c86850cc6194c4ae87e71856201a039c073100a1fb4414864b022e02e45d240f78b1e100407c87d71b5a16ac2f185db054610dc16b829f026217142e186b311c903b60758925006903ae050825b006a039420080eb01da10cc67886850ca625743fa80f70fae254207bc25b080203b42198cf10d0a194c4ae87550ea60b2c2c440ed929e36b43fd40eb8b2609ec01a80eb023a16ac22085e30262325452b8da717f902860728401014203dc32d811701da10cc67886790cfa328c33b812b102e158c1ec891e825703e46d886791946370441940f7814200d40728401076a056c205812b0b1e066c40988010866045c6788679194603da0cdc03501ca02840ad812b046a00d407280a102b6066c095c8190802259c2198cf10cfa2b6433b86791946102c07c84e51ac22534074811709ee04ac667415b806a03940ad88130c7e20420adc03501ca02840ad820d046b36c433c8ca30cc6163c2d585e30c6617642ed8511054635dc32a420d806a0394050815b0337163c2d585e306d217620adc4010b2609ec4b3843319e219e46518853073218fc2008cf10cfa19dc21e80f900fe178c4208a550ae21a72050c0350b56039420080eb01da10cc678867d0cee2b6449284010b2609ec05085ed0fed028620087d71ac2256c0748db9106a24b42af846b0142260a076c8130fae266a075c035023a16ac1e284411b160c4a05fc729034900d605f8035041a039420080eb086633c433c867d0d0a27746518ad90ca60f0407480ed080210cc67886791946277407c862b0d5d03b607c862b19de0b5c088829f024e029447540eb930236b441840bf806a083407282b700b233cc2ba8a43080201cc2cb82d70866157c6788c790cf21a6c14f860f0faa169c524407398f6201202cc4010d5900d605f820d006a039420083af00e601642198cf10cf619f425c867701d620f42b183430766165417380e9095e20d4067833481d71004219815b19e1016602c896080e710045218575056e33cc039843319e219e434d8da30ba60b6c1088ccd0fdd02fe01a82f7041a096c18c85b101ca10041d780bf086633c433c867d0d0a328c33b8ad90ca6066c11d823705b60b5c10e829f01d61f94052892d0a12343c2e38dcd07963442075c29f01f20f0426c8cef025e03a407580ed04aa0454023892d0b2a1cec39b817b046908de1d7811d078a0a8c14a8297046e1fc407c83c1062a136211dc7ff078203a449688df0f9a24820cdc401086633c434286530cf21a6c5218575056e368c2e9851114a20b6c16b84af043a08442a88509053e1f4205fc40100e620c407c8943193210dc07482d7125a0a7c48440738802290c15b86bb19e6294416d82d7095e087414f85510a121f6a01ac0e5041a00d403980bf0336209c6de883c833710040728035041a01cc2198cf1017e056e34286530cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x4213dc2b704f50bde2f1845085d700d446942dd88123402162c5e70aed094623b825082ef07440bb406b86f601aa00ec43305ed006e00e801a850710cc21a42678312099a059c5b90165021e04384ec84c7291c008421794ce00420adc15108b6119a0a4c4031931044e07f8412813b047c6db401b80360272086c0a9186902de2018cd08167162c46640ad856e251203fc03d04460d946988bd0809716ac2f185dc802f0b1c0ad4011815a012c00b807f002211646c580650f461a5416283670a0e1cc465e8a06815b02b43b3807f802e00d402540618a320ad42e9404b8b2e005c05686f90e1215f4364870900c2178c387857507aa19f433b8c770abe23d4025870480c31c242008d8b1b1a1a54532821714de13bc2a387010de2292c19f84331ba207541ad40279b161cfa00bc027015a1d9c00b85a50f75005e2e580270e1202b43b3859708c6007422f80171b161d2c060852713f5017e1be8262804f36442ea80ad0b2e16ec3c882830292009c37c836d0be21c3a013c597015a17546c885bb0f220a0c0a483ff06da16ec16e859b080603e42f9802702ce01842ec85170a260adc50881a5022a041c33c867b0cfa1afc11c82950cc219746d980b706ee0dd420b81130af61d0c3628745021a12d402f832505d6261a030c7a71ba219e4651820d0ea1009e07c80270f4e1e6c38c843300c201fa013c0f908060b742ec85170a260adc50881a5022a041c33c867b0cfa1afc11c82950cc219746d980b701660ddc1ba8417022615ec30187170e2a1b0c25a810d00be009c17583248c07043403087428be71e342ec87408b370db437585d90da50ffe2dd875f0eba0ffc6e886790cc6358c05c873e829316ec2cd86030c0e0ffc45985f30291181e2dd836d0f3617643a146038b76180a141c5bb0f2202b42cb85110b360a0c301c70111661bfa141c5bb05061e3c1ff87910b2e118c22f81490b96149a0a4c7a70b0616dc3a285e5029116366af84eb0cf10a0e2dd87910b2e163430186630cf2374464583ff0505180e28885bb0d5230ac3a1459b8ebe1d741ff86a90cc6166a1b6c5830bca0db22f9c5d90e8917c628c86f48bdf0ba43a144b5896a11c423683568bb302e428c82c706120de2096c0b90259175638585d5015a1dac05a87b68bab1e942cb87b70dd2100c6e887850e1619e407c8ca3041a1d3a2d2c11d088216dc132457d872a3644380437b814e1692056c0ad06f617642cb85d505c2364468880350d921c042008dd10afa1a14329867919462a6c16d86ed04421bd2056c0ad0bb21ba42f6cdad0e15176e571870e86f702b41bd87990f2e00d437f437b8baa176c2cb8433067e0e5c2ec80ad0bda1c2c08b837b0e9d17b61ff8dd10cf21a6c2d986630d521444342865309a61c3c2d585e30262177437882a3053a0b5a2edc5970baa176c2ec43678a9e15141b345eb97d230340e08c628bb70e5c1ff8d910e8a27ac1538ca30e02045c50a45d58bb6175227bc2a709ed09361d680a90499176e05687b700ca1c222ecc77d015a1e1425dc0350df90b1617082e5015e0b1217bc3f709750a0e2dd8792815b0bdc056878d1b2202b42dd876f0dae165c17087730d3e233c3bc85110505169617082e51b310bde05682f70df9166e33c8dd085ef02b436b82f70ef910d621a859a85ef0b0408b840319de328c33c85a4817f363c17b40ad817e02b437245d59b221e8a05fc0ad0d920aa42cb82e10f3a1a7c05f86e10dd60fdc2c185e10b56052436945bb875e132a056c0ad055616a46d6859705c21a7c382870918e619e434d8d650de916963ce81a4815b36b4056870e8b370b8434f87b28afb0a9c37a40ad85c21a7c2cc80ad1b5a1c12056c79d026222bc15185e107fa15f414e80ac8b3336b4384436785c20b941b345978b321ebc36e87750f56100c1708703056e22ac64c87ad01de165a2ccc4410b321c0c36e8dad0ee916666c587608b2f1a7c3d442098326082205dc4d7017503b607480ec8b2b16a430786b11a7d15de2bb858d85c21a7a2bbc40d0aed10462f384108b131af433386a88b0b36b4474457f89d619620b4caa9152e05a4547457d8b0616ac38d879d0e560524378436980560da2214c42900e51046206869f0ad633542c285a5090614a407984108aef1a7c2b58d530bdd024e6a080930b9113ce1a984f28ae716ac69a428381de0a0a2b8c571072e24122b8c8ff072a23ea2b1c0470642018c68e844c8ab7120c39140bb893a0dcc05d851b0c921822292c1b90a490f460dc83d082af012424d817302ad14962428c428a3f0ff411dc0fd047631ca28ac5091b1913de14e8db489d70adc084428389d60a0a21cc519087110f620c843c89d719bc33186a8825b0b1c096444399fa0a6c22144e581de2ae21b4c47106d113665f683211549135628485e71b19134e01a8064843f0a9c10f44bf99d233c21fdc43507f512c6190808c86970d2c217447b88f634346858bd288f72e245d781c116fd11ae105851a830f061c50244518d0214bc35c444787ae23e2221c2ab05ad10f61ee83808877015c0b144298aca325220dc29b0bd509ee325827b0d121a6c189c3d70d1d0bd66318bb5038e2fa205fc31305ea19e2056c403017e0b5a04fc09f015a00821d5c4a302a1095e241830084a30d3c18f82de849b142c1b742498492) (ReplayFast.packedGroup 6 0xe561ce871f0729023603a808c894b06e46e7408d863a0d44238808c893f11b41aa84b08933032c5ad449789121c8a1fecc3311090be61fe82f8892b01c468884cf1a59123649f8065128d0fc61f88c5e8907231c464447d93a601944f0447b905a1f1c032883e88f32c9c5ce81c517b911de5938b9d03be30c2235c2c7025a1464640446782023712231cbd103fd117e280850d09860f9a214c5e308510e5624e846a813302641ca4445845e11120fcc02903f105de23981768037004c00d43d3919e147429083d3002217d21a1c11d068511661fe84e485230a4419c437d86e608641be40618a3216240304395875a32aa17bc5190729098e17b854704c511262f18572871f0b8c172838e876f15ac66a85e7196616c41db85c087c300441d383868423084411c4395872a112468d43d78c2a0b5c1f083d71499112633f844888a310b4524415d835a06ac23480210b220572226c2ab056e2202223c2b50556218a21ec2b50a32018421e8d6484230844275443b87ea129421d4445899e258a21fc50b0aa110d66a8841383da0c121c7c38f0021103e1b181fe85630ac420182d70c5a1054671420f9336226c20789cd1396083c4e782b7082625ec26a8903105624f407c84031a2d104e6d6882a881f00d44e543098a123232107c82b13961e843cf8035139a083c4d889cb006a273407c88cf07a614444e4893d01720e5c184820c881310242078bad03c22bfa207c1dd03be2cd2204cb4b177a076c62d44058a461dc2200cb3b18c607345f44249827204fc12443ff86a60a321f1c403097d0996008843f04c90ede28185070d3e1604020852917a10bee024849b1a3d0b6617d8c0d05b22c921d8c02b0ac509861728260873f2f5c59081c918110e6e6028b1d03922f521c4c1bf03aa2f9217dc2fb17d2075458b43059b960e241828c0c871330a40de8b92870f0b8c172838700210dde23d8377071206f40eb8b8287132e440e58b7a86ef11ec68681dd1b3d0db61b683771632075c596437783c20754600436d97f62c9c0ec8c30836b01f423781b50b890cfe2d883b2829b33ec0a6433388960ecc2e243178b5a159c2e143038ae22434480839911f90986171826100210c065fc8b6685f706fc0de8b3a84cf0db413382fb037e0dda17dc26717ce075458a426783ae07640e08b0a84c30e9c1c441b1836206bc22a8cc084af12f42fa4251891e310a127c11d052d091e2d8875684832ffc0ba8ba0847f09546dc420f8aca083a08fc1b30c8206c408f842e841f103c2c185e509e1081610282b5056e219a102c93b056622620fcc47302f204ca09ac025026906562078332830b2a640c28bc8829f00fc0a7418582f22dda0b2c5a905560b5c30a84470ca105561088224818b05c40624151876a0fb41f28d9d05f600e419c4137840a04da000c427084a0ee41dd8001052e0a6411f825f145103ee1da83bb006e03d2000ca2b07720eec1208a270002282c1da82471bb62822000c00101b600040c28141019e07d2062c49b02a9019e239816d080900060c28001045a288a000c9e5005206140dc8a2902ea065430f86270c42069c33a863b018a28cc0008a39073a089450e820f145e099c51a8473073500064f280c5146600a40ba81950c4e19d4312866d0bfa28a44f183b100ce28d42398323067e12dc22683d500c60004201849b0932125c50080fb143a19cc0b286a30c16098463b8d33049e289a033c9e5018a28cc0148175032a18942fe83b5093e019c1db813b001e2874024806306320c7c12b8a3080cf27940628a33005205d40ca8625060608740c28141076a0fb41f28a3703f209445188483007a0c040578066818b279410e80c5062e28d429989e5043a031418b8a3502a228e2062c9e502ea08740c28141018a07e41cf853f146903164f281750052065431285fd07aa0314500439f830a06e40a089f103f214b46638a38862f06140a0831707fe07e20a8c02902ea0654310863b0c3e069c0c281b914520e7450e818909460894108815114010e761058cc2867f05d4014847306460f5425b844d073a018c000839f092a126424b8409067e03ec1f1866507010ffe1da8319064228c41b082fa873712546b74195830a06e4514813308fa11cc51d819514690c5e1da83fe830b06141298a2a830b28ec0c285bf147906160c2839b145506561dc83b50902168c2b74185947628a451e85a1146e11e41dc83b50ade12042468401146200c451a831714520b340998195030a189c4f28a1d0cea0c84202c49b096d1006514816704fd0c5e5118a2b039e001c1698a2f14520eec1228253144e28ec12f8316876f0ee41db847f09b90ffe18c8321064628c45ab8a3287ab011c031439b83ba070c51b42df85be19ac1cd437d893a35ac1bdc71f0a350dde0de8b3686db0db41bb8b0703962c6a1bbc1e1039a2f4a1b6cb2317b20724605434f986e2b7a170c3b5085d0b2e11c8678851b2cac1468b2c851f0b2c20282ce851b0d3c59440bb851e0a32026c04d043201d405d42a18b160a82013c011074e1d2c01382e10e9e132c3a1839906d90b863a082630ea21d2c3698a430de9009e13187510e961d04008843f19621d1421982e10e9e100422286790d3616cc01342e199621d14170869f0bce132c3a385ef18d50db66c8874486cf0c84570435b9b36)) (q (ReplayFast.packedGroup 6 0x2f41548446817b2144153884c80d702f403588d7109e36b4003406b817a01ac07f884f006a0bd446e40bd81fe100c11d80bc820b04fc09e871d0b6e0a6205ec0bd002e01ac079c6ef0de2112205ec01701fe001c157814901d200d40358cd50e661cd4224406b800e03fc00e88df00d6246c05e80a701e631cc00b8cd510c203a411a40f381fe100c00e86790cfa328c56c8d0101d2049c0888a9310c102f607f8403003a24242198cf10cfa2b641188d0080d7001c00e80ff04b6218202fc27b1169007607f80f30806001c05e805f003a005c66a885f15c6214408e883500d6029c33e867710121322079c7bd017b03cc05e805f003a005c07f8cd5000e00d42c240f381fe03cc01a87e281e7017c00e8112817b017c00e801701fe00d405e8cd50fc502f602f801d002e001c15b80ff04f600d466a80b505b6241c6d8867904220baa02fc0ff01d2001c02f8035056e02f40a4801d002e1b4436683b70fc502f6003805f056e03fc13d80bd18f61f5205ec00700be0adc0ca405f800e03a43de805f10a216a414d82ab07ad017e00387bd01fe100c092812101d201ac33e867715b2041402d85b1017a171c2e185450a86038c454805e80d71bbc00e801701fe069467884330b62215c27b806b10b20e5c42a40bd803a005c2af856b05fa217a02fc0b1003a005c07880f301fe04a402f82010da21f4405e87dd0bb20bdc1cb87db00d61f62100c05f032b03a40a480fe80bf007400b80f301e202c407f86f1109a02f442c851905ee215c0358855060e0e5c21c841500bd04a607480ff0d9a0524377401d81fe0fdc218801d02521f4c32387bc825303fc28f801d01fe0fdc2188cf10cfa2b6417c884e803b03fc003844301fe00741fb843119e219f456c885105f21f5200ec0ff000e04a400e81950afe0de43ee85190fa1065607f87bd01de1a0c306885f0abe161c294401d825203fc00e88550f7a03bc34183cd10be04ac42b401d81fe0fdc2188cf10cfa197433d86610cf2001c2bf80b504720c0c1bc87d90d961b3c3ee87db060e0dd4174801d064a0d5c2b08200825303fc1fb843119e219ec25c8007032a04a415b80b506f21f643ed83cd003a095445d437981fe0cf61fb843119e219f456c82f8825303fc1fb843110aa1ef407783cd078604a442b419581fe0fdc2188cf10cfa2b6433d84b90cf2001c1d2830b067a1ef407786830786217c0ca8104867b15fc11c85110ab903b65e080ed07f103fe42e80ff000d08c607480ef0227335400b40ff8fc203fc6d688e681ff03fc397842881ff1f8448c80ff1156245a07fc11312320cf407f411392320de447385b1023a236c118811286f336b43f0433d8fc20adc6d685cf11ce157c2d885e70b850bd62f088af192a2864151855f0b9e005a07fc0170b0e1cbc398841081d703ac6418378802f244442d80ff122a005c3ef800704f60adc05a820f1b6219e416d821111a1005e47280351226179c07f89150fbe31e423180f90b521cb44688017067a242a07fc00705ea236415780ff0e5a106c21488e485eb0bd44728dad0fbd0bd601a8cd312250bae17588d485e717ac0de81d717ed02be05782f2852f0bd414b8bbf03962e1214bc1c303ba2fda12fc29704be33e2285c887006a267a21fc17315e109161228aeb03c22d4a122c1dd03b62bba0f8c1e1183d04061d6843e812b07c404a40ab956e0914547409b81361adc080409b8156026a241c0af1ab6142c478406d80da374a23ec47d114d118e2198431041d0f8e07783e2881f262443f806512f90a16020846282c30d84207415f82c2057c22e828485bb120c42540fd81fa0b7454486388a2f0764603419585ce016c0ca41b5860a06d46a844f7876a1282231ccbb08c51256117849482330eec08c44b582f612d20acc46d1ad9040e081815888530d6c21443a3814e0e8a24bc365092d057609e815c85ef10cc17b42fb82e60bea09ac1730269012e2f185ab009509ee15b827a88a7223401a89ae85770aac15d427b8c9609ec651869b082e10546ca44478566232a15fc40b08750a3e20b84150c8a13da025c28f00950a962298d06815b0a9405642898b520a2215cc2b7088d02b605682b912bd0aee16082be815b02b415d446792d2119a15dc2bb10e5144e153886e857f0afc43244f986460c8461c41f986462da40fc44f189e213e21fac26d07e9046608c842e89f3314c5678321189107960df8b3283a3138c0f2401f942628fc0e889f8801f003c00f80f4838b2e9c5ef81c5165d129e0ef8b3a8797129c1e544f588a611546bd8162836706e40d9444f89ea113c27c450197c6353459943c580920f12029c053196e115467d44f189e2312c1918acc89e30c7418f8ad0838f2e746178179157506165ef8ba7038e311a0b5c16b030913b65ac8aed03be2d42275c1df165d13a60af8161002636220b5c16b02da05cc548416b975a2b440b58bc8893f31545d581df166501d603a849e84eb029412840958b922d7c2744091820209d2001c09100060252274c5c9186e0dfa272c4d706f90e161c284ca89bb074c62d44cb841635a2261c31905fd12d619084b4893b021c261437b893a0dec50144c3824610ba073c0e702a9079622585b1023d05360f284e9029912fe0f38c9e897b01f431444b5805611c41ea84b19a3a35b21fac26f07e9) (ReplayFast.packedGroup 6 0x45c154821f0c960a3c344438785e623b21bcc0710341093e2d8824e86ef12b4102433f88e20c8417d42eb82920a7c07482ea842708ec10985c6837306e425e410183720cfa013c1b9004d001e0808006802300440034095812a001a142c285000d0dd6241800686b7344c003409f813e001a0b0c161000d06d60dc81b486b3308c003435783720f2a029c1b900a50d260dc84f483a306e40e84343837234a219dc1b909d10cce0dc8494864f1144003426784ce001a184c309000d0c9628a800682bb0574003410f8372043a189cd21000d0c1e0dc833284a306e412841b1837206c208fc1b9023d056e0dc815a845306e4114430383720d62126c24d000d024e0dc809285fb135400342f98372310a17bc1b907650bd61d0800685e706e432042ed83720d0a086c10d000d0bae4968006858706e416142e98372350a173c1b908950b960dc8cca801306e400442e3837235ca16dc1b91b010b360dc8d448597356c00342c983721a2a160c1b90c350aee0dc8d04856b343c00342078372081a157c1b909550a8e0dc8cae854306e417642138426001a0a2c145000d0a760dc8cbc83df07bc00341eb83d6001a0f3c1e7000d06b60d68006835f06e40d7428989fe001a116c22d000d08ae115800683ff07fc0034147828e001a0fac1f5000d0a1e0dc86288147028c00341ab8356001a141c757000d06ee2878006815302a400340af815e001a000c001050606f40dd8a12850728fc0e18a0e84f7075c5a5409b98aa2eac0e98c068023004404d409f8022027a048c0110121099e008845e84cb00441db415d8022057212bc01104ad098600882a084ab0044673406f802201ba125c01119090926008833a8237004408d4237802208da123c01118f908ee0088cea847300442fa4235802232a2118c0111925085e0088c96842700442864205802211a2010c011004108060f68aa68243127c09081dd03c22bf20fec1fd175a137460441fd83fa073c0ee8c1a83fb2ef40eb8b8e83f7306c60481e1164107de6b88550833f228403289da82cb07740f08af682770aec1a4888c826308141fe412982522ed458181e1177d04a609484a718c504a60ee81db169d04865dd81db169103b62848006801f003c07681050eb503b600786fb0242003c07687810daa04c408b85b508b203a4094413185460b04457878881db003c09080350df5003e076800f024204143b480350ded03b60768131027636b4386413b824203b4007829b027204ec57185a9055605941eb82d7082e192c322869b05120a1c2e8874d0496084c5bb413181da36b42f1813d0de604c40ca8006801f04e409f85e7001d03b63638121033e03b40fb81fa81db067c09080ed03f7041401a876881db179c0828139027e1d8c639867b097203b20cfc29b0552067c0fb812111761b7a0fbc5e7027204fc2b58bc0833f1b9c01a8120832b067c14e8be882431dec0ca81210b5622fc3b287070f921b8a0d2c131000d04a666a8776801f0fe45e0856b001d04863bd87b902420ad43a441218ef6048410e87b90252065614d81050ec904a60ca82d50c961a6c09441958b4e16a445f87648253183c3da86e307ae03a40778cd50f61048608a8125027204f408981210b7e0922090c139027e0fe208ac13d0272378c6848006822707dc1bb8006820b16c445f40ff848e001a052c0a5000d03963268ad90c961a6c6518cef06263342013cd41196e00ec05e401181ca004425d802681cb1df4008c35b00221d9c07280110b310396372801181ca009c00882e505c600d464485da81cb0d6c0728027804e0d6c3b586e90bda1e12079c2b704f60b6a072c0350df1009e089810501fe03cc0138261016236443be86fd0ee60b1c14183991a460392089c0f3042e1e32082c0f30dad03fe07985bb0edd03ce10b85bb01fe1e5c37f879b01e61b6207fc21701fe1bac07f81051b221b6a082c0ff0dca0f8428883990b1a1b2207fc02704c202c41f08511080e03fc15a81050e12039430e86c10ba216a41ad8766820b009c15a83e10a2203cc6c88701050633c433c869b0ba216a41ad86f881ff009c13080b1042e1eec3878d91056603943d38ca305060e6463a40f388060adc08a8a110d7e17442888387071e0e4405882cb034902fe0ee8b92817b099c0fd8006813b0bcc2f58bdb0396307a044c1fd017e001a00ec01d10c6249c15b8922803b00741598a20803b220c15a8876802f0aa42894007803a001c3f285ab0d9a005c07f80350fc61784035c3d30b85005e3de8007817a001c00e80ff013a218448d80b5121236c433e8ad900d6005c00e82f910c101ae00e806b000e218407f80b5121236c433e8ad90cf6198421985870e721cf408e840d016e03a4520812718e20b9c01e808907be119c648890e813b001c08e8281020a16dc03582c904ca03cc009800b013a025c60e8ca881e7001c035892f0592329c6ee40bd803a03fc01a886101fe001c08e806b08820b242db8ddd0fae005c1da82c2800f001c08980bd032a04a414d80ff01e604820cac01d10c204a607c841a824322ec00b4113817a03fc201885101f210dc08982cd19ca0b6a089c0ff10a200d4474801d11d602f40898ca30cf231cc00b856b064d044e07f80f9080610dc16d821d119603fc01a88e9003a23ac10688e3074e17942668d2e817b))) (q (q (ReplayFast.packedGroup 6 0x32ec2ad8c630a9607fa060c33f063e316c0638c5480fb00ac01480c080cf012401880630bfe19d403e8c5b067e019c060cc4d077a2eba03ec07d011b152c631407d9816030416540318006059c1178c0b011a2ebc0ff807d18b6131c26780c70e4631546268031026a2b4c18f80c316b20f542fb81a7186206245e5839d059504d6117808d013101f6117808d03fe033c257813516b208bc04681ff022601f4605800315a6052c1ed82af075e318425a8c4d0e4611540d9414b826a2d64023808d175e00a41178c0b02ce01740fc862118aa18ec0aa8c630a6e318209ac22f011a030c0ff408d826a023456982e50741031e2a48c62811b0e1c59b800300e2064c65d8c5b189a031c06e8b59011a315209ac22f181604d4569818103262f2c62d814b02af031c5ac4135828e08bc0518387166e302c0b38003026a089c31e85fb1862059c0c8817f18b62f2c12683c4826b0e1c59b8025028e08bc0518c0b02ce000c618819102fe316c5e5824d067e055c09a8c4d04b20ab41058cbb188e318422285d705a10e1e0528387019e2b4a1c3c38707430e845e5817f18610e8662d833f07a231321c3c22f1816059c00184cf05c6060c2ad8ad317963134024802b18c614c42a48c6118aa0e7418f84a8859731842988c62849b0c6419082ff1899068625a8c608007029c001810d070e022204cc0cf03fd000e09c83eb049a0d64021849103420b2c04c800300e201a412383a080070d341f580a9166e08b400186050bf60e8c1268043092206840b380bd075a31545698cc505ca188c62d8bcb06460f121f5c0a707a22a2a172c19118610aee15d82e50b7e3542172c5bf0576104a01dc03b05ca094464643cd879a07740f089ec87b70abc2a84085884e047404243bf822608a603e822885f3152c09441c983922fdc0f08b168393072417c421f843e0efa173cac5157e0d5453b418f831e09fa099c02d02650a0e22e845704760a0a0fcc02903f1070e17381c283a30fac479401f803e07420f8c3db03e10ff60ea8b4c87b314041ec81e103962c421fcc5670ada08121cfc1d515010e260eb81e114e90c161828389073d0fb601b84a487c70a341a883ff18790ee655181cd14f50dde1f683b906ed0efe56183bf151d0b561f1844e83c7078c31b82d482af0124254815687cb0ed43ac43e38d32000a1f0c47b105e00d43e143db87b607640ea8c6287b72d3c0eb8b3a8683044c114ca07028a0a1a0e2c1910451050e1688143197d070e0e181c4858f04e409e81128137026c1a081d7039e2eea075c2c701d50e6e1cd83fc87a717142e482bb1afe30821ddc54f0a8a04821c0c50b13390d8e5318a1b03ba29c219bc17902da2a72198cb051672139459b432587c20c940f081dd15f50c962758ba6835f06bc23c4313991a0aec41a429d88620f8a133cb79177a05cc54a41db88a626b207dc3210d2217f41e2407595562c6c6058c0916aa01d4602401f87f2007c0ea81db141d034e3338380813f0a7c1924021876a0eec6ed401b84ce006c07d80d3076a22e4248842507720c4c2cf856e8037099c06983b5117204e421183bb07ca008400d81bb06d6027c0368b5e8037034c02183b5117204e415d801a80430ed406983a91171006e151842707760f94093801b06c601b4010426781a60f441da88b9084a0a0a07dc3d101a7034c2138127027210941dc83b507da0f9401f80fb066e0f6c24284d1053a15bc13385c681a700ec1f683e501a60cdc26783da81a70fb41f2820901a60cc20d7c1af03920f4a0e1c4071702076c0e143f987f2007a206c8390f8a00d441d4407838a07240e1439b873606fc0ea8be087fb0e6c0de8b0e860b2c4c1828b348387071458681c315f50fe64f981cf13d90fde005810e83cb2f8c0f28c06835f06bc59342f78bbe23dc17b43e1976e2cf40ed8c4687bf0c8c18f8b4084f32ba456881cb154d090619182411871061613c818487b32d240e48bf287af0f5c58981e117e90f5e0e581c9169505960b2847687a72df458481db17b90f3652f89fd03b6285a05dc2f301760212182c1bd164105960b28b2d03b62e8a17cc1cb169d06be58481c315ed021617982f7010a06ba122c24509d9027604e830484f309e40e581c3176d09e65c081dd17d50956087800b06b907c660681f11649040608085c4836b32542e480ed0a0606d204ec09d03e60b62103c45b040d09262e182550b91081e230827881431aac0508248836b06d417c820680d717942d5806a8797270c66a89be84bf16c412f43c387b207d21dbcd5702250cfe015833e800f08b400343b3820a10a20facd0903e904fe09f8559040903ae05c851901d50b7e29182de84ab16b412a42ab855616a4077829b07ad09e612a823b0b8907fe13c81fe874b34242a2808887430934656810c828b05145078a1703ae284a0a2c145039e0774522414594be074c51f40a3814605140ff4207840e049a1a0c34118310e3e1d083a5071e2a321d2c1d303ae2a421d0cab3152a073c569434183ba2e32124c3410a0a09221c7c1dd15550b7e18882a989821c82138cb4903ae2c7a0d4c1bb06dd01e626d80790351030602484a90739006618180e2802b006400a80c082bf09c40af428f863a00bc238835105bd0906190831d158104ce2328132843f090410f8179170d087e0bd8240822f) (ReplayFast.packedGroup 6 0xd9427e854507a21084213842d023e3522069c123013d02be1e881f4813f141c1e8809f01120bcc1b5809f011207fc4f7854f015d02e6204816b0172077419b40b982d6102413381e1087e29ca05ac53d086902c61f9843a813f0f4404f8425083e06e4028409f813e02c400dc3b5003632b2058c36501aa051204fc36506be10bc1e880d5140d02562f380ed0b92003c2b4856b06fe36346818207036e02f4044822b0129027619a804a80f303ac20e80b901d604b423584190c320f74069407387e2150c278404b80f203cc43c809d00e6178c0d2804b059a0654433407980e602c404e809f034a045c01a807900e502c604f807301e601ac01a897680e701cc413807301e625e40588dad013902c6039889880f301ac49c407381621f04058800f00e60b14449809d016201e41558878816302d404e80b1056e027c175805e816b02740588dad056e01cc04f8149067a03a466a89728163027404f80f300be0a6c401407381e601cc44b80b1016901ce039809c81e701e404e40b5813a01cc41240b1813a36b44bb40a18b8e15442d385cc813b221404e8999014202c44b2809f0eda31e421882c5132502c6442809d026224a405089991022027c05a898f08661db407c8d2b142219e40758ca3021204fc0978511074e02c41c58405068e179c11c8c948143027c01a8996813b221404f803500d6265a039c09f006a2b8c039887880f316c40398281020a0ecc050812b04ca179c17e8de71b1a325427d82570472124c14f8a6514c6314462f811f08e212cc5f4809d0d1a14bc0c58c6500f21262039c59301e6164c03940f38142027c079809f014215d401a80e5111e10cc3e08d3f0cfa1a1433b865318ee157c184829f02620b5a079c035113103962d880a711de20d2050c9c7112e209404f80f3014226d46d88679042224e204fc14b132a03944ba809f1129052e07283b312e903be1318d4a81cb22544ca8dad1045027e072809f126d03964e280a5014226cc4118065056e0a7c16b80e501d203bc1e5409f904602844d98065138603e40a5813f074e02844d98795106a16c413285e70b8a329404f8c5916760d44628414b841a02e430c861d0cce1b040a540a1823a02d4053879510460eb4050813f126e03e408e812701d2083405c86170c32187456c86670d820f044e1806b029710f44e2413f937222444c88821027e26f452182b71376041c19e80b719ae26da09fc06b006a26ea09ac53d0a7e01d2073cc0715560c7c60240df86422cd2064cacd06aa29e2019c033006e07fa063c13f042d01d66288ad7063e3162035c00f00d5019e0ec81e103fe0ebc65d8c0d0a920374066807480c7019c0318002818b163c17b40c18bce33fa05fc2b3056e252c01a825c811f30e462083550519015e21a80bf00ae023c5da405780ae379205fcc0d00ae307a057c2f302520d8c11984be813307540ec8002811f074c001408d87122aca033c0670a2e2cca033c1e104e1018e60c81d51691017659a81d903f5015e0eb80be80ab0724200405180a2029c1d280ae80a302bc2838296809f2ddc5e68bc7160a135c279404798ae135c5678c57178e0e546034045960a07345e1403186322892015c2af0225004e240813e8007011460580cb00ce00c40098045181635c4630816308b6000c027802b030e0cd462d8ad3189a315418f8b59080a0dcc1478935166e085425f8be6808b00ac00980670062281410e81f68057000c626804f15a6031c6318c5b0a9e14dc6058c61096a03345ac4013800631340278ad300ce01445ac8013018e318c62d854f0a6e06846054013809e019c028804701c60294027806700a2011c0718c0b15a6000c6268c55063e2d64022802b0062297c530805500c617e432b801318b60cd41d8836909a62122009c01305b60a1c089405582f605d462d82db175d011e0278ad30006313462a831f00ce01445ac8057006208741168c630a9614e462d833518c20e341b9828f118624d44c881790436078a001c04701aa023403380310006023c0fb4003809e2b4c0468c5b181605ec023806700060114028805700aa2d6404c83af18c632ec29b8baf0226318401480c101ce0172060c72308aa004c0d9409995a6316c605817b14c2315404c8baf02260f6c0fc4099997622e40e88268811f035c023408d826a0cac19680670062297c5308d7d07ea30c2023c04f00ce00c4047804718b602341d580e2811f000c1d78c631976153c0ff4047895e019c018804716b2359c2a8822d0546056c0444047809e2b4c62a8323166e009403380310162011c071822d05462ebc044817908e60d5c03184b118c1013e06d80dd011e019c0278031140a1542047c067009e00c46b840679796019c56980cf00062f2c0338ad3011e3134197809918b6302c0b8849b006207fc151827702ad02660018bcb00ce2b4c0478c4d065e316c01880d1045a032406f82a316b231545d7808902da0bcc631853918c20e2c1b982191179023e5e5806715a6023c06d8c5b00ce2b4c605815702e211c424d806715a603143178675096e0c7406e8c54811f2f2c0338ad3011e023404c408f9796019c1048ad280fb082c0478225000a0e1431e406780ce05bc0b98c0b011a316a033c031000601f403383190182313465d813518b60c8c62a8c630a9e035c0ff41358006)) (q (ReplayFast.packedGroup 6 0xe0413f89f7149d0076013822d045e0b3c1838009003a0f4c0c2401d804e002411682cf045e024c06a81c28013002409d801c804f003c07740258a0e027c1d68d270b89005e19a80f90095002615c80170039001e1d680a7000e0dbc00481ba802b303c1908c168013042c01f84a506dd001e00480a7002a23c409383d1045a00945128c37099e001a012c015014e080c2e34015808612940dd4009827200dc004811b034604e4004811b0856029c4ab4009806e04e4053812701ba00241ae836f06d60ef41a2807100d2091c6564009814e036c09380bd05d206ea000c00101aa0092000c009004a0054000854f025100060048015004a000417c812c802b000400a8024801300040128009002b151c2a0812c80130004013812d004a14ec2a780030012005409e80d918a2317c59d8bcf18ca03ec0ac4027804e000c0048025090a06340a6854d0a962cec5e78c6518b2013424c4027804a009c2a58054804f000c0048045002a00940138173009d002601280e10011009e5f281cd166900260128001001204b200ac001004a2b5c00a854f025900562a580248003009c012822f054600540008a6314ca06e414b4015804a08bc1518085004e0224094854b005200ac05c80148053009411782a3004e04a41dd85390a9e02244f78085076a00bc05d80030052022411780cb01a609141b988c5117a0d4c10d8b2e805f0ed4012822f0546009c094854b13de0224042816b038e0cec150834904de09b415f82fe80570a841a4815280532ce40ef8bb0804f009c01285470a8a02142a081510052048c45c8d488053151c2a085450052317c5328c5915ae0c8c02581d1081608bc0588338804f009401385470a8201fa013c497004a0c3c186832b06521514014822f02c5009601280270056125c111840b076a003c0f984350a7a00042a185bd0b7e01fc03683ef00f6092a015c027004a01cc02583af009202d40964027808e0094015809f004e01d402b80490095009e015809f004a000468880268057011c012802f0056154c2a884cf000100ae012802b005e011c01283d1009304b468882da805f011c025802f1976009c03a402f809600941c7809b005e0c8c2ad81fc808f035c012402f871e000c09f80e6804f0094053804b004a00040b38003058e009c2a48531098e1304073823b03a60704068802f008e31246278ba909ae060c5e2820b06f60e4c1cb893e808f000c012831f14ba296c04d8183008e0dc424e402f83a6059c548818301860492013c149004b009c0018025005e0124025805d03e22a2c033854901be2cc202ec049009600bc0138003004a018c073831f03b22cc2024c027075e00bc09681ff038a0db2017c0eb004f01240fa805d004e05f4013804b009202bc182802f00fa0c8404140af8a7e017602481f507a2017402481f505d2042a041ca79037e2a8203ecb31037e2f8202ec02700fa14f40644027809207d4013805d1a2101f6096805d815e012602e807d01060ebc02480c98096015c65d80728107038c164855480fb01742a1808280bb0c0c29f80e280930d8429f854307520fc4025402f955604d46044015802a150c00185370a9e07fc02e83ad075e32ec025812f026201245558a79159a0324017807c809301240728c09067e3012072c20b09be132a02ec0150a86153c0ff800300ba0ebc025802506420eb40338cbb1661009655581d914f100560968025028a0054057808381c60c0c0794015825a00940a2801501ca066465d88b908160ce41f7806d05de010c24880e3022a08c411a8247010608ec17040e5825a00940a2801501c604540728551077a07d404080f5050a329402080f1078e0a4207ac025028a04b407183bd106a044a072c52b00370ef40ff4015813e04341de8007813e001c0dd80bd01c622c4101810d0086006c072835906ea128400a80f481cb34dc0724145825a051404f80a8828b04b4000819919760ccc05240298052012c62f8ad70646316209ecc5f15ae05cc5e74029863204b4116822f0546317c5da8ad700522f3a091c3f71b39036618c83f1010a32ea027c123045a08bc027854f01b2151c1d7812900960a8c1f8404f845e08b4091812d0546009462f8ad7179e31645da8323005311cc01482fa804b08bc116812d0546000429c8545077610240658003009e11b4092824506460cc401282fa824b2a6456a8acf09ca2a1a091c5410006152c29a854d18b231945e784d706fa1262089c1ff14b207d2000c0cf01aa0514052813d0296044c506800102460a4c007812482970a8c0a4c0d7025904f606a8145027a07a40a4413d827a138c237811d024b029c09280d7025a01fc24b8223061a0fe42434149845202920a2c0a505b6051405282db0a7a08a20a2c53d022504fe04d81d3063e2ea209ac321180901ce09a807282632b54627832118b904be54c8bc506422f22096c33509e2012a095c3af0095047e190804a803f07d44fa801e822f06b40d582368213090461f40d197c22f8c18f831d15422f94171853d01a1023e1f1808e81a3044c068808881a708b406580d281f313c41ec83d7063a0c8c1dc8adc81e7154416480bc81a70bcc1c5409f813e109c210842d010a034c1b284fd07a2047c0fa40d3810a034c075c3d103fd021604f812301d6027c478854f0842021402a40eb813e) (q (ReplayFast.packedGroup 6 0x2a3c0168aa900022aec1218abd05a6004c31286210c0218ec1358227150a059c1d5821e8027007c53b8abb02ee094c5618ac90946004a011c001014a067400b80bd004614ac5654023802e2b1c0ce8aa9014a29dc529807702ce04dc31a86010116008c1e1401b8456051c0ff400f875a029c012800f008a1c4439384e70549003e1d68045001e006c0278049108a00ac2d782031a4e124402883b680370eb4000801b014e01340188374803700040078043007a00fc11d86870a9602a400d4043802e011c1d68045000215442ab804305ea149a021c3ad008a0304021869680370eb4022801b0099014600081e703de014201dc28106b500e600080a5012a011c030803912e225bc0318877001211d201cc0610072263401a88828073000401c8063080602940338a430aea21c437b8ccd10fa01a443d84331b8619e433e869b0cee13246d0803b0abe12bc42380530456012c0a3801915be0fa400a81b50b8e028411d8537055100ee0b38611007601ac00b804a80d70ef41a783ce80d30eb42734067910211340318107142202dc19e80e9130a049c088829513d219e4219831b12fe0e44273406380c60094406406380c200d43df405f8002029409340598256027201cc05f04b2018403187bf080600940238881015a220c01c8059047d018e012806104b6203407b80471319017e030805f0f7e0ac4023888280bf017c030819b1292203202fc06100be1efc158806b1105017e03082590336017c18a880e80c3202c012898910fe25b403088ab131501860128d39081d0176145811680af042404e405581562aea029c001064d013e0008282809b00040d4404b80020ad2024c00101fd011e00081a4808b00040dd404385e2012a01fc4cf009500f6262804a8077102c02540398af203f2008c2c70021001e0038019113a222401288a5034a229c09c8ae310fe02940768c8d0abe16c401288a5034a229c2ba822b111202f441a81ad035603a40a1886b07f622841fc80f107920b7c260806f07ce227c030804a806f146403c402b8002084a00fc0010149006600c8cbb099e0ef200cc8b9008632ec2058019047a0ef400e806d04ea04e411a401d875e32ea00cc8b9092232ec006800101da04e42e3823b08160ebc177400d802a003400080a501b607fa00ac00101d9003665d803909220de2000c017003a003423f8019022a141c27d853d0a7e007c26784c10096081412483170ab20aec5cf8037000200540c8830103aa00aa01bc2e3032e18c2015cb2b16520c7c53b401f801a007400b80190a7a011402b4019803a07cc00ac00d003a005c05a400d803a003406b80cf002a125c1b28223007a122403f815107de0c2c186800f081608ec03d829109c2046200ac00d019e000400b80d7002a06f419a804b003a006400f802b063e07b45f8402b83da2fba00fc0cf000206f41004019819e00040de80d7066a012c00c831d064607b45514019819e035c0f684d8802b0cd40258019003e0054557401f863a0c8c5564019866a0064025400d802e003400f801c801b0074245800d00a600341d780468033305c00c8ab0804f00bc1ef8a7e80330c7c608400d803a00341f6801d002e0c14277800100322e2c2a183fc801b00740258141002e009c18e8321005600dc0068543156a0754541403787da0072015c01d0916005c08a800101ba0d0c52e8a5b18b2079408d85bd0585009e00e83ed003a0f4400b8001073600642a18b4503aa00fa00cc01d002e006200ec01700aa012c00e802703fe013c1e88049006d009e00e80550096005c06b80cf012e0004026814107a2009c006801503ae00aa013c017009601341e8803b004d013604d838f064607f200ec0550096005c02680d7019e029c000855b00ba026c00e838e80bb1494026c0550096005c0ff81f107a20b8c026854900c501561d7801700ba07fc02a82e3062602f416080e280bb015400b8525077d015600b805501ae033c04b833507a20d0202ac01703fe02f418981b080930c74190806301ba0124000405380e20d0a013c001004e09e4014831f03962fba023c3d1066900de01b804701323012027c1fb013209ec59a404d8002011c18f8049811a0e241cf4047806e02640f08c12808b355416c403f8a8e305201bcb1d1686075c598402f967e29f45a38335023d009601280a50129009601285e7005e00dc0808054806f09440808296804b179c0768037002e009201bc0ed0bce07cc00b8434804b009402b402f8bce1724076801700ae07cc012c25505b1007618f859d03ae16740e78bb8802f08b400e85450a96153c06a802f004a036c00b402b805631ba012c22d045e014c11680d5003a1514017854f0a96036c204812100020cd40258323063a0092017c037005e007429c822d0a8a035411782a3064a0f344f7808902ca00fc2f280c504f900fe1768008806f08b406d8000805f00742a280d5045a08bc151808913de0f3405d402b86ce31a2014cae9063e31b2013c323063a2b740e58aa2804b29ec0f08adc803b08b4117801d012600a4127802705a200746c6850309f615042978c950b62041408e822d004a08bc014829904be031c0af8273095a0ddc1f78311069606ba014c01d1b1a151c64a822d004a08bc179810f03da20d406d823d000220d42d88105023a340c14f826505c2) (ReplayFast.packedGroup 5 0x1000600fc00b80a5022a002c004800d0022004c00a81ff017a008c0038005090a0984007814f00bd003e24280a3030600c2003c00f002e029400a81ff00060034012801101c6004c01f800704fe064400d80590aa2010402283e5070600644f38399004e0b540144019805e29b402e8a6a8023029400b8011002700640254011802a003c0018017001200cc0088025014a07fc0c780bd00b6003401f8007011e0f8414e804500be083c24780f100860144026400d8012005c00180a5000e0e441d380dd025603346af867d15b2003c08a803f002a0114012805f009602f42af80e9186e008401580870c1a004c1f78103048e118c2068dbb016e228a004c003007e005402480450082013c02f400580b2001400e831f00ad001e00480170006007c01f8001002a011402f804b000e30da004c00f000600fc0048017008e009423d80bf08fa007c08a8001001622ac4a389d1006e275c00a80450082017c025855f009e30dc2e782df07f2067a005c02d051202f2004c889004a003c01e899c8007003c004805300062672004c00f006a0024012847a801336b40064003802e00040528009001a0af40058039000500d60068dad001e003401a8047004a210c6c2882e801b005c00080a5001200ec029800b05360a9c001c00f001a000a01ec0651355002e00580098012003c0238025091a003c01a89411b0a252a004c00f10d621a4023802508660024437859510d9002e00b8001014a002c02a803d057a000a01ec0550002029400b803b00a60a9c00b80a50016000e0528015008e000c01e8b2f188a01761aa82d48077003c02380250096017423e400b8016006401d4055801e0004052801700aa011c012803908fa0f844e88713113900e60078047004a012c23e805d00ca0a6c01c405d801e222400388a505ba08842f440558536014e0078053004a0e02029c433008e009400480390b2a114a01dc03b01c500e644589ab001e0e046c281da806300c401c405180ba00e2004c2810011013e0a180388023004401c404d82ba00e2024c3b3007101166468038808702cc01c40418b6200e201fc11d007100f614082ce80630174048402d835a00e2015c1ab0071002e09580e1014a00640b081ff03ea122427184c30016010441a81b6804702f404080e2803b001404e84f91875006600780188027361c01c4005803e29dc0008023153e00140f58ac505aa008c54f8001000a07ac562801f14ee0d341a982e7003a2b02002c00500260152002c017003e07fc5478aa914ee000454b8169159614f42958ac3158e11cc07280050265004e0118a9f002e007c0ff84e314ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19236 : (runProg 6 (evenMask 217) (s19236,get4 s19236 0) p19236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h64 h72 h78 h80 h87 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s19236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5002 u76 76) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1149,Z6118,Z1149,Z1149⟩,⟨(R u43 Z2248 43),(R Z7648 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3372⟩,⟨⟨(R u65 Z232 65),(R Z5265 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1466,Z6727,Z1466,Z1466⟩,(R u113 Z2550 113),Z3762⟩,⟨⟨(R u107 Z554 107),Z5481,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1781,Z6942,Z1781,Z1781⟩,(R u126 Z2769 126),(R Z4224 u79 79)⟩,⟨⟨Z1018,Z5731,Z1018,Z1018⟩,⟨Z2022,Z7415,Z2022,Z2022⟩,(R u107 Z3028 107),(R Z4578 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5022 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1206,Z6372,Z1206,Z1206⟩,⟨(R u109 Z2321 109),(R (R Z7688 u28 28) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z5298 u79 79) u112 112),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z6809 u94 94),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,(R u113 Z2603 113),Z3854⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5531 u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1853,Z6977,Z1853,Z1853⟩,(R u120 Z2818 120),(R Z4329 u96 96)⟩,⟨⟨Z1063,(R Z5767 u96 96),Z1063,Z1063⟩,⟨(R u120 Z2078 120),(R Z7448 u28 28),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z3091,Z4628⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5050 u76 76) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1305 u90 90),(R Z6460 u94 94),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7755 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3575⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z5381 u96 96),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1588,(R Z6842 u28 28),Z1588,Z1588⟩,(R u120 Z2661 120),Z3886⟩,⟨⟨Z883,(R Z5563 u87 87),Z883,Z883⟩,⟨(R u109 Z1918 109),Z7017,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2879 120),(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1099,Z5806,Z1099,Z1099⟩,⟨Z2176,(R Z7488 u64 64),Z2176,Z2176⟩,(R u126 (R Z3205 u110 110) 126),(R (R Z4928 u76 76) u79 79)⟩⟩,⟨⟨⟨Z161,(R Z5221 u79 79),Z161,Z161⟩,⟨Z1388,(R Z6588 u94 94),Z1388,Z1388⟩,⟨(R u113 Z2515 113),(R Z7791 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R Z5454 u96 96),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6870,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2713 113),(R Z4100 u76 76)⟩,⟨⟨(R Z984 u87 87),Z5679,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1981,(R Z7193 u94 94),Z1981,Z1981⟩,(R u26 Z2956 26),Z4528⟩,⟨⟨Z1115,(R Z5867 u112 112),Z1115,Z1115⟩,⟨(R u43 Z2224 43),(R Z7598 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z3291 126),(R (R Z4961 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5006 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,Z6182,Z1154,Z1154⟩,⟨(R u43 Z2252 43),(R Z7655 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3390⟩,⟨⟨Z247,(R (R (R Z5272 u79 79) u96 96) u112 112),Z247,Z247⟩,⟨Z1490,Z6742,Z1490,Z1490⟩,(R u113 Z2554 113),Z3767⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5487,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u43 Z1792 43),(R Z6961 u28 28),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u126 (R u120 Z2775 120) 126),(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1024,(R Z5744 u112 112),Z1024,Z1024⟩,⟨Z2044,(R Z7425 u94 94),Z2044,Z2044⟩,(R u107 Z3037 107),(R Z4586 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5029 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u72 Z1239 72),(R Z6410 u28 28),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2325 109),(R Z7732 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩,⟨⟨(R u72 Z289 72),(R Z5313 u87 87),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1575,(R Z6819 u28 28),Z1575,Z1575⟩,(R u113 Z2616 113),Z3861⟩,⟨⟨(R Z746 u16 16),(R (R Z5542 u87 87) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1864,(R Z6994 u28 28),Z1864,Z1864⟩,(R u120 Z2867 120),Z4338⟩,⟨⟨Z1068,(R Z5778 u96 96),Z1068,Z1068⟩,⟨(R u120 Z2087 120),(R Z7454 u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u45 Z3121 45),Z4652⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5199 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1314 26),Z6484,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7776 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R u72 Z385 72),(R Z5409 u112 112),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1611,(R Z6846 u28 28),Z1611,Z1611⟩,Z2670,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R Z930 u90 90),(R (R Z5580 u87 87) u112 112),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1931 109),Z7023,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 Z2883 120),(R (R Z4402 u87 87) u112 112)⟩,⟨⟨Z1103,Z5817,Z1103,Z1103⟩,⟨Z2197,(R Z7534 u94 94),Z2197,Z2197⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z4937 u76 76)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5227 u79 79) u87 87),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1392,Z6630,Z1392,Z1392⟩,⟨(R u113 Z2521 113),Z7819,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3688⟩,⟨⟨Z459,Z5461,Z459,Z459⟩,⟨Z1742,Z6874,Z1742,Z1742⟩,(R u113 Z2720 113),(R Z4112 u76 76)⟩,⟨⟨Z990,(R Z5710 u96 96),Z990,Z990⟩,⟨(R Z1991 u110 110),(R Z7238 u28 28),(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u126 Z2983 126),Z4542⟩,⟨⟨Z1127,Z6006,Z1127,Z1127⟩,⟨(R u107 Z2228 107),(R (R Z7604 u64 64) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3318,(R (R (R Z4969 u76 76) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5012 u76 76) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1158,Z6304,Z1158,Z1158⟩,⟨(R (R Z2294 u76 76) u112 112),Z7668,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3436⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z5278 u79 79),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1509,(R Z6784 u94 94),Z1509,Z1509⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨Z618,(R Z5494 u112 112),Z618,Z618⟩,⟨(R u107 Z1827 107),Z6965,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2787,Z4254⟩,⟨⟨Z1030,(R Z5754 u96 96),Z1030,Z1030⟩,⟨Z2049,Z7430,Z2049,Z2049⟩,(R u107 Z3045 107),Z4596⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5035 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,Z6422,Z1254,Z1254⟩,⟨(R u45 Z2330 45),(R (R Z7737 u28 28) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3517⟩,⟨⟨Z300,Z5319,Z300,Z300⟩,⟨Z1579,Z6824,Z1579,Z1579⟩,Z2648,Z3866⟩,⟨⟨Z750,(R (R Z5548 u87 87) u96 96),Z750,Z750⟩,⟨Z1884,(R Z7002 u94 94),Z1884,Z1884⟩,(R u120 Z2871 120),(R Z4352 u112 112)⟩,⟨⟨(R Z1090 u87 87),Z5790,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2102,(R Z7458 u94 94),Z2102,Z2102⟩,(R u126 (R u109 Z3141 109) 126),(R Z4674 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5211 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1324 26),(R Z6545 u28 28),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u49 Z2505 49),(R (R Z7781 u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩,⟨⟨(R u72 Z391 72),(R Z5425 u87 87),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z6851 u94 94),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,Z2674,(R Z4064 u76 76)⟩,⟨⟨(R Z934 u90 90),Z5657,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1956,(R Z7073 u94 94),Z1956,Z1956⟩,(R u120 Z2889 120),(R Z4420 u87 87)⟩,⟨⟨Z1107,(R Z5829 u112 112),Z1107,Z1107⟩,⟨(R Z2204 u110 110),Z7546,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3235 u64 64),(R (R Z4952 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5247 u79 79),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1397,(R Z6698 u64 64),Z1397,Z1397⟩,(R u49 Z2525 49),Z3708⟩,⟨⟨(R u78 Z492 78),(R Z5466 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1768,Z6932,Z1768,Z1768⟩,(R (R Z2756 u56 56) u62 62),(R Z4196 u79 79)⟩,⟨⟨Z996,(R Z5716 u96 96),Z996,Z996⟩,⟨Z1996,(R (R Z7248 u28 28) u94 94),Z1996,Z1996⟩,Z2999,(R Z4558 u96 96)⟩,⟨⟨Z1134,Z6050,Z1134,Z1134⟩,⟨(R u107 Z2238 107),Z7618,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322,(R (R (R Z4974 u76 76) u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5016 u76 76) u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z6336,Z1167,Z1167⟩,⟨(R u45 Z2309 45),Z7674,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3464⟩,⟨⟨(R u72 Z277 72),(R Z5284 u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1517 u94 94),(R Z6797 u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2578 49),Z3816⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5502 u112 112),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1837,(R Z6972 u28 28),Z1837,Z1837⟩,Z2807,Z4312⟩,⟨⟨Z1038,(R Z5760 u96 96),Z1038,Z1038⟩,⟨Z2060,Z7442,Z2060,Z2060⟩,(R Z3076 u28 28),Z4612⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5042 u76 76) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1293,Z6438,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7748 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3545⟩,⟨⟨Z320,Z5326,Z320,Z320⟩,⟨Z1584,Z6833,Z1584,Z1584⟩,(R Z2653 u56 56),Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5556 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,(R Z7006 u94 94),Z1888,Z1888⟩,(R u120 Z2875 120),Z4366⟩,⟨⟨Z1095,(R Z5797 u112 112),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7470,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3150 109),(R Z4706 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5215 u79 79),Z139,Z139⟩,⟨Z1360,(R (R Z6568 u28 28) u64 64),Z1360,Z1360⟩,⟨(R u113 Z2509 113),(R (R Z7786 u64 64) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3635⟩,⟨⟨(R u72 Z395 72),Z5448,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6857,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2688 49),(R Z4088 u76 76)⟩,⟨⟨Z970,(R Z5664 u96 96),Z970,Z970⟩,⟨Z1965,(R Z7141 u94 94),Z1965,Z1965⟩,(R u113 Z2928 113),(R Z4476 u96 96)⟩,⟨⟨Z1111,(R Z5846 u112 112),Z1111,Z1111⟩,⟨(R u43 Z2214 43),Z7574,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3258,(R Z4957 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5259 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1448,(R Z6722 u94 94),Z1448,Z1448⟩,(R u49 Z2529 49),Z3758⟩,⟨⟨(R u43 Z519 43),(R Z5472 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1775,(R Z6937 u94 94),Z1775,Z1775⟩,(R (R Z2760 u56 56) u62 62),(R Z4212 u79 79)⟩,⟨⟨Z1005,Z5724,Z1005,Z1005⟩,⟨Z2017,Z7407,Z2017,Z2017⟩,(R u43 Z3009 43),(R Z4568 u96 96)⟩,⟨⟨Z1144,(R Z6066 u94 94),Z1144,Z1144⟩,⟨(R u43 Z2244 43),(R Z7633 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3352,(R Z4993 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5003 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1150,Z6124,Z1150,Z1150⟩,⟨(R u43 Z2249 43),(R (R Z7651 u28 28) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3373⟩,⟨⟨(R u65 Z233 65),(R Z5267 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1468,(R Z6730 u64 64),Z1468,Z1468⟩,(R u113 Z2551 113),Z3763⟩,⟨⟨(R u107 Z558 107),Z5482,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1782,(R Z6945 u64 64),Z1782,Z1782⟩,(R u126 (R u120 Z2771 120) 126),(R Z4228 u79 79)⟩,⟨⟨Z1019,(R Z5738 u112 112),Z1019,Z1019⟩,⟨Z2038,Z7419,Z2038,Z2038⟩,(R u107 Z3031 107),(R Z4579 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5024 u76 76) u112 112),Z35,Z35⟩,⟨(R Z1223 u56 56),Z6402,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z2322 109),(R (R Z7696 u28 28) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R u72 Z285 72),(R Z5300 u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1572,Z6811,Z1572,Z1572⟩,(R u113 Z2605 113),Z3858⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5532 u87 87) u96 96),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1856,Z6978,Z1856,Z1856⟩,(R u120 Z2819 120),(R Z4330 u96 96)⟩,⟨⟨Z1064,(R (R Z5769 u96 96) u112 112),Z1064,Z1064⟩,⟨(R u72 Z2079 72),(R Z7449 u28 28),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z3093,(R Z4632 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5055 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1306,Z6464,Z1306,Z1306⟩,⟨(R Z2456 u64 64),(R Z7757 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3578⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5383,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1589,(R Z6843 u28 28),Z1589,Z1589⟩,Z2664,Z3910⟩,⟨⟨Z906,(R Z5565 u87 87),Z906,Z906⟩,⟨(R u109 Z1924 109),Z7018,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2880 120),(R Z4388 u87 87)⟩,⟨⟨Z1100,(R Z5808 u112 112),Z1100,Z1100⟩,⟨Z2177,(R Z7492 u94 94),Z2177,Z2177⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z4929 u76 76) u79 79)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5224 u79 79) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1389,(R (R Z6598 u64 64) u94 94),Z1389,Z1389⟩,⟨(R u113 Z2516 113),(R (R Z7793 u64 64) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3680⟩,⟨⟨(R u72 Z402 72),Z5457,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6871,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2714 113),(R (R Z4102 u76 76) u112 112)⟩,⟨⟨(R Z985 u87 87),(R Z5701 u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1982,Z7200,Z1982,Z1982⟩,(R u26 Z2962 26),Z4530⟩,⟨⟨Z1121,Z5903,Z1121,Z1121⟩,⟨(R u43 Z2225 43),(R Z7599 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 (R u120 Z3292 120) 126),(R Z4963 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5007 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z6298,Z1155,Z1155⟩,⟨(R u107 Z2270 107),(R Z7656 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3432⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5274 u79 79) u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1503,Z6758,Z1503,Z1503⟩,(R u113 Z2555 113),Z3773⟩,⟨⟨(R Z589 u28 28),Z5488,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u107 Z1815 107),(R Z6962 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2776 120),(R Z4244 u79 79)⟩,⟨⟨Z1026,(R Z5746 u112 112),Z1026,Z1026⟩,⟨Z2046,Z7427,Z2046,Z2046⟩,(R u107 Z3041 107),(R Z4587 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5030 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1240 120),(R Z6414 u94 94),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u109 Z2326 109),(R (R Z7733 u28 28) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3500⟩,⟨⟨(R u78 Z290 78),Z5315,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1576,(R Z6820 u94 94),Z1576,Z1576⟩,(R u113 Z2617 113),Z3862⟩,⟨⟨(R Z747 u16 16),(R (R Z5543 u87 87) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1866,(R Z6995 u28 28),Z1866,Z1866⟩,(R u120 Z2868 120),Z4344⟩,⟨⟨Z1076,(R (R Z5780 u96 96) u112 112),Z1076,Z1076⟩,⟨(R u72 Z2088 72),(R Z7455 u94 94),(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u126 (R u109 Z3134 109) 126),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5203 u79 79) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1315 26),(R Z6492 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7777 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3614⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5420 u87 87),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R Z6847 u28 28) u64 64),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,(R u120 Z2671 120),(R Z4061 u76 76)⟩,⟨⟨(R Z931 u90 90),(R Z5585 u87 87),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1939,Z7027,Z1939,Z1939⟩,(R u120 Z2884 120),(R (R Z4404 u87 87) u112 112)⟩,⟨⟨Z1104,(R Z5823 u112 112),Z1104,Z1104⟩,⟨Z2201,(R Z7535 u94 94),Z2201,Z2201⟩,Z3211,(R (R Z4942 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1393,Z6632,Z1393,Z1393⟩,⟨Z2522,(R Z7822 u64 64),Z2522,Z2522⟩,Z3690⟩,⟨⟨(R u26 Z462 26),Z5463,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1743,Z6886,Z1743,Z1743⟩,(R u113 Z2725 113),(R Z4120 u76 76)⟩,⟨⟨Z992,(R Z5711 u96 96),Z992,Z992⟩,⟨(R Z1993 u110 110),(R Z7239 u94 94),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u126 Z2984 126),Z4544⟩,⟨⟨Z1128,Z6008,Z1128,Z1128⟩,⟨(R u107 Z2229 107),Z7608,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3319,(R (R Z4970 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5013 u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,(R Z6314 u94 94),Z1161,Z1161⟩,⟨(R u45 Z2299 45),Z7669,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3437⟩,⟨⟨(R Z272 u14 14),(R Z5279 u79 79),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1510,Z6787,Z1510,Z1510⟩,Z2575,Z3800⟩,⟨⟨(R u45 Z631 45),Z5496,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1828 107),Z6966,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2801,Z4256⟩,⟨⟨Z1031,(R Z5755 u96 96),Z1031,Z1031⟩,⟨Z2050,(R Z7433 u64 64),Z2050,Z2050⟩,Z3052,Z4600⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5036 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1255 26),Z6426,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 Z2331 45),(R (R Z7738 u28 28) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3519⟩,⟨⟨Z315,Z5321,Z315,Z315⟩,⟨Z1580,Z6825,Z1580,Z1580⟩,(R Z2649 u56 56),Z3868⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5550 u87 87) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,(R Z7003 u94 94),Z1885,Z1885⟩,(R u120 Z2872 120),Z4358⟩,⟨⟨(R Z1091 u87 87),(R Z5791 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7459 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3143 109),(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5212 u79 79) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1325 26),(R Z6548 u28 28),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u113 Z2506 113),(R Z7782 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩,⟨⟨(R u72 Z392 72),(R (R Z5426 u87 87) u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1627,(R Z6852 u94 94),Z1627,Z1627⟩,Z2678,(R (R Z4068 u76 76) u87 87)⟩,⟨⟨Z958,(R Z5658 u112 112),Z958,Z958⟩,⟨Z1959,Z7078,Z1959,Z1959⟩,(R u120 Z2890 120),Z4470⟩,⟨⟨Z1108,(R Z5831 u112 112),Z1108,Z1108⟩,⟨(R Z2206 u110 110),(R Z7569 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z3236 u64 64),(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5248 u79 79) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1399,Z6716,Z1399,Z1399⟩,(R u49 Z2526 49),Z3716⟩,⟨⟨(R u78 Z503 78),(R Z5467 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1769,Z6933,Z1769,Z1769⟩,(R Z2757 u56 56),(R (R Z4198 u79 79) u87 87)⟩,⟨⟨Z999,Z5719,Z999,Z999⟩,⟨Z2006,(R Z7263 u94 94),Z2006,Z2006⟩,(R u43 Z3002 43),(R Z4560 u96 96)⟩,⟨⟨Z1140,Z6054,Z1140,Z1140⟩,⟨(R u107 Z2239 107),Z7619,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3325,(R (R Z4978 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5018 u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,(R Z6346 u64 64),Z1168,Z1168⟩,⟨(R u45 Z2310 45),Z7678,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3465⟩,⟨⟨(R u78 Z281 78),(R Z5286 u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u26 Z1520 26),Z6800,(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u49 Z2579 49),Z3817⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5507,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1847,(R Z6973 u94 94),Z1847,Z1847⟩,(R Z2810 u56 56),(R Z4316 u87 87)⟩,⟨⟨Z1041,(R Z5762 u96 96),Z1041,Z1041⟩,⟨(R (R Z2072 u8 8) u56 56),(R Z7443 u64 64),(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,(R (R Z3077 u28 28) u64 64),Z4620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5044 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1301 u90 90),Z6442,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7749 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3546⟩,⟨⟨(R Z323 u8 8),(R Z5332 u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1585,(R (R Z6839 u28 28) u94 94),Z1585,Z1585⟩,(R Z2654 u56 56),Z3883⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5558 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,(R (R Z7008 u64 64) u94 94),Z1889,Z1889⟩,(R u120 Z2876 120),Z4367⟩,⟨⟨Z1096,Z5799,Z1096,Z1096⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7475,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3151 109),(R Z4708 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5216 u79 79),Z141,Z141⟩,⟨(R Z1383 u28 28),(R Z6578 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2511 113),(R Z7787 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5449 u112 112),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6863,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2694 49),(R Z4092 u76 76)⟩,⟨⟨Z971,(R Z5666 u96 96),Z971,Z971⟩,⟨Z1967,(R (R Z7144 u64 64) u94 94),Z1967,Z1967⟩,(R u113 Z2937 113),(R Z4514 u96 96)⟩,⟨⟨Z1112,(R Z5854 u112 112),Z1112,Z1112⟩,⟨(R u43 Z2221 43),(R Z7577 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3260,(R Z4958 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5260 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),Z6724,(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,(R u49 Z2530 49),Z3759⟩,⟨⟨(R u43 Z521 43),Z5473,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1778,Z6938,Z1778,Z1778⟩,(R u126 (R u120 Z2762 120) 126),(R (R Z4214 u79 79) u96 96)⟩,⟨⟨Z1008,Z5726,Z1008,Z1008⟩,⟨Z2018,Z7411,Z2018,Z2018⟩,(R u43 Z3011 43),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨(R Z1145 u94 94),(R Z6068 u94 94),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z7643 u28 28) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3353,(R Z4994 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5004 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1152,Z6140,Z1152,Z1152⟩,⟨(R u43 Z2250 43),(R Z7653 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3375⟩,⟨⟨(R u65 Z237 65),(R (R Z5268 u79 79) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1471,(R Z6738 u28 28),Z1471,Z1471⟩,(R u113 Z2552 113),Z3764⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5483 u112 112),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1784,(R Z6950 u94 94),Z1784,Z1784⟩,(R u120 Z2772 120),(R Z4232 u79 79)⟩,⟨⟨Z1020,Z5740,Z1020,Z1020⟩,⟨Z2041,(R Z7422 u64 64),Z2041,Z2041⟩,(R u107 Z3033 107),(R Z4580 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5026 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6404,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2323 109),(R Z7703 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z5304 u79 79) u112 112),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1573,Z6812,Z1573,Z1573⟩,(R u113 Z2613 113),Z3859⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5537 u87 87) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1858,(R Z6981 u64 64),Z1858,Z1858⟩,(R u120 Z2821 120),(R Z4331 u96 96)⟩,⟨⟨Z1065,(R (R Z5774 u96 96) u112 112),Z1065,Z1065⟩,⟨(R u72 Z2082 72),(R (R Z7452 u28 28) u64 64),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z3099,Z4640⟩⟩,⟨⟨⟨Z88,(R Z5193 u79 79),Z88,Z88⟩,⟨(R u26 Z1312 26),Z6478,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2457 u16 16),(R Z7769 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩,⟨⟨(R u72 Z383 72),Z5390,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1591,(R Z6844 u28 28),Z1591,Z1591⟩,(R u120 Z2666 120),(R Z3918 u87 87)⟩,⟨⟨Z921,(R Z5576 u87 87),Z921,Z921⟩,⟨(R u109 Z1925 109),(R Z7021 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2881 120),(R Z4392 u87 87)⟩,⟨⟨Z1101,(R Z5810 u112 112),Z1101,Z1101⟩,⟨Z2178,(R Z7532 u94 94),Z2178,Z2178⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z4931 u76 76) u79 79)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z5225 u79 79) u87 87) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1390,(R (R Z6600 u64 64) u94 94),Z1390,Z1390⟩,⟨(R u113 Z2517 113),(R (R Z7795 u64 64) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3683⟩,⟨⟨(R u65 Z440 65),Z5458,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6872,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2718 113),(R (R Z4104 u76 76) u112 112)⟩,⟨⟨(R Z988 u87 87),(R Z5708 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1988,(R Z7201 u64 64),Z1988,Z1988⟩,(R u126 Z2973 126),(R Z4534 u112 112)⟩,⟨⟨Z1122,Z5978,Z1122,Z1122⟩,⟨(R u107 Z2226 107),(R Z7600 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u120 Z3295 120),(R Z4965 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5009 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1156,Z6300,Z1156,Z1156⟩,⟨(R u107 Z2271 107),(R (R Z7659 u64 64) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3433⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5276 u79 79) u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1506,Z6781,Z1506,Z1506⟩,(R u113 Z2556 113),Z3793⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5489 u112 112),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u107 Z1818 107),Z6963,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u126 Z2778 126),(R Z4250 u79 79)⟩,⟨⟨Z1028,Z5751,Z1028,Z1028⟩,⟨Z2047,Z7428,Z2047,Z2047⟩,(R u107 Z3042 107),(R Z4588 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5031 u76 76) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 (R u72 Z1243 72) 120),(R Z6416 u94 94),(R u120 (R u72 Z1243 72) 120),(R u120 (R u72 Z1243 72) 120)⟩,⟨(R u109 Z2327 109),(R (R Z7735 u28 28) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3501⟩,⟨⟨Z292,Z5316,Z292,Z292⟩,⟨Z1577,Z6822,Z1577,Z1577⟩,Z2626,Z3863⟩,⟨⟨(R Z748 u16 16),(R (R Z5545 u87 87) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1877,(R Z6997 u28 28),Z1877,Z1877⟩,(R u120 Z2869 120),Z4346⟩,⟨⟨Z1077,(R (R Z5782 u96 96) u112 112),Z1077,Z1077⟩,⟨(R u120 (R u72 Z2091 72) 120),(R Z7456 u94 94),(R u120 (R u72 Z2091 72) 120),(R u120 (R u72 Z2091 72) 120)⟩,(R u126 (R u109 Z3137 109) 126),Z4664⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5208 u79 79) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1316 26),(R Z6540 u28 28),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u49 Z2490 49),(R Z7778 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3616⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5421 u87 87) u96 96),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1621 u79 79) u96 96),(R Z6849 u94 94),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,(R u120 Z2672 120),(R Z4062 u76 76)⟩,⟨⟨Z932,(R Z5653 u96 96),Z932,Z932⟩,⟨Z1943,(R Z7030 u64 64),Z1943,Z1943⟩,(R u120 Z2885 120),(R Z4410 u87 87)⟩,⟨⟨Z1105,Z5825,Z1105,Z1105⟩,⟨(R Z2202 u110 110),(R Z7536 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z3232 u64 64),(R (R Z4947 u76 76) u112 112)⟩⟩,⟨⟨⟨Z177,(R (R Z5232 u79 79) u87 87),Z177,Z177⟩,⟨Z1394,Z6660,Z1394,Z1394⟩,⟨(R u49 Z2523 49),Z7823,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3694⟩,⟨⟨(R u26 Z473 26),(R Z5464 u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1754,(R Z6892 u94 94),Z1754,Z1754⟩,(R u113 Z2726 113),(R Z4192 u79 79)⟩,⟨⟨Z993,(R (R Z5712 u96 96) u112 112),Z993,Z993⟩,⟨(R Z1994 u110 110),Z7246,(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u126 Z2989 126),(R Z4554 u96 96)⟩,⟨⟨Z1131,Z6042,Z1131,Z1131⟩,⟨(R u107 Z2232 107),Z7612,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3320,(R (R Z4971 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5014 u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,(R Z6316 u94 94),Z1164,Z1164⟩,⟨(R u45 Z2300 45),(R Z7672 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3460⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5280 u79 79) u112 112),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1515 u94 94),Z6789,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2576 49),Z3810⟩,⟨⟨(R u45 Z633 45),Z5498,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1830 107),Z6967,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2802,Z4280⟩,⟨⟨Z1032,(R (R Z5756 u96 96) u112 112),Z1032,Z1032⟩,⟨Z2051,(R Z7434 u28 28),Z2051,Z2051⟩,(R (R Z3074 u28 28) u64 64),(R Z4602 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5037 u76 76) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1261 26),Z6430,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u45 Z2334 45),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3524⟩,⟨⟨Z317,(R Z5322 u112 112),Z317,Z317⟩,⟨Z1581,(R Z6828 u64 64),Z1581,Z1581⟩,(R Z2650 u56 56),Z3875⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5552 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,(R Z7004 u94 94),Z1886,Z1886⟩,(R u120 Z2873 120),Z4360⟩,⟨⟨Z1093,Z5793,Z1093,Z1093⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7460 u64 64) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3145 109),(R Z4698 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5213 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1326 26),(R (R Z6565 u28 28) u64 64),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u113 Z2507 113),(R Z7783 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5428 u87 87),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z6853 u94 94),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,Z2681,(R (R Z4082 u76 76) u96 96)⟩,⟨⟨Z959,Z5662,Z959,Z959⟩,⟨Z1962,(R Z7109 u94 94),Z1962,Z1962⟩,(R u120 Z2891 120),Z4472⟩,⟨⟨Z1109,Z5842,Z1109,Z1109⟩,⟨(R u43 Z2212 43),Z7571,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3237,(R Z4955 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5257 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1410,Z6719,Z1410,Z1410⟩,(R u49 Z2527 49),Z3719⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5468 u96 96) u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1771,Z6934,Z1771,Z1771⟩,(R (R Z2758 u56 56) u62 62),(R (R Z4200 u79 79) u87 87)⟩,⟨⟨Z1001,(R Z5720 u112 112),Z1001,Z1001⟩,⟨Z2012,(R (R Z7264 u64 64) u94 94),Z2012,Z2012⟩,(R u43 Z3005 43),(R Z4564 u96 96)⟩,⟨⟨(R Z1142 u94 94),Z6056,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u107 Z2241 107),Z7623,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3328,(R Z4991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5020 u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1201,Z6350,Z1201,Z1201⟩,⟨(R u45 Z2311 45),(R Z7681 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3467⟩,⟨⟨(R u78 Z282 78),(R (R Z5287 u79 79) u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1521,Z6802,Z1521,Z1521⟩,(R u49 Z2588 49),Z3825⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5522 u87 87) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1849,Z6975,Z1849,Z1849⟩,(R u120 Z2815 120),Z4326⟩,⟨⟨Z1042,(R (R Z5763 u96 96) u112 112),Z1042,Z1042⟩,⟨(R (R Z2074 u8 8) u56 56),(R (R Z7444 u28 28) u94 94),(R (R Z2074 u8 8) u56 56),(R (R Z2074 u8 8) u56 56)⟩,(R (R Z3078 u28 28) u64 64),Z4624⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5046 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1302 u90 90),(R Z6446 u64 64),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7750 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3547⟩,⟨⟨(R u72 Z330 72),(R Z5333 u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1586,(R Z6840 u28 28),Z1586,Z1586⟩,(R u120 Z2659 120),Z3884⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5560 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,Z7012,Z1890,Z1890⟩,(R u120 Z2877 120),Z4368⟩,⟨⟨Z1097,Z5801,Z1097,Z1097⟩,⟨Z2155,Z7479,Z2155,Z2155⟩,(R u126 Z3186 126),(R (R Z4922 u76 76) u79 79)⟩⟩,⟨⟨⟨Z150,(R (R Z5217 u79 79) u112 112),Z150,Z150⟩,⟨(R Z1385 u28 28),(R Z6580 u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2512 113),(R Z7788 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5451,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1678,Z6865,Z1678,Z1678⟩,(R u113 Z2708 113),(R Z4096 u76 76)⟩,⟨⟨Z982,(R (R Z5667 u96 96) u112 112),Z982,Z982⟩,⟨Z1968,Z7191,Z1968,Z1968⟩,Z2942,Z4520⟩,⟨⟨Z1113,(R Z5856 u112 112),Z1113,Z1113⟩,⟨(R u43 Z2222 43),(R (R Z7588 u28 28) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3261,(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5262 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1464 u76 76) u96 96),Z6725,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,(R u49 Z2531 49),Z3760⟩,⟨⟨(R u43 Z522 43),Z5474,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1779,Z6940,Z1779,Z1779⟩,(R u120 Z2763 120),(R (R Z4216 u79 79) u96 96)⟩,⟨⟨Z1016,(R Z5727 u112 112),Z1016,Z1016⟩,⟨Z2020,(R Z7413 u28 28),Z2020,Z2020⟩,(R u43 Z3016 43),(R (R Z4572 u96 96) u112 112)⟩,⟨⟨(R Z1146 u94 94),Z6086,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z2246 43),(R Z7646 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3357,(R (R Z4997 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5005 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1153,Z6160,Z1153,Z1153⟩,⟨(R u43 Z2251 43),(R Z7654 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3378⟩,⟨⟨(R u65 Z239 65),(R (R Z5269 u79 79) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1489,(R Z6739 u94 94),Z1489,Z1489⟩,(R u113 Z2553 113),Z3765⟩,⟨⟨(R Z587 u16 16),Z5485,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1789 43),Z6959,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 (R u120 Z2774 120) 126),(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z1022,Z5742,Z1022,Z1022⟩,⟨Z2043,(R Z7424 u28 28),Z2043,Z2043⟩,(R u107 Z3035 107),(R Z4585 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5028 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6406,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z2324 109),(R (R Z7704 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z5306 u79 79) u112 112),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1574,Z6813,Z1574,Z1574⟩,(R u113 Z2614 113),Z3860⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R Z5541 u87 87),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1861,(R (R Z6992 u28 28) u94 94),Z1861,Z1861⟩,(R Z2839 u87 87),(R Z4332 u96 96)⟩,⟨⟨Z1067,(R Z5776 u96 96),Z1067,Z1067⟩,⟨(R u120 (R u72 Z2085 72) 120),(R Z7453 u94 94),(R u120 (R u72 Z2085 72) 120),(R u120 (R u72 Z2085 72) 120)⟩,Z3105,Z4648⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5197 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u26 Z1313 26),Z6480,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7772 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3599⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5392 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1592,(R Z6845 u28 28),Z1592,Z1592⟩,(R u120 Z2667 120),(R (R Z4054 u76 76) u79 79)⟩,⟨⟨Z922,(R (R Z5578 u87 87) u112 112),Z922,Z922⟩,⟨(R u109 Z1930 109),Z7022,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2882 120),(R Z4400 u87 87)⟩,⟨⟨Z1102,Z5815,Z1102,Z1102⟩,⟨Z2196,(R Z7533 u94 94),Z2196,Z2196⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R (R Z4932 u76 76) u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5226 u79 79) u87 87),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1391,Z6620,Z1391,Z1391⟩,⟨(R u113 Z2518 113),(R (R Z7796 u64 64) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3684⟩,⟨⟨(R u65 Z449 65),(R Z5459 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1731,(R Z6873 u64 64),Z1731,Z1731⟩,(R u113 Z2719 113),(R Z4110 u76 76)⟩,⟨⟨Z989,(R Z5709 u96 96),Z989,Z989⟩,⟨(R Z1990 u110 110),(R Z7228 u28 28),(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u126 Z2978 126),(R Z4536 u112 112)⟩,⟨⟨Z1124,Z6004,Z1124,Z1124⟩,⟨(R u107 Z2227 107),(R Z7601 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 (R u120 Z3301 120) 126),(R (R Z4968 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5011 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1157,Z6302,Z1157,Z1157⟩,⟨(R u107 Z2276 107),Z7667,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3434⟩,⟨⟨(R Z270 u8 8),(R Z5277 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1507,(R Z6783 u28 28),Z1507,Z1507⟩,(R u113 Z2557 113),Z3794⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5493,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u107 Z1819 107),Z6964,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u126 Z2780 126),(R Z4252 u79 79)⟩,⟨⟨Z1029,(R Z5753 u96 96),Z1029,Z1029⟩,⟨Z2048,Z7429,Z2048,Z2048⟩,(R u107 Z3044 107),Z4592⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5033 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 (R u72 Z1246 72) 120),Z6418,(R u120 (R u72 Z1246 72) 120),(R u120 (R u72 Z1246 72) 120)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7736 u28 28) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3506⟩,⟨⟨(R u78 Z293 78),(R Z5317 u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1578,Z6823,Z1578,Z1578⟩,Z2628,Z3864⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5546 u87 87) u96 96) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1879,(R Z7001 u94 94),Z1879,Z1879⟩,(R u120 Z2870 120),(R Z4350 u112 112)⟩,⟨⟨(R Z1089 u87 87),(R Z5787 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u120 (R u72 Z2094 72) 120),(R Z7457 u94 94),(R u120 (R u72 Z2094 72) 120),(R u120 (R u72 Z2094 72) 120)⟩,(R u126 (R u109 Z3139 109) 126),Z4672⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5210 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1317 26),(R Z6544 u28 28),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u49 Z2491 49),(R Z7779 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3617⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5423 u87 87),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R Z6850 u94 94),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,(R u120 Z2673 120),(R Z4063 u76 76)⟩,⟨⟨(R Z933 u90 90),Z5655,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1955,(R Z7033 u64 64),Z1955,Z1955⟩,(R u120 Z2886 120),(R Z4412 u87 87)⟩,⟨⟨Z1106,Z5827,Z1106,Z1106⟩,⟨(R Z2203 u110 110),(R (R Z7538 u64 64) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3234 u64 64),(R Z4951 u76 76)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5234 u79 79) u87 87),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1395,(R Z6672 u64 64),Z1395,Z1395⟩,⟨(R u49 Z2524 49),Z7833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3707⟩,⟨⟨(R u26 Z475 26),(R Z5465 u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1756,Z6897,Z1756,Z1756⟩,Z2734,(R Z4194 u79 79)⟩,⟨⟨Z995,(R Z5714 u96 96),Z995,Z995⟩,⟨(R Z1995 u110 110),(R Z7247 u64 64),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R Z2996 u90 90),(R Z4556 u96 96)⟩,⟨⟨Z1133,Z6044,Z1133,Z1133⟩,⟨(R u107 Z2235 107),Z7613,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3321,(R (R Z4973 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5015 u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1166,Z6334,Z1166,Z1166⟩,⟨(R u45 Z2301 45),Z7673,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3463⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z5282 u79 79),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1516 u94 94),(R Z6796 u28 28),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2577 49),Z3813⟩,⟨⟨(R u45 Z634 45),(R Z5500 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,(R Z6970 u64 64),Z1833,Z1833⟩,Z2804,Z4284⟩,⟨⟨Z1035,(R Z5758 u96 96),Z1035,Z1035⟩,⟨Z2054,(R Z7435 u94 94),Z2054,Z2054⟩,(R (R Z3075 u28 28) u64 64),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5041 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1292,Z6434,Z1292,Z1292⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7747 u28 28) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3531⟩,⟨⟨Z318,Z5324,Z318,Z318⟩,⟨Z1582,(R Z6829 u28 28),Z1582,Z1582⟩,(R Z2651 u56 56),Z3880⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5554 u87 87) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,(R Z7005 u94 94),Z1887,Z1887⟩,(R u120 Z2874 120),Z4365⟩,⟨⟨(R Z1094 u87 87),Z5796,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7464,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3147 109),(R Z4700 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5214 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1327 26),(R (R Z6566 u28 28) u64 64),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u113 Z2508 113),(R Z7784 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5443,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z6855 u64 64) u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u49 Z2682 49),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z960,(R Z5663 u96 96),Z960,Z960⟩,⟨Z1964,(R (R Z7128 u28 28) u94 94),Z1964,Z1964⟩,(R u120 Z2892 120),(R Z4474 u96 96)⟩,⟨⟨Z1110,(R Z5844 u112 112),Z1110,Z1110⟩,⟨(R u43 Z2213 43),Z7573,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3246,(R (R Z4956 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5258 u79 79) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1411,(R Z6721 u28 28),Z1411,Z1411⟩,(R u49 Z2528 49),Z3756⟩,⟨⟨Z512,(R Z5470 u96 96),Z512,Z512⟩,⟨Z1772,(R Z6936 u28 28),Z1772,Z1772⟩,(R Z2759 u62 62),(R Z4210 u79 79)⟩,⟨⟨Z1002,Z5722,Z1002,Z1002⟩,⟨Z2015,(R Z7402 u94 94),Z2015,Z2015⟩,(R u43 Z3007 43),(R Z4566 u96 96)⟩,⟨⟨(R Z1143 u94 94),(R Z6064 u28 28),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u43 Z2243 43),(R Z7629 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3351,(R (R Z4992 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5021 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,Z6356,Z1203,Z1203⟩,⟨(R u109 Z2320 109),(R Z7684 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨Z283,(R (R Z5293 u79 79) u112 112),Z283,Z283⟩,⟨(R u26 Z1530 26),(R Z6808 u28 28),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u113 Z2602 113),Z3830⟩,⟨⟨(R u109 Z664 109),(R (R Z5527 u87 87) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1850,Z6976,Z1850,Z1850⟩,(R u120 Z2816 120),Z4328⟩,⟨⟨Z1044,(R Z5765 u96 96),Z1044,Z1044⟩,⟨(R (R Z2075 u8 8) u56 56),(R Z7447 u28 28),(R (R Z2075 u8 8) u56 56),(R (R Z2075 u8 8) u56 56)⟩,Z3089,Z4626⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5048 u76 76) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1304 u90 90),(R Z6458 u94 94),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7754 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3572⟩,⟨⟨(R u72 Z333 72),(R Z5374 u96 96),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1587,(R Z6841 u28 28),Z1587,Z1587⟩,(R u120 Z2660 120),Z3885⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5561 u87 87) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),Z7016,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2878 120),(R Z4380 u87 87)⟩,⟨⟨Z1098,(R Z5802 u112 112),Z1098,Z1098⟩,⟨Z2175,(R Z7485 u64 64),Z2175,Z2175⟩,(R u126 Z3195 126),(R (R Z4926 u76 76) u79 79)⟩⟩,⟨⟨⟨Z156,(R Z5219 u79 79),Z156,Z156⟩,⟨Z1387,(R Z6586 u94 94),Z1387,Z1387⟩,⟨(R u113 Z2513 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩,⟨⟨(R u72 Z398 72),Z5453,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6869,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2712 113),(R Z4098 u76 76)⟩,⟨⟨(R Z983 u87 87),(R Z5671 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1976,(R Z7192 u28 28),Z1976,Z1976⟩,Z2946,Z4524⟩,⟨⟨Z1114,Z5861,Z1114,Z1114⟩,⟨(R u43 Z2223 43),(R Z7597 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3263,(R Z4960 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5263 u79 79) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),Z6726,(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,(R u113 Z2549 113),Z3761⟩,⟨⟨(R u43 Z531 43),(R Z5476 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1780,Z6941,Z1780,Z1780⟩,(R u120 Z2764 120),(R Z4220 u79 79)⟩,⟨⟨Z1017,Z5729,Z1017,Z1017⟩,⟨Z2021,(R Z7414 u94 94),Z2021,Z2021⟩,(R u43 Z3018 43),(R Z4577 u96 96)⟩,⟨⟨(R Z1147 u94 94),Z6088,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z2247 43),(R Z7647 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3359,(R Z5001 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19236 ok19236)

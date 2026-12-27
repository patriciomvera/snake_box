import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s31485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 10805829785) (lf 9150296712871999160344) (lf 10805829785) (lf 10805829785)) (node (lf 128107668971721) (lf 140751649538068) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 6493992585651732906004) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79791760605869320014209028) (lf 954870333587488792) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128104447385737) (lf 918821190502809630) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192783) (lf 6272523563778688778248) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347121) (lf 936846589766008882) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 113810124972175) (lf 918841538581725238) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 918834384642424876) (lf 16174686377) (lf 16174686377)) (node (lf 1777863) (lf 8707502790911056789516) (lf 1777863) (lf 1777863)) (node (lf 17249001663) (lf 1153049058962374692) (lf 17249001663) (lf 17249001663))) (node (node (lf 1677910035) (lf 7526956208386795044880) (lf 1677910035) (lf 1677910035)) (node (lf 1564831) (lf 954876376337989696) (lf 1564831) (lf 1564831)) (node (lf 1990887) (lf 8781442889593360089100) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 8560172052492199690288) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 1116976278525018136) (lf 1400995) (lf 1400995)) (node (lf 15772246155) (lf 950357388916310052) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 1153019371074240532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6198790635083801870468) (lf 918823944785068062) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 1080950779504230430) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1153002877594271752) (lf 123709085573325) (lf 123709085573325)) (node (lf 1108019665060905138) (lf 140750240350270) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10035389073414974177288) (lf 113260637044800) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 169328146415636) (lf 1008916274136809516) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101272217) (lf 792721504743063564) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 8707745999584586399782) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 756683905188560912) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681079912863791333380) (lf 8855365006862502707272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 8707745985290935238668) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8707800049377184710706) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 734170311808974864) (lf 13221568645) (lf 13221568645)) (node (lf 12282306727) (lf 7527172385566955733016) (lf 12282306727) (lf 12282306727)) (node (lf 114912724033677) (lf 1062965521945559082) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 882795697656070180) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 92369916002344) (lf 11476787339) (lf 11476787339)) (node (lf 16040468623) (lf 8855446048566051340318) (lf 16040468623) (lf 16040468623)) (node (lf 123709085524113) (lf 8707628889501600137224) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 6567806592340562624548) (lf 16712130791) (lf 16712130791))) (node (node (lf 97317584773257) (lf 954873085252239432) (lf 97317584773257) (lf 97317584773257)) (node (lf 105015642841239) (lf 918834384642506806) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728667) (lf 7231862344203410636812) (lf 1728667) (lf 1728667)) (node (lf 3178765) (lf 1153019372550635562) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161576596) (lf 819734301314039824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5302198343) (lf 8855446074954330406990) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 738678309348737038) (lf 7047274535) (lf 7047274535)) (node (lf 3457353) (lf 140753059119208) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355786375) (lf 734173610880778264) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 8855392002071987912728) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717255) (lf 134154580066420) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 101166479573034) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758505101) (lf 109964249595948) (lf 13758505101) (lf 13758505101)) (node (lf 1450033) (lf 927833887450071080) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879364) (lf 8707745983091911983112) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956185273) (lf 828760198977306660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 1080980469741125716) (lf 1220629) (lf 1220629)) (node (lf 1116994424628641944) (lf 8855392018564662329398) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 141302345441441) (lf 6567806579146423091212) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522841) (lf 828760199782613040) (lf 3522841) (lf 3522841))) (node (node (lf 10805747853) (lf 7600977371862391160848) (lf 10805747853) (lf 10805747853)) (node (lf 57729796874249) (lf 950356287794053132) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 8707800029585975410702) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391829) (lf 1153051260938453072) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 123705863954577) (lf 7600815246673852039192) (lf 123705863954577) (lf 123705863954577)) (node (lf 7969930299079227113608) (lf 116010289201200) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1153011674492731412) (lf 1925227) (lf 1925227))) (node (node (lf 92919001325703) (lf 1080971123154092056) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 1080950779504066590) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843418185) (lf 7674476113383164837896) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789224625) (lf 140749435043890) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13892837519) (lf 1008906383028650038) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 1080963973643681836) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635)) (node (lf 17181819070) (lf 1153052357497307172) (lf 17181819070) (lf 17181819070))) (node (node (lf 3691241495) (lf 8855121781696298680336) (lf 3691241495) (lf 3691241495)) (node (lf 175926223028272) (lf 1008922871206674496) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925315) (lf 7231925394598193938444) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 8707800048277673082928) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7600878297068635340824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 1062965521542905892) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726093) (lf 140749837598740) (lf 15906726093) (lf 15906726093))) (node (node (lf 7379454317793767399558) (lf 954849988058570782) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 8855337962174994251806) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178595529) (lf 792721504474628104) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121131093) (lf 1044949473497514064) (lf 8121131093) (lf 8121131093))) (node (node (lf 79724190736521) (lf 116553870237760) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1008918473160097836) (lf 1499191) (lf 1499191)) (node (lf 9150593986187708924056) (lf 936836692819181580) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3252619) (lf 6567833617236861780010) (lf 3252619) (lf 3252619))) (node (node (lf 153933305790472) (lf 7822176171160722800656) (lf 153933305790472) (lf 153933305790472)) (node (lf 125907840344261) (lf 9150593976835685220424) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 8707800028486463782924) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 1044939579503476798) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 107212047745040) (lf 11074183301) (lf 11074183301)) (node (lf 12282290311) (lf 8855337958876459368472) (lf 12282290311) (lf 12282290311)) (node (lf 1062963875027697804) (lf 950363986791481392) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175194319) (lf 1071946882005975076) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 954870334661230632) (lf 1155085) (lf 1155085)) (node (lf 12819193999) (lf 92363272060968) (lf 12819193999) (lf 12819193999)) (node (lf 8265082710607389065360) (lf 7674638242969750470664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 8707628904894762926116) (lf 2023655) (lf 2023655))) (node (node (lf 6493974569610265067656) (lf 927853686511222860) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9076653869361651925142) (lf 1080963973643763766) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 9002749775282748817420) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 140749837778986) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 8264961079325340647440) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 9150666047623862812768) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 140748226936846) (lf 15638257863) (lf 15638257863)) (node (lf 3391821) (lf 8560226103384309628990) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 9150666008041444212760) (lf 92919941079177) (lf 92919941079177)) (node (lf 936862535504150670) (lf 1062965523690389572) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13577312605488510795824) (lf 1098971778305130538) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43431850270731) (lf 116561319460908) (lf 43431850270731) (lf 43431850270731)) (node (lf 35737416605713) (lf 1116985074618204200) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 8781587002582412951560) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445854497302812229816) (lf 936849888569327652) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1677893637) (lf 1080987066810892384) (lf 1677893637) (lf 1677893637)) (node (lf 1414164371210584090) (lf 9150666024534118629430) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 140752589619360) (lf 7674611223571009454092) (lf 140752589619360) (lf 140752589619360)) (node (lf 3473695) (lf 9002812845468741419056) (lf 3473695) (lf 3473695))) (node (node (lf 87971266199692) (lf 8855391997673941401616) (lf 87971266199692) (lf 87971266199692)) (node (lf 12101532530700077023240) (lf 950373879980359692) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136905372803303) (lf 747685509006147604) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539285) (lf 1153055660864077932) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 123705863905425) (lf 819738698689380376) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443753096) (lf 116011631378500) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1153014973027663892) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454789) (lf 89620801224734) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 7822239229252087496734) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62127843418129) (lf 9002641686692668473352) (lf 62127843418129) (lf 62127843418129)) (node (lf 8892402629997261095088) (lf 127555698163816) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 26939175854093) (lf 1116992774085738550) (lf 26939175854093) (lf 26939175854093)) (node (lf 100067571941522) (lf 113254932676652) (lf 100067571941522) (lf 100067571941522)) (node (lf 2023575) (lf 828743704692031500) (lf 2023575) (lf 2023575)) (node (lf 2105585) (lf 8707628905994274553894) (lf 2105585) (lf 2105585))) (node (node (lf 12282175639) (lf 711647910256951312) (lf 12282175639) (lf 12282175639)) (node (lf 1614019) (lf 1117015860944044096) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 882806691430170636) (lf 1597603) (lf 1597603)) (node (lf 3506485) (lf 9003074054247129382960) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 1026913085091496068) (lf 9150404799263056248856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344237589254090412032012) (lf 950352991003951142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 1153051256911921172) (lf 15906676941) (lf 15906676941))) (node (node (lf 2885787659) (lf 1008913529518686238) (lf 2885787659) (lf 2885787659)) (node (lf 12819243179) (lf 9150503881753393463326) (lf 12819243179) (lf 12819243179)) (node (lf 132505178595473) (lf 1062937482117349384) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712114389) (lf 140753058922600) (lf 16712114389) (lf 16712114389))) (node (node (lf 114908697059465) (lf 131948912050211) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 1080977167783411756) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 1098966279404814348) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 7674638261661448142890) (lf 3514795) (lf 3514795))) (node (node (lf 119307817394325) (lf 79169132527632) (lf 119307817394325) (lf 119307817394325)) (node (lf 125908377247941) (lf 8265096220299510841420) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 8781713105571002810380) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 1062957276547874884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 107212047908880) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 8265060162915189489688) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465414) (lf 116010826219570) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958119) (lf 792724804620124198) (lf 1958119) (lf 1958119))) (node (node (lf 9887652990688889487364) (lf 1080971124227833896) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040583335) (lf 954855485616783400) (lf 16040583335) (lf 16040583335)) (node (lf 8855446076609772716176) (lf 7674647250169005228040) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 206716307161204) (lf 828759099465662500) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7674638256168252850312) (lf 1080976073842098252) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107875993) (lf 8855337975369133785142) (lf 101717107875993) (lf 101717107875993)) (node (lf 778271) (lf 6567788564747913576460) (lf 778271) (lf 778271)) (node (lf 3440913) (lf 8707800044979138199594) (lf 3440913) (lf 3440913))) (node (node (lf 1269899) (lf 927820693310537744) (lf 1269899) (lf 1269899)) (node (lf 8486430125394151096454) (lf 116010825875464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 828755799454334990) (lf 15503777959) (lf 15503777959)) (node (lf 3408207) (lf 1153049061109858372) (lf 3408207) (lf 3408207)))) (node (node (node (lf 22541666230281) (lf 83567380529176) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289447) (lf 7379454321087469649950) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 1099008065611399276) (lf 1712209) (lf 1712209)) (node (lf 132507192107217) (lf 882802294725836848) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9961593089371192508422) (lf 131954482479148) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446953) (lf 8265060171711282511912) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 8781713103371979554824) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007731) (lf 140749837729828) (lf 1007731) (lf 1007731))) (node (node (lf 117108257235091) (lf 1117024659922944112) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 1008916274136809536) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 9002776796880513089548) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 1044936280431722544) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399822) (lf 711652306961285144) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 110514274869385) (lf 950349690858405902) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 101165808386068) (lf 136905372803301) (lf 136905372803301)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 927825091356885016) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 130856044986478) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 8707655917696434176020) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001391241) (lf 89620801388574) (lf 92919001391241) (lf 92919001391241)) (node (lf 128654337392778) (lf 900806791725056030) (lf 128654337392778) (lf 128654337392778)) (node (lf 62128917192721) (lf 8707502788712033533960) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 17181376672) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398543) (lf 109955995164736) (lf 44533509398543) (lf 44533509398543)) (node (lf 3422855189) (lf 136347495432236) (lf 3422855189) (lf 3422855189)) (node (lf 16711885013) (lf 1153002877862707212) (lf 16711885013) (lf 16711885013)) (node (lf 17249018097) (lf 1153018272770555942) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282224791) (lf 7822131135164449013776) (lf 12282224791) (lf 12282224791)) (node (lf 46734412161093) (lf 8265060189303468556360) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1071957875780075532) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 1062950679075455026) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192706764834) (lf 954846689523925016) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 130306155323595) (lf 116010826154026) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648379043718709326) (lf 792723705108496420) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 10403029131) (lf 1116999920575774750) (lf 10403029131) (lf 10403029131)) (node (lf 11879637135) (lf 9150512888952648220702) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353741) (lf 7674593206973476683784) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023543) (lf 140753864228980) (lf 2023543) (lf 2023543))) (node (node (lf 97316510998665) (lf 136350381572160) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015777091735) (lf 1080987063388209196) (lf 105015777091735) (lf 105015777091735)) (node (lf 614427) (lf 6493992581253686394892) (lf 614427) (lf 614427)) (node (lf 3227913) (lf 9002803834970951778346) (lf 3227913) (lf 3227913))) (node (node (lf 119309428072601) (lf 954842291477250064) (lf 119309428072601) (lf 119309428072601)) (node (lf 8412634141899923931268) (lf 9150593979034708475980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1153052355886694412) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 1098992670636671056) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 1008913528579162128) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 8265069170114444247064) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967755) (lf 116011631575108) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946257) (lf 1098969579281874982) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797121270329483268) (lf 10939269164) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071961176731369638) (lf 819747495453573160) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1990867) (lf 1062950676256882696) (lf 1990867) (lf 1990867)) (node (lf 141303956300009) (lf 8707655926492527198244) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013707411) (lf 1080977173353726030) (lf 12013707411) (lf 12013707411)) (node (lf 101717040758936) (lf 7822347328837284118582) (lf 101717040758936) (lf 101717040758936)) (node (lf 193520556818524) (lf 8781397853597086302220) (lf 193520556818524) (lf 193520556818524)) (node (lf 3408153) (lf 9003074050948594499626) (lf 3408153) (lf 3408153))) (node (node (lf 10805797005) (lf 1116971880478670864) (lf 10805797005) (lf 10805797005)) (node (lf 57729259986953) (lf 950340894631034892) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 8707655914397899292686) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539279) (lf 8781695128555888640080) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760533807327459983364) (lf 918823944382414872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121808009) (lf 9150341752166807830558) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535523155985) (lf 5460866824533992112136) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419363505) (lf 1071953479075741744) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87420906365063) (lf 107214598045750) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124826914660876304) (lf 8855446054063609479208) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 581655) (lf 6051171644292049518604) (lf 581655) (lf 581655)) (node (lf 2105581) (lf 8707800041680603316260) (lf 2105581) (lf 2105581))) (node (node (lf 117108257235077) (lf 684626311150501904) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309023) (lf 954875276826345536) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 7231916387398939181068) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 140749837828144) (lf 3227943) (lf 3227943))) (node (node (lf 855771900802187414) (lf 7600770210677578252312) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 128107132035269) (lf 950356288330924052) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 1071944682177413140) (lf 132506789159081) (lf 132506789159081)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 90119) (lf 90119)) (node (lf 10805829777) (lf 756688303235072024) (lf 10805829777) (lf 10805829777)) (node (lf 128107132035209) (lf 116009483894820) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 828752501322055700) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 84122371432583) (lf 1008895936929988632) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716705222793) (lf 927828389891768350) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750412305) (lf 6493884492663606050824) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057660081) (lf 1044932980823097394) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13892722831) (lf 927848737836482614) (lf 13892722831) (lf 13892722831)) (node (lf 16174686353) (lf 927841584031383596) (lf 16174686353) (lf 16174686353)) (node (lf 2023641) (lf 8781289767206029213708) (lf 2023641) (lf 2023641)) (node (lf 17248936127) (lf 8781713118765142343716) (lf 17248936127) (lf 17248936127))) (node (node (lf 2080579607) (lf 7600743184681767469072) (lf 2080579607) (lf 2080579607)) (node (lf 175926223028272) (lf 1008919572671742016) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892547) (lf 9002803818478277361676) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 8707746005082144538672) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 819738699360550936) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 116010826104868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144652) (lf 855785094202769428) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7379382255801213173892) (lf 918841536971112478) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964965) (lf 1116979577060065310) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595533) (lf 738678308946083848) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007157) (lf 936856485370658884) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750796) (lf 113262784528448) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 169332575715364) (lf 1080973869248479276) (lf 169332575715364) (lf 169332575715364)) (node (lf 16711885001) (lf 801728703997820940) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 8707800042780114944038) (lf 3187075) (lf 3187075))) (node (node (lf 1261021641035644936) (lf 756683906530738192) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926681115941660810297348) (lf 8265096218100487585864) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 8781532961585907662860) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 1153051258925187122) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 10000375941) (lf 10000375941)) (node (lf 11342766215) (lf 7600959361861928157208) (lf 11342766215) (lf 11342766215)) (node (lf 130305886822541) (lf 1098994318964588586) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 936838893184614436) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 107213658521640) (lf 13624270987) (lf 13624270987)) (node (lf 12819194023) (lf 9150593953745941037086) (lf 12819194023) (lf 12819194023)) (node (lf 132505178546321) (lf 1153014972222357512) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130743) (lf 828755800930730020) (lf 16712130743) (lf 16712130743))) (node (node (lf 114909770817673) (lf 1008916280780783688) (lf 114909770817673) (lf 114909770817673)) (node (lf 135802505322675) (lf 927841584031465526) (lf 135802505322675) (lf 135802505322675)) (node (lf 1663131) (lf 7674584201973245181964) (lf 1663131) (lf 1663131)) (node (lf 3195149) (lf 882806693443436586) (lf 3195149) (lf 3195149))) (node (node (lf 7969822186296669536392) (lf 7379517363785671557136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6912811079) (lf 9150593980134220103758) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 792721504877281294) (lf 7449927719) (lf 7449927719)) (node (lf 3490121) (lf 1099008063799459948) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355835527) (lf 878288798956634136) (lf 13355835527) (lf 13355835527)) (node (lf 10920940892388331929636) (lf 9150539907251877609496) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 131405532717199) (lf 17181376595) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695729) (lf 882798996190953514) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758472325) (lf 112155286667299) (lf 13758472325) (lf 13758472325)) (node (lf 35737416605737) (lf 954855485616947240) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544200348022960848916) (lf 1153029265873731592) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136904835801273) (lf 8707664933691781955620) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1677893651) (lf 1080980471888609364) (lf 1677893651) (lf 1677893651)) (node (lf 136351858360472) (lf 9150539923744552026166) (lf 136351858360472) (lf 136351858360472)) (node (lf 141302345375905) (lf 828755799320117260) (lf 141302345375905) (lf 141302345375905)) (node (lf 3359007) (lf 7231925414389403238448) (lf 3359007) (lf 3359007))) (node (node (lf 1319061) (lf 7822338300747308433424) (lf 1319061) (lf 1319061)) (node (lf 12101532530700077023300) (lf 950357387305697292) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 108807751488355205487820872) (lf 1153035863346249742) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424597) (lf 1153055658985029712) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 10805780625) (lf 7822176175558769311768) (lf 10805780625) (lf 10805780625)) (node (lf 8560226109437932765320) (lf 116010423418930) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1153012774004375572) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370119) (lf 1116982327987077144) (lf 110511187370119) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 1116979577059901470) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388905489) (lf 8559919828922833928200) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419117745) (lf 104465953980478) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7600770206283894702214) (lf 1008913531129298998) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 450611) (lf 1116992771199516716) (lf 450611) (lf 450611)) (node (lf 1728663) (lf 6124985642184786214924) (lf 1728663) (lf 1728663)) (node (lf 140753999085758) (lf 1153055656032239652) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10268893331) (lf 9150269686876188377104) (lf 10268893331) (lf 10268893331)) (node (lf 175926223028272) (lf 1080980466318344256) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925283) (lf 8560090967907697573900) (lf 1925283) (lf 1925283)) (node (lf 3309873) (lf 8707908134668730171440) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 92370051022980) (lf 7822239225953552613400) (lf 92370051022980) (lf 92370051022980)) (node (lf 59928820162573) (lf 1071972720797663268) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177957) (lf 8707800032884510294036) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767399556) (lf 954852741804097566) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926672416781) (lf 9150485867354883948574) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858284177) (lf 101165808287752) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712114419) (lf 1062963872007028816) (lf 16712114419) (lf 16712114419))) (node (node (lf 97316511015053) (lf 116561319460928) (lf 97316511015053) (lf 97316511015053)) (node (lf 11437512784544503578646) (lf 1080976068271767596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778333) (lf 1044923083876270092) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 828759099868315690) (lf 3293443) (lf 3293443))) (node (node (lf 153933305774088) (lf 8264898028930557345808) (lf 153933305774088) (lf 153933305774088)) (node (lf 112713432342661) (lf 7822347340931912024140) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 8707908114877520871436) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 1098982775032021054) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 9150485864056349065240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062962225558880396) (lf 950367285326413872) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 1098968479770247204) (lf 16040943823) (lf 16040943823))) (node (node (lf 42332338626571) (lf 1008898686447255592) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040583339) (lf 900812289283031080) (lf 16040583339) (lf 16040583339)) (node (lf 8855378520966094717072) (lf 8707655911099364409352) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023607) (lf 9002776810074652622884) (lf 2023607) (lf 2023607))) (node (node (lf 7674566190327676371080) (lf 954875282128011340) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076626847213796245654) (lf 1116992771199598646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 1153011673955860492) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 8707718980185845383210) (lf 3293455) (lf 3293455))) (node (node (lf 253979) (lf 8855256889685120040976) (lf 253979) (lf 253979)) (node (lf 15503794375) (lf 116009215262728) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 6493992582353198022670) (lf 15638257831) (lf 15638257831)) (node (lf 3457357) (lf 8560226106682844512324) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 878301993096364056) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 756691601769955358) (lf 128104447402149) (lf 128104447402149)) (node (lf 1071971074416656526) (lf 1098994320709419076) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488242360368) (lf 140748898172970) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43431850270727) (lf 123156241842220) (lf 43431850270727) (lf 43431850270727)) (node (lf 62126769446957) (lf 7822320299542938452008) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109380) (lf 9002947931467330224136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9187586568371679461560) (lf 1044936279626416164) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5704458261) (lf 1080987068958376032) (lf 5704458261) (lf 5704458261)) (node (lf 1414197357364789290) (lf 918844280247222336) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 140752589553824) (lf 8560054939110678544396) (lf 140752589553824) (lf 140752589553824)) (node (lf 3490079) (lf 1153019372953288752) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 9150539902853831098384) (lf 1302559) (lf 1302559)) (node (lf 12101532530700077006856) (lf 1062965519932293132) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132506789404841) (lf 765699907515662356) (lf 132506789404841) (lf 132506789404841)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 83567179038744) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663051) (lf 116012436684880) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 6567833605142233874452) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001325701) (lf 107212987269150) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 8264961087021922041886) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1152998479547695112) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107209818288) (lf 129754721419372) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 44531361898509) (lf 1116999922186387510) (lf 44531361898509) (lf 44531361898509)) (node (lf 133053122240674) (lf 116553870213164) (lf 133053122240674) (lf 133053122240674)) (node (lf 1108004269683425430) (lf 7231790286609372577804) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2105569) (lf 1153014974235623462) (lf 2105569) (lf 2105569))) (node (node (lf 10671546515) (lf 7379409277394614468624) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 1117024657037197376) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 936849886958714892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522869) (lf 1153051258790969392) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 900803493190172696) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114947084) (lf 140751649685542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152652) (lf 1153055654958497812) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2885804043) (lf 1080953531370700830) (lf 2885804043) (lf 2885804043)) (node (lf 11879669903) (lf 7822347315643144585246) (lf 11879669903) (lf 11879669903)) (node (lf 123709085556937) (lf 140748226887688) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205973) (lf 1099008062188847212) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 97317584773263) (lf 131952334995520) (lf 97317584773263) (lf 97317584773263)) (node (lf 101717107957911) (lf 1008922871206674476) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007699) (lf 140748226920460) (lf 1007699) (lf 1007699)) (node (lf 3547567) (lf 8560081977201117233194) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 900799095143497744) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747289221) (lf 8855392030659290234956) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 9003074034455920082956) (lf 16443613413) (lf 16443613413)) (node (lf 3195205) (lf 140750643200068) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 900827137522073616) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 8855355973274968883224) (lf 57727112241189) (lf 57727112241189)) (node (lf 100948774286038799349235726) (lf 950367285460631602) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958095) (lf 801732003874881574) (lf 1958095) (lf 1958095))) (node (node (lf 9887797105876965343236) (lf 100066497314860) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040386703) (lf 1008898681950535720) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 1153019370268934152) (lf 696403) (lf 696403)) (node (lf 1693419988264583272) (lf 7010555471708161441828) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7674638256168252833928) (lf 1117004870861127756) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136901614297257) (lf 7822338321638029361206) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 828753600296828940) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 8707908131370195288106) (lf 3457297) (lf 3457297))) (node (node (lf 10671579283) (lf 954842291477413904) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 950373879711924232) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 828759097989267470) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 8781713136357328388164) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40133852274697) (lf 107212584779800) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521160359) (lf 7822176178857304195102) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523156041) (lf 140753327775852) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107185) (lf 936845490254381104) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87420906365067) (lf 136350381572140) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 8855355982071061905448) (lf 62125695639569) (lf 62125695639569)) (node (lf 680007) (lf 1153051256106614792) (lf 680007) (lf 680007)) (node (lf 1007723) (lf 8707718976887310499876) (lf 1007723) (lf 1007723))) (node (node (lf 14295408787) (lf 1117024662070427760) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 1080973869248479296) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 1153014972490792972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 1062950678941237296) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777367054) (lf 711652308303462424) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035271) (lf 116009215361044) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 855771900063236116) (lf 128108474212521) (lf 128108474212521)) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 417827) (lf 954846689523761176) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 17181597856) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 9002803822876323872788) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187435657) (lf 107212987432990) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 918821190502973470) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 1152999579059339272) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852679219) (lf 936853186835775550) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175837705) (lf 109964249595968) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852154917) (lf 918844280247222316) (lf 7852154917) (lf 7852154917)) (node (lf 14564368537) (lf 738678309214519308) (lf 14564368537) (lf 14564368537)) (node (lf 17249018081) (lf 1062950678270148646) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159239) (lf 8264852992934283558928) (lf 12282159239) (lf 12282159239)) (node (lf 55530505183301) (lf 8855355999663247949896) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047258181) (lf 1098979473544347660) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 1098979476094484530) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 10847144904496058220550) (lf 1008889885857677336) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 950367284923760682) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648379043718676558) (lf 801730904363253796) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 11476770955) (lf 92369915838504) (lf 11476770955) (lf 11476770955)) (node (lf 16040468647) (lf 8265096195010743402526) (lf 16040468647) (lf 16040468647)) (node (lf 123709085556881) (lf 6494019600652427411464) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 8707610890496253411364) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697043081) (lf 136352529055808) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505339063) (lf 1117015860944044076) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007643) (lf 6567779557548658819084) (lf 1007643) (lf 1007643)) (node (lf 3293449) (lf 1153018273038991402) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007049) (lf 1008885487811002384) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412670170696942895236) (lf 8265096221399022469198) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1153055654421626892) (lf 16443547813) (lf 16443547813)) (node (lf 3375433) (lf 140751448506448) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9597689991) (lf 1080971122617221136) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 8855364980474223640600) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858300559) (lf 114361557999696) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 140748629737510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940491) (lf 4496818220) (lf 9731940491) (lf 9731940491)) (node (lf 1071953479747289230) (lf 8264961092519480180776) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728659) (lf 140749837500424) (lf 1728659) (lf 1728659)) (node (lf 136905775456441) (lf 8781442902787499622436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 1117005970372755534) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475176) (lf 8265069186607118663734) (lf 136351858475176) (lf 136351858475176)) (node (lf 193520556818512) (lf 9002758782482003574796) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424537) (lf 1153051258388316202) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 7527172381168909221904) (lf 1319067) (lf 1319067)) (node (lf 57729796874309) (lf 116009215295500) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 1153018271159943182) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244369) (lf 9003056057440805912656) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605864921497911300) (lf 918841536568459288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289445) (lf 819741997224263710) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412361) (lf 720652915320127496) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347177) (lf 1098975076840013872) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731956871) (lf 900819991971561526) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161333628944) (lf 9150593959243499175976) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 974871) (lf 6124958620587021942796) (lf 974871) (lf 974871)) (node (lf 2007277) (lf 9002947946860493013028) (lf 2007277) (lf 2007277))) (node (node (lf 14295408773) (lf 6715299469142098378768) (lf 14295408773) (lf 14295408773)) (node (lf 12819292319) (lf 1008918473160097856) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 7674638245168773726220) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 8707718983484380266544) (lf 3309863) (lf 3309863))) (node (node (lf 855771900802187406) (lf 7822131139562495524888) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 114912455598217) (lf 116010825973780) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 1098966279941685268) (lf 136904835670185) (lf 136904835670185)) (lf 3440993))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 756688304577249304) (lf 15100813471) (lf 15100813471)) (node (lf 128107668906121) (lf 116009618112550) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579047833768) (lf 7231862348601457147924) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 92918464454791) (lf 1008913529116033048) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521225897) (lf 954849988058644510) (lf 128105521225897) (lf 128105521225897)) (node (lf 62127843434513) (lf 6567671468958578475016) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 1062947379332612146) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671480971) (lf 954863187500105782) (lf 10671480971) (lf 10671480971)) (node (lf 132503030800529) (lf 954863182198259756) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777815) (lf 9002650696090946486284) (lf 1777815) (lf 1777815)) (node (lf 17181884654) (lf 9003074047650059616292) (lf 17181884654) (lf 17181884654))) (node (node (lf 1677910023) (lf 7822104113566684741648) (lf 1677910023) (lf 1677910023)) (node (lf 175926223028272) (lf 1080977167783411776) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 1153018271025725452) (lf 1892515) (lf 1892515)) (node (lf 3178801) (lf 8781532981377116962864) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 7379517368183718068248) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 950367284521107492) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144620) (lf 1062950677062189076) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7379454313395251101828) (lf 927831144039825438) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 7527172388865490616350) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858316945) (lf 747685508200841224) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131123) (lf 1062957274937262148) (lf 8121131123) (lf 8121131123))) (node (node (lf 10035389090457605750792) (lf 116553870213155) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 169332575715348) (lf 1117002666804314156) (lf 169332575715348) (lf 169332575715348)) (node (lf 14564270233) (lf 101165808320524) (lf 14564270233) (lf 14564270233)) (node (lf 3195139) (lf 1153051258119880742) (lf 3195139) (lf 3195139))) (node (node (lf 153933305790484) (lf 7527028265980833103888) (lf 153933305790484) (lf 153933305790484)) (node (lf 97926681115943859833552900) (lf 8855392028460266979400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 9002893890470824935436) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 1153055656971763762) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 734173610343907344) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 7822320290746845429784) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062963875027697860) (lf 140751649718314) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194319) (lf 1044925284241702948) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 918841537642201128) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 9150666011339979096094) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353681) (lf 6567833598545164107784) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023667) (lf 7010528450110397169700) (lf 2023667) (lf 2023667))) (node (node (lf 114910844559497) (lf 1080973874818842696) (lf 114910844559497) (lf 114910844559497)) (node (lf 7010591510958326464662) (lf 954863182198341686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14094516378) (lf 8707601870102859120652) (lf 14094516378) (lf 14094516378)) (node (lf 3244301) (lf 1044936280029069354) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576584) (lf 7527091316375616405520) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6912860231) (lf 8855446078252865290324) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 101165808336910) (lf 16040927463) (lf 16040927463)) (node (lf 3539273) (lf 140753327554668) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 89620398571544) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824421) (lf 8855446045267516456984) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405532684431) (lf 17181597880) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 1044928582776586282) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 112161125400620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055115281) (lf 1008898681950699560) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544308438262509879316) (lf 8560226073697495678984) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445854497302812360920) (lf 1153019372147982372) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46730922074131) (lf 1117009266760155220) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228276267) (lf 8855446061760190873654) (lf 4228276267) (lf 4228276267)) (node (lf 140752589619408) (lf 7010528436916257636364) (lf 140752589619408) (lf 140752589619408)) (node (lf 3408159) (lf 8560090987698906873904) (lf 3408159) (lf 3408159))) (node (node (lf 1319053) (lf 7822347307946563190800) (lf 1319053) (lf 1319053)) (node (lf 12101424440460528091144) (lf 116010825908236) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807456308923179341512744) (lf 1153049057485979662) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473749) (lf 1153051262549065832) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 15100813465) (lf 8264898033328603856920) (lf 15100813465) (lf 15100813465)) (node (lf 8560262138234951729288) (lf 14161477792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 6494019607249497178132) (lf 7315742763) (lf 7315742763))) (node (node (lf 110512261111943) (lf 1116999920173121560) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192781) (lf 8707493781512778776584) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445818464107210014928) (lf 107764488863812) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1187857) (lf 1080963977066709046) (lf 1187857) (lf 1187857)) (node (lf 942131) (lf 109955995140140) (lf 942131) (lf 942131)) (node (lf 2023623) (lf 6272559594774731063308) (lf 2023623) (lf 2023623)) (node (lf 16510730430) (lf 6494019617145101828134) (lf 16510730430) (lf 16510730430))) (node (node (lf 10671562903) (lf 711647908914774032) (lf 10671562903) (lf 10671562903)) (node (lf 21475369008) (lf 1117009263874179136) (lf 21475369008) (lf 21475369008)) (node (lf 1990851) (lf 8707664920497642422284) (lf 1990851) (lf 1990851)) (node (lf 3375413) (lf 1153049059767681072) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 125355601207458) (lf 8264961083723387158552) (lf 125355601207458) (lf 125355601207458)) (node (lf 59928551661581) (lf 1098994318561935396) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 1153035863748902932) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1138699) (lf 954870333990141982) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 7822338308443889827870) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353743) (lf 936836692550746120) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662549) (lf 140751448309840) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697059469) (lf 123156241842240) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512784544503480342) (lf 954876376337989676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761931) (lf 1062937482385784844) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 7010555475006696325162) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 8855193839290336739344) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377215173) (lf 8265069198701746569292) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 9003056020057410568204) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 140750240546878) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 878301992559493136) (lf 13221798021) (lf 13221798021)) (node (lf 1384489) (lf 7600977376260437671960) (lf 1384489) (lf 1384489)) (node (lf 1062963875027648652) (lf 1098994319367241776) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958123) (lf 140748495519780) (lf 1958123) (lf 1958123))) (node (node (lf 42334217674763) (lf 1008913530189774888) (lf 42334217674763) (lf 42334217674763)) (node (lf 16040419471) (lf 918826688060948520) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609906966672) (lf 8781442887394336833544) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2039929) (lf 1153014974101405732) (lf 2039929) (lf 2039929))) (node (node (lf 7674638247921714299016) (lf 954875284275494988) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9076653869361651826838) (lf 7822320307239519846454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 6272640659568023879692) (lf 794719) (lf 794719)) (node (lf 3326223) (lf 8707746001783609655338) (lf 3326223) (lf 3326223))) (node (node (lf 1302683) (lf 900799095143661584) (lf 1302683) (lf 1302683)) (node (lf 13490512007) (lf 950349690455752712) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 8707601871202370748430) (lf 16040911047) (lf 16040911047)) (node (lf 3539277) (lf 8707800059272789360708) (lf 3539277) (lf 3539277)))) (node (node (node (lf 40133852209159) (lf 83567178965016) (lf 40133852209159) (lf 40133852209159)) (node (lf 101716705222823) (lf 6715371534432717832222) (lf 101716705222823) (lf 101716705222823)) (node (lf 1071971074416623758) (lf 140751649931332) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312604388730732592) (lf 801737501433020464) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43432789811215) (lf 123158389325868) (lf 43432789811215) (lf 43432789811215)) (node (lf 62125695672337) (lf 8265042157312772997160) (lf 62125695672337) (lf 62125695672337)) (node (lf 972894631594852500) (lf 1153035862943596552) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 9445854497302006923448) (lf 1062950678135930916) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5704425477) (lf 1117015863829921888) (lf 5704425477) (lf 5704425477)) (node (lf 1414197357364789274) (lf 927851479636181056) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1153045214162190496) (lf 8707628891700623392780) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522847) (lf 855785096081817648) (lf 3522847) (lf 3522847))) (node (node (lf 10551960965571011592206) (lf 8855446040869469945872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455614661) (lf 1098994316951322636) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 792721505279934484) (lf 136904835915945) (lf 136904835915945)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 1335431) (lf 1335431)) (node (lf 303139) (lf 900803493190008856) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 127557510103144) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 828759098391920660) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187370117) (lf 819744752982736926) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736873683535806474) (lf 8855256897381701435422) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750363153) (lf 6493893499862860808200) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445818464106941382832) (lf 130854233047150) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 26939175854089) (lf 109955995140131) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 123151745286188) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101272277) (lf 8559955859918876213260) (lf 15101272277) (lf 15101272277)) (node (lf 17249018097) (lf 6567833615037838524454) (lf 17249018097) (lf 17249018097))) (node (node (lf 12282159251) (lf 7526983229984559317008) (lf 12282159251) (lf 12282159251)) (node (lf 1663171) (lf 7600977402648716738632) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1044936278015803404) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1153055656837546032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 918817891968090136) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114897932) (lf 950356289807319082) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 747687708834709540) (lf 1957999) (lf 1957999))) (node (node (lf 80396297311661228071944203) (lf 1080971123556745246) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16040468651) (lf 8265069173412979130398) (lf 16040468651) (lf 16040468651)) (node (lf 132505178579145) (lf 7674584199774221926408) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443547861) (lf 140753327358060) (lf 16443547861) (lf 16443547861))) (node (node (lf 114910844559503) (lf 131948912074816) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802102669491) (lf 1080980466318344236) (lf 135802102669491) (lf 135802102669491)) (node (lf 679963) (lf 6125057699778824273932) (lf 679963) (lf 679963)) (node (lf 3178761) (lf 8707655929791062081578) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007061) (lf 918813493921415184) (lf 119309428007061) (lf 119309428007061)) (node (lf 8412670172896167502018) (lf 9150539935839179931724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1153051256375050252) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 1044949475108126800) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 918841536031588368) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 9150503878454858579992) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644900102929465358) (lf 1062965522482430002) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 101166211137574) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 107214597963820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583311) (lf 1080956277062205480) (lf 16040583311) (lf 16040583311)) (node (lf 1745107) (lf 936849886690279432) (lf 1745107) (lf 1745107)) (node (lf 206716307161192) (lf 7231916400593078714404) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1204243) (lf 954876383787122766) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 8265060179407863906358) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457348688) (lf 8560036924712169029644) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522833) (lf 1153049059365027882) (lf 3522833) (lf 3522833))) (node (node (lf 10671579275) (lf 1008885487811166224) (lf 10671579275) (lf 10671579275)) (node (lf 57729259987013) (lf 140751649439752) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 7231916388498450808846) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457359) (lf 9003074065242245660740) (lf 3457359) (lf 3457359)))) (node (node (node (lf 40134926016521) (lf 900809545872900120) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 8264898036627138740254) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 140753864646772) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363561) (lf 1044931881311469616) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731956875) (lf 136352529055788) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446929) (lf 8265096200508301541416) (lf 62126769446929) (lf 62126769446929)) (node (lf 778311) (lf 1153055654153191432) (lf 778311) (lf 778311)) (node (lf 17248985325) (lf 8707745998485074772004) (lf 17248985325) (lf 17248985325))) (node (node (lf 10268876933) (lf 5829855753602429288464) (lf 10268876933) (lf 10268876933)) (node (lf 4362592287) (lf 1117002666804314176) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 6567833600744187363340) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 1071957878195994672) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572064459407374) (lf 7379409281792660979736) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455614601) (lf 950349691261059092) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 936836693356052500) (lf 136905372803273) (lf 136905372803273)) (lf 3318163)))) (node (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 1008889885857513496) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 950352990869733412) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1153018271562596372) (lf 1941613) (lf 1941613))) (node (node (lf 110512261177481) (lf 900809546275553310) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131661) (lf 927828389891932190) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 720657313366704136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16443662515) (lf 1044939577892864062) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 112161125400640) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852154901) (lf 927851479636181036) (lf 7852154901) (lf 7852154901)) (node (lf 15101272265) (lf 747685508469276684) (lf 15101272265) (lf 15101272265)) (node (lf 17248952545) (lf 140749837746214) (lf 17248952545) (lf 17248952545))) (node (node (lf 6715326495144419672198) (lf 8855148803294062952464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 46734143692805) (lf 7822347338732888768584) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258149) (lf 140749837533196) (lf 7047258149) (lf 7047258149)) (node (lf 3359035) (lf 140749837844530) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 1080947480969347096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871749) (lf 950373881993625642) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 101166076919844) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 107213658357800) (lf 13624254603) (lf 13624254603)) (node (lf 12819243151) (lf 8855392005370522796062) (lf 12819243151) (lf 12819243151)) (node (lf 132505178579089) (lf 828755799051681800) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712130803) (lf 1153012775078117412) (lf 16712130803) (lf 16712130803))) (node (node (lf 97317584773261) (lf 918844288233209928) (lf 97317584773261) (lf 97317584773261)) (node (lf 101717107859607) (lf 1117024657037197356) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 828752500785184780) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3326217) (lf 828760199379959850) (lf 3326217) (lf 3326217))) (node (node (lf 6789122479188201341064) (lf 1080943082922672144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412670172895966150788) (lf 8855392031758801862734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 720657313769357326) (lf 15369543845) (lf 15369543845)) (node (lf 3408201) (lf 1062977067757174888) (lf 3408201) (lf 3408201)))) (node (node (node (lf 10134560903) (lf 1116982327450206224) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 9150512885654113337368) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967751) (lf 127557510299752) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913457) (lf 792727003643379754) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472331) (lf 13086752812) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176731336846) (lf 900812289283194920) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1744981) (lf 7674728314962298044424) (lf 1744981) (lf 1744981)) (node (lf 136905641238713) (lf 9002803831672416895012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013756563) (lf 1008922875703066708) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 8855364996966898057270) (lf 136351858475160) (lf 136351858475160)) (node (lf 141302345441489) (lf 1153012773467504652) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473689) (lf 1153052357899960362) (lf 3473689) (lf 3473689))) (node (node (lf 1269909) (lf 7822320286348798918672) (lf 1269909) (lf 1269909)) (node (lf 44535120437257) (lf 950349690724188172) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642281) (lf 8707745986390446866446) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342673) (lf 1153049061915164752) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605869319544422404) (lf 927831143637172248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 86865713922078) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434569) (lf 6051162634893771505672) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856689) (lf 140749300826160) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113809185431687) (lf 900827140072210486) (lf 113809185431687) (lf 113809185431687)) (node (lf 91882494649641645356941328) (lf 100059853537324) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 12618104422855913029654) (lf 6493893502061884063756) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 17181868268) (lf 1153035864822644772) (lf 17181868268) (lf 17181868268))) (node (node (lf 954846693886673028) (lf 684626312492679184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564855) (lf 1080976068271767616) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 8560081960708442816524) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 1153025970023153712) (lf 3326247) (lf 3326247))) (node (node (lf 855771900802154638) (lf 8264852997332330070040) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 128107668906181) (lf 950367283447365652) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 140748226986004) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473761))))) (node (node (node (node (node (lf 1106053) (lf 3195235) (lf 1106053) (lf 1106053)) (node (lf 88521357598865) (lf 7379454317788934766616) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560262142083443769540) (lf 116009886548010) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052578913616040) (lf 8707601874500905631764) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 110510650499207) (lf 1080953530968047640) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104984289417) (lf 1008893184392396830) (lf 128104984289417) (lf 128104984289417)) (node (lf 53331750395977) (lf 828739306377019400) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419314353) (lf 1098976176351641650) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671480967) (lf 954870335600754742) (lf 10671480967) (lf 10671480967)) (node (lf 131953274978448) (lf 1008906378532012076) (lf 131953274978448) (lf 131953274978448)) (node (lf 1728711) (lf 720657313635139596) (lf 1728711) (lf 1728711)) (node (lf 17181884606) (lf 1153051257985663012) (lf 17181884606) (lf 17181884606))) (node (node (lf 3691192343) (lf 8264825971336519286800) (lf 3691192343) (lf 3691192343)) (node (lf 21475369022) (lf 1117005965339246656) (lf 21475369022) (lf 21475369022)) (node (lf 1990891) (lf 828760197366693900) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 1153029268558086192) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 3020234789) (lf 7527091320773662916632) (lf 3020234789) (lf 3020234789)) (node (lf 59928820162629) (lf 1044951123033391140) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177963) (lf 1098979474081218580) (lf 16175177963) (lf 16175177963))) (node (node (lf 7379454317793297612932) (lf 927848736225869854) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 7822320294045380313118) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 765699906710355976) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131109) (lf 140750643003460) (lf 8121131109) (lf 8121131109))) (node (node (lf 10035389090457605734408) (lf 116559171977280) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 169332575600660) (lf 927853678659469356) (lf 169332575600660) (lf 169332575600660)) (node (lf 16711884953) (lf 882793497290637324) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 1153055656166457382) (lf 3227907) (lf 3227907))) (node (node (lf 1261021641035644936) (lf 7600815242275805528080) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 117111747322053) (lf 8855446071655795523656) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 1153029266142167052) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 936853188446388286) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 878288798419763216) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 8265042148516679974936) (lf 127005875314855) (lf 127005875314855)) (node (lf 936861435992506508) (lf 116010826203184) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974511) (lf 1062939682751217700) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 927848736896958504) (lf 13624500363) (lf 13624500363)) (node (lf 16040419495) (lf 819747494782402600) (lf 16040419495) (lf 16040419495)) (node (lf 8855446076609906966728) (lf 828759097586614280) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16577880247) (lf 7231889378995314442276) (lf 16577880247) (lf 16577880247))) (node (node (lf 114910844690577) (lf 1117002671837872200) (lf 114910844690577) (lf 114910844690577)) (node (lf 9076653869361651925158) (lf 1008906378532094006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 8781388846397831544844) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 1062950678538584106) (lf 3211535) (lf 3211535))) (node (node (lf 7969822190145161560200) (lf 7822239221555506102288) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5302181895) (lf 9150666041026793046100) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 855771899660582926) (lf 16577798375) (lf 16577798375)) (node (lf 3375437) (lf 140753864425588) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13356032135) (lf 107212584615960) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335525) (lf 9150593950447406153752) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071971074416656582) (lf 950373883738456132) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 111225344864161882050265136) (lf 1062942981286101034) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1171471) (lf 116559171977260) (lf 1171471) (lf 1171471)) (node (lf 62125695672361) (lf 1080956277062369320) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308434414017740820) (lf 8707800026287440527368) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445854497302812360888) (lf 855785095276511268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5704425491) (lf 1117009268907638868) (lf 5704425491) (lf 5704425491)) (node (lf 8254808107) (lf 9150593966940080570422) (lf 8254808107) (lf 8254808107)) (node (lf 123709555343520) (lf 7231889365801174908940) (lf 123709555343520) (lf 123709555343520)) (node (lf 3440927) (lf 8707664940288851722288) (lf 3440927) (lf 3440927))) (node (node (lf 1220749) (lf 8265096187314162008080) (lf 1220749) (lf 1220749)) (node (lf 12101532526851584983048) (lf 950367282910494732) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 108807751456828358694338600) (lf 738678309751390228) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490133) (lf 1153055660595642472) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 8855193843688383250456) (lf 15100813457) (lf 15100813457)) (node (lf 8560262142083443769480) (lf 116011228725310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 8707628896098669903892) (lf 7449960491) (lf 7449960491))) (node (node (lf 84122371432581) (lf 756694358199435294) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118005452542083208) (lf 7527091324072197799966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750395921) (lf 8781280757807751200776) (lf 53331750395921) (lf 53331750395921)) (node (lf 9445818464107210014896) (lf 114361558630480) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9346855575561) (lf 1080971125167358006) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602945163411) (lf 112155286831148) (lf 133602945163411) (lf 133602945163411)) (node (lf 1630359) (lf 6493920523659648335884) (lf 1630359) (lf 1630359)) (node (lf 2105593) (lf 828755801064947750) (lf 2105593) (lf 2105593))) (node (node (lf 10268893319) (lf 6715326490739862650896) (lf 10268893319) (lf 10268893319)) (node (lf 565315) (lf 1080987063388209216) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1153019370537369612) (lf 1990819) (lf 1990819)) (node (lf 3391797) (lf 8781713125362212110384) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 1026913085091496068) (lf 8855256894083166552088) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114947140) (lf 140751649669156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177933) (lf 1153049057888632852) (lf 16175177933) (lf 16175177933))) (node (node (lf 1006739467) (lf 1008895937332641822) (lf 1006739467) (lf 1006739467)) (node (lf 11879669927) (lf 8855355976573503766558) (lf 11879669927) (lf 11879669927)) (node (lf 123709085573265) (lf 1044923083607834632) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114405) (lf 1062977066146562152) (lf 16712114405) (lf 16712114405))) (node (node (lf 97316511015049) (lf 123158389325888) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015777091763) (lf 1008919572671741996) (lf 105015777091763) (lf 105015777091763)) (node (lf 1007709) (lf 1071944681640542220) (lf 1007709) (lf 1007709)) (node (lf 3482023) (lf 7231916403891613597738) (lf 3482023) (lf 3482023))) (node (node (lf 101715631349909) (lf 819734300642869264) (lf 101715631349909) (lf 101715631349909)) (node (lf 117111478853765) (lf 8855365009061525962828) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1153049057351761932) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 936856486981271620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 89619861864464) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 7822338305145354944536) (lf 26940786663461) (lf 26940786663461)) (node (lf 61028331806735) (lf 140751649767472) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911055) (lf 765703206855852070) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217707533) (lf 1080956280485314600) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819161231) (lf 927833887449907240) (lf 12819161231) (lf 12819161231)) (node (lf 8855446076609906933904) (lf 1153018270757289992) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1693419988264583272) (lf 6567833613938326896676) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7674638256168252850316) (lf 1008918479804039244) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653868811560468630) (lf 8265042165009354391606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 6494001588452941152268) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 1153029268155433002) (lf 3375377) (lf 3375377))) (node (node (lf 1269907) (lf 918813493921579024) (lf 1269907) (lf 1269907)) (node (lf 13893165191) (lf 950352988990685192) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 6494019603950962294798) (lf 16577781927) (lf 16577781927)) (node (lf 3359055) (lf 1153035866970128452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271621) (lf 89620398735384) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318121824393) (lf 756691603112132638) (lf 97318121824393) (lf 97318121824393)) (node (lf 1071970524325265550) (lf 1062965524495695952) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192107241) (lf 101166882226224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43432789794827) (lf 131952334995500) (lf 43432789794827) (lf 43432789794827)) (node (lf 35737416572945) (lf 7822338313941447966760) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098997070630109332) (lf 1153049057083326472) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854496202495295672) (lf 1098979475154960420) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10268876947) (lf 1117015865977405536) (lf 10268876947) (lf 10268876947)) (node (lf 1414197357364723738) (lf 954873077803057216) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 843877) (lf 8781415867995595816972) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 936849889374634032) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399830) (lf 9150593946049359642640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147973) (lf 140751649472524) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 801728704534691860) (lf 128108608430249) (lf 128108608430249)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 918817891967926296) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 129756533358700) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 7674638249566820237332) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111941) (lf 878301993499017246) (lf 110512261111941) (lf 110512261111941)) (node (lf 15771984011) (lf 9150404802561591132190) (lf 15771984011) (lf 15771984011)) (node (lf 62127843385361) (lf 7674485120582419595272) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445818463007429755056) (lf 134152767930484) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 44531361898505) (lf 109962102112320) (lf 44531361898505) (lf 44531361898505)) (node (lf 133052920774802) (lf 131948912050220) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564368585) (lf 8707529812508821061644) (lf 14564368585) (lf 14564368585)) (node (lf 17248952545) (lf 8707655927592038826022) (lf 17248952545) (lf 17248952545))) (node (node (lf 10671546503) (lf 7600770206279531741200) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 7822338331533634011208) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1062950676525318156) (lf 7315726437) (lf 7315726437)) (node (lf 3408183) (lf 855785096216035378) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 10846928731713944436742) (lf 927825091357048856) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082885) (lf 950357389318963242) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995278) (lf 765702107344224292) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9597722763) (lf 1116982328389730334) (lf 9597722763) (lf 9597722763)) (node (lf 12819243175) (lf 8855364983772758523934) (lf 12819243175) (lf 12819243175)) (node (lf 114912724066449) (lf 1153011673687425032) (lf 114912724066449) (lf 114912724066449)) (node (lf 1117027414004498644) (lf 140753461575790) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88520417976457) (lf 131954482479168) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015777091751) (lf 1117009263874179116) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007691) (lf 6272631652368769122316) (lf 1007691) (lf 1007691)) (node (lf 3211529) (lf 8781442906086034505770) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349897) (lf 927820693310373904) (lf 101715631349897) (lf 101715631349897)) (node (lf 7822338331541218279556) (lf 8855446073854818779212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 9003083041655174840332) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 1062963873617641552) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 927848735286345744) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128487) (lf 7822347312344609701912) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929432590) (lf 140751649783858) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 1062940782262845478) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887797121270128132100) (lf 4295327779) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 855780697633505422) (lf 1116985074618040360) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1728707) (lf 1044936277747367944) (lf 1728707) (lf 1728707)) (node (lf 206716307144808) (lf 7674638258362913259556) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3422724115) (lf 1008919579315667022) (lf 3422724115) (lf 3422724115)) (node (lf 136901614182553) (lf 8855355989767643299894) (lf 136901614182553) (lf 136901614182553)) (node (lf 1585320401457348688) (lf 8707610877302113878028) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375385) (lf 8781713122063677227050) (lf 3375385) (lf 3375385))) (node (node (lf 10805797013) (lf 1080943082922835984) (lf 10805797013) (lf 10805797013)) (node (lf 40136939708425) (lf 140746615939080) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 7674638246268285353998) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490127) (lf 1153051260133146692) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40134926082057) (lf 900827138058944536) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 8855193846986918133790) (lf 101716705222821) (lf 101716705222821)) (node (lf 62127843434573) (lf 5239505895649074839560) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074417) (lf 1062946279820984368) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113809185431691) (lf 100066497396790) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124835161333661736) (lf 8855392010868080934952) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974919) (lf 5460875833932270125068) (lf 974919) (lf 974919)) (node (lf 2105589) (lf 1153029267752779812) (lf 2105589) (lf 2105589))) (node (node (lf 14295441557) (lf 6198790635077291409424) (lf 14295441557) (lf 14295441557)) (node (lf 35738356211743) (lf 927853678659469376) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925349) (lf 828759097855049740) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 1098979475960266800) (lf 3211559) (lf 3211559))) (node (node (lf 720663361889681550) (lf 7526983234382605828120) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128106595147913) (lf 950352989795991572) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 1062937482922655764) (lf 136905372803241) (lf 136905372803241)) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 1080947480969183256) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 950356289404665892) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712141) (lf 828760197903564820) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 110512261243017) (lf 900827138461597726) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 954849988058808350) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858317001) (lf 7674512142180183867400) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 1062953976402378814) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 112163272884288) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852040213) (lf 954873077803057196) (lf 7852040213) (lf 7852040213)) (node (lf 16711950553) (lf 765699906978791436) (lf 16711950553) (lf 16711950553)) (node (lf 141303956250849) (lf 7674728331454972461094) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1253401) (lf 9150296708473952649232) (lf 1253401) (lf 1253401)) (node (lf 55531042086981) (lf 8265069196502723313736) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 8707718963693170966540) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 9002866889763781591090) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 1116976278525181976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 1044951123436044330) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 855774099891798052) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403045515) (lf 878301994170105896) (lf 10403045515) (lf 10403045515)) (node (lf 16040583345) (lf 9150539910550412492830) (lf 16040583345) (lf 16040583345)) (node (lf 132506252353737) (lf 7674611221371986198536) (lf 132506252353737) (lf 132506252353737)) (node (lf 2040055) (lf 6494019616045590200356) (lf 2040055) (lf 2040055))) (node (node (lf 114910844559501) (lf 927851487487967304) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802102669479) (lf 900819985864589366) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 7010501415318493364236) (lf 1728715) (lf 1728715)) (node (lf 3391755) (lf 8707664936990316838954) (lf 3391755) (lf 3391755))) (node (node (lf 7969714099905612644488) (lf 1116971880478507024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630279) (lf 9150539936938691559502) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 1153002877996924942) (lf 7449944167) (lf 7449944167)) (node (lf 3424585) (lf 1099005864776204392) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208302727) (lf 1116999919636250640) (lf 11208302727) (lf 11208302727)) (node (lf 57727112224777) (lf 8265096191712208519192) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967695) (lf 129756533555308) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856716849) (lf 801734202898137130) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731940485) (lf 109962102112300) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176328683662) (lf 918826688061112360) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 64327135043605) (lf 8560172030501967134728) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641107641) (lf 1153018272636338212) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7748434236364146507923) (lf 1008922877850550356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116994424628641944) (lf 8265096208204882935862) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 123709622460577) (lf 6494019602851450667020) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490073) (lf 1153055656434892842) (lf 3490073) (lf 3490073))) (node (node (lf 1269901) (lf 8265042144118633463824) (lf 1269901) (lf 1269901)) (node (lf 57729259970569) (lf 950352989259120652) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 8560226076996030562318) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375445) (lf 8781713142954398154832) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605869320014209030) (lf 927848735823216664) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160357) (lf 900806791724892190) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523123217) (lf 6124949611188743929864) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419347153) (lf 101167016443954) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10671497359) (lf 918834390481076278) (lf 10671497359) (lf 10671497359)) (node (lf 11879653521) (lf 900819985864507436) (lf 11879653521) (lf 11879653521)) (node (lf 1777875) (lf 7231763265011608305676) (lf 1777875) (lf 1777875)) (node (lf 17249001711) (lf 9003056033251550101540) (lf 17249001711) (lf 17249001711))) (node (node (lf 1237015) (lf 7379382255796850196496) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1117004865827602496) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 8707655913298387664908) (lf 1925351) (lf 1925351)) (node (lf 3457321) (lf 7674728336952530599984) (lf 3457321) (lf 3457321))) (node (node (lf 855771350710796430) (lf 8855148807692109463576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128106595131529) (lf 1062965520469164052) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063144) (lf 6272631656766815633428) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p31485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe84983350666000c1118bd3050a32fc675869d20c61b742d681590d6e0d8c28d908b09d932fe06b8cb5063e327e64f81e31959189606b86251969322621f85448ef3035c65a8223199232fc15087791911332606b8cb517a6186c3c08c89055a339c30a80c50a891e060ef85448b4f0f340114067871e137c1d140039992035c65a8003049e32e412683310446097467285cb04960194033801317a60c542bc869f0a261b8c1af85250c05000e00183312125000e66480d7196a085400188390ede33a42d386250451169e06b8cb50b4e1e046754ce98446035c65a82a705360aa46448cbf19ce325e05d907c8f03035c65a85a32111189601a803120e6327a001ccb91992000c84942398c161892001c7810eea035c65a8215065208e411b85710b86000c02c8ce9192e425c14a9094a12f035c65a829b212b0b3465f509384460c4406b8cb502b2327c11183130d3a0c7c675423981ae32d410a8329066232e41278238a1170fbc28985c90c05417e28b8512a06f16b430050138cde18027f7c0670495337602590368dcf1b9c28186ee8e8720ec3a148e38b624212403c83f10551c8639080048e4b1c9400247879052205a3bcc1e519591cce1c785a509be0e92391c21d1fdd1a6e21e85448d2b06a42e6c7330ec108c610e85b1046111962db83bd843a08c2186c391077908ae10e8045045508ce41d87868223087411640d781ae1a6c664821d045a08ac2db804519ce1a5408840d799aa093482f869b19920874133827f197233942e080d70b7608cc0058025008a01346448cdd061a32fc14e88e2861b08742dd82330016418c6688049193e0114644804d00121a6c66482990c2a339c155877881af33ac18680d719a10c3613f8ce50b32099c65c85c1049a417c10e830d06160c7464f8049046616dc2de8ce719ba0e3c2328cbf0c1a08e42b987771076201a232cff10092087414c80bb08ca173206bc9b5211a417c194827f19ca33ac2cc826719721704126869b1992087465f82390eea1c8c3a0881301ae08cc2db8ce7053e198c80940d78d3633240128045009a322466e829d0162422c06b49b5843a26d2847c8390ee9417e10d8cd10432423a34ac2ab19110446673869b19920874117822d045633742d8804519ca32242268663085a2cac088869505a61a42472c21d0b7608b2471d05f085a42223bcccdd1912339c226842d11c91ca639487788b9b087411985bd19ba16dc673869b19923224226842d11c60442232c69b1992087400480bb046632242db82ab19cd018e1c9806308ca17341e850918c261512847ccbf211b087484685770af20c5c00c8298a11b0874119800900160c5c2c38298a11710b467386f919d91a6e34d8cd4a1131bec67350878b76420e10e9082a10b08741195083808a08ca840c391009a16f41dc507f872201342de83baa0fb185414c507b842e08e283cc7230eea08e283bc21d0b6208b283ac8390f0141ce64481e1195941c61c883bd004641be20d8448a0db004c1e6817d0a4a103a835c51709dd41a63a2906790521ed234dc277043a08bc66e9067045a012464f804519120094005838f043a15e42ca85b10b6e16ec6728ce719d610b426f83a50f621ed439187290eea20143a2869b197e02c415280d68d370ad415982af19d2325c65c860b0b7e016410b8573047e1a6c194831519a1419e13b9061843a08aa117c21d009a16f4117477390521dca472c8e50632335465a9061046608b4664827f04ce1a54672461b8c36031c14c506582b2418e34e8316a0c3335413b822d045615dc004829891c70b842e988e5046616dc67382cd0cc61a4459546959972174c17082570b82238c472800b004a0114644811120be32fc1668ce90cba2cac34886f90d29417e058905f0e461dd411c832906160c44668505f8e82035a4dac3110626002c2bc8232822332241708c97029a04444da505d8a2a159a82dc21900b208ea82cc74f20af20fc3b150558b6a1bf2829c22320a3073c18b504f80aa170411d504d844640bc011815903d1412e27f80bf01861512538c38b0e6320bc41887a68ac3158438246058c0a29c455585dd15511cbe41988350e5e1cc43e0875f07d2412627c81a6a08f1b5c1f58833208b20943e050438a3a13042b34a7993ea27fc2ed8a008c0f03e481d46058c0a29e42ed8a768c0b177c2f08ac48aeb181c2ba8604a083147c38f8568a07f128481ec41708d140ee0e681f687df0ff41f78512a0730df416b441183aa008a205c4110a02102a81bc39109d216e41de5035843a16f411950338c2e1512818c525038540be0e781d1004540b629281c4a0571fe4814c83d0fc1409e20a8430a04b390413b8e70a047346c13b8d20851f087410f828e8faf1cc43eb50218792105c24f8468a03f0f24236501d8966159280dc417088940662a8818303e6405e0d490158ec620fc3ab41c786aa149c0e241bd838e14140de40c5818a0a62809c60d0c4940462df860f0c6d403e2d685fca01b0c2c195500b813e1032804c2011ffd401e1bb8ffca00b05dc1059003837e070404c835a8a57134c29584e4a00315342a385589fff07340fc4ffd831207ba7fdc549091e10c27fcc54d0932156a7fbc5491feb15342478554817302e47f9c0bd0a893fc62c585771fdf01241194fed82b20c527f5c2150451) (ReplayFast.packedGroup 6 0x384895c4170c5e1122884d0010d5241f21a3c1a5197e1b421a2c3450a220d1a882c18321552b5e0bb81910a36070245dc8bb140645945358183159242c43b1883f0eae06948828ad70a2a05ac5684ad7a26e441245dd16514d6441456488bb15ae14841ba83870f461e9c41f88310ec620bc85884fb0da21a8c354912aa20b2b4c564854d22ca29ac8828a0303060dd48845105a2ca29ac564854d06ea459c28d910515a1459e564837511762b5c2a683870f4e441c88c883109f6151c4178ad10da213540bb86a309dd45968938ac6a2c71dac0f75161813640b28afd02f03d14576814882ca2b703840a95159811e020c01151578d521b42835c4d520d545561b687970f3f20f43cf5151907e1e527cbc30b1f2d3eb63268acc959f1b44403c8070f291fae41f87eb09f92b3636286c90b252b2e2a28acf082e2b32563cac715922b2c7d6820514d643a61bb9073a0e643a27d6cac715a6454450181870a9a2b248aa8ac715920dcc5648acb040626847d6871115aa430617a90c11ff13eb656391511406061c2a68ac91f5a4556535837722113eb6563915111760d84564837307023eb28a9c4d502ee146c277515195922b1c565820122a1453635186d0a29312fc28e8564959722ec8a983611d32452438e88bb15ae2b548a69043159615d42ed8e90a29345245695153a292452c569514995922b1c8a4915194d6453e1bb8551031244228a6c9a115922b5418382f51cdd452656388bb159245241b0837307023a2a3d6c7af0f59452e2909136a29306341c08ffea28f0d6c74c47d5904a1f528a2c7a30709450e07091418c5e12f4224513f80e606a289ec645079244ee20b8466a2731aec80651378e2615a289ac5db0da944ce1029126a26305ac0d1512f89261552896c4d90a8944ae56890f189aa43c2860d0c10ffd44a626d84d502f9449e0cc837b1ffd44960828022a24712c42365121897215922f8c5f1223a164a88fc07303453a8e1cc8ea2a23b189c37e41d383a6008a88dc103204144663d588010ffe15623b6c7af0ed9445e25d85668f3320c43cc5115834a444e3fd911190621d6a887c6c10d7a164a886c7ff10021eac1c6510ba0e607ba884c387220f1e8c3d5883f10021d8c3ff81ef0a621562882c54721261562881c4172203191423350c5a18a1d8a87fc54d039643ac0f746a189b21a8245dc8bb15911dae3b590c1a1820e2287ec4d509dd22ee38788baa1f70e9c27550f98a9a156287bc0e1094a105c22350e9831242c286dc413089541360cc90e4a01313bc0b081a4917b135427548bba1b61afc80488bb117a43a437286e90e0e1c142e290f30dfa18442d586330b26038426c86a1065e0c441ac80130032002c105904ca1eb20043ff50f38d7e432a878c17709dd43be1078568993f18443378c9ea1db056418850eba02a0692874c5271406436c282851915a2147c56990010fee20fc3b190e921ce0e0453550e9a1ca29ac873c183216143961018ffea1b71c3c86d50e387024386323870a8157065c1e68512815302a400380aaa1b71afc86d8a6b21bf0e0438350dd892a1552851c5f12145436e4d090dd1406060c35f870f0e0e1c141b890daa02717142d59012a1bb268435f90090a4e1c3c38387050dd20dc41aa8ac70312436e8588763107e1e8c1c190d985ea191c56a50d78c6a19aa86ac64d0b25434e32686510b2543461be8706a19f134c866c16b09c9432e3238704a1931c5435f86ab0d5e1c14863c63d0c82164a862c83f0fed428629390a08c0f065c30341d583aa03cc0fb50ab89a642aa861c7ff218320043d550bf841a429a85dc4d3030605ac0d287570eb220fc41e87630fc207bc29884e4a15b148c2fa86eca01340243588ad0a12f1e8c1c35009a15a425c80450b782ea05bc01150978a8e42da804d0ad09a61a8c85d883d0fc213940b58a030a4e1bdc804856915a5402626990bb107a1f843518ac9215a13940b58a0320021ffc40087ab212e063480490bd86e20e1a84bcac9212e29aa85dd0ad0ff2400485bd0a715a542b626986a3216e29ac1008205140642b456950b7959242dc501820d15a642e6800908b8ffe20041ba908aa16f2b2485ac18321621d8c41f8757216705ac0d250ad8a8e42b2858c55106ea072c0f750ad82d642b23dec7e1107a1ef23f1c8310fc542be26990ad89ca40ac80050ab89ca0694854c7e1107a1d62853c51f211142962e28704a1471afc2f485930c7a1c12850c1910381427e0768124a13b1aac3578592a12f15440e58375212e0d541c38ac70f56401c84dc8010ed5425e29388bb212e07040c8818b158e0c4484cc30b1cfd425e1ba817715a2425680090938ffe2004845c7ab070d422638d8568a0fb1b4483cc7ff100220d2839c38720cb1d8c41f87a2a0a310842a24fef8a2e13b2674c3a709d91dd603d85d18eea20e439a45cf8ba2173c2894ce78d961c1a672c21f0ba23fba66ac7110e1533262c3858b20a132fe41a8cb990021d7a1f7c5af07de180a64fc5ab0c651dc6370835a8cfb000c66880d7196a0c6464f423384661dc2001c00319a909c633e85ab0b9609c42ff4bd3844641923dbc60f0c491de628185608c4b02cc14a42298d86148c2fd86ea842b1fd43db40038ef2035c65a821521260ca41988cb90c4a000c672859d0b82094c11490790edd)) (q (ReplayFast.packedGroup 6 0x5ac7da87b58f6a069290bc1cb06e2479290ac20314fa42ce0c190b2a42746640d2521183b61512907c183030e29f466b8afca41b058490540ab962a02ac07c520b81c207a2804c8d911ba05840bd8173034a05fc0c18a7d0406181c804520983da14e42295207879212ac20752058902468c0818b10a3f7105421747e18ff220f43f084d309c21a8c38a86e4a3ef2bf40c385558a9a06a48898554a3d711c4243847b161e440c58846958d2a40022acd10b077102ae8f58a13117602ac5868077233215340d5875b10621fec2ac855b0a9211c4249849508f62c3c58b89b122ca2c428f5c5191626284c45d8fb506b11a5634a8802a1ff060c87f519982c205ac8cc50cd8a46429638c85f50dc9413635186b11626134c2a390cc8157148c509854d1176236446e83590d863ed458984d50d622b2487d816102f605cc58785490ab21fec418875b034a06ac0bf818300e229f44d88203015640260ea80229f6b40040b587fb10621d6c0d281ab030601c453e8cd7136103e61b180f899af0dfc826466f8076028207ccb1501f2140c804852911762c3458c85e119ae47dc46c88dd0e0a19149018b110dfa11ec33786711f69335e50988bb161a01dc58c85e10e222c5c2ba84931d22335c7da81430151402658c8b152012145c589854723d6284a804c5171626429458a422d8bba47f207cca13162a03e411688bb163247ec5898711162e17743ffc4d5240a1ffc3fd8801106220d43ad9008a40b15342ac8ff90ab615244d88471161e0e9c87d80e123ff1bd422651fb94262c5407c822d214b1c4458c88bb162e17742a3854d23fe156266ac3bf14d513be2c085fe845b22ec58c88d923f62c4c3ca822d09de2c5c2ee8fc11de217fc2e58f1d04a2093c66d8f7908060c1c09791a31f751e5626a86b519a91e3636490a489df47ec58988bb09aa236490287050e121ae436586c506e22bf40c3831322720c2c3ca8e7f107e078c3c6882b0eae13bc0d486a30646097c369520589aa236446e86451622480c27790fb0dfa2c3c0f1867108ea3a3a901c6b50d5a431a900c6bb238a2bf28ffc7ff100220d48fec6a90dad46f60b591bca3f7151c8f5c16b0d5242ac8f584eb83062bf48e28a7c81f322ec5098b19162a2c342f084eb01f22c4a8fcc0df02f607a2275cb0d1632284c45d84eb2001189e3138acca3ef2c6445d8b0d0bc215d47e051f581b6008a8f9c3c90a2547c62418b10a3df0fdc28951eb830e42aa626c4df189946ce25985668f6b061c57e47878f0e1ed23e0d1b30f7d1d7e35186e689d71ffc3fd8801106220d43ad91d687cf457436b40f989aa01dc8f584fb09ee06a43ae875f104a20043e0883507ce1b5c1cb86a309d503ce07980f90045475e03b85e123ad47b6261809b037e143c20751eb89aa17848f486d509f220cc41a882510021f043af83e703560e5c0b084eca3d301dc2f081a9197e1b528f3c4a10889199e37286fd0ba6187433350098daa1b5c27d86a3201147962a8818303dd478e88881a8a3c3058487e51df8f5a0e128eec8310f7d476e88981aaa2eb45d40d451d98eb620c43d38386a3af46dc0d44207831a081c04d81bea3ab1c4486551d388e62ca28e8c38122dd470e32391c2a1e71c6487951cf8d860d54376519995922c4a2b0c6450ac11d8e41f876323314736365863523970df438650db8cca114430e90daa333466457e91c98d964342891c6450e0a14340819122a38f1aec36a51c586fe339a8e1c3810e11138e26984e2a38318bc58743ad89d643ec1d68632a37f45dc1c651bd8d5242aa8ddc075024d458e2a89162a37315441c587a30f4e20fc4188763105e07bc8dbc4fb0da946d61e083e8a36720c4410518b88e215448a484ad097246cc5868b11161e1eec07683c1082a20fc8c551b3a29212b45869173162146c61e08b10a35f03b458851ad8a322b228d5c70f23531afc37451a780d6026c4d882f302493ff62a88ffd234b0dc456a51a3891a124c2408b0f161a46868108b108e5700143fa872aa33f16ac2c9519d830606928cdc4710906123c588913d161d46662a88ffd06e245ba8cbc6b90d76144c0c88afca32b06f48c9c1bf03220d6a8c8c3c92201463e28781bea31b41143ae47e790021f9a3aac7af0ea9460e45d80a92306333a8c5c7cf08a5462641f87cea30f0bc417789bca30b22ec0548cc7230701c403a8a148c271ba437385090d821af42d585450c26164a3b0c7610a9e11543d787d8a3031c748a4517f8d7e1c3c864917d8dca1a84851517ba2a21e8a8bcc4b5089945de0d29175a2221e9a564c4d5159143ee26a90fa99d3135467451738bc201d41e0847f07d145c63d6838ca2df1c4432387089047209441151698a0a1444374510b8c5e1bf286cc5450dfa44743178422a0cb1b042f486e499ab0eb42754ad58e1e2b2e35f870695931ac42774ac78cde1b92535c06b081d280e254901e9343154488548bb958e1b2c56588bb15920814107820d14d626845018375030642c43b1883f0f460e2c86c82f515aa0df466a4ad386ea060c1c3906521612b468ae86d095972b4c56488bb03b62b1c36591690e1a1c1c3888ad515961ffc40087ab070e0e341ba90d914d6080c4d04acb8a9a40042ad8ad1091a120426a8acaa2db105c2a2516b8a86112a8b4c37d158d459e2098544a2cb) (ReplayFast.packedGroup 6 0x112422684190766164c84282470bd60a321e1d2390d460ca4509806b246a2c34036820314fa060c1078b15220e2c6408680ab049a155c3fb87fb0fe647749208b17060a42ec34892251efe3c7c17e87890e5246cc11e83c307c51a4658683970d22174c922c6d309ee0f8a920c5db0dad48e60359235161a284c1018a7d0306083c58a9107163202ac2788397247214c42a48b0f01c2490458b923b24871fec2ad5241860a053407381ed247f415c91ec7f70ab548e61cb8b0d00d6284c1018a7d0306083c58a9107163202ac2ab87f70ff61fcc8ee923b162e42ec34885d324711a461828b0d0d22420414650bb848202aa348c30501c218bc85d814d08921a442318b10a47747743f985db24730f8c27b86d4a46f19143825235841e2c548838b190a2e33a487e8b0f0d4615242ab87f70ff646243f9922f06b948ce3889231a4061c12917c6d10dae13dc2e99207162210548e68450a45b1054228522b841e2c548838b191626151c2ab87f92052489c914c6a909c9489e8578b12a44b0f7c36b52238ba61b5a910c3d90da9487e28686ea8f6b02ac50983530f6948761d39208a433068c909d0a909c510e621c8544a41317ec20551078406083c53e8b15220e48228c3cb0f0a92155c3fd9111230d48268f48b12a40b0e5c86d51ed8b5e0ed28f4ca130a8e155c3fd9111030642bc0d251cf888e05cc20d8022a33346640d15071872e2c3483883e508920f048c8c4171621461e28c92131425446636186eaa20f083c58a855b0a32284c1018a7d03061fec8889212a177462482b83c1217543761cc90db82d6138a85dc83b01ce0bfc0a650af82d6284a851c3c9080d41c65868397008216d41f283b9077e0f0421e906d88d22c42827c03d008213b2802c0610a2506560ca80228f8f10bc22891890f8d20fe2a790da907b012c838483b8a9e48221d6c4d5075920e628d900490631534883482f8a9a4462414c00720d9209629291ec903f1c5485148198a8e42ba40ac551217520460229034901312a48c8480585c6461a400c54d21b9189610b86248f5f096482741f18aa207c211bc217046d156e2a6855a8477085c11d423f842e08fa14ac21905290e861c783a087470e3c1d143a5871e0e92273c4d309cd114e2a7845289cb134c27244e189a613820fac55103e907b62a881ec83e715440f944578a9e115a228c54f08a111562a784548f271ebc3c9472d90021cb23e1c8010f851c9e41487268e7320a439c472590761c923d9c83b0f651fd641d88148f9720943e54753904a1d4a3bfc8250efd13f641884fc8fe720c4417473f907a1cfa05ac83d01691f2641e87c88f1f20f43c7453d907e14f23cec83f0f391e863d0881e8fe31e8440847dd8f421f723dcc7a10f711d2e3fa874a8e771fd439d4573907215ca390c8390e411fbe41c88188ae720142b947ed901215ca29ec7f10a791cfe3f9853c89fb1fb427e472d8fde13f205ac73f0169001639680048e4f1c9c00251b38b8208f610b823ca25f1534897518b831207be2a881ee8aaf15342ab518580320c5a0adc69d02b60ccc18a50fb8a2e43ea8c1c1cd040206340fc51798d761b42803c551200d43b629391ce840f149410350a186aa4282831c22321d93fbe26a8fee8e6700dc39947b784321eda114c353045133461119062876b0e441da43bb87220eea062c2210189057e26d815e8497087c12544f189aa13c2276c4d509d9108e1ca8422876f0e441db43b987220ee21e8c39307a10a661108298996b035c65a40038006334218bc223062d0c5611183148623088c188431384460c4a7f6c2231fd9071e0c881c6a25714748d950898d8a1a8264bc221192d186e110861aa03b147480e50658416037c06d9041804642dc3dfc18b037d1c7e04d820b01c2052c07a80fb216e482c2a1902f0756111a2b0d205162d02ae0558a1311761c7c58c87bf207e26c4038918101521c74659871d207e26c40389181161a081453e8183231647a42b28ced0d7211fc2b08b10a07f083c7e8c4c51bb71c742b547bf8e3e2c6450988bb162e177438987bf13620c1c03882f32306333c7c6851d080615923dfcb1911762c5c2ee88dd041e43bc821856b0a2a2c342ba84bb162601dc6778b0f07321efc7e84bd7840a48640d447cf820640fa3dfc041076d1c7e50988bb0a3e1efc38f9121208243bc8a48565161e08144d88b0d015211c42568a7d00e22f5c58881830782105407684530f9e20fc3ab81a88f7f2c5c28f8a1311761a544d8830700e20bcc38d8569230615946678205094e29f458880ed1bb6016c050800902151a5628f820f211117c637486e720ca1af42f840f982c207a2055c0ab01f2284c3df86949f770664663c37b03fd2b2630e8397019210b48bc8b0e8eb703b4588837d0ddf194c3864695942622ec4d88071162a1d6c5648cdb0152148c2fa86ed0dde1b0c57e81870d2a1ac45894ac9962a1c643adca13117626c40388b17060e3fe417984990ff646147b78cc7188e20c429183f50eb606a40bf81870a261b0c57e47bf962a22ec5648b0d00ee1efc58b87191d32336c09b81431f76121c23d8b0f22562c4290dc37121c148660c18a7c8f7f01dc2a684930bbe156c3fd88310f7e1d6c1f48fb589f206a2564c523162a1c3c7da8b131d32078c5644fb5917640043fd88310eb6))) (q (q (ReplayFast.packedGroup 6 0x1fec8c487c92222482465a84dd16261ac411491f715f913760558b0f0fee462429185fb0ff21f24904867d012e073426e921d070207fc073877321b5158658a80571362126405585fb1426236446e91ff1626151c39385570ff240a42b050db880e0e5c86d520980ae26c4055806b2412103c1cb83bf07922c4420a9027021e114a3b9c3bf07921dca90ec5230a1e144420386eb0b720c328e7c5f9074e145c8e7840aa41f106c22351f7830e06a2001c003142532d60558a1306a647da001c003196a0c640d551ff8a320e9c90e91cf99d2025c04681e1239d45961e08452a1b71fe481490db14251dce3b98b10a2bf01041db50cf82fe06a23e7c38103fd158629186bf0dd61a8c867405780ae11c42b087cf161e457c821856b161a1c742448b16832b066c0ca47cf8ac2015c238915f0ad61c7488b850122562c3458b847d0f9e2c428afc20f0ac140ae28f871b0ac93a8e87d83a723fd376e08181508ac3015c58a8ddb161e121c5868471015602742b085f908ea2c44509840b072e481c28b8b13161e152487c87f92052436a6edc057162a376c586847b1622158423891649bb702ac2b0830500ae11c42fc86978c5e1c4434b47d7a05613823e5c0e121ee07a41d5902e8ac32c542b080568ebb40540f641d381c2457a098c39909c610bc06cc7cb0fc9034627190290ff2155a02bc0571426036406884c1161a04c40e984bb161e131458b84af16222c642ed875d241e06923aec3c10eba41141f183991626145489b478988a2199439cc7d7104d074e0b0816b1626145487e86f70ad104c60688057214d034602b8a13162a156c3fb918901a205fc27c818703062bf453e837f0d9607f4073810116221e24386412d9bb607b2068ca13162a156c3fd9111034a036402b80ab1426236446e80d100d60214048813103a61ce2068ca13241e058406c805711b223748578b1301a229f430381cd23f207a409680db207617660c9802281a342bc58a80ab00ae036450985d90ab61fdc82b9189243e2c3c2a48b1301a215520e9c17f030629f40ea81d303ed176658a8b191d4617626edc0e70192461a40bc38115a91e2631a84568bb3284c06c855b0ff6444402b878900d604c42ec81a28f13205c5098ddb0f122c4a90fc4b7094a03845868b11078220ec8f4c0e7230f0bfc0a44ddb8156151c39385570ff240a427284e30d460e5c82e8b0d07322c3c070805701560bfc8f4814901fe29f240bc0d900ae02ac46c88dd102e0214048813b22bd205e6ed881700ae02ac2a385570ff240a427284e30d460e5c82e8b0d07322c3c90581cd23d229f282ec5230bf6487c2064817942602ac39383530f6a2c4c57e8757030e415c17e88169d472c640b090af1bb746b4589481780ae482c8c345d982fe060c81d8a7c85fb07240e68a7d06f207ba119d02f09da43f490581a18b720ee206cc0570156036411981a105f90f0e8ae84e085fb2c647478cad051202747548b0d0bb6376c58b41a18342015c6fa8e8f00d602ac06c905d162608cc58c90430ad62c3438e8b170bb63aa414281530086038458783b71d4508ce28f85668343015c06c905d244d036602b8b15102e03640d08a7d1632236446e8e8f1bea441c1e18b1281b3036440b8b1900ae02ac086824d1d1e32b4144827d050602747548e431ce62c342ec80350bb63fac11982fc8ee7105422940d980ae2c5440b80d9034229f49158b1311b2237474783c31be91d1629c84528787181c0bd817300460d740cc81d48343284c0c183c3034903669158b13102e015c46c88dd02c23a3c06c8a7d039a181c8fc81e901b60d74011819902be0cbc0fc40d980ae284c7478029034201ac58a8057021a02ac12692330a922c3c0708d2902a6036413b82850e8a390c3b98ea8a46b16747f552338aae1fdc82b80570156072c0f680e7245f0bfc0a8522b962a205c912cb19242b42bc883c5472013155c3fc902924513ba62ab902b09c9205e40b8b1499cf1ef41f247738b3a1dcc7f548179426015c7478727162646b43c4c3c320111c9e509854702d6155c88987b487371cac3f642398e26339a0a1c2410699015e5098203041e29f458a81830ab61fec88881a91426441c58c820f162a015c2ad87891626050c1018a7d01a3060c08688db11ae1fdc3fc87fb20ae46243e491112012069401481631dd22c5c26184b1097a2c345888b0f00da0f0420a8549107611440778727102e1d14068902708660e6c11c4ee98fe642ec58685171dd243f457e86a322f142ee3f9923b24820e5c78fc6a309e13ba628b84b721fa2c3c351922e8f13284c1078b150a8e155c3fd91112429015e02b8a13040629f40c1820f0e732c54123c3c30351015e123922b041e2c54774855b0d46316c0358a13040629f40c18551220e2c6408680ab049a236446e87f70ff646243f99111201206940148f1f0caa0c147b782fd0f121ce402b86b92465015e36987eb00ae0f6403d4f1f8d462c6458b924122f22c3457e8517245e33a45874ee99426080c53e8183041e2c541e18fb920120694278831f1dd21a460269034848f284c1018a7d0306083c58a83c30352091c0d243c3a222490a123c06b2456083c58a9107163202ac46c88dd02c248d4586835d24721a8c1e18549161e1ad435680e1048e2c5c92085eba0f2156a123c3050c5e) (ReplayFast.packedGroup 6 0x25c02b8213162a000c2388561163248042ad87fb0fe648549148b12a4332c5400184711426156c3fd911100ae084c0e681092431489e67490fb02c21a8c8c8512588e248222b0c00308e202ac2fd85610dce1c9c82ed0db1625158600184710d621584589409780ae084c0e68a13162a000c23880ab11b223742ad87fb2222489c82e806b012e0fd404691f715fa06647dd86cb0a26136c8925227962a000c2388a13244b148c28b8b1924122c4a82ecb15000611c4509855b0ff644443f987f900ae084c0e6905d099a2c3c1e485490e1e2c649128afd030e45e48e381a50d46174c0b0840d21fa0e5c9028b12a44b3eec1bf86cb08be1c32902d02921ab1aa4270505d962a000c2388a130ab61fec3f987f920521fdc8c480570426073482e8b19244a435420683a71626151c90250d58156236446e85d30be617bc8e38afd03320dfc365870d0a26136486a505d962a000c2388a130ab61fe4814805704260734055904d21f641743938b12a0bb17ec82e86eb086e14242a25219a3ee3eec57e5191834a433e27d86d0a0e3174c20640038006433c38e90dd162641c4587854b23022c341cc8057142626c4039820514fa060c9139218a0e3000c1028a130006433c8158b1923022c3402b89b100e61c7486e8b1309a615942808a7d20e22bf428190d0a15342a40d550cf962e464402b89b1161e12440018713219d48a636886a3243f078c87e520f82c247fe37b90fca39f02e407250cf80ae26c450985650a3a2c3403990cea323000c58b8a1320562c6402b89b123222c3403991b18bb63ed457e91a18e2647228c8c00322bf1c4c80e510381ce03b48d050dd8a2a1592867cb0f161a1594676851516260e648af8fcea0e3060c2a886bb23ee1d5c3f59103236133560738cd49f6b47dc65f91c69e3f00f40514cd581da2c4420b865308d5316e1f587bd8f7a1382400c0dd241d1f4e27e84dd8ece1f4c41d41e186a62bf2001c0571362284c58a8213039a13745868073092a078462d8b0f0a9220043fd880322221d5466a8b13000613548fb8afd1f76039c02d812501460b84004803d008213c437b86fb0a8a118c3494cd580ae26c42a488010ff644448ee8495142601cc1cc8cc79f6a0f9262dc1e1162a015c4d884dd161a1254109862f18b6156a65ac6fd08321ad49018acd0e09316e02b89b1161a12545098073039a1fec40191110eaa000c8fb8afd1f76039c02d812101460324020844c94d702ac38c85f70ac1078658a8057136213745868495142601cc58b81e1161e152440087f90ff640a43f991dd2222437458987cf1632184e2ed86128f9f14648d686b102c222f40d183970d2f13e41f241e1962e2c5402b89b109ba2c3424a8a1300e61a5c58981e11632176c2ad87fb0fe64774888861387d60fa41cb84f909ee068c36781611e3d078634b8b1300ae284c4d884dd161a01cc58a84950cfa084c0e688d911ba156c28c91ad0d621fec401816103c222f48ee91110eaa1ed430990708d2f2c5c58a8057136213745868495142601cc10981cd0a8e20043fd87f323ba44443ff8b190f9e13fc34b85d307d20f048c885448d2f284c58a84dd161a015c4d88073092a2c5c2a388010ff61fcc8ee91110ffe2c643e78505196a200c3aa867d0d2e039c02d812101460324020844d0df61be437347ff8bb60fac1f484f909ee068c26f86ce8f9f237446c80571362084c0e684dd14262c340398b15092a19f42a3880110061d5465a86130ff6444486786968c27039c02d812101460324020844d0df61be4309469780ae084c0e687ce89bb015c10981cd14262c544d880ab09ba1ffc2fc8697161e123c2a485570fee1fec8c49111239e2c4c26a851714d6316c66386cb0a25316e5098b190a9a2bf41ae81870d7647dc62d8cd50fd5473e58a8697161e152450980571362123c2ab87f92052137458c816b2451331e0cc8cc70ee51a5e05587ff00ae084c58a88d911ba473c58986972097151c3178a1300ae26c42418b11082e111487c87f92052481234bc547015617e40e68a130aae1fe43fd9029222247fc03591f715fa066434b8cc781ce331a34bc5470aae200c3aa80571362049417086968fff137458c8057042607345098b1513622c5c24c855b0fee1fec8c487f3222248ac587904b1626145c90f85d30ffe480436a521f9426145c26a8a6b243e144c20786b900d61b440d591e18d464782535c50f14d6433a825cb1500ae26c458b84990ab61fe481487f7231207349199239244a48ec20484ff0a0614142a2838103fe412c3868463a066118c211523b962a015c4d88b170932284c2ad87fb222202ac035828904ea47dc57e819907021b2c1a65239962a015c4d88b170932284c2ad87fb2222102c035816b0355487e90f8772a4672c3c2a49205142548ae58a805713622c5c24c84dd1632156c3fd87f3042648ac589851721f60e9c67486a303c2113437a92010da148ae26e921ca44b143c1df850707921514588841308a6487e07387cea43b2c5402b89b1162e1264912520982d6441a8ffd2050815137602b8b15136202ac2fd84dd0e32436c5898561091e120c5878b110c5e105c0f28448a1b7078c8d645619426151c39385570dce1fe4814904c89bb148c05585fb14262c5402b821313622c5c24c8561161e15242ab87f70ff2)) (q (ReplayFast.packedGroup 6 0x2c4c587854b0d521f8a055c06f00ae26c450988d911ba2c5411480ab0a06145c586849505ee07240e68a7d0e221c1421792030a92470437e42f780ae26c45098b15045202ac28b8b0d092a237446c800300de140c03984d50e221c1490186450dfa436433880110012028c65640ab8c2608a45098b1500de000c46c88dd01560bdc0e481cd039e29f4388842f0a922c3c31786fd2406334438286cb15fa0d7484c40ab80ae26c40558471092a123c2418b0d161e2c442fc83a721450bde509805713620bdc58680730452135458a806f0006236446e87110a8a13ac0b081ab22221fec2ab8549161e18bc65a44eb89aa151427681e9008e10fc8e742f780de02ac2fc8a130452015c58a800311b2237438882f702c2187c58785490aae1fec88881a5030e13aa30fc7110c5e12d487d92030d190bde26a8ce905ed184e114806f01561c642fb86b10a3217ee35f86e484532c541148b12885f060c2ab87f720ae45bc1b881ee8453015c4d8806f045211c4247904b161d08a685785470aae1fe43fd902909ca08a417ec6a9163108a603780ab0e3217dc3af41a3830603b43b081a480df2c5c03781a3161a284c02b89b100e6000c85391b11631068e001851d226d025e56884e480df2c5c3e280571362284c58a809703462c642ad87fb0fe64774888806f161a01cc309406f80ae26c45098b15162e1f1404b81a31632156c3fd91110fe61fdc82b800311b6235c1148b0f00de07240e68a7d03060bf2037c55b0ff61fcc88882290a2e13542a2841300de1a8c8c8816105ef3fbc0f483af239d01be2a4855b0ff644443f987f90f9243f445e8161072e46440d281ab1ff610bc35386a509f606040c2806f0196187c36a872b0baa1fb2114c517244d068e02b89b114261f148d686b102c2068c58680732486477488887ce8347284c05590fb04522c3c57e8549030e44542ab40979626487458a8a13162e1f142a385570fee415c04b81c9039a29f48d291e4812f284c02b89b105ee148c58680730a0a2c5458b87c50a8e155c3fd9111000642bc0d18183012e29f217bcb1500ae26c45098b170f8a151c2ab87fb222247743f987f9205217ec58680730ffe2c648268727215e13940d182f7030e174c88c8afc8bf72c5c58a87c50a8e155c3fc90290bf6487217ec2fd03da1d6e3ad8afc8bf7284c3e280ab209a17ec393870f0dcd2f5e02383b881f3032407c4a6ba27a2c423e2c4710006015c4d88499092e2c543e28b0c89bb444426e47e3897212b45878b1107320f0467384e08eb71b2c3ad47d3897e1f1628e85668ac306641bd81f88abf47741f442f787d60fa426f904883c3012c0f44097870207e2001ca130ac22c3402b89b100e6025c001847103c22c542568205162229f41e080ed0306478c26e41e1800611c42ad82f703c22c6402b8553042648042af8b131426158458689b100e6000c23887fb0fe6477488881ab02c21ed4368455f942615845868057136201cc04b800308e2157c58a84b9095a08145878b1114fa0e641e080ed03060f948ee84dc8abf07842af8b1883c3417404b800308e229ac58a84b903c2152c58747bb82c206aa3dac6a309e20e5c663455f9426449400141e1812e02ac2fb84d31426158458682f7000611c402b89b10abe12b410281e1162229f435c854f078203b40c187d28ac30bdc04b800308e2015c50984bf095212d458a821316222c3c0e684150a92155c3fb87fb22a24624888856116321ed458987bb02c2069427c818708a62bf40738fba8f77145c46c88dd21fa480c8e2870915fa0dc40c391388f6b15843da8b188ac3025c00184bf162a0bdc2b047b5812e000c25f8b15224a284a17bc711012d03ae365837f0e1903a607381fe816b048409380eb01d20bdc395878a812f025c10280b51626284c3da8b190f762c3c00180970abe158c2388057136229f40c181cb065a2c442538b0d00e62f5c3ab905703de0de457e87998ca60d9e3658704865b060c20a80ed03da1d9c3b487f322221f540d2845302c213dc8a690fc816b025c10287bb161e152c50987b51632000c04b8b1708e2015c4d887e314fa025c00185630f761f1402b81cb1426060c2a886b9161e152c2698471136202ac12688db11ae105407681ed0eca1d9c3b4873f22221e6427e87d5078a0f1c22a86350d961c2457e837123ee0cb419581a500de08ec0ab83670eee1c9406580b48f8b025c10287bb161e152c50987b51632000c04b8563162e11c402b89b114fa060c3e287e39622129c58680730732176c3548c5a8f8b2c3c20a80ed24491ed604b82050f891d7e88887e30f6a1d7c27241e18156284c90a86ed030e07823e2d05d14fa1eec58780970a96466458683990d7e284c02b89b100e629f40c180030abe158c23892150ba60fac3e285cd17ad46663dd8b0f0a96284c0c18003012e157c2b180ab0bf61afc90a47bb8006025c58b847100ae26c450984b309422c3458880730782466458c85db0f75466604b82050006025c2598b0d09422c441e08a1300ae26c4039855f08e229f40c180ed09ba44448cc47bb87d21eec82b91892456081453e522b830648a6076883aa44b1c1c38283710c6a07cc22a92198faa1da290aca130dca1a8c855c16b2155025e02b8003012e133c50989b1161a01cc90c409794262c540018471244a) (ReplayFast.packedGroup 6 0x2f426784170a8a0724321868d81ce097a321c1ed03e206241b8814315f918fe073811521ae11ba05eccd5017a284c588461380060d4489a84a98d762bf21f7c9b1162a01bc5868b1709262c4c2a385570ffa208c40187550ff6477445d83e780ea08b212fc65308dd08b62ef82f307d60fa4092866b07320efc1e080e70c6a2c3c588841708dd04862938357038502f61e08c5a812b1aec884406f80de2c5458985470006236446e822d00d6025404d809f011626c405e812116320f9c0b090b70d52139481487f904be18bc25a80dd20dd0f9e46c88dd205e26c400181e907ce2c3c072848f016e12a42a38a7d0396155c3fb87110ec50f9e46c88dd205e07a458c80030a4a0374011818b02be07041ad832f23060fba090c003012a022c04d812103660f9a090c5f500061c6487688dd11b2149481781e90242039400c831122fd12a60c6903a824317d438c90ed205e18bc25a80dd0d1a008c0c5815f0c8618fc189909d0d3e433205ec003012a026c4d8806b0a8e08040db8a7d07ce2c641f78b0f091e155c3fb87f91006415c8c490290eaa1c9c25480bd0d5213847dc8d9315921bec7db40bd936203240728121017a02dc3b943ef94fa26c431784b522060fbc2418a6a87df151c2ab87f9100640a43aa812101921f8c22643e791b223742fa871921921b9a12fcff5161d08b658985470006236446e825f0bf208b40b083e7161e0fbc309847119ce14941ab8719215a14440e2461391ba2364001825f0bf22c4c11683e7161e14943ff840f16320f2458884750c250fbe00185250a8e08041058a7d1362123c2ab87f70ff24624814872707f6138a1f3c62f096a20a2116c0030a4a08b40df88250a1e06344d8840f14fa12d43e7422d800614942a388d911ba08041058a7d136208b458784b52206103c1e48b110906155c3e583cb8faa1ff212fc0031626151c45d83ef07ce1f840b0817520c2097c23883cb19cf402458c43cb88e2000c0b085250a8e236446e85f5079610341cb80d0996b13e422943cb82ea143428383cd0796433485b902f20a2427212fc1610006149458985470ffe2c6435484e5205220b4911825e907b11d4916425f961e000c292840f08160f2466e8b1108ea33ac77d825f1fb51ffe2fa840f0816143466e90cc8fc32c4c2a383ef07ce2c3c0018525037e063453e87e1098608b44d843e79626000c46c88dd0c5e12d43ff81611052174c2fa8b190d520f9c272482982de102c41483a9107a037485b47ff896a1f8629281bf0a1e103c2fa919487df000c5898201041629f44d883ef0f9f2c3c116c48f0a8e155c3fb918920ae08b4254c4a9162210540768cb508a508b624785470aae1fdc8c487270ff2000c2928409045a0e5c3e2d20516311dce076906c87df000c10589b1162612d41168003041626c41008a7d2206466c58c84b50c5e000c29285470aae1fdc3fc918920521ffc001852511b22374287850d077e141c1e483cb1622114c209844507de1f2a116c0030a4a151c2fa822d081e155c1e491f08e4f0f248d7877287f70e5c206422d800614942fa840f081614341cb87e080df2c5c0018525162a2c4c2a3806f136212641fd87271632155c30987f70ff6415c3f98761037e027c11688ba8ec3000c0c8818d15fa29f43afc3790eb7072c8c54727962a1c9c001852505ed1c9e0378727102e29f2393cb17136212642a385570fee415c3af4403831e41021fdcb15162e2c4c03789b10932151c00182010aae29f440187fd0eaa208c3e28b190e4e2c3c3ad84cd0ec201ac04f83fb080622ec18382f30bba3e04093842d0cd91d861e48b15162e01bc4d884991632151c2ab87fb0fe61fe40018525240a0e5c20685d323f91d6e5898727162a2c5c58c806f136212642a3855710061d543fd87f30ff240a43e487f72312000c3b0809f117617748e3875b234d1d865878b13162e01bc4d88499000614942a3867d0ec21dcc3ff4727962a2c5c03789b10932151c2ab88030eaa1fdc8c490570006440c67387270f9d339e24f8b1118b632d627c81cb03d9316e22b883b239a062457e47cf962a01bc4d88b1709322c642a385570ff61fcc3fc90290fee462482b87cf16220f24509c4170ca6119a3e7d1030006149446c88dd0f96174c3e787ff88121f8e1cb90d48f9f0efc8db883a8f97102c20783ab077e141c1e6902f22ce114a3e2cb15162e01bc4d884990a8e155c3fb90570006080453e85250ebe0bda3b0c0030a4a039c076810f16220f24234840908260e5c7fd42f791b2237438786bf05ee10bc382475f9362440c39545398a7207b2395cad506e2072c0f84727813e469c45d471f86e202ae31a870c80df2c5c00185250a8e082c04d80ab00de2c642ab87f722a2184c0df820702fe064453e8afd0c3f0de489c461382c2441a217c6510c9a4272037c06f00062c5c05585250a8e155c3fb87f920ae40a4217816109ca1a8c17b442f8006082c04d81c715fa149446c88dd037e081c0bf8511031e29f48328379039607d43878ad501ce1c1415f814885ef1c3c35f86fd0dca1c142d582298c2218ca037c00311b2237403740ab8006082c46c88dd0902468c2468b11161e03f407b90b70f9501be25b871e80af1c448e440038006015c4d88a1300de02ac85391810e3a2c6458685690ad601cc28a84710972)))) (q (q (q (ReplayFast.packedGroup 6 0x115241dc0ed03d9193e7c384df1c39192e327864b0b2520a687e88bd0dfa05e43ffc5b50771184e38287070c6a0dc430984568f8b0f44289443581da45921dac4e101b210d2037c54b204e03642704003876a000c8a5806e8e5b1fcc36a46138fb21db40f844a98e5a20d21dac06f041a000a12dccb503d908ce2dc83b480df000c03786130a3605dc87e86ad04662b5c57e8313213108ce03780030a3605dc87e86a309da0e5c3098829161a2c5446e88d90f8a08cc12d8b1906a212a457e882b10661aec1859151208a1c4490187050e1214442868371037e47ac195806b0d2d08ce001806f0c26146c58a88d911ba22ec0bb91ad09da43f458c9195072e1a8c035904f0ffe2c3411985e11362125482347ff80de000c28d861302ee46b48ca904f09aa236446e8ce90136022c81791cf03d108ce0bb851b010608ca3f0c62f0c560ee212dc6b104b5184e001806f0a36135458a81770402082c8d684ed21fa29f44d88b190b721a8c3f088bb10522c3424a855b0fee1fec82b87f323ba12a43ff8b0d072e000c03781770f8a146c0e1806b01260f941dc83bf07822c4425181cb0c2520a6037800302ee20a23f0cb1500de000c0bb91ad1632146c87e86a309da0e5c10589b110522c3424a85e10fc120a658a806f235a2c64001851b21fa1a8c3e288d911ba33a458785490e22480c87c87050ff61ae43f986d08fff143c8cb86d08f8b000c03781770f8912a6001835109521b423f1c3c908cd1f16001806f162e146c58a91ad09da43f458c83970d461f1458684930bb61f8639392428f9f02243e5c18f037d1f1658a8b1700de46b458c80030a3643f43518ce9161e12342a485570ff61fcc3b988bb013e1b4435d8afd06a2064481847738bba1b5a3b0d0fd09da1a8c1cb92448e4f1fcc8ee9244824302240c781208c87082c04d81bc8c4f18ac31345fb8a0614440df42fd808e0eda12dc52706ae0bf205ec3c1245902d629385f706ae1bb2037c0bd00de2c3458a8b130a8e000c05a816104b62c640688b0f0c86139481487f90aae11c424a847b136217ec58846438d522c4a068c547090e0e64068425b82c22c34589854704b61a8c35784e520521fe42ab847b090e2c44587862f0ec618b602583ba84b7000c293871911b223740b7817505fa0d5c0d983551176418457e83110616334c772807504b626c41818f6a8bf7105c0ba80e121ee112431683ba8be3038487b8417073b0eec2da844885fb1c642f8410783fe04140838022816b01bc5868b151626151c05a8b0f090e0e642ab87f92052138417e8b1300de2c3405a8b0f07322c542a384870aae1fe481484e10d4602f400185270e321afc3828ac70df902d605e806f161a2c5431780b508e2125423d89b11622105c0708448816b02f431785fb0caa01bc5868b151626151c00185570ff21fec81487f323ba1d8427084e5072e0e743b18b1107821dcc58c8727037a01ac32183e90bc222ec049808913622c442a3855710061d5446d88d911ae237481781e90192059c05a477391b22374346d0c90d191d8658980bd0d460bf4346c62f0e321bf2321c06f161a2c4c00180991176178432145fb817a19540378b0d162a2c4c2a388db11ae40043fb87f90ff6200c82b918920521fcc8ee87550d1a26c424a85fb16321d841cb839d07322c3c3178763162245cc1e086a909ca1dcc53e80ed02ce20ec22984fb08261b3c22583df019202d23b9c20100051d865898b150a8e01bc58680bd20021fe481487fb23ba1a344d884950bf6435458c45fb8006149c38c87610bf60e5c1cc8b0f0c5e1d8c58883c107d201ac03a88bb0bee0d5c09085110dd91d8e251901a8bf71c641f585fb00ea17dc45d47618e32236446e85d30bf60e64587862f0e57432437e45fb8006149c27086a30bf51c9e00186d70da2178435d88bb06a22bf2346c20b0005184e27c83c103da2c44073903c817b2c54589806f161a2c5c05e86131631090e12180688c87000c46c88dd00d6023c04183eb205e0e649058b0e8c27151c89787fb0fe61aa492043e786ae06be04c81bc817b02f458a806f161a2c5c58981af0c2626c40018b170a8e44bc3fc902902c2139435187fd1046200c3aa87fb23ba149c24983e711760d5c8d5461382c2184a0eac18d03aa181c85b46139626151c89787f92052138c1cc8b0f072e1ff441187f72312124c00190f701c22c441e083ef107e115c2ef80e7117602648c343ef8c6a0bde387822d8d7e1c120d7cb171626151c89787f720ae000c0d78a7d03630e048c141af8006428457e81cb1ff902f658a806f161a2c5c2498b130a8e155c3fc9029000602f40b081b1035e139435186a923562c6205ec003041626c41008a7d162a01bc5868b1709262c4c05e806b036e08b445d809305ee0edc58784d107323eba17bc003162a2c4c0378b0d162e01ac11688bb0126022424985470aae1fec8ee87f30fee462482b82f71632176c1f484f70d521b3a17bc49311b2237481782f71622105c1f7868d0e550fbe283854485ef0f040768c5a845b124c2a385570ffa208c40187550ff6477411640bd962a01bc5868b1709262c4c2a385570ff202f458783990f8a000c29382f6817b26c458a806f161a2c5c2498b130a8e155c3fd87f30fee462482b800307de1d840908b190c26070c27f85010a06) (ReplayFast.packedGroup 6 0xe4c2c1857b0a3a1304957c407081202742ff52ad896e4a52955c391072a038422552a9896e111a953c88d0bb621da902c5492409480e901896aa54b130c94a52a387220e4c292840ca5434a7c7a382a91e554a7e14d82a31ee5402e2928391072617e4805529d89ae0e4c945c6cb25154a6e2518b0c95fb11c457e8b0d25334a6423a8487127d4a664a4847b12792c361c883951619488e28d9222a52f0e5426b81cd0a894a561c8839301361494204529387220e54317844aa52335dc6cb829f1ac52bf61c8839315f94a0613d9280a51f072c58751f5893247d2946c52709ae0e4c361928b8322144a587cb0f03dd4a266f7831b1bcd4a1e403861e8f83247c1cc892a883f11f48da87c10cd903de07b841f08d113a638a822c895f12bc107856a86d713a41dd436986d614ec1b450c5a18a07c2942c24106951ebe10b87ae8cdf04e4337528384420a642c48022a50316c402283bca4ff4434800527d84ba0a9c45d527b8396479293bc5b124ed49e60f181c2a4ef0a0493ac03f077949b613a926ca4e710b458d52718b96092a937ca9f07322a62936c5cb00be092a935c44f202149a6029807aa4cf0b1c1a7526180aa498283dc0550479183e3b7908f20f50a563078294a4cb19742df85e4a4c70164930c5c30475497e05b810aa4bb1fdc535525b847649662f292578fe21df292ac5210ad1494e29386ec9f7f3bbc7df825d1eed41a62918527014d3fae01983a120d2034a015c02b1fd5445e2908211222d48fe0768483247e07c2926c3c108f6114a4a5c94d1296008a5d7d24d173611ec5d752519dda0c647cc4b95891a2e52927c47708fa2e625cac48109262e52926c475090e2e82925c5190d6222f23e9c20d0fa5492628783f7037d491e2d585b30dc9490e23d855689eb13cc27a86f1039614f291dc5db0e4d48e628d808f02f206fa919c1770a3613b487e85b923f207a490580db0772026c918c403037d010602085af07fe0ee2915c6150b6e18ca913c5dd0bb62bb2911c17709d944662ad91190ff948760708632a42b00f40534e839c76394c1298e82a40b123477d520392de176c4a14039806a00e40188d12a40347f49008945091a24f2900c493090e25428fec96b128611f44ab51f5961e1d7a8f8c4a10ac947ae1858f9ca0ab1ad482a88bca3c71fa43c98326a3c33b2c782829f1db947066a48f0505563b72719c31b1c6546c676f8d4b05563c1a30cc61b0c3246be0628544a3570a8c6fb51a784f241828d1c30b152d462e0e5861f06f2462a760cec123460a8c1508d8ca3473b8c1528d3a9d833cfc76082ad1ac13e6e7cd91a31ece0a6c77151a3853e0a8c7674f9b9e7e3ca41548ec09c3f3e6c70f831f1dc1466e8cd8d3b053635d28cdc2a1053a3b3a8cccd611e520a9c76051978b6e04428c5c7970f3e0da28c3c5150ad145fe31586b50df9457622a852d0aad438e28190e2a2b715242ab51558a9212342ab5113892a01cc2ad911323ed44f62e9909aa24b012402684eca20b16042fe409181220a34022815283f7480c0fd869299d31fcc88891048bd7124c2f59134868f145c87d8ce90d4605841a35119904619a21f5c5db00e606a48c683eaa20b44148bc5115872e0faa882d1e103490d1e35d8346a2070c4c34f87068823145c67440438086011c2764193810a03ec0a440f3832603ca0fdc6272461065e2d5828c81e703cc0c981fd03f6065c20850eb81ea03ec01150d79ffe064c0e68505032e07ec0f484ed016e011c01150d583a2073c0488085004542be0228fdaa15b12dc8ad4fad8e0e3eb438450a38af20c4a84dc5050a1e1032509ca13231542661e780fd08d141f61548ec4a0df161c35b5009813a4022836c0df23e91e6e1bc81890c3e072c3cd909b03e9064e0c98ffea0bb41f487c504d854e0ab470c504b8e76203a824c41508a9409e30f90270ebd33560c38cd48bb3065c2ec504781fe07ea820c30b06f2455430f44a989521b5281ec6350e0915b628e84c10ad940c625d856a95a32b44270461f8312187a816c5870c65409e84d879a876b152c1cc83b48f230b34386432589ca1e44192501b9b763e541538f0aa01317e4261840a9ffb01247fdc5bb21091b4e004801902f917362a3910487b31aa45af43d589a60f543ef87e920521fac2e6882d034e0f64369452b830643ac8f243d780960c321eac4d30a56139c1eb81a70eae17343f5883707a90f5e1eb83df0fd620ac3694ff589024822200c54b09c90fce20083f30a2517262e485c70a253fb68ae84e481b3152c21980d909c93f6e2db9084812f151c04b4fb9a22a3fda7dbc18703493ebe0ac817c9f031aa42a5809689c70e642714efb8da241e42ab4ceb8fe6444436a84fb0349339e34f8fec99ab060c54b4cd3895a15aa1a3c187068d1e463f38790996b12e42b54c5b8a3a15a258cc4990aad20c64188386962f027c1a8819120592c5625b80e102992c4e46b90f896230ebc0bd8fee8ec718bc3b14b0fa18a29aa586c62f08892bf629185f5080d2b5e00480a2800b1ee40024ac980e20492337c05f0cdd2b1e1ca854487ab0f543694a7d872e111a535c5470aad284e8629000936314440ff48dd80e6176c7da48db86f2072c3fb9057231517ce2ee88ba8bdf17bc2f9859291b318442c948d7a0f245e23f6c7ed042a0e8229cc0ed0a72)) (q (ReplayFast.packedGroup 6 0x2361e6808d08194c8602d80a09077060c41d4343a4a238921a0c3430682144a985c61b0a894b862d985b509e14b5e0ca902f01b607a2914c06b02a147ce23a915aa22702ec07250d7a02a49ea82ec5bb07792c4e83593208faf41ac1dc84f08f770f0498647b58bc2152c97047278a921f5a303c19523e50f9614d8e4c840f05ac354840081a31c9c0688933171e24dc103816102ee07545c5932513ad081e2a48201230606340e684250d9a081c2ab87fb0fe60dfc5a486bb25c6455c96b8b8a840f121c2478b73040e275a083c1d5040d03463938933171e24dc51e8549020e2dcc24385570fee45441f28b49030e444c4eb82030f6a05840688b8b02f6181c07947b58e4e28f45c7810716e60f945a4911313ae080c2a484870aae061c35d87f722a224dc4998ad11716435c303c37122710f962a48b73090e155c3fd911119ae275c03987bb16e615242438cd713ae01cc1f28b8b0aae1fec88891dd0fe615543da90ce87cb152424385570ff647741cc83e509f21552083c727171e28f449b89330d9a041c5a486bb1626058482e89d70406181c1ae92cd17164c0406d879500061c8c831830b1b0e3b8406382a11e792c4e35d8549259a2e2c83586a31625041e3938b8f147a48a49888b8b162205cc39381cd033224dc499837f020d4afe23a8b84a453152421290f926221fec5c587f320d61a8c36886b906fe4afc38647d78d521f5a82ec1871f71235e87c87fb0fe644448c84727971e4c2c46b905d0e4e1a8c9958b8f2616235c82e86a90e4f15245b984870aae1fec0c884250fae2e2c3939222a0bb4c2c5c78aa111ae06442a486cd0a4a417426a817721e24ca435189d7091e43e43fb87fb20ae46243f986d10d7213ec27b91f324522e1282ecb8b0d524c2c5c78aa111ae152436690f90fee1fe43fd905720521fcc20081610da213ec27b905d2653082c58b9192a0bb1b2c5c789d7091e072c0f7930d06e21bbc5c248d7969241745b988d70d464ca4995d15317154ca65a4905d25be2dca46bc54911ad4176292905d0d4643c43548b8aa0bb1aec82e47278a3605dc0d08397209e1c9c0e185e106a22b9a46bc48711ae155a82ec54920b94c9e22c84cca6172e3c5508a3d262e1fdc3fd90570fe644449938b49262246745c5816126162dcc24393170fee462482b86cb24f60dc438686530c6a02f45c2530b954228f449b89330f2a145c87e86a30d5a1b4435c927b06e24c2a993caa1171e236c98b5325891e441a3ebc48707321f5c2ab5323879247cc07b8194a6434204278531f81164192979c0db0a4a458404d850f031e100c97392f3043e087409f828aa63b1a8c8a9531b900e44e298cc3cd25cd0eb628b83aca62f152487c5315a04e28ba989c1770342413c0df50418d524102988d2cd09f646f281ec6b9207946e60e5837523714c3e40282e911754c3620a80ed03da4864229530ba1a61c32984c2f105d622ea983c2e907194c168698704a607072c1ba9162a37b152c8de530182e605ec01152ff86ea060c80b927aa5fb072c97dc375258d4be6389870685bb191c1be82dca5ef0a642bb9084a5eb0e4c26b8512818f074405d80c703d2151426a86d2a5d3188433447bf89aa02e20b8c51b02e21efa96dc2bb056e1c320d0d2230a36068487844038a0a100a93ec27f07f2013a07dc0fb04924ba28f1cdbb0636363a8f0cef11ef23f0493e8d9ca007140c28886cb20053dd68f08f7505520a6c7ac4f759f220a8c79c4f6fa3c61002797cf2f05560a747a64f2f9f060a947974dd39ede374c2278f7482bf062c0af47658eca1d9c81487f325b5090e07d83cd0485426e2be858507ae426a8c9c5250136464c32152f3a56e149404d80df20ca15f42c2830d213717fc84d52f1a32e04442dd86fca5df345c68482a91a1d4bb6111821f0695463e280918ea5d73f1c71484df1f654ba61e68068a56f026c95b92a2a5cf103c20485af06194b5e28d92d6a5cb016c01d80a4a5c714940df81c1013e0d6a3dec4d30a961cfa040c7bd07c501fe03f8001010141062a592e28a67410429984a8a5c7176c970c39907870f0c36b4acf8d762b3c30f5239a44643c491c81a0a5bf1aec56852dd832202641a881c4a5b7138489ec6d7072e44f20a1c37d0d9606441a88142a5b3225444b80228117063c04581bea5af488c0bb90f10b7207a402183b895a3152c1cc86a915a14b5637b90f0a5a715a428190dea0df15dc83752d18e0e3eb42819054a59f0bac1c252cd82d63e02236c1030ca611b2965c2e90709138e2a584e2940f17742ed8a06812317e4048503585d6188437c8f7a812302742619009051a024481a419385fe064a919c20b2465462e185918aa083072c82041d5840607525d7cb95175d493e240924e9dd3151c77452498a0249221b5c5b906d519be137866ea34f00fc8d352c98a2a13b292ac20d24a91e5628b87948c0f080c30352c78ed607c2962d12f09261ff4411866ca5871b148638708a0bf135482f52c188f60f0422852bf833207340ff92bd89aa4aee2a284638186118a1e8c20f2085018603083f107a11f1e20a87c6a573135c1c985270d7e144a823c203039a411a957c3910726160c2bd8517255d4ade2c1857b0c064a942ff52b581321802959c391072a038425e8446a3cf0e441ca91e6a563145445e44c18722) (ReplayFast.packedGroup 6 0x1e5c3548f810d762d3c3da8ada95db3ea45688cdd02c2462c2a586a909ca1fa481487ad105a1b5c3548aed0f6a4d2c59082e30709462e7d48ad1034633740bb86cb26f53ea65688425034633740bb8175076e058410593770f2e3e0435d93050e223ea4753479796be2ccc0c4837722720c2c8c5879722a21e3c3d1832105360e129bbc143034533760d1820b15a21094366900319ba4ddc9b7937b0d522bb43da8b2105c64dd43d387f30ee6015c5d34aed95da410402b8af8a6f72e8c5998af5044e178417193750f4e1ea43f988230dae1a8c9bc8bc5091219b29bcc7110e0a4bc476f86730df94dde1ba92d523aa4c1435d818926db4c6c8ab5305969e41045b252d586ea2ccc5af8189227245443d192cf23aa2f1266ed22303420e4400692d495a3068c1058ad1260a05dc5c4854b02c21aa42729029105a026c2128f810dae1aec2e98b47162e2b942ee8b8f07af130c388840b07ae337431586fca60b026c292892f125a082c04581bf20ca05fc0c881e9168e40bc35d8379162244e45c4915126d92b460d18b71084a2b440b0817702ea2e241db8f810a961aa41cc90410d760f0c5c78b470bc21c4457283511f652b461058b71125e24b4366900325aa2e242a586a907322b441e186bb0bc22d1c9b78ae4a5ab146c87892d520aa1ab4982537586ea0e129b9c3c909564b9a9b8c2e31355209610591930bf220929b7c351035d4dae8179232a6d3146c9b0d36721e1068e0d1936926c20cb49b5536d9056455a9b5d02726ca1aa48d08a2aa6d3145489b921f0d464d949b0521f8a2a487a9b3c6a326cb0dd40e5838713424b343d353638bb60bd48dc5361865a4684997d0271445491617592e888bb1244067845d265d129e28e84a70ac9485e0f99219242d1976365837d0cb91f0e3e183e28fcb13843f29029208a20b4922535f94e21b429aec2f507194b363f990cea42f11e422944358916105421a45a78726169a3e6c2eb07191e26245812688bb048c3aa87cc87d746841ae432d95a60cb21a0c6f7243d0cb61969311204e46845a2432d8f121c4c86e832d259a0d04253902723422d0a1a0c71321ba11c428a905509aa060c90b845d07d6246c48b902706822cfa22ec7130a2a415486e84d5109e214481389c106831b2c97c870508ba192c1a086ad0d414b369669181094e2e12966d2cd0ef2485a196c71321ba11c428a878903960cb49a9d0272342270290bc18313a22db48138073242e2d0a966c18313ae2dcc81380731692485e0d486cb0eae4be482b92168f131c4c1e8820f207e12bc87791870ad6140c23887050c6a4d749a98789259a41045b6478996de2e042ed84150f114d765c592cd17094d6e1428362a6b31d0c39b53578f4e0e2a8e5c6cb23954386365837d21c14d460768c9a8cbb1c5c87044518cba1142997c491019e18842194cd3a0b2048a3bcc7170c8a12b466987790ac932fe120830105b90fae1f58cbf072e1a8c9584cbf80e6176c0d48cbf0dad4af62d585fca0930bc42ee91b8a06b1ebc02a87749f530e5c1cc9009169d3e9e07681ed2432412274dc6b521f929661c388218d761e8c3d391510fe644441959179063a06920d1c1a3265e068c56983f9a04e2d1a1e6d1d50e22189c37e42d784820bfc16b41a38396068c1e68ad307f2261c1c387a320ae1b2c1be81f10e1a03b43298a5887f30f3456981a30d9a015c1fc8a5f0d521b2c1be88210e0e0d8c37b8faa87f30f34569805714ca068c21286cd0d960df4383870d0ca6296423b882106c628347d385dd098e1bdc7d4851707f222f2410ca650d960df438382ff206a28721e6c1a303d6109451d86cb06fa475438680d10c6a194c3288b8308ee4b345c492bd079a084c2668e9a879b0df41e68820a57b1b341b18ae51f4e17742638fa90f2a17fa410c6cb23aa03441be870d0ca62e0c23b84150c9a18d495e8820a69f027420743cd8d961c348b7935083470dc4365870d0ca618d48b7934d06ea03445c1841508ee4b349a783cd02c2068c4ea882126a310940f182ff09aa4d421e6d34d06e21b2c38686350ca60dd45c1916f01a211dc966934f082a0f34410cae50bba4d4c3c4c6650f12208427b872ca6a7188400152cd882a4b34354816b09ee100422887bb8faa1f921e6c37122de0dd406886cb0e1a194c5c18477125e24b40e5864d269a060c0f58425257a084c4ea83cd0f762dc295ec24101a218d421282ff257a4d4a9aac6ad21a513ce20a91890a7a13cc91652bd89aa076c30c92bca6a711dc20a892f125a10941e68b710006176c1e086210f114d460ee81e70a8a4aec0a4814f013a1164263534f86ea2e229a6c37514754d2e2f0837516e128365728ad314190f36588934b03a240bc0cac19507994d2e588851709aa07a42a280b90c0e108a9a4d05703dd426e0ba909b08064d2495145cf8b9e092a9a4c57b0b0617fa2c2c57d0b0a17f29a3c57b0b0617f29a2c0f5216d4d0e2be85850bfd1b1e1a683450d8e0c5a505ca0b00ea26129a0c6710e094cfe2a583990bc21aa41e1466d8c4219b299ed05724f54cee0248fdaa673056418b53378afa162c31953358c420bb40678d7ea667060c0d343cd879a417a816c57920594cc630a8298a57b0b6495e82d6a65f409c51647d78dea4b843eb532d8bba2baa995c04902f94c9628185050691))) (q (q (ReplayFast.packedGroup 6 0x12f48858543089a16e4316920a8d270c0c38886470c5e12f4349478b8a3605dc91c920b0a86450a1f2c0910d9a0be41f2902726ca1a8c354915316990f961f283750d9a0df40a1857526ca3a7435186a922a626aa1f2d3650d461aa48a98ba485f3067c08686550606015c8b787110c8e475474c8e7d1d6e400c1ad81b3049a32cc03f87350e76423c3c5926105f2396c161826707ca39aa048cad30122410c2a991b9018629028dcc71320613efe1ae8e989d2b44dc28192f8941b0a14207487584aa49821ffd30905c62be2048c09110ea1b340618ad3269a294425b80e10cbe28341b18e8b05e22994181862f215a113411783ff23c21bdc7df42f185e217745384e8b8d461aa487d8a5e8cbf027417f90ac812321d456980910d9a4dac073908b0ab611c432f8363013a48ba32fc3751d323a2c1be8703262a3a5432f865b23714dae1ba81cb03e2415c3d18ba281231b3404852e98bba0bc4335446d879211b207dc19b01f5281e35692168be74d5483540918e223a641ae83630d960c1404883370e0d0d8691482e105fe1b342468e8f06c2472c31a92e90be619aa43ad36d26d62b4c524887510ee4d940e5837517461aa44d087a30f4e1eac4178a4509f6415c3f990f50a92135436a81f10ab6290450380e708e212040708a430296105c86a8544a6d74dac9b6cad3148d4dae569936517461a8c41785490e22442c52053638e22442a914c18324511f660c89312834f069c8c691b48edb1f643b681eca6c30a241428152a6bf030c5be534f8d7612a29a5c50d0a0617e49a7533f944628f435d85ea973b176c2f08ae694fb29f4249847b177929f65d2848117391f9e87a87e70aae13842388a7ca65b2b8c3b98b8aa6370c0c0a9530fa1d60522982c61d25220a941558f2aa5f7150c81783b3088d405e0c1901703d94bce3af8b3ea5bf03d40a4439d873a111a17ec44105f94b561bb91638312458a16ec24105b9334e66981f0a45307b40d480e724514ade1d884f0a09f124c85d49ad82c233aa402c805261e4c244d647bb81da4bf21d7c2f501da4bea027c3990f7602f2021c3af209e010c892804e817b11cc05e5217a1a6472a906c5e10dad462e1d39222a2f7150c90647cba466146c0bb922303a2073c1d9802322b21f2a8b8c47d0cd5021e1d385170b4e021c2044a7194e21b5a8abc3a7082244e64008194a22b0bd4878c0ed258d10fe0bb9223087e07a284dc27d04550656588819526011ce6335873908ad3ea614285749f031dcc1788837a2e220da7b7cf6f090a125c5214f6f92fe11f44c14cdd89f61cb2265c65309952eee178838c97470dd41c34b4f85de0e2a56dc35b22c12b4635d91569357176c99643f987820fe23ddc7bb104910d61cc88248347454430f40c38186068c1ecc71324a90f5e57a814316bd030e0d184350d46454c1ec89ab1746030c1eb9363178a257c4ae83cc904b152c27043d9904a030c1eb81a3086a0f640c486a322a61aa44af895d26060bd41e68bc487b31a8c8a983d894071aec9af4825834610d4351915314061aa44124a03834610d4351915301860f5c17789ab25fa46e407380ed0bba2eec3cb8a03178926ae354843487f70dd41fd482582862bd23cbc6470ca62f023b2c6a926c910d69b283d687f74c0c27d935e87f303b420a921687af068c1eb852507f20fec5678b4687f7068c0a186cb03460f5c29283f901862b9421a83fa88a3473433544358dee47221fdc10d0006089c172937901a20c1c3108f950df23e421fcc6a30d5243c45c443d781862dc424583d71712152c1cc86a90fca13842ed87df171e45448c487110c3e10d45a38b830d9648da1ebcb710186068c212851b21e21a8c1fd8ae507ae0fe21fdc48b00ea17843da86d7171220cc911904522290f5e28d81770342413c1eb40c381860fec4f386a926ca27521fdc1a307f6030c22889d48a1f0c2c18984778dee3e72228c52526c10fee06189d50346277c1fd89ab26d24cfc4f343fb8186277c4ea81a3084a0fec4f3814325be27221fdc51b02ee43c40d086a3209e0f5c4e486bb06ee062498d86d087af06441a881c284bb149410581771622022c57640c383462b6c04d852515a2082c21286cd07f6464c95b816102ee05d412e835b22c2142c287851125ce130c84d92f303a215141ba92d50186152c354814909ca0b848ef87e884bb068c3668adb04160fec8c9817702c22b4404d842508a2152c35484e5205220b436b85d307ae152c27287e90f5a0dd47b7838504ba4c2457c44518d96068c2128adb01361b3410583fb232605dc292817526e605845688bbb15ea2ccc171822726ea1e943d4878f10460c9c3519379178a177423b866c87f72b440d18adb013614941058425162e2d3c1fd816102ea4dcc3b2854b0d523e0427286b909ee1aec3ef87e920522d6c8c487ad105a1b5c20a837523aa2d9423b845107091d961058b170f2d0fee0d18ad115b6082c58b8b4f0136149436681bf0bf6209496a837502fe152c354876507f61aec9b643fb8a4a082c04d81bf02fe2c5c1ba918f0116190c484890b160e2d9483281cb259e07a40fa87a5205e039c814814b09c249f41fd4b4f8a4a082c3668177162220e4045882502fe0dd4576890911d625a489c917b259d2bb6911839126d52b6e0d18cdd02ee05845688fa915da) (ReplayFast.packedGroup 6 0x1ac90581c923d207b20b6c19b01c201840b68b6f0bb6124c75493611d1d066e2a3816b0d52235a0b6c06101c205b42ad8ead0ff61be4888844922f646720b6c4930902246c48b8b6d15e2105c84c40cd80c203342a987130186461c5bc8acf01ef46845a040cd80c2154446880f710e221b451a8549091a456c3fb87f90ff61ff48a891890f9240a43f98823033628cc04e82f91472441c354816702da20948bc8397073e288c00181cb0c4204b42e985d5081612ac51b84150f7a10cc37986f10192033417f8453078e0e6a17cc09d10de21cc28b861f14461b2c17f837d25a205e40ca91fe8337018446880f7146a12348ad87fd10461fdc8a885db0c3e288c001848d0c4204b68e6866481fb473405e40f780c2234407e809d01ee066c23884ab0ab61fe43e487f720ae060c030900f000605ac5bc8b810a9218840e58415025a10ca0cdc061201e05ac5bc848d05f103de07b84710ab61fec88887f30f2a2c4428b81830caa01843668ce9233a05848358fef0006421435186ad07220fb436886b920be0d840cd891d266e188437b8eb486c305841ae8b4106263a6431087d724a1066e0cd92d681ef018407b8223043a24742a4848d1d02390c18c831b11ad03de3668655255e2c4428b84d500c20d84246848116ee409c1e48b4101ee1b2c30343618a2e156c75687fb2222483c8ce40fd80c2234407e8061010a156c3fe88230ff61fcc3fb9057000648245bc8b6f0c42176c89a927b0cca1ae438f42f98ab61ff441187fb22221fdc82b806116f2072c1b040fd80c22344042855b0fee415c3fd865505f2131c07e8eac85f34444042919d02c242ec979927b0d961bba07ed111010a46740b090bb00062dac31086f91d550216249848d16d501a660680610f9e0be404280690d2628f2042c693171d01a632f80610b9a02142ad87f70ff6415c888806912660c1425e81cb245101a60c191e101fa409c0e5927b233a2d240f6837102c21b2c07387070dee01a207ec3050e222bca042c0fd010917363168b8b0d5205ac2e640fd922e24cc23d871122462482042c47123c2038456d8af108f602140a9814b060a03f45c251e1a56624da578c4d501c24bec9058af10a892b6e5b9891b060a1c4456d51b780ae472c5b98653221711ec5c242f980c20be406845858e22121c8ad87f722a246248918a370c3e02f4511863506cd0a3e2c2828e81a303445be50938e22448a336c2e70cd9403e8ce91110ff6442c8008b789fa301845c78ae511a212f431780e12286113430d8003045e089c69e8eed054a3b0a606c0610d9a0d8c0018c0d1d321bdc37c8e971d263f446f881e703ba34942a282a50c3639827e8c31d063e39fc71e8cdda0c20444538c00b0af20c5a468c0c316f520c6830822f02f613c23e7c0610aa63f44389903126bd1e361cc894e86d7488427e40918f1a4af480786fc80c30184468836b0122424c06187cf222e43523e7c0c312d625a45db87cb0eca2f12030c09110622344030836b012229c404c90d5229e1f3c0e58375070e4d943d586a921ea2d842ad835119560f8466e47cf8a3605dc91192dd0f9e0ecc4868aeca1ab4d9435186a922a62eca538c091090e1efa122c6a905d629c2034d20b09e243f40e881cf21aa0ecc280850500460914034510ba62e030a57ccceb0f4d23461b5809111a2030c5698af92127072c1ba85db19b9410e1568e7699671aa440a48d1812232cc468931510630dd42f584fb106123468e5865306ea072c82185db09262342821ca5b174611ec75bc7ab1d4f43d42ad4cb383060dd44184af994ca46e45294af78926156a579c4bd15b707ec885472d8b7a0eea1b5c36b00c20be47e8809107a61c4474c835123aa140c288869301864c4c56d436b85f2018404c809107a61b343888cb323aa1ae4801872d1d4e012c1b587e10df91cb61ee83df0ab61cb43fd4af188364c02507c04525ed233e3d0877c85f31b343888e9900ae0d72030c061141e0be404883d3119e452c57c922703960dd466e48d19d3a156a467c7bf0926121c46788d115e61f2c3b28af68f7f422c2ad406180c21b343df462ba126156a030c2f9141e024436687110d96448c38286410c563ac40c883751fa23a640308ead097a0e1c3d590f50ab6030c578406198360f841ed8cb31d4e06ec03085128c570f4c3154e9d8fee1fec82b87f3236e07ba66ec387134233743d34e3f80924182315c7110c55283e04885e107a61b3471f85751d22283c1ad46ef86e21bba71fc7111d6218ae3c686030c5616b437e42f98d9a0d8c0488e990e220be2507c37506fa3a722f8c4a50be10be61e986cd0aea0d8c74885db0bc22b4c507409185f2452c04847bf8e22451a021c09b02e2010c0bc80228487026c12141798f7e4b7a021c52502f2010a5afc2271c892d56111821f069d090e0c7824288a705240a980e708e2114a57ac5dd0cd52b6e5d88b55159f1aa456749ab89864754288934b15b50f9616091ca85f326ac06186cd01220f9417c8af5204e4d945aa890912161aa43e58b5e95eb1b349948b1702ee4d943548bc520922bd24d5c3e501221b349b48375039626ac8a7936517462684354882f02fe15248b08b530cbe0d6a4d5c6cd06ea072c9948b1706fa05d49b28ba30f4620bc3ce852f20c20db418d8e3e8c5b038438891430c5e)) (q (ReplayFast.packedGroup 6 0x10c88b8171051e2e2435484d3012a0efc5c785db15ca07ec3b98b47105a20cc0c8878f0efe000c365822705ce0c8c1318309046a0df41a7428f80860184034911702e224b449787ca82e314cc0b08171051e0d841df8095008601a403080e102ea05bc20184e7220e249c0c9453386c201a40d78171051e0efc04a804300c2038490585430806181c2ed8533094a054c22482850df23f72299c5db0aa2190c5a28b8103121aec1e085328c87151c35487e7106a4902303c06116922b3c5c5440388e2124c0a580e7080505c6147804300d201840b885d5a446454c070839107620ecc66880030f96421437d822111ee0c2c760428f86c201a49b781610d9a0efc04a83d306a20a3c96e851b00860184070817502de17c425484e7032510ce8838b8a86c30efc04a83d3008601a403086cd0aea2e741b0835b037a10cc0ba800320c217c42548607044e3baa254c493221510ce366843286c301a41b0806100d202541df84a908e2181c02184a5173a038400185d502ea17ec90585430c860524170862d17162e041e0837d23961c1c31a86f90cd6112c41383970f85190e073862d17162e0417383c1239a1ce2316c6a914d641e4906460795ce2b8c3548a6b0ff61fcc92045d580c202541df8b9d07a61b342ba800320c22d7a2e6c6cd0afa163c49386b70d52089c77f44e7a20e24aa254c061012a0efc5ce83d30d9a15d47548493236d11a61e59242877f010c25e931b073f038402141fb812a176c35d818900d2010c88b80610aa212a41df83c11706129420b913b08d20b046ed419385fe4c3a07dc5db258903d65c58b810bb60f041f18397239a20fa04ac0690086445c030809501f603d45a38acf171103d607d804303f612dc03492ad0136064c04a80610d9a42b4070814b073e05840ba865f01e9100e3cd8b4887db1e6c5a240f581361b341ad82f922c203d4201439f8a4a026c3219195231e283207dc1fb00d2010c88b8061073e24b407d439f80d207ec04d8525032206fc0b08b170086064c04a806105f203ee04d8525032206fc25b92ad01c2052c07d934485f3249c460839f126507ee04a806116de07ec5678b3e83f701840c98b73012a2dbc0348043222e2dc40fd816102ea441c2f8848116d907ee07086a9222e2dc42a3936f24162b742a187730fce20d20c9c2f90325068e2a181e88327010c316809580d2010c8c580690086018448d89170f95010e0348061008602548a58b7a812b030c021c06103f6064c0218b41012a2de2021c19303f6154c0218061090e15243938557168a068c3fb419383f6154c021806900c2064c5bc86a909ce483456f936f02c2441c249847b07d9139e2a3883521ea44bc92183ed96fa424c5bb43c78e1a18d405e86531701064e2a9804303f6018403487270652064c1e3814315c50f1e3938b8b0bb6152424385570ffa208c1f641fb80d201840fd84e716821aec94383c689cf15242a98043090e155c034806103f61fec2a986cd107205dc28891d5209e03421e3d14d22a507ee034851b0aa6010c1e987d880870184468806900c21b34021809901362dac2a481fb06b63a6438885cd078d090e1138ef083f70184034804301362dac2a48099122e020c047805715da0f1a021c06900c207ec5b582f90baa139c5a086bb008644245bc4043923a247c12182ff0085175603082f916fa01a4292891d0d9a2b7c8ca8161073e09745bc439f8a8e1aa47f6877285f301a436682f9162e26aa0fdc06900c207ec1cf84e70baa181c2a4806101a212342ab87f722a219940b0861f0cdb441c5a246658a9212342ab87f722a201a403086cd25c6187c3fd87f30ff240a45a286a9227a2092303cb3f16e62dbc35d86a924091756030806903f60e7c27385cd00d205dc034851b00c243f435180d1240a1aec47b825c8b9b2cfc5b986bb263a4812273cb1725ba4dbc5b9851b02c202148838b6e88670d6c0bb81bc873f07ec2a48061073e10cc1e3445397162bd4571443380c203442a4848d0aae1ff441186cd00d214948ca8161220e018457185dd07db19b400143c795ba2dcc5b780850d52155c83c8772873f01a41b0c6cd0a3605dc8ca4305891a4afa0fdc54900d2018436682f9060a015c4d5891b122e2cfc35d81fb159e2dba0fdc7110a3620a435181fb08e23bea17cc7110d9a015c8a3419380ae2d120bcc6b909f613dc35d81ef16820dc438686350ca620f45a1416d8d46481207ec6cb06e21c3432980fd146d0336388917f25861c1a063c1cb202d01a66068069019a46e403080cd02da28ec063865f1465031e07080610bb6124c0638a390a8e1aa48838a6b0fca05843fb87fd072e482c8a888230a86187c2258a230c3a04b2063c5db00c221bc439855102f2129451b83c1018e288c0c486bb0a65031e070819305fe1b2c1be82410e0e0e7c98080c701ea40e20bcc86f10e60be20b6c0cd0cbe060c03080cd01c215440b68b710bb6069c5a38179171205ac35483d50dae13dc415882d106a46248148cb909ca139c999852d072e01ac87b8b8305fe114a0bcc92d125e060c1b08471094a05e45c141a78c3e201c8e3417981c20bfc1be819325a20e7c0b09301034e01ac0bc439fa41640bc37b83b309e10d86496892f05f303840c98af082db060c070816d08e2156c3fb87fb20ae44448ce81a902c2) (q (ReplayFast.packedGroup 6 0xf4c2a984e10a720e5c318923b1715138637c84e08a7b078c31f8143173914e6225844d082e133a270c6fb18ea10e47f144bd9d9a3c1c1528d4a896b125423d89d085f719fc9a0425b8af6163435b4237892a124c4eb40ab80da082c3fe88230ff61fcc3fc90290fee038c05581e500ae096c0a186a913a62b8c11b8b8a84b7050c9968631072e151c26981cb0aa2000c18382fb0896104c20b853d08a2096c36b89d70bba268a228cb850ee62b8217dc6f90df6465c80d423785e612642ee8450825b18bc25a84448157454c91186ad0b720e441d38917242d01b63fe88230ff61fcc3fb918920ae038c2a981eb04260384365812d00da12f40e58237147a28e435485db092648ec367839709f613dc87b81ef146e0dc4055883e846f1b2c3fe88230ff647743fb918920ae49ec1b8870d03362e2c249865301e901b607181eb0aa6084c09680e10fee462426a869300da28f411b81d70a8a104c20b8a37239a4b0211bd04f0ff501b60e586cb021a1fec88887f30fee415c19484250306475c93d81ed06e21c348ce81a909ce058c0b4806d126a24c4573865305fe09045c280ef0e421c943a087850eee034c17d82371a9d04b60f58553042603840718539097a138407087fd10461fec3f987f9205228cc51e8a39096e1aa43b98631140a0e5c04e90f7089a102c51b861d0ba6120409644e18a72072c07181eb0aa6084c07087fb222212f436587fd10461fdc82b818324f607b41b880e70e1a18d40cd8b8b16de06a425b902100d62e040a6848105c20bfc22944bd8ff240a425e862f26c6113435183970c62138229cc7fb2222038c36581eb0aa6084c070810d0fe6135429c864302c2075c2a283950836197c87d81950d464644437465fa33a28ca321c7fb22221fdc82b84250d9a10445198919122a2dcc0e5927b030607b41b8919d0352014c386816302d2194c5b680ef0e421cd43a0807b01a609342ee857506c6365229cc0e1097a18bc2268655074e14e231fd1dd0fe6146c3b04607882e11aa270c1cb0ff644443fb905709c228e22eac41721324bea29cc7fb22221fdc82b8b73146612f40e584e1830607b40738303029a01ac0d44361a2da2db2071d02703c6038c10583610c0e076429c84e10ba914e620884e115ee14e2303cb491446066c5a2841109ce2cfa2ead0010ab62bdc2388481169a11b45ac453995a62892270c8030f5a1fdc82b8375259e49ec50841d995a628ba071c0e303d6154c109836103b2272c4d787cd0f5643d48008af7138e462c4e141d981c60d840f1841903b212641e7d10d0ab5076620c838d0f5643d4800855b16c212542088b5081c727041b08b490932156c3fc902903d6154c10987fb0c7e0f3c5a285470d5213841cb87fd104623dc47c800305da072c071860703b1038e4e08b490932156c3fb87f90ff60f3c5a284d30a8e072c29c800305da038c2ea86f9089514e62a88413082e1cfc12d8b42879f488c8a98411072e1a8c91d8b3e81c727045a4800305da12642ad88030eaa23dc47c80c901ba038c29c83ce8c7f05840bb866c8c63151c27046078c3a18c4314866901f62b3431a8b3f0e1a10d41b8923f16850f3e09183cf01da008c5a184db22d917562a28509189e1c1c2e6c2bf0e090f3e5a489c100062d1424c82ed2002200c3fe87551046049c09180e701da2d0c20b83cf204218fc2ed8b3e88330bd41748b0887db12642418b5c86c30d849b3936286c3409c31788f911ee0d8407084bd2286113420c936323aa16e45664361938218bc21281e50e224d8c8ea83610a121b1436483ed242114ee17482ef117514e626a8c89244514de28b84068a6717e4203425b890603b48c490570a7614dc12d4247892a01cc12344e78bb62bdc24987fb135a42ea0ecc54303b2112a258c5e50742128e3d9880c893f03b422bc53909f2115a21ac417093e1f8a16cc79105b110ce0b58ee886c310cc8ea850d0d960d848138b4288672ddc322836704c50efe24185490aae1fdc82b9189077d0fb61ca841301da120c20c902711ee164c35a85b907da113453584b50fee2cfc8c4924c880714c42ab41fb876207ea1dfc415077703b412d439f8ed2415c3ea87f722b90d8620b84a322010be620b8808851f12c48804263a04e2d020fdc419159907062a484870382155c35487f7267a28e20e0c549090e155c3fb87f920ae40a421a927b1471068e519817196de05160c191bc808701a40b880610086025404780830132051488b81a303662b942f083d30d9a3f4400190610caa089c2ba8eea8347445c496892f03a505160e0806902e2020c0478095008601841cf81a303f602640b082f9173a0f4c36685750366020c04785f1000612a42738433216e106c1ce8145220e2b8c1738f7083f70f4c25e862f22822c34226841b077615f485b41a3873e070403481710132020c0478095008601840d18b9d07a61b342ba85f12416000c83084a903f640bc495862d118507ee2e688c08347068c8a041c180d205dc0308069008605c40fd80990d9a0d6c28d81c1031617520fdc06902e20264041808f012a01840c883d30d9a1e2c911915315da15d45ce822f0006230437b82271e0105c60348043222e01840b8828f171207ec5678b4683f707ec0308069008605c49b79117125a24bc070817502de064a0fdc06100d2) (ReplayFast.packedGroup 6 0x1f2481480f88e8b37c48318e7e8e7f06640848739839a07fa38fd0a909c51bce28d825d041619b491c46f186f6460a377d2bb0e091b3e71483191f391b1e6fe83191d111a9e34e831281f30e6427180f9086107d60e5818906f207d2349c20f230d19b610587ca8cd71c448e246698b361ebc1d086658f661dda32fc283036e0282322c4f907d1190e0c4928e89c306f40e281750a16063c270436b89060daa31fc0ef18ad13a632284e88c63147c2b245f38a4e1ba201cc0390be6342401b8d408be700bc0198e048bab380c18e8eee8b73392c6f384df1c810eee8c490570775169e753882688a31b2c38644038906114491e439f8906098c1cf87f7080508ee1028ffe843701246f68e6f063a39ec2dd80491bda055c10d804d1ce20114690803f19520094088824d04fe099c73a8e5107be166c2e080550476032e1c787770ef61ecc392873b0742032c03d45858016002414c8587062d15560138597085a14f61ef83a08a7318d402744f585ea443458c44f3830e296225ac37503964bfc8f280f520ae047c91e41f183960dd40f844a98e1e194c116446d83221b0c236449f8ca6472a236c35525d9118e1be8ad488af0dd41e3445385ea0e22201c40303e111468c49057093d02160769057231202141b8870b0c6a115a1e3c0850fee0d821e2c71325a50efe2a18462875304a4972408b8a4a022a1cdc0fb21b10dae24c849517410496176812486c3120c2ad430582ee46b2179c0ed0eda1152131c483010907be24a855a83db0b8c1c641c18d0a19ec22641a38d821bb20bcc9a900e62baa0b4c5b10e45058e7fd92b7210903be26d84d9062902168c4905701da07cc0f884f90e8901b6036808501a2082c077805708da43548e586530f7e126424089e081df03bc236914f138a43541ba90c081df453c84590f90a9223fc48093650d460f32068c08500da03448e5805708da194c5698a53149a0dd41c384811d6d0346042806d229e11b45698a26810b01b4042820b01de05a42a490f90ffa208c3fd87f302c6154c0a191cb00ae18d432980d1060a05e435484510ee6072c1df89a282f3274c57182f308a505a60b1855316f2400435487fb0fe6050c02b8adf0ee603420b1c19122a6146c35a86ad253a03f6365837d16aa485a077c06d04c6152487c87f720ae462407783a9039605e488440ef80da0214131854921f21fdc82b87fb0fe646248a986a3039605e4368408580da154c0f58213010a072c07e84a9204e152487c87f70ff6415c8c487f303461b2c0778a390d52442486784f703de0dc438686350ca620f451b40ef8a9243e43fd91110fe61fdc8c490570396154c2a881830336467402b81ed03522494494816302d2034402983b1239612345c08635082a48b427983c501de13dc27a86f30daa1b442cc839a83470ea40cd8a2281fb12a48138549034643e439381c10fee2d141b891890d960f1a042c06d010a1e5428b80fd06c221cc437837d06823eb21b0c06d010a03f436585170f2a07ac2a9821303060d8498b87f70ff6415c8c487f3222246740d4816100d641ac7f786a30d5a0e4436886d709ee174c903927b06e21c3431a883d1242434a1b0c06d010a03f43658517162213540f585530426247c48e83610ab611c402b80d109024c8c5bb4361923a247c3ca87fb222246740b085f3239503f699782630a9243e43fd91110fe61fdc8c49057233a05840e5906b02f24532042c1eb0aa6084c036836b010a28d451985850a9203440e590f90bb61fdc74e918901f9021603681eb0aa6084c1b586cb0aa2060c25a8549262e1fdc3fd9057231244448ce81a902c605a402b80d1010a139c48c8915039607b402991cb0c6a194c5b68361082a03bc27983c509ee13d437992050d4e0e6a25ac06d03d6154c109836b16d6139c02b80d086d71b341ae82630a9243e43fb905725e6121c1b58585267d0dae87c87fb0fe6154c2a8818309ce1554068871123aa318c35c836a895328d40cd8b7888db15241d9d08b21f10ec6255846c8757149494e43a98ebe2d121b0ca3316da479438f883c846f011488940e386ee0e2a036c1e306c2082c03680e30d9a1a4c8e5865306ea2b4c1d483870f5620bc87a8547046e156a1d4c37d0d961c1c37c92ab0dee076c8e5820b09aa0d0427885450c3214141d883b308362d5486986a1061e008c875824905ae0d8c363436186c2038c0f5855304260644365806d06fa472c3838b550ca6422c800855b08e2079437b86f922a611242268a7d0a7e0e5420d83a90a4a0eac86985130d420c3c2d3436180ae038a11bca570902298207dc4d7158d03d60c1930281570bd407d406d80da40042ad8237041603d431781e5015508de036855b08e24004071855303d6084c11b8361124e24ac5c58af709022dbc5c090f7082e42643f183ab075240bc896864a86c3156c23884d5096a0d8457b84a923c224cc87b841721320ecc270d02f0a8912d607086cb1d4643421b0c4d501c211c448d891716e612045b685d506c108de0f585530d26084a07ac0f5231608da055c471089a112420b84b501560e9c4e6848316d902ae05589d2846f274c24c8b8a81eb08dc4e6849916e502ae2418b8080db038c3fb87f90ff61ff48c4902923ba208c036820b015607940ed8057046e14f427091cb0ca61aa407a44e1846e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x420c7fd85791cf60c5c38547f99cda1fb618e8e7a8fcf1f9c15582a51cb91f9e733829d1ced1f8e6908d2d053e347a322c645227d1f660c3882089c73c7c051803b03d110be21784e28f971b0c29390ed206e1ba23e1c20b00c1185e29383570389180635f917c8b930dc484a45a7a1863fda2a6c201031a042481d44fd89aa46b4358924b0dfa012c34d87fe8863153441e903d09f910be3ef918901790b9617291ba87db1724300430581ce194c2d341fb885e0bda0ecc3050d7e2da40ec83d916ca07ec3e18a9483f706c40ecc3050a06076454a81fb040a44da0fdc3050a12076454a81cd0a8a28bc30b89cb0d7e2da435c890d121e2d940cd8b6103f61a8c35a86d1159a20d420e90f507da156a0fdcb65145e0c1435f8b691692185c4e5819b16c214240ec8a95039a15142098503121a243c45e90fd072e058421881fb16ad10c62a48ff7091e1ef43fc88030f921eb4218811b071907660ec8b488c2f0c142818617152a1f2c5b2820f226d1f2e18286bf16d21c0603680428c2f0c1435f8511040643941ae87011d310c165a48305139610643f143058f962da43ec8a2f0c2e2d941828a95039a2434487820303362d848fc838101e51f8e3f1861716ca1f645178b490f962da40cd8b6109aa0c1454a81cd22da0fb41e747e38c2e2d945a48b57221a3fda3ecc30503622a523e5c305152a1c3c86f43058c2e2d943ec87e316c20c14517870706e21f2c8d6816121fd1f2e5b4835d00da3a62182c3050f951f960b5852a8fc7185c5b290b916911f6630b8b650e1e1f2a30bc3d9145e0f1454a92f906e2185c5b0816b0faf072c2954617878a2a5438992f906e2185c382890d121e145490f905526a9185e1ec8a2f214e461c5b48cb316c1108e30b84228f9f44449ab47cd86e20e120eac0e1039a07540f447cb96d21f0e03687c30086272a0d0c66d04ba06823e1c7c316924d9435186a922a62d823e1ca2f096a2d2229ec59b0a791896847907520b615c431247bf840240ea16ec3810e190b6612082dd0c8e0b623ded1db21f11ee630d8615235d1ede0c493028f17226c061891e8aeb15d4142828703791e16174885a85cf201400182e715ce0bb44d142e785ca0b9c4eb47839322030c4e7473d9a42043c6544459817211642a240798f721cf403c477f87be3faa39fc1cd11362264817472b831e4012385c31d1cd902fe05f81cd02151b8e3718e388ddf0a9475f46e39cba0a846904459a066116421146db84f641da326c083013606b43e245ff84ee04421f9c1910691092613889d2816b1b0c0c885270be602d41a6834919a22f4c124800b014a070a138c3f3138e09c44f385ff21f2200c3d6860786e60e1a1f9c3f300ae27a21f9c3f30bfe09c487c89e68bff09c44f385490bfd14d6417838885f708b481582fb0d7e147c217864d0dfa0cf6923863284e314d44cc8553067a278c06189eb217e09c22ffc33d13c5171e17d902a8b4f12843034535867a13ce10281cd226e1c4c27f85030a0a1bbc81d44b78a3e1c6c24dc2050ad10bee35f82fb0e55110e1bd873e86bf13ec8bb433d93a60cf432389e906be27ac38786bf15aa437c1b8837d137226644e382eb0396458a1afc33d0ca6279432389e906be26641e289e70902156c1f9c8030f5a1f344dc43c5840a0f121afc33d0c8e27a432989e50a9e0d7c4f38713203a49548d089dd130a271c1e085db030e0ddc8e3934f105614d49a4435f867a191c4f4865313ca18d4240855b0b4e453c3fb92e9138e415c4d4814321ce261219ec9d32396271c19e871313ce1c3c4f5914f13320dcc27983812306261219ed1cb138e08b438489eb0702409c4cc427393621c32138cad31309086e1c787ec82f31afc38540efa5c213c487e84430a2e2f5a045c08b02f201dc03889dc8117282c5224065884e0f741d0405184e6171c04590770436014419e80ef06be172c36e86e304e20c7c743833100c90d7e1af8e3b06620d6a1afc0ef0b960c7c1b1835b03220cc474385ad06be180a19ec0511ca61b6c3bf833c86bf14949248512867b41dc71a8c050f0615d42d6815b0d3a17fc2e485170d6d09c603283311c7503be605833101dd014683b8bf31bce37bc6f483310b96019402886e304e237da10dc2730b8e022c83b835f1bce37a419e8df7043609c21b2c65909350cf602883371be60abc1b28dea80a30ae46de8bf30b960cf4936927100ca327415782bb00a21b8c6f58df907e60a8c6fa8117089e12da1afc273011641dc1af876d0f0a172c2d685ff0d0e0c64726449b889e126a1f9c68907e615d219ec505067a01923c2c6dd0edb0c6418e8e4a8d8f1b1c726435f84e60d7a36dc6e11cb50d7e83b83191c69086e3708dfc811709cc728808b06be0cc410d8e6c86bf172c2d8824b000e0ef210dc5b104360ef2045c08b0dc239f2032cce504960194289408b9bda38e4728827301160cc418c8e6c811737b42e5824b06be022c30185ad063e39ea2e3c2730a06144436d85c7067e1db40df835e8b8f09cc6f48e510efe171c36d85ff0b6216b471a8783863e39623bfc6871cb509ce14282731ca11dce008800901490cee19d86db05120d6a3b6c33f24d91d86990805b2306042a2b6c1bb080a02a225bc0b30f6e03c43a5878282e708242b64087896e2c4420883a7100205cc043930081f3) (ReplayFast.packedGroup 6 0x346c72280511c8109e632c85c3089e03c431b82158f421d32028ce39050a18340288215060d09a60238c89239d014671c82850676390c035810d02563704059805304d2195433b8e49089e03c43a687a10c6e170c0f3805084d309e4142826903ce1b742ba83fd232909a62d7826884f316bc412826983ce0384186407d873639c44088d2080f3058c152829f0ffe01f4134827900f20e6c69088711ce90e6e13b86db045634aa03cc61d1c72346c72282850676390c10a83070256370403c819f06c6209437086fc84f309e4403433b8d1204fc183407980a600b42d083dd00ca045c03c427980fa3a440b182a50c3a21c436d87e284d301f40b182a5053e09a413c8ca918f64a046574279a4ee469c73a42698ffe328c3ff807d1c8a058c14f8e39054a346c1438139060e01f43ff8e4502c60a7c71c82158d0e39320aac269180638e468d8ca31c8a0a0c01d8139105215b418380b702aa02a4052805f06761caa0aac5f50e7a209a03ec163054a0a7c3ff807d07a60f7c1ed821502aa09a6134822b20c200fc63d426984ee09f46544155980638e468d8ca31c860554141803b0ee609a40724215842a201a137d1cf04d310ec3c0421580fa0f7c0b1829f1cde469c6554155827204fc656407d82c60a9414f87ff00fa055471c822b1a41055603e81550456058c03e81550b420e3c152860d043218742d99061234e34c40248c7b1a0e019c3d88215211e203c3d78d1d057634bc32b85bf0bc61a942b9415580fa058c15287ff1a36055471a82690576392413784271c8604fc183868b1c9909be2d083a10cae18343c3423580260c5a0aac7ff02aa328c10dc25908bd055613785c10ffe058c1528d1b00fa174c09c80b71b8200ec60185a10c1a077c0f38de702aa10947f980e482ab01640598235071e086410d83a10d321ec4847872120b608fc0aa81571d060ca418a40b7807604e405b83a905821d8421a80e484df1ffc0b182a51a3609a601b886c80fb058c15287ff00fa00b401b88c104d20a7c13c855484d30a7c2cf8ca880fb058c14f87ff00fa170441f807d0b821f9c3ff807d0b8216fc400407d82c60a7c3ff872d107e1cb43f387ff00fa1cb46e08165857238d203ec24d0e6a16841c78163054a0a7c10c87ff0166416c41e880b101a203c3d9873b07460e84212826904de014c03e872102ca0e6c13288c19a3621b60f38de6873734740f38de884d309340b1829f0ffe38e4728839b04d204349348ca8907b09342d085e50cae20f441fce391ca2099c737483d8fce200671a82bb1c911f9e13b82651ca909be1378ca504ca328a137c26f04f238d239ac5a10eee20043be472d849a117c0b1829f0ffe15542cf82790506201a2cfce3904fa39ba2aacca3195209dc655445f8b820f7c01685a10cd21ebc310925882c7398422f8e6302c61ffc71b861d0b66155413e8277194e1f9c2cf87350fc5155673485a107a64184088800b009200fc2bc85b11bd6329c73280670f62423c3964067806e019a22fc7ff0d2238da0b1c7ff1c6e058c22f81630ffe38dc2aa86db1cc915563ff8e371c7e20f465387ff1c6e08bc7318deb0456347c2aa87b1211e418400588e5022239a42bc8e610e5b0c7472f831506520cc4727823d80aa170412c823c82c71ffc71b861d0fce1f8c02290610c3a1f9c3f181e70ffe38dc30e87e70fc6011441e8ca71bd6167c731908102c61cb22cfc7ff1c6e18743f387e3008a39747fd8e690b3e20fc10a880f10da3982438c5b1210521b6126826704fe393c73285c107be198c2f2483f80521ffc71b861d0fce1f8c0228ffb1cd2167c03383df11c6399241ec7ff1c6e20b413e8e60905b00fc830433b8cee0cea414c05d035a02823b0c2bd0ec1209e33b83f700a2144c11a833b86760b7a410c2530b82016492d47878f0e188a3ffc2a30ffe20847344825850a1b741b148218dee39aa3ffc2a30c3a0ab468f81e7063e1ffa403ce3d054639822d9c8e50b76420c40387e704ee16ca403c7e304ee3492400c7b30fe20e8431085e48fff46ac6f543b98b5e0c3602383b920d60c3239ec28303660d8a39ac1e71bd51cce99c905303d11c2e39a867fa11e1eba2d9ce93054a398222fc2771cc103be38580ef073616e42db85b30e46013401f845f053a37ac7318ca702361bec73484df1626092222fc0ef0e16117c37d8d3088bf03bc1cd85b90b6600fc63d804d1a4e1c2c2db87231a0e137c33f824905d20bb408f8d2908be2e2a33fc6a30b6e1c8c58945b98b72347c14d8d1a8b730a9c14e8e368b673f6c385445f8cfe34ca1cdc0ef0e16397469082a11c7216dc39181e9039e37b437c92f10df642141268b131cf6001c026803f1ce232a426f8249063a033c39e811d1cda1ccc6e18e7306221ec405f845f0482423c73c92611ca103be38587ff1002201c0f381df0b66424431986f901721bec072839b0a8a03bc01d80471cfa0a6c2dc8ca30492045408f8dc108b6390a2d9c5b3100f302414d8c028b67079c40385b30af202e4072800b062e208414d87f89043392c18e8e3a900f37b414d8de690031ffc3858e3703ce37ac37d831f1cd11ffe857870b8fce1f8c3858801182e399c14d87ff1c8d201618e8e8490030aa414f8e37180e1ffe02291ce8e171f9c3f18e5d1cee0a8c71c804501ca00640f38ded008a)) (q (ReplayFast.packedGroup 6 0x1e60bf819d10e601e40bf8021001e0e44925817d09260674495848314d61fec88880210b1a0c5c007857b02d610cc3519085042a06940d5818700e223e41a988c28b9f072c41d42158bc6387c18d85d480f305fc0ce885100f2038495588730722003c010924b15aa0bdc387892b02fa3f6c001816b1a32382415f82a71c3901e60ce8215123605fc43984930722247c92582f7125618d403c421582fe148c10a45c987220e5495442158d7e2b5494b837d042914b63fb91f2897707742a2443190b625ac1e388b482ff10c40bf82f3033a124c42884bb0c76226a25dc92f09060de41e344318a4e067426b8393251623e20bfc2f3033a05fc24943ef9dc23d8414d8f3c86c30afc383417f872224bc925892b09a60d8448d9295255a11c448f8a6b25721fdc3fd817f03222b543879151231210c447c837109ee40321b0c39124960fbc82b863b06c2226a1f7c92f08f6497449543618ebe4a3447c42f3a17e067417984b711350bce0ce849306c240ac238887305e61a5442842f3830610540e583ef05e50d860ce902b06c2247c25d885086c307ac0ce8493003a005c086810b123e043438d800f002e4074051887301da1c6c48d807319350676249819d0b9214b41ba81cb06c2147c2e7864510d640ac38d86c30c2211c40bf90ef108603b4330887b0c1a44544444661882a4892322d0bf06c1173e1b085c9217e0ca428f86bf04290d861b0819d110a172429681cb06ea4a344858189134117261b0819d0c7612dc442452d86c222c40ce83d910c50d8640b839106c2492c45685c915a90d86249864507221afc95c817f21621da482b87d50fee0d84800852d0aae492c8ea85ce8a5b0e442968549244609244a682f7255a18d496089408c8b067440b886303960dd41c88645249622045878ad503120df443546458926120457e88888c77063495c40e9833203a22e7c48112c5067694b86bf033e008400b8463033a08542e785190c8a18ea32cc1cb142519161b9863915a64254456463b801e008400e801715a64b6231ccad31161184636185ce8927124c94b88a68927124c43f8ad31245183625c8b0c8927124c1ec89568927248c1c8922312aa151c249895b252e229c07d87c303920dd442b8a13105e2d3c4818143118d124e2938391244625542498a6b0fee415c49184d707264a5c94580fb114e240c0e490068bc7387c71383191ddd173e28f92f489272bf44ac848d092612644a4893f255a215a2dec391244516ce0cc92f48aeb11c494a92988ae7090418345719a7a358c1518d968adb18e42b8863a8ab30ab47684555a23a22f41c8859284f3182c13c40678b320f7c033450f84fa4172256d05d0dc9117e6bb8d3d0536358a1fcd0a307790c161138ee0818f1c6406341a9878a06a42b691a100060834107857300060834107850f0aaa0ddc0c48553060a287c8c08a150882285c0618a21205612b41fc8a1888831c742ac9120860b000c1bb85530882030c18291810e3a1de48ea850322422c9c1a48b1a860b1b342a9845f0e2640745918073069240641828b30888315d438d84408aeb15d42d985bd167a460459245bd8b7a23c447782fa8b7b460447088df05f516ce80e8b23164a167e25c902a8aeb06241bb91d9227d1556107820d135e076450891810aaa2bfa287c0030a1e15ce56989788a1f0bd43db8ad3142106a62b691a114f615cc4c6850f000608344f88073030e06a488887a70aea2a2417a88dd071646945454575841a27c4039818703521d5c8a88575151640ac25c8a8121b604fc54245758d760dcc1fe450f94fe143c545871b203a1c6c449889105f5143e2b6850f041a27c2287c56d234229ec0cf86cd14fe1c4c80e8a8106ba4c44542921f0d5a143a2b9c20f0adb46848a590a70e263efa2acc50323a9155603992fe8a7b01cc2ed8497226a20cc41a90451972191226ecad3000504fe039813e88bf2cf40618b2a88831c7459e4435841e010a217c381208d0ff60c3900c87530bbc1c640978d521aec04b43a1831a1efa1cdc2f501e90d26076847f0782060c26e913e867f44947fd433b86e208e2040c39908e60f0404040b5a1da17d436185f303220d2405a8bd304164282186cbd306950aee016853c842b005c010819d25e9058e3e7913e82ab00f40be413f82d61c7a063c51924961ac48d686e50b5e43340bd8558816f01ac97f40b380e2031a03ec8e5106101e60b5842e80bf017c23d91d280bf2c8423a8b1a80a318443398632808f0144023880680a3011c03c86911d19011e03c8163054a0a7c3ff804700a2349c811822e80a3420c11585bd2049011e0288c031c72346c7208047027e017c7218441239d017e09f8047180601f46518283105202cc71a805f0cde02940dd83f10a260cfc2e740b3850602dc6e08307008e19842cb860d0166204c405815507a61dcc07284250c45055602c85c1042a08fc3be87a124d6055472442158b82178c366828306520d6a059cdc10fde191c9358e4880fb19842cb83e100fa370405982b91c6a05941608e4882cb16fc2f2867f101502ce12c816480fb01ac07380b300a6045c03e413f8b2e043409c812b027e328c6e08e430166014c330807d80fa39242279011042a03c203ecca31b820f8403e82bb1c69055633c8e4c80fb170412c85e524ae416a028c15500fa) (ReplayFast.packedGroup 6 0xf2c29d8353a52e211a138c3912446003c010801d002e241c45f884d0a8e120c177855710061eb41f18b4f06ea4b6204ec391001e0e4c00b851d06a612fc04e41f580d641c205fc07900d207d44b7806104e2223405f8967078e4002138c0bf12ce149413843e3a3060dc48ef427192de4a74489827107970dcc32c41f58e2601a403c80612302130442f897305ea147424980bf12ce407424d8953117210542a580ed08ba06a20b9c1cb21e102fe1c89223111a028e569827080c301a403c849302e6028c03081f5017e25bc4a385bd111a2bdc1e3c7f720ae439c138d297117102fe03085bd00d205cc051806104e202fa1bcc8b10186253a138c49303ea12042ad849303ea1fdc3fd90570fe609c443b837909f644d21bcd0b105e74a5c4314271a1ce139c10841f5928a25ac23d85bd1112156c3fb905721ce02ae94b88b480c3028c0b9806100d209c4055894512d6258c39389508157028c0b980612402131c034827100f24d1c24980ab0c6a07d41c885db1f960de41e3915507321fec3f991cb05e6241a1e3c00f0042007400b894b14d6472c3fd89010fe60bce35d9134815701e40559201098e4d1c2498391001e008400e801705e6176c7e58fd90e061bfc7e4837506e60de41e388a31296240453585b30ffa14a4411814325d223121e3d155079602f21bcc78d12bd0bce9008943128224f453587fd10460bca055d201098e4d1c7ee92030bb6250449e8a6b0ffa208c05582f3a48a2382055cfdd0b1215ec32b86331fc101862498069014605cc13880ab252e257c4568375039648fc0308248815701a40b980a304e2124c0fa80a300d205cc13880bf0a8e4a5c0348173014609c424980bf08f6155c40187ad07220e5417984cf088a18740558375039648fc21892cf109102ae45a80ab108d0bce03088b50bb64aac30e92c505d6224a030c06d00c102fe051807902e64d1c0349203252e22c407d80bf0f862b4c44240bfa3fa124c00b8859017e133c0768dde84e301e4249896f12e6259c2408a6b10061eb494b88b906ea4b3c47a425b830e4d3a051c06907b2028c43b929715a6227a051c06902e6028c10780790af61c4c2b486932062140c382822904b61bf2137cf071b6a0a847ad40a3a52e0f6400b807909260074085800f002e028c9a3839509ae1c4c2a281c904de210c431888901da4a9c6f2426f87820e44137837521ce1d9c3f991dd05e6217c42d852b0bb611f40b083e30dae4b2426f827085e701cc9a8426f9172211c45a80730bb633ba0b9c0690926003c1ca84d7003a005c0b9826f207e0f6405182f30c1a03940d4854503920f1c1bc8433108e01cc067817f18f510ce239839509ae15140e483c107220dd40ce852b02c24b243f28248878f210c431887b08fe0ba41ba80ed019e334a179c71705e50de642a8349114509be0b9826f00d10b660e580ed019e0ba4669426f80f2251c2a9826f113e030c306893c84df081489388fd06e61c5c1c08ea082e701a403c849302e6251c0fac94303ea084694b889e83eb0dd40e5806d247e0184429417f872a135c908417382e605fc249806923e61fdc8c480bd0c6a200c3d68711217a1c220bfc49302e611ec00e801702fe07d442a84c9252e1c44451810b01da378a104c37d0d960c0416c41f5892605cc0bf9293161a003c26b826e82ff11ec959855b0fee415c94b916f00ae228c1b8875b120105ce0b9894f2566253c03c896f092601a442c81f502fe1e9c3f991dd22e623340a1890b22f21a8c9b1417f90b206c4458837502fd07d6442807325fe4744458417fa59623b20b9c07912de02ce06180a7a52e22c204ec0a1081101a694b809d10a201a446180791276124c44d80ed016621cc05383d9125d029e07680b310e6135c1c98483078e05fc1bc87fb11f2477494591730a4a246a04ec06900f207d4497809d113610d449d409d8e260824461893b0722003c2c1857b002e02740b99031230e21cc48d8603014e1f042f0807719bd07d603c929712761c0444d417f872229ac911892a80d301e40bf885100d221cc49d92971136069e1058042813b1484108856880d305fc428807909260e4404e89372012246c034892f034e109423984c507221c5c86e87c11f9d01a649d819f252e226c0688068834f478448f409d80f224ec04e81f511f24a5c0d3889a83eb05fc42880791276335c44d819f00d2226c0cf80d1041e24ba04ec65502fe214403c893b09260e441c985d30bb6246c260809d125e103424085170a650256036809482ff05fc0fa8713072a135c2a28553126e043403c893b0926003c2c1857b002e175439f80bf086603b448f8de5203a17f22eac39509ae15142a985db1236407448f8433801e005c061873e83eb05fc49b892f09260e440fa892b244621cc7fc87f720ae10ca0fac937125e121453587f720ae07d443984338b9e10ca0fac143036223e444d80ed03e914ce904892a88674a5c44d435387220e4c219417f82fe0d4c49744338a3a12fc29943538e2e0434249800f002e495443991491236028c23f807306a6247c25c8cec86a7124c38b9149123611fc1e0925510e6067444d82f3a1c6126a0cec1cb03064c320bfc10d0926120c0bf87110aae1fdc82b90e111f21d7c8e8889a82ff003c26b8549123e2c34137929280f301e4179819d125d))) (q (q (ReplayFast.packedGroup 6 0xcde22786870d0a49dc0a686750caa093c30d846b134e09fc6a9424f8b86498c4678636815b36a46d88d571a02046422780590b86093c93b8c8d015a21d2127c5c300b235141279263015b1dec3be874b0f4203c431b80ad0c120a62026c24b05861a1c33a867b0d0a0b3c32a82a70556013475d8dcd1df23c0c02c80af0226113c078874d0f4215b2026c5b10e4616c4026908482af0cdc931404d8d0e1a1493b814d058619ec33a804d0382055c33e8cf119c2326408c8429089e278430d846a82af055c10bc24d20ed055e02680250a6637847158fcd1fbe3c8c057805924c616141c782170eee3e840ab87248a67046c16d8fd31e42377443a8055015e113c19bc77b0e9603c216dc3dd085226942fc89da84971a1c33a867b0d0a0b3c16d850f0b9616c413583bd000e092c19b852c859f0b2416785330a1e16c493b85370aea15dc2a185830e46345a2c1c29f0e4634322bbcc81053e32322a1c2550a8515d66a6829f1aad150e014850f0a860a7c6b48d6f10ea1ddc3d980650d22359a2a1c0550052143c6d48db1023e21d43bd873b00f60f743488da08a6f14cc287927705560a747a88cc11e223d5c02a887504aa1dec39d847d07ba3cbc296827f045d14ce2998d7f1f1e3e2478b82631db249dc66580550d2241dc797824d07ba49842e8847c8a6714dc13182a51e6e3afc7868f310b6249dc3918cbb1c1a00a434890770a663cba29bcd811abe35ec6a782a31a7216c493b87231906343c014869120ee35e4299c24d00ca1994930452da60a4a4414e8f468a434c147b9450f8a1e0a9c155829d1d91143e2778d45053635b2277c29f055234da267c2a7055630a2264c42d18cd13162158c688987125424c8b9a898313542a244938926124424689de8927276c24c8b9888fb009c08e807a84f3016413c436580ca0f7483387db06c909e6057827888bf117c23e8ed1053a3b0a23ec2a705423caa23ac5b90dc5117632582f688af0f7c1d144458e2e171a21fc02d0cd102062a5808087170e2c34640658b4201921cfc1410cbd042e076839e810f042c0434433865e0c4a218c711246d0efe29f83be87c700fc28743aba3ce01821c5d29b00c10ce6176845c86570a2493e42ef8a364c4a16ed21f230d04c62a5813084e7150c21f42718d82172c9294263855a0a8479a415d82ba3342106c2a90556346a0fac319063a3c2a0f8c64f1f29075e76b82ab1a8504b677682ab1a7904267198e0880130444830857700120a62015c5a30055038e18c8e7e817f15e427740b78ca60b72059c3810ca6042413940a78e221c2204ec5030e09025635d81870fd501e60238e7680d302f48c4852c80c3025404e80bf00c201a424980e300f2043405381eb016e0eac05940b781da0e441c9851d016e083409688890d964bfc0c1806b081211c425985630cc22542096c2f5018603d48af887a816f44ac061895105ea0f6407a887a814f029c8d080e2814f0254053407981c6025404e80bf00c201a403c80b7025a22c466b8858825b13048998846816f0e441c980c303e214742608855225612cc1068409016e210a071c095013a02fc030806900f2124c09680e30186075c0f8c8590216253a0ebc4c122be2152071c0e3204e0762071c0ed03e2415c3d1837505ea4b3c07188d4825b0bbc04e80bf00d21aec1b9812d116a06c4444909722a20ff2096c07900d2018405f809d012a04b41b984530f4e1fcc888929707220e4c458851d07b2218c8e381f523ed04b694b88b10982211a04ac09d017e01a4249812d012a09c419581b10ab61fdc40187ad04c6075c45a8453108d098e82b83750ebe098c426432b84e2156c3fb90570656439c3af886a86570cac177c00f0042007400b8430812b04b405f8069013a01841e98493012a042c17783390ab647cc240895086730e443fd87f322220e2c19c85171fde22f40b086a3219e0694179438b801e008400e801708620dcc84a4339a52e22b2177c10b0722488c04d85752546174c17787fb0fe61b5c36a86a90d76241a177d15b14d625320ebc00f0042007400b837106e6460c96c412d80c20eac034809d092604b413881d705e6115c42141d780d2124c04e82710ab61fdc82b90e703ad09c6241848110b5075e04e80ab00d2124c240855b10061eb494b935d108d04b605f806107a60e4404a82f3025a080c07d81d71fde066c456412d892601a403080bf02160f4c04a809d025a12042ad87fd1046335c45191cb0c6a4914449412da24e22d2085c0e10b91027602b809c81670184059851712be01a444290b5116102ce03488590926007400b86cb0b664bd4458821302160dd40768dc50672371a04ec0bf00c201a4138809d0fa6402c952890b119a216417781b10f6e22c204ec09d07220e5409680b3129d02761e8809c84e302fc03080690926003c010801d002e09c41c5886b07c6156c3fb905721ce10c694b92d887c7120c23a884d256624021c5c391072a0e2c195848308ea04b442a432b86e61aec2ad87f70ff6415c8a887f322221d7c8bc82f3030e3edc18e832a878f145c45e438b8d760e4400780210726007400b92b30986181c3d387ab0fe643d436a900123e6174c29b894a84e3018403484930722488c80592a504e20e2c3d590f52002156c241824887170dcc1c588c9169e09221c5c3730716) (ReplayFast.packedGroup 6 0xc647b043159e760a846c242fd9f260ab46c242db9ef60a8c79642cf9a963b7c14e8ecc85330aac6234231809a08c2096c12d1da10a567e3827b9c520c7c7784279a30a0a62135cfab1c460c7c773426384c63bcc14d8f4a84c70a7c83e424f9f8a42bc6ce401986260c442c380190531092e1518e18847f4a7c795423182ba15120f0ce0f1c1a0aa46ff4131882a04c209ec2e123620aa41538db4813b02742b44135839a47e203fd0c900fd04ce2878ed91e6a0a846bf412f86ea0dcc54b412b8e8a38f418d8e9681ab031498540d381a6035476282a51a7d035615682a31ac9034e6cf8ef305423d2a058c571054a0ab476140ad83c63ffa045d2bb03fd01fe29186bf214901068ee9111198d00be2898231047e0c0c0998513026a04ac09784d525ea078421282b300b2022c017804b00820f4c2079129033e071415c812f021a136c0698bd50162009c03f80ad0e6d01fe09e807e81a70a14370934321d500be26a8135025e00bc045d07f045e09ec207402f857204cc0978bcb005e04cc09581350a7e1124159805901621094086824b01a601041e98c0500aa04cc09a810d1826300c045825101a9034e01782b300b202c4212800d01a6301402a8c131806022c60a825107c2035606a935908f9092e212808b005e02c406a874120ea0a5460c41e18a26078411f408b98060a84159808a83c304cc2a0812b026a04bc0f084d525ce010211fc133026a144c11f8c1283af09640eb423f8a260c0c118812b026a14fc223812f081204cc2b38bcb18220f742148b9b1732040c5ca4231825604cc5ed42178d561a820ebc027206907060238d2d1cce0a8472341978a32144a0abc46d1211055628c81550d661b920aac5af0b5a22f20a7c5b7032d05363ce87a281ff066407f81fe80cb01942648c6e827b30cc617825117a904665ff8c7109be31a206bc22109b2135c30a919e8063142428582c705960d32017c031005e2fd2032c4290989016606b8c1d00ca49dc06b8c1d00ca00fc0458c350a7e136426a84db187e046461d805917be04f46218c39022e09f45fb846509be3104225842d15de095c18e8c31186e0cc418a413d89b2135428484ff0b760f8c35b86f70dd9019606b8c1d18720194078c27f20ed019661f806501ae30745e7850709fe1a4461d840d07be04f437d933b188603c45fb413d98762f7c0458c350a7e310422582ab24e503c65e780d7183a30e43488c3b07be022c61a826109aa137c0338aeb0f62099c0784065811630d45e7826101ae307461c804500ca08ac85781e7210a3fec348826718822fdc2ca8c43187630c433180670b82128c2f2411f82fa078c0e2411d84fe08c2045c0d7183a022c47280d7023a307208cc0d70d223072045c0d7183a310c0458119023b09dc61c411981ae38fc60e408b81ae307461c808b187e16c42ff408b97ee035c60e8c3904ee08bc61d84df02322f3c283850b09fe174c1ef840d011606fc08e822b17bd047626a8b1f0a7e032408e8b97088e112c0a38683060d0476067820b0491022e28384ff0232174c2068bcf18760f7c29f84d50116301c09e814717be30f42238429172d046606b91a71839034e2e280d280cb1354032411789aa136c08ac1b302a9044e1ef843e81e319fc61840d781ae310c37b8c4481af136426d831b062e30da069c4d909ae16ac46c406587a60f7c1f08c3b05fa30f2029c053022a01ea02cc1e5180d013626c84db062d010629f84d5073a0eda014c4ff0a890006342867b0cea1a1c1678029000235fc7c78f891bb202bc089844f009a3e0c02080591db2098c30d844880b349dc1178ccb049a09ac02981571e2d010605780411996014c07887490e52016476c822f0bf2420202cc26305863c5c1289262809b1a1c33a867b0d0a0b3c01480011bb23e247c7844f1afe044c057865506e20e5c01984290382013493b8ed904c616a41618f170c36016423580f116ee1d243a690670fba0e9484a849c809b35fc7c484291bb23e3c2278113029a332c4f083dd203e276a000c0290d0e19d433d8685059e00046eb8d7b054a0ab47988ed70c3649dc06b846b00ca053408781c11efe10b44f0800904fe374a000c0290d0e19d433d8685059e000467e82a5055a373c6e5861b24ee053464a811d00ca37540e082db049a0022000c0290d0e19d433d86850caa00046c082a5055a3cdc76d861b24ee33340268f8500cb08bc2fc8532809b044c057842b0b420f747f54001809a00046a782c31abe0a8c69c85b124ee09ac11783bd190635e4012811706c90006227842b00ca044c057842b089e03c4000856d103602b63a180d280cb182c3a3874d0fea1e8431b856f0c450136227860b00b2170c1278637103a1ca411f8329009a044c13c404d849a1dc46bb40298d0e19d433d8685059e174c32a824b0586013405682a90052075c67c8d471a6a0464305844f00b2170c30d824f0c6e11ac1718255025a20744e88c7d0dc21ca40a78b87047e06dc7da8a3680531a140148d9304fe0022014d2770b621a1433d8675042e33ec63b8d030e46095402a8875023e33dc30d87770ef600a43d9873b00ca01ec67f83d30a65085e343868524ee053433a8119042e35646478255066e09fc6cc45338892420219bc675045e07046d184271349085e08c860b042e0cda1b2c42706c9)) (q (ReplayFast.packedGroup 6 0x14f637285d3236a46340d54163830e0dcc0b145018ca6140227bc49726ba14f42ed84f70f4d0ace5c385cf20b20aca003c2052256001a1fdc6a907f5138e0f390a080b73dcc2ac8d7680231bdc8a94007839a001c00b84e2800f07342718011000e005402d85b28567121484f423b807a3eba087c5af156104161028595021e0b8415986c5020a176411d46d58eda3a1c18f8e3a8d9f05ac68b410f995634940878dc48d931e0c4ec46c59cde0ac423e45d9839a07a4058821d009217622caccab0b2a349220fc61b098101de5598aa70bb6107c03b82ff14e516be55c85af23f51ad635a8a688d832b4c4cf46bd8c3602c235ac9ff0186294a359c6a902d646421d7c1cb075d1ab68df84fb0c011a960b591be8adb15b464346a183ce07022b6c56d19791a664ec8b7509162dfa22bc02d08ad1a5e5c99027154111ce5d78ba7176e11cc5e04661972a1982008c01115ad0c460058310895b00fc25646958bee17d405246938a16070a313c00d003e05f2312c6270e0912b683484ac80570a8c312876f0055017602e90048d1b00fc82e402780aa009a1b0c6bf06c208b2344c2bd0e111a1617b82bf15a90f862c683950abe0f820bcc2c1057a05e2249c4970925065e26a81968cfb02bc08786648cf72df44eb8aa1170a072c7d345b38bb240ea280c5b30a0247c233cc6c306b119de10790308ceb142438246718f0a24da013c02700f511be28f90ee87c30e4c237405387be014a0b2c3e102c919be0d992148cd319c41144053805a166c029904b24c9130e24784c28ccb165c216877e8cc714ec9b889ba8cc3493c5cf8489175901d64be8a3300ea281232fc9f7091627d232cc84310820bea327c86105f516be55885af157d193654e84a71531192e4c9899f0bb62672200c16b080119264fb89fb073227d2322c0c317910ede52889fd0186299a125c2ab1bd907861db81e10536092a320d26f153518f60238df68c2b01cc8ee91110c2918ee1558d2484e309c43e54637844e0c9a311cd4506363632038c071134601dc4e6407180e601c456e46158d2e447a2aad1d50e2245fc28186c90d8a1552308c6b5140d0d7e1c3835f09dd183607687968c1717845d346098af24412301d1a1131d180641b86d08bfb468454743ab8a2a0e4403083ab117a1bd48f845e3a3420762277c3870e621b421eec3dd055613ba22bc59b08ad0dee1648790813b1c4c04e4135840604d210bc6bd042d03fe1bd80fe8bab0bdc31e864109d2018484e40f98a9603e205ac3550169032e01380ca85f71c4c17d416584b205922e8c7150c01172e35f9002833b11e40ce459d8b3a20820eac20103a90a3612082ff051917262ee8af91775171e1c08fac88d311a42dec4150b7917161c9839508dd170e74d8a0721f902f690c80bc8b7b11cc8b245b980c243aa1f9c6c307e516ce250913a8b5f0e64555453586e614d22b1c35500c2149c38a86bf0bea1b7440f860109b20c440c5c01303161f122b0d2470d5e1bf22afc65300c2434a2aec30b064912ce8ec8fb683fb37b470e85631c2d018e1bf81990d9612cc2af856101d607f42a08063238a1574289455f8ac6471227bc4f70abd063e0c781c4824b125c092447f81da0f0423f8612829b0dcc185814d070916b627a83870a6214bc0a645ab91b63fe20a6c14d06d916a61aa86c30be5168e04d92b48b4343041244595823639ba2c4c48308a9160e86081d888df11bc030439b87362de22bbc2050ad515be17a82bd1cf90e6e1cd8aad0ade15d621782488adf0e6c55681cd01662eac2b78bb1090647445d9855b0ae30bd4886456f87360f1455644bf890618aa1cdc39b15a6293a1cdc57104920e6c5a98463176a0e6c5a984bf176641242b745718f862ed456a837108c641cc5a944bfa1e62ed425f805716a515be0a18aee897f0e6c124914f086a2ec21cdc10d0aea293c25f8bb50ade0e6c5d944bf8aea0ddc2bb8bb3097e15c45d844bf8e2a293c3bc8bab06922e5c25f86308aef062417a93028aeb0f648a78bb08ae30bdc274863502162eaa1cdc39b049115be0c190e70ece4444388856f176246045cb90cb227e140c87782488adf067c06884b5008609222b6c2a519b1159e70a8f77063a3d822a1c2150a6f1bdc1ce40b181623d1c2b882a11dd914ce0dd864c899313247ce452d863e3da2291cbf518420c7461645219a763b3c1558ee284bb037c04d852520ca097498c450f9d720c7c6fe44c99de20c6c7e344c5a3364662243cdb3063a3632224c43f0891075e1ef81d688cf0e4c1ca846700c1017e02f8b2f164e121c58e44a38c92018486342578946095c12a8c8a894731fc1308d548853320c6a782591af90ede1db8e00877b3b342148ede847f0ef411f449d81764a0a23ec0471d2508fe11f8ed085b7146c19f426384c60b6a232c04708d6119473b446b808e399a232c29b1c8d0836232820d1c8e0a9c69644659c72410c69041338a1e04ca227c03f24ee3fec373433f8d220cfa224ce0f1c1a0aac68644479e7235c41558f58887f10fc14e82a51c3110fe687829f1a2d10ae2968520867f0cfc45e442985360a7c783440f85360a9c6b94315862a3b7a099c13307bb0f7415686ee87bb34e41518d5e85b70b6c76943bda5423b0c14f8eec876f078414f8e06873b1b3c77843658552365a19bced11c2a) (q (ReplayFast.packedGroup 6 0x1894347830112ed01de02081a90e264954002809100ee18c48538ad505ee11c40ed837101f6025405e82d90ca621f417d40bd89e6193a04ac87905f501de0d482e9000a13cc38992550aa601dc04a80a903964b5406191a1146102a650089fb13ea41044ff4095873629541fd89f680ef06a4174800509e61c4c92a85530a3a316c253856503ca01dc23880cf012a0dd416c80c314b9025650089fb13fe1aa43108dbb0df636d2048c04103520014279871324aa1de48c090f305d201dc0678091012a122c06782e906ea072c16c817919a64b5417280e7145232fc504409586ea02a2048ca0113f227ec32f864900df1aa4037407793ee1eec5264041835200142798713027e010404a812700ee11bc85381db01f6024412240778e2600140d48095024e13cc03b8091041e12bc04e8635216a02f417580f4817b16cc05e8bbc8123041412440778e26025404880050352049c279810f04922afc5538abd095e176c175862100ee3e32087c713000a13cc0d48095024e05ac0b1820f21de12bc2b58e95013a13fc23883710c6a1864023810f0f4a1d643e88383034a0bac27c922d156d043e2a587c92052081c087412789e60e6c093814505d611bc1194095800a13cc389903f0ef209240a290f3012a0416082819c812b134c4cf899713261aa4103854f0782013c3ef80950c6a0d9c4c74041827e06a400284f30e260f4428e9181094e09242b2806100820bac10286bf15aa0bdc2b083710cd21bf43518815048b13cc42282fa840b092411980f502c74c444cf413f83520014389810d048a04fc31882f721e6132a09fc2e909e6058c11980f5040a04fc55f84f7154d058e17480f504b604fc553865d02c62a4209fc13f155646f410381870fd22a343d687cd0471096e07a8aa502c617f2122c1a905d20014389851d2302129c12286bf05ee158411486fd0d46096c07a8ad506e201840d482e909e60e0c3d29029080222ac17d425b95aa0dc41cd881500c213cc45082fa848b06a4002871324aa13cc1748233019e316c0f283eb1b3908ce1cd823303061a92119cab10d5205ac3564205955204fc55e41fd85061bb2092c3990a96049205ec0bd21cd06ae11991ed0dcd067685a8992830b0bb432a80cf266a2f84848833c830331b4639842d17dd05e63a987a9070505ce1e0819c828b42d44ca4127a16a2aba092c3c10f8d04162a5816b0732484c859408585d639f2031c51d2302126c5c581451541001e30a875100e61e22002c71324aa1c4c33b8005000e213c0828005000e25f4389901d086e09240b5808513ae024480e89cd13b2176c03193531321018e2bb820500c60d747484085897244842bb85031322486c3eb4007800a001c04288410209021638980070a3e15a40f1849b0b3e00148d681a9049201041758ad506e21564389851f093621140824007800a1c4c003898b0352021421b82490d524d944ba4085a03a25fc2bb849b040a073425c85050a2a07e44c4824906e2176c1224041a16a2672003c3c5000a1b0400284370492134c1e285e30e264074003804106ea32ca020c993132e192c2a783c104b6180a003c437049206a4389901d097232d4890862f26c60794281844d0d464be483f8371027a13bc27d86a4800b1c4c80e8005000e28cc02086310a3e11c4250849b146e27cc07683c10d7e072c3094041800a001c51f83c513e6178c51b80ed0f3646845114007800a1c4c80e80410bc63dbc0038125010a21f4082408595aa0dc435f82f50e2602148a24125896e2184082c51f0d7e1c4c2b082f7214e076c31885e300c207ec2af86fd09b210e2003c0410e26407400285e30caa02440038437020a0ebc52e876514ad041632a8a7907d63f02054c173148501060028713203a178c020859f096e1afc5248a5b13fe072c23f404183520ba42f18005000e110452d87bb13fd001e2f1806103521c4c2bb849b039a001c03184ff00520d7421c843b020900161e2800505921c4c80e80410c62147c23884a10ad2078c8d680a900e62b541b8812503060d245c090d72261049635f807300c22a7444c8a9f02d607ec29e40a980060bb454c8b6d16de03b40b581fd02f236fa020c7130a020b24002800305da0f1432a8713203a01040398497012210dc09282b300e6176c6778f8d01520a0c7e0412595462a7c2ed816b0d521cbc36b40418e26407421b85ce800b13b42b782c90cce1c4c28f856903c618c42388425235a06a42ec807305ea4c1c2d787a70f5213e40c0818523ba4444020875307d206ac1c78037024a049c2eb816b015e0e9445480048ccf1c4c276851f0c62128403084710ade0b2417a901d0d7e0bdc56a863506e20e243d488230cce03d444e81fa89db13b42b782c909ee16bc8d08cd48bb3060c2d7c07322ea4d7227bc07309ed13b62b782c905ea1c4c80e935d0f4e1fcc888843701ea2aac3598aa6886f1c4c86e91870a2a076c0f184c1086e13b22b7c2c90e26126c28281cd040a07e42b781f685931c4c80e82c9088217645b98aa10b5e178e38985008bb311041648713203a17645698aa88bb306a417481630bc516ce2d98aa88b9f2a645ba8b6d16de060c35490ab02d614c48ce9015107516ce85a8ba48b5f0d245c245598f9e42ca164c713040a15dc24d8505039a07dc0fc84ff03520b2402384391d69) (ReplayFast.packedGroup 6 0x3a45698cd70d961c1c37b84510342075402f8a8b1122066c10484d5020e139c30c855f14fe0b5c844830f16220812074c0030342200c3d6838d26124d741c383710d961c1c38884510fee46245698653131a04040e680e88343000c02f82511422068440187ad17460e344f8866b19ae287c17a89788343017c001825114221b2c80090f90ab608242a48471142e068450a849515ee11ec4bc8a1f21262862128c3730c0e0c2c3d187ab0f3a43d412890f883ab000c0aac70f02a905ee1c684831d6d055602f86bf15aa0bdc1b890950412135435891ad249614640aa86fd02f607743728545087a08a42fa87e081b7080c06d41d3a52e224a04dc20b0a4a026c98f41ab86e6114a0d4c05f20023fdc0f7855b041211c409a41a78d5209c20d0d18b08220e9c4338865227104d644888931502455c53f410780be139c3ca8a7e820326dc02f89bd09021b2c0cc81cd04820d3c386804d0c6a459c22a40f980be2244544808715ee29fa079c6f70d8d036e09a80f280bf06a402f80db150e096c00140db84ba10bc4dd405f84ba26ec47588ed0416036c0e681d5020e0e849198b291642039c0808209165e017c20a85bd01f21f4206dc25d1376082c47588ed034e2cec29381a10356079c06d80df246106ae0d081a7167609744dd820b15aa1c3c17b82d506c205220d0c261160e09744dd820b11d623b40478083205e06840e981b3216e106c831830b18a215120d0c25d1376026c59088eb11da023c0d0820916520e641308b07034e2cec185870f05ee1afc31f81ab0ca2194c2994261834e118c59d41a7950e09740d389ba84bb0984001837304ba2c1a130c0030566287412e8b07070e1f6459d826109650ace0d882b284bb0974159ca8705662c1c00183750396096c086837d0286198c96380ed165e194c22842b3a1d2000a138d1530411097612e800284c305840b591ad04110976378825b150e19ac12d8a870332073459c825d0d960dfc66b91cb03fe26ec31a80e701660b4c597834f090a0e343d1918908aa104c026854484bb2ce40e682f501fe26ea12dcad3143906ae0d58fb284a314c4297836c841308240d48b328413094454285750006096c50d8251150a09741b88373160a06642218739165a039c2418eb70ab6200c3aa826104124d7459a4261917614ec564425d870e1eac87a8ff71ff207bc2ad839b166a2c7c24182f91659096e1288a8523060dc4001825b0492097425f8b2c84bb09442a68a8484b7094454283a101ce23a4473810703aa040458f839b02f211a45964251800609448748b0484a309442318b3684a309441ba800284a3000c3808249070e4d94860882f0d462cd49b18178848b092c6834233854a3cea107ce4d1d6a0ab469942078d860644138830d0b51081608185b8834712ac957410f8986043c5d3848b176d06762f681a2831f31d463684df1801062e1c98391080d0226044818e826304c41f6418583061d748ce41798a92151c1cd4145891e05120b9c31107f105c667a8ce309be32820b2d2cd0ff5058e0308103027d051624c8aae827f15ec1f040fb8a4e175435f84e9235203ec37241318db247ba093c65b02c90496388862481b3038406c402b84a200aa091c66108e5043e086849280a70984029410586aa0fca07dc5e90ac503de26d818a81b34a5412e40bd84ae10a2054c0471d3d027623a93310419025609e82fd2361024618a840f059d02066b982ad1d9901de0f2813280df14643724063808e3ad2020cd9d1ef20aac7e240078d2e0762002c71324aa06a403b804103521c4c92a800500de001c28f86bf214e076c0f181e501f61a1404880630102061451e409188de213c17d40818352001c237868505ee147c35f856104521bf435580fb0c6a18c423884f300c6033c0408183030a24cc22e867a81032a8454f86210d9d018e48e82fa800f13cc92a8007146a27cc51f8a3d14721aa4031897d041e0f44257809d146614e451b40638c4249540678491076a28cc25380a9146d001e279800700c602040c18091065a27645c68b75172612bc0b584890c4204c45c3409187a209248de89d8810326445508aa3153e0f4425786a915322a742ed808080c713cc4e78a9b16fe0e6c1e88551030605ac3548b6b07aa1aec07b400789e6043404880cf012a018c1968b8d16ea1a645c9816b07320bb400340638a3a129c2b2847100c62e1c0548b9280c714742b28471094e060c03180a9237a2e02054c2ed019e03b420a812306721d3c29883ba812b033c5508aa3153e1244310816b0d5203641da84150c99024654d8b7f073605ac0e590270a560cec5a0406f808206a400284f30e2649542a9903f0ef246048798091146a25f451f8a33146e28e4067848b073201ba048c6c90122033c04a80a9170e05cc5ba40a9830605c48de8349170102560488a9d15462a7c320847900dd024654d8b6b06922dda020c1a90e2649540208077a30e145416e833f03b6079437d86b10982186c8d0804f86ba02c2020c1a90e264954002804100ee013c048846f0cb1024627992550aa6024404a80a9041e0f44257856b013a11c431a86b50c42030c5318a4b024a2972054c0c3131502564ba83d10151024652a89f7086a2602027d255207e1de48c0824912fe210c4c08841130611144c586a9009e020431a85d30bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x6e04280e901d603e410f822322a61a8c9b2801b0d9606441a58b5506a20dc4178888e8037020c07486a326ca007c006801b002a094496c40f981ca073426080fd020e080407c410781060874111835d10d2139c47d8517020214dc87e4101843a05840f18e990dee04aa07ec251010503e60c6817704e64b8c17740eb8b1e15f404286b7010603a411180eb12c2151c35483b3116603940ec837306160e047cf40eb810603ac298852f0a8e000c175814d120a0394455870106ea1682075c08309ea03ac07280fd01f2094448240fd86e20dcc823884a81f3425404140eb8766007c006801b002a22ac35480eb25b20dcc50182eb000503ae1d9800f0b1e15f48e580fd0ca606444528ff510c103a6042808312e203a44b2854701d60ecc45b40eb89ea03aa074c0e9116e03944888373061616b4075c42f10b903a610e822306ea2b4c860888b10ba454c10580cd82ee03ca030c70f235a077403040858e1e0d8456a837d102e020c110821d000602440f281df00c2021445981d907962582041c005019a020c484837d01ca22bc365821f04460d3c0c88ad311050396365821f044602761bf8199069d020e001800506160ca404180cd043a088c072809d11960d6c18240e5800a0c2c194808312da088410e822307de0d740d89027115d02764b686bb06e60c044b492cf0f4645441fe861f110606c44574083800a033404e888302ae0c2c00180e511960d5c342808281cb087411182e3044e1a14767409d819a0014072809d102e22ba04ec003043a006c85a80f512ba0b848d681e7013903960cf80e515a6080c45740e5902e084a066c0051259030e8d68926815704cc00140a38122000a043c1f50211020e110821d0446000c18583ee80f3082c010406189aa1ac437e84fd21220eb200bc00f0106023c817801703d1008629384630042017e00782f70d7e1c3c83181fb042e1bf4923855e8043003c17b8ad50d7e1c3c29383e701f60d840fd82d50ca21bf437292470b46404c58a8c9e803b0a440b4828a802f057c836400fa52e005c007805f0722488c03c8061072a21cc44d870103062144123891b1012039200bd297001e24bc007807900be0eac3c5400f8146021c94b86390722017c95886a32592058403c800f0042007400b8ad306be0dc41b9823925b1028e043805f0722488c44283ab252e030a043c0a300be0e449118079010e210c38082f2810f01841ca839301560a3c04340ab81462b4c1a9408780f21c04043805f00f2084427380aa81470e4402f80a30d46033403c80e9096a08447f781610a2e04342c68021062e488c0078393002e0944075855b1ff211c4204818b01420a241af82750bf20dc41a281d881d7200c3d69307000503a603c81ef02ca091a066c05f0722488c03c936505e5028e02f839124460f1c051887703de422c17940a380be0e442788161078e01cc25a821080e707bc03991da810f017c06681a300c101e602f80cd0722488c44680a31275017e2c88163000a4a5c02f87110b22000c04380e900f204fc1f280e701d6226c45688970a8e14d2075c003010e4bf407240e98b2224bc45880e925f901e602f87110006021c00b8021003a003c941817f0df201e2072c003010e005c010801d001e4a0c066893b126e214403685ab0932011c47c91cd2231017e03084d7072a15141c8805f0ec643dc001808701ca076c73e40e580c216443298689027d017e2c88163001e16340108591003a15ec00b805f0946171405380032506039415e90850121017e002929701d601840078021003a005c07c8847113622d40a2805f10061eb40d5879925b103e6002929701d605e403084d7072a15140e485910ca604fc233870901ce11c41b890c50aad03ae066837912dd030e066887b111a030c43140e981ce04fa06dc5711ff103362548060816f3b3c76e831d1c01021e33882ed05d6214202fc1790aad000e0018155010e017c05b80cd01b642541c382090f46454c82b86a301d21d7c9b28b0a81d3033405b80e881b70dcc1ba8a7a819b02dc04380cd06e20dd4545814300ae1b2c38388bb15121bdc0d38f80819b021c0c880b700be033406d8701212a22440e986f30411036e04380cd0322017c47988f50de6425410440cd816e017c06689bf2182015c59e40cd810e017c1c390950f4e1eac10487f321ea454c35193650da2263435c81a8816f021c8c1837f010e460c1b88201031a073402f9095041205dc28d883909d5021e02f800304a203ac00181a1016e2b4c0e981d500be2c2c469819b0412021c40187ad070e0e341b880cd01b610644d7408780be068405b81d51616066c10484d511a603ac0e690f90ab61524580916d1606120c23d89af010e2bfa075c003034202dc56980e980be094453d40b780be068400180b7200243e42ad82090a9211c436580e901f203ac0f78ad3026903e605b805f0342156c07486cb21f21524800820909ba2a04080843101f10406238805f026a11ec54140eb95a62632074c05f2002082426a81cd0cd6335c893837f033203ac26081e30116105c208836b137a2bdc4d940b78006068440187ad070e0dc43fb918903aa017c36584510e0e18d438880e9167a2b4c0cd8a890412073466b8199016e13044de81ff1662104c073858881d3000c0d088030f5a0e1c1b8838d2612) (ReplayFast.packedGroup 6 0x73c0e882bf05aa065c0a441f381c238fc8cb869122d6482a0f7c52724f2071a0eac1cd0c361514285850906f61ce20e9c1e518360274031407780ee11920d7d31d0491069e0c892668313165c2e082590bc905ee2238f91054a360a080cf2902020a946ba41538b360f6c2df84b08247363c68c831d1b75040e70e8f6b063a3e52068cf4f1b4e0a8477b40ad80060014010804313fe28f40e6842f0166262452d82e902f5010e51e80ad0086453c0ec404381a2118c53491cb2342194c31a802114b6100c021898881a303442318a6881a303448d0802081ff010c5c9401d813206bc120801c811f000c2d486fb0d860d540c885a92142023c5e981e71ffa04141a58573058604ca069c7b905bd02b60028020811f149c0c8835521424b7404740218042000a047d161040d0086010837d15aa00848e58b8f1792023c5608ad314ca1f0c0a189ed07fe183497e408f80420df436587070dee2e3c5e486f9239607340cc912701fe02b439c81e513da0b0416982cd260e0d3c09987a506120894348878f09e20c8c3548bc48043008456081b1171e07641b980211582205c1c0835d1f2e418c35389b504d500860ec802114ca2e3c81390b501a500860ec8189171e25a40108bc10246023c081412383b206245c78bb70246040e4f682e92605023e10581032236069c07084a50be2023c0a5402183b206245c78377004227b417480ed0ed607ca010cb8f0f8600845e441238c8a008610589690041034e5e280611791004655081b10021030e18e8f9a80231c3c069899d158a004455e86a907b203640b08ac10a8e13943f48793064e1eb419283090aba076410586f90dee079c00180c30c6e0b8453b838525ba0d441b8932481b32b141058ac11166151c35481d326de02640ec83730d76280c77d82e108e2376c0a980d901c2048a0e9cac50d52151c1058a7723262aa4302862d0f6a0f0c23d8aaf072e43dc55b40d38e1e2b140e980d31579074e1ec8ac122a622cc12881d303b1034e1ec8ac12002200c3d687fb0fe6034c56881d881a7050c1d48a76819b115c33f87b08137034c066400f801e026a092c00f0249074e00786108393003c2e341c5801e170a0dfc00f221d01fe007807e818f003c06341ab801e17420d4c00f09c1064e0078192834f003c3364195801e06520d1c00f0799068600785ee833f003c0fd4197801e45620c6c00f216d062e007909c830b003c5664183801e40ba0bfc00f0b25008e0078022810309bc25e82a3010105e627f850b038905960b285df0bba2ea20b2c60b1791058e06191c082af37c474b831f1c79038e6f880e31c7905566118c61063631420a6c5270dd505166258c4d17f104fe6dd8da709be346209ac059189e0a745f7412b9e160a846dd41298c7639ba085cbb90c422f22084cc930556333a083ce251f320c747e141019ece363414e8f3e81fb0b140a440f987e2065a075d04d25dd030e06182ad1f220a9c06140e99d963c141528d4881cf0a9c1b240e5983e133c5ee40d3854e0ab47c8831b1ecd0336061862306360aa46ba40c39b660aa46c1409d8c361e02041cf0d05563532039cf2f1acd00ae78b8f8302263e2a00fcf491f8a0a946ce401b97f6318418e8c50801b003400f88990036205c49c401f801a007c00d8939010623dc18591a50b16088410e857d04461afc17b91d50c6a194c34289210006042c2628f9b243a213a00fc00d003624e4361821f0446007c04e8898803f020c006801b127211b443791a5039643fc3f281610185006e006801b010600ac44c80e5003e006c366821d04460d7408082148057034407c8002803f003400d886f01060874111801f01ca226406881830e02072c079884f02c201cc7dc8185122e247407380ed2042248200fc00d00361b3411188f706ba0c2c23b401b8362003444c86cd010601b400f801b22a61aa4493401f8b1e08742be8223019a1ada00dc21d044601b48a989270056206200ace6b1c9a0a84699400d801a00540cf801b00ae0d7408080e8802b0034041819f003608741118719002a189c569801f01a60944335890481a705ac7108e090636206200fc21d044222ac0b5927f0006384414d8e08801b006c879801b0e22088c006866b003e21a41ae91ea803f006c00687110b1e15f4100801f0d6e03aa006c00d0036020c1288057112900ae3b68e86801b006c879800c802b006c38c86b1235a078c075400d802a0dd4445821d0446000c015915302ee03cc0f2800c8057020c84a8964802b020c9b281cb076614bc1ba8ba30f461e741b6831b0036087403687111c9900360748221043a003410f8223002a1bec37b80d31d8212f409982bd06320e7c6df8e0b194238440158e3081f3088402380f90df61bdc03140f9843a088c07586f91d66391c18d8e8481d708741118e4d1d120c6c75c40e9843a088c2a14085a59e000a00fc201074207340c684d50a36488c0bb81e9037e04a4134401b810603a4075801b003e22cc072806b84a2076200fcad326ca4c74443401b81d603a4042808301f2006c07e8251112a1b2c00f806a81fb1c041ba8ad321822102035c21d10c2139c44e906b21f6058445085c9091a15248ad888f09ea1ef43fd884500d633ac2e9828c803f1a8c9b2886109ce227400f83710dee1c1a00fc62b06be12340b084111141)) (q (ReplayFast.packedGroup 6 0xcd467340fb8e222b2c2ea81ab0d7e1b948d4832f01f6053203ac22b045e465c226407180e201d2084c7af0efa1fc43bd873b0b8201542cd83df0226179499a807a8057332c7c18f171f1600ac06781d680831bdc37d90871ff600fc472804104ce09fc0848f9302fe421c7fd803f11ca1bec020826704fe1bdc08486911f1a05bc7c3417fa10e3fec01f88e50df60104133827f0dee333c084c17f021233ca0bfc69102fe36d408d8f251fca075c7eb417f855636bc6d382ab02ef086c6ae41758f66115a0b7c21b1e3105966b9829f1b69010637b90870df601020aecbe50532317a0adc4ff0d2501ce14f808300e635ac10d8c8082ab09f4416414fa06608b20a6c3590bee0d7205bc0b7029a384c18d8e1a829b0c6429641338df61be404341319e0238bc18f8fe6825f3b34708831f1ebd042e0ad869d02ba10cc0fc41059dbe387418f8f9481eb1b549448dfa81db03b431f40f3809a315c076cc2f063631d2071c04d02a9025e365834e810f021c77280971f49036e2878e4c81b33bf47f1831f1c59025e18f8e2080af001404b800100ae126424089968153001453a800115c9025e04b8b83090a275204bc4990902274202bc097090a015a04bc005156a00045c140858006011c027822b00f302740268c0317e60c646054057800a266c00089d4809f000c02382b505ee0ac405d81df00ae013c50780e280af0134985404f85060ad4228870d0bf60d72010c04d0139006e7a28fbd054a365200bd1c9002e1bec0018001000a1a9c00d804f00ae41bc04280db06ba01e405482eb0042076455e809702c2036206dcc6501aa007c0f39087073902a67c98c4f01aa3cec15282a31b0a421c1de4085958a468c1758f9d1ed601e617f835a80af005c37d800300ae074c1ae801f1d32186c0ed84c0809f006c001806b000a015c1ae82131d31006e00b86fb0006006c0d8835c803701e400d820100c5006e03c801b009d01e61c081d4809f013c0f2847c803700342dd81c8802f472400b835d1d321bf40f181db0036085403c83712205006e00689b50b6e422400d9091030a05fc328870480f307940f1800304d6085400c831308be1a7c2e64017a392000c8a981b100d6082c00191c922a606c400b806b800201e4054806b133a263c042824880d7036c03540a9800a00045608abb1526021617586a906e6280a03cc001000a2b0c4cf812f158a468c2d64017a3921bf4006801720c6079c0ba816f267607ec1ad84c8802f1bf400685cb03ea1c143838229205a0afc16885b70626085400b814f06b5010e7a0831b1ebd00760f28080800300740218001235a1464006805e80030004874801d0152076456983752182010c03c8547105e021203cca2b00f20922054d0f300870074054800126ca1a8c1ba909515a60074874800d0e0203b48a9897b2182155402140ed803a00041ba90e9001a09240d1858281532b4c000837521d228c402b909516c5015e001915302ee0b6c35386f70df603cc0e981db083e020200ec05715a6007202bc00106ea015c23180a92392472c37b86350ca6454c84a8bc7177a1f0c20182488153118c001800103960dd496787a30f5620bc3ce90f50a5e151c2ad836f09020a4c1be91c923961bdc37c865322a602a40368bbe811f078c74c401d86fa472c8e486f9003a0dd40f580050426303c74f80030c32011a00ec003003a015c056401d80020dd4175870107121eac87a855b15ee12042318a4b07622972000c01d08c60004874800515a628b2000c01d03960dd487480050002023c4e490f300420bd425490f116b5023e03c801c80b700340cf4001803a1b0c1018355016a03b40008bd32142082c02d86f724a5016e668800b0026001493b86950042023c00182eb0df6016a047c287060d0006076801d016a0d5436185f3029a00040478287060e082c098408f800a0004010801d06aa1b0c2f98003029a1be405a927701da0c24101837502660a4c1b4879f0f4a4b3a000c08f003a0d5436185f3029a080c000800281db023c00e80b506aa064410186c306960b0c15b80f5029a49dc07640f5811e00741aa81910d864a1405a868d06960adc161820301db117c00140b586aa06440f7408f803a023c38c80b4811f000c00e819106aa1b0c1a68375000a00841758241011e082c2b98f6c811f04143618131011d0076001800501da00841758375003a0e143d387f315a643a40f5800526064d9482484fb0d461aa489a80f522a60edc7458a4681eb0f5c52f40ed803a00349b381a2803b0014102800506ea43a45b380ed003a000c07a81650d960df40a1805718923df438686f90c32098c7bd81f30215059600e8375070a1ea441187a50f1e00148748b6701da000c0c8830305fe008457d82270d960df438692db0c6a194c1a78bc306120c840b09329175205948b8401d800a43a45b380ed01ea000c170800505c62bec1a8801c81db00144f780ed05d2000a076c00506ea072c4f790e916ce03b4963420595a6299a07ac003000a43a45b381cb06ea081401082eb01ea4b1c533820b13de03b6076849f1785081600290e900ae2d9a101c1e509c507fe23a81e702ad07b680090c303d9071e37d8080826301341aa85270322071c8508bd3267205342bc813080f3003403c41fb8132064a0fac0e1001a172c90587050e0e) (ReplayFast.packedGroup 6 0x3b1a073c0e7066d05b60b68d10812f4b6c04b41658dc20a141ad413d8dc24d6a096c6870dc23ea208ec049023a01bc37281b502f901f6170813d00fa05946da80410d2206140968da7210a16c46d78d9d02aa099c0bb8c9280fb0b84155829d1eb601047f481870092161403e418785561a447eb908520c216c47f28fc502aa099c679818d1e4904b6024812c830b418471f812d8b0a048a073c0e702590606290831d25de0aac7034179887e38320b6cd9b063a361a0b5cd891aa2086c64240538d22360c6d98da51b36055464880f11b5a086c6ad82c7058a36dc0298d0482cf3d8c78a8cc504363d920b0c329047904ee3488041024a04ec21f829f090e368401b842b02aa32340ae8d5704aa04240788daa82bb0cc413381728277010409286911ada111c686831d1ac210ac0aa813b20ee05cc1988072827709fc1338072824b0a741558124826b15140c2831f1801029e0538074819f0f7c2e080cf0bcd04967ac81251c1e078c23541258d223d3418e8f471e7e0554660812520ee05cc7a983290662019c788812b8f62170412c908f20f50496019824d04fe099c13b8f5302123c42063cd71054636ca035c1c1000a02ac17f801b04260d5c1a881b901020d0403540a980063ff40f181e70151022e0f380e5097501fe00d8306809f079c02740698a4e0d5c0ce406182563d7a00bc0691322270403089d9000a005c4ec861f22a220ac35d8acf035e1b42034c06113b2270400281b1002f005c388902723862642030c00513aa01841248ad506e20bdc4e0806913ae205c329899100ae190a034c2f70c6a00144ea884f071613a403f89cf13a201a44e640618d7e031c030401793ae005c4ea808b1382061c35d9109049204940b085eb034a273488883470ff645544e7412593aa005c35d85eb139a0d1c835816d139d022e4ea89d70d96022c00b884f0336092427389cd082206540e8841b0981022e4ea89d7002e273c8aa87fb2222066c12484d509ce273428b8125132207341bf91cb0332022a092c84f233a05840e2411f9b5e352c1298d5c803b007403140dd8dca19e437340a98df60372053c123054a3fa403ecfa3063a38c203acf411c220c747af407184263a447468e55043632aa00dc07506060c0400d807d23aa140c288850d014e1b6c117882d1c7e08ac20681c300e2321a053c003014e089c03e8301003602a469e40a78c8e472c879807506022ba456c91d1204e29ba03ec0c90c8e000c180801b001a049438880a705624bc4058407580fa01d400680030602191c00d8125014e0ac405840a983ca38f203ec075000602a411381e703ca021472386811c9901d6180800300ea08bc4728e3f09e201f4054830303da09241cd85a7075101d6978868b00e901f60018301003602a408f807d0e22090a08fc005000247448798ac30c8e472c54986bb05c22aec354860081530c0408f91d10151047e8b7838100020c041be825114d9032e7848f5d054236e200dc647239643cc1ad400b8162006c215800b234e15b2005c0cb023e10ac058813500160a9478782b90cfa3742005cd5304ca239471f811120c2366c688857900160c7418b8d86826b032c10d811f8162047c15286911e85047e05886911b2103363be87f10eee1ecc1ef82bb0c420622065c42b01623d1c6cb8219234e1a442b68fb107be166c0668fc311ca3ff412682651c4a3c6c02a87af0eee032c3d9816708ad03363488fb10b361a8c0668e3f022241845388106819b0f7c12682651e36170406785e70d520332067c3df101a203c3d9873b0576033c01341198b3616642cb8fd481df0ac438440b3850e07f2056d27707c61bb200bc00312fa005c38880ad05d61c4c4c3800112ea0734059898309020f3a00bc97d01de00144c391c912f6453c4ba91c3002d03be4be86bf0002437c4ba40dd8dee083a046c4d509b64caa032d1a700ca0794032804501ba135426d817902fa0374032811f01de317a032c005023e046426a853f011a41fc225839b026a141c03284c709fe142428584d1005e097a09ac4d50a7e112c1cd80650d160602032c06517ce2fac2138be8823f037437c8c648233046408f86fb09aa023483f86f9031d047e99d811981ba317c06e84d509b6142c27f81190092469c08f4119a34e046429f84d5011a41fc22580dd02b61354046907f0db631645f28bd117f6317421683df02d6290208cc1e7008a1354046907f01de3fec08c40ef8456013e0f2804e81bb09dc1158277232e000c4728e3f09b2136c18b80090342068c1528058811b1a4406e80ef011a00fc0018fdb02aa0572046c4ff0a0e10342d88409027603bc06e808d0006421483b832b0bf2057491586f90269068e5ec8bed063a2f8a0d0cbff18e20c7462a419f98d62ff418e8c528277087429f84d509b6141c27f804902fa04ec206811d03c606a209dc4db09aa01240be809f1c7d03be28384ff234e1b6c20640dd8a0e13fc06e9281234e103206ec50709fe0374438840c81bb023428384ff24ee101c09d8003046e03ba046c21d09b613fc0cf80450456420c2d8808d01b9067e10e853f09b2141c27f844b1fb6465c01f840d0c5206820c6c11b03ad0616617854482ff34c468d831b1a4503be0f280ee81bb03740114089831a149c04440a180ba02820a9c65b02a505be0aa844e829b))) (q (q (ReplayFast.packedGroup 6 0x1b0c20e80f6801f149c006800f016a017a007c00f001a0d5c0f18089000201a429386bf0dd202b40f3800d03161bec14b80aa801f00341ab81e301120774000852700220a1c05986e70d5e003a008c00d06ae078c044800100d2149c30b9169031610840d4400f8a12003482881be800f017411d866f01f222f2000c0030df21bdc0078001000e00440f181e500ee112403889b500160ca4348815502ba005c00d8029054a3cbc0418f331976096401040299a9e02f46be8d791906008602a80cd2365006e1558072802f1a4400b812504ae36ac6d08c8d1aae00dc0844017805635fa008c00103c6001c00086f90dee0044348908d09e2186c0f281db089615140d081a3033e0aac21681450735004600380010df21bdc30d81e503b6058c2a280eb009a148a003c0110c3600040ed800700ca1512003c0010022078c00386f701c6035c10a40118002079400386f9001e002a003c021002209dc00086f90dee006c17f81db000e186c15a82b10a8a14243864007800a084c1a8835722a60794063806b002e001c01480b115462d2c8fa8b90805300143548a9f00da2e22010c00104020734342835d07ca3eea008c00100fe082c014400180660044000802105fe00a638783628043004401982ff0042011437c800f0016002471e4001812e00440108033001a0ad400081e903a2073c0cb82b10bf61c32000c61b000212ea013c2771c7d004601380470dee009c0108011001e1be402280010052014c15581e903a24bdc01f8033005a1a4484681670fda0912014c3dd00f6035c15580b68023008402280270df2004401883dc8023077401080330df238fc024801102aa0264014842a8023012401080330292025c06092f68003008401980450df2003426d854103d20004072808d1c7e01240428192800300842a081e909aa136c28385090a1613fc019810d008a009c0078065005e2f746138c2303ee2fc41528115015e01645e6814b0cca0ad43458c251856012c32b817d00221c3c00080fe810b02644164071827605ec080831d02f100860648033004e1bdc02380210176037c97b808a8067009c37b803300e2011c05d81e7141e03d2038c033004e008601080468067009c0078033010a026c03f8277234e06f41328691000a07a40e680708137011c0328ff101a9021602280270dee011c60180d7028603d2019c6f9041a00cc00786f70df2009c02280850d2238fc1268d2b1a4e04a40aa826718f602fc68e4097808e009a019c00f0dee1be40138045010a025c71f824d0d220aac73a8e71006604a40aa82671952042472840978df20832042c085041a0aac023908d0ff2092a042c07b008e42346988d23063a341a029d08d02da0554348800903d20934133805303a24bdc0128085063a34546858d13021231e2042c16b1b1501ee6a480e507ba342418e80d71a75011637b86f9004e0ab403d87ff044a01140f480c5199205fa022c6f70df2009c03d87ff055a01140268142808b1bdc022814280f70a8c03d802108d501ee154822503ce021405b404597c60c6c5f6402d855e03f2013c0270df21bdc7598c171c8e0c7c6fb81430d41009e37c86f7001e1a4404b824d1d5e3acc60b8ea502323a4c13b827d04ce32c472b8027008a00b408691cf084a044a016c05507be00b4385807a804f32c4696809b004d00a630d92f700520cfc36940bf805a0422013c3df019e009c35481750e6d02c655f80011719027601683df00aa1dd411e409b9cee34b408d8cb0812f04442bc822b1c7e002439986f90dee18f44028eb2801f003c001408b81ea079c0bf400f8dee022c43881e503ce003c10a86e1012e061c142812d232604f204bc08b10e2003c0f380b701361874154852303ce025a04dc08b10e2079c00786f90342025e04e818901860782045c00f011603c436d804102d205b42b382ab0df2041a045c6f90dee025c045800f042a02fc04d8163030202da04bc00f015602c409e816503220df43658096811703a4045414383ba4c2a074c0bf03ba1bdc071930a817f003c09e816506fa1b2c0d3870c8117003c37b809b0063186c045400f809a035c388870f0dee003c36d80e903ce079401880bf02ad00c636d8187006103a6001800f0db61be40748187016103a6001800f0db61be4388870f016202fe142812d027a059405f93392651031e07480c705420ab47ac400f80061be400785b101e20612007c0030e221be402681430e1e1bdc002823f015606240ef81e703ca02e42a281e1063e05dc07083b909e2003c3658333065e114421183bf08b211840a8851303761014294400f801a0d74189800f0c1105de0f080ab04d213c40bb84df0491050e086814301e2061c0c781e5031a1be4055418f800604340a1818701e21be4232818d809a006430c832f08a106260b1809d1ee9061e3438285060d050e001818703ca076c0a186db0df2013435e85448287079400181430df242342154187821a06340184143809a1be411f80d7803218648e5403180061bdc0ab803101ae1a1c183814320c5035e0ab81e703fe08340c380d70f7100c637b815703ce000c0c481ff041a00648e580310f71062600186f920c6449c0c482b5239506362d892770db6420c2ca4189800a084c23e41878afe160413c40eb863e03aa0c2d083085505de76a8ef5053e) (ReplayFast.packedGroup 5 0x34646d38daf1aba04ac033402783ce012401380288057013c7f4402383ca036a006c0010019006600d80010045005e0038001196e328418f8cf4802742bc03140078002001c00981e51d31004e01780070059002600d80011ebe3fa414f8f94800f004c00381370272426c001801b000239ac0158e4c800f004c0f280010012005c0038c1b007600cc19a801906c61b7c05040198032004a019c0170d4e001a015c29b1cf9001e00981e50002426c00386c68013004c0f280172136001c000800902161b1a004c00900560d6c0d681bb0026079484d803b000e000472686c718360cc419a805d1cb6144c05283d307ee0f241fa8eb124be3ab46e480570b3900ae00981e50033426c00d8001050639ac73e8e4d0536000a00bc01303ca000400380132136036a009c007005e00040198013007e49dc01583e30af2048c00b801906c5005e00b823520d1006601780010079004e01780070002346400d8d4b063e36ec0e3802f000e00640008d191a960c7c6dd80350066004c01ec1b71a65004e00980011a960d644128329066236bc6ae811f0b82183c91a40138036000405140078366001c0f3803306c5001e0f3802f015206cc000803306b21b0c00391e31a9649dc25680130239001e36181b3022e00f41998faf0a32001a019c01b00020a0c13e80a2805f00bc001403180360004030402f800200bc00d80c901020244021803300fe0a0c37d8031052a0a840f18e4c808700cc01780c9003600040018091050e01fa01bc35900120d6a019c02f0192006c00080030122050400a4031803600047668043025e05647a481150e7a0534037402fa34e032401f800300533f6c014402d80023672015c27d24e900a600d800100fa3e4c1198d84804701d4091829d020500860f88171023604fa00dc01b0005003e000800f0529006e00d8001056a03ba00dc00100421bec020801b0129008601080010f72142433a82cb0e0d008600086fc8037000400d8c970df9006e0f381e5008201e200cc0011b1e352c18c8d18802f002400080dc801f0cbc043400980b60022006cebd063e3c9a004c00f001a00042d4800902e6000c008c22b0002465c71f80a6801b003400780010b5203b400186850022079c04a87b9012100460008087062600642bc85870dfa18cc082809101c20b9a006c00d0a4e03ea007c52700020d5c00780110dce45a40e1828105290046008800f00020d5c0de81db02b601a4006814f03150046000852700221afc05940118002000c0b7800f024200340498183013e01a41ab818b0df61aac008833702be0d0c0738023053e127402c80b88023149c18983170462)) (q (ReplayFast.packedGroup 4 0x8ac857802b0011002e37d801c800f000c00d80011e9200147e386fb1f8a007c15190871de10016000800500060034007827b000e3de414e829f049d001e000827b000e1b6c00d800100163f14027822a800f000413d86db0d221a8c003919704ca336c78e8e291f664bac7e0831d08ae3e743d889b5211e0582007c0050002023a006c01b00023d22002c0030d460004009800503ce008a002c0010d46004c079801b000a024400a808103c6076c0998017026a003c126826d050a04c42cc800d0032032c01080d9004a109434d811301a10096000801b010202443398007000a014481685b5062603442058329021e0272010c673028e10e4993401983c6000400d8091001e09b400682850262093400b80810266076c07980050c6a006409380d90d06051c266902d08b610cc069400d8002003470540198002006c04080f3084a10e434d80d901a200e40a9400f8002006c04081e3026600dc00783350e0d004e351801b0026006413b801199ba0042009c01b000207940094019804e03c434886a3000e006c0008019005226d466e815d004a0ca4126802d005e00cc01a85a500423d5414e8f8c806b001c00d800119860a74667402187be027411e80210eee1ecc1d1403380360004789829d1e3100be00d80011e9e0a747c3402d9926) (q (ReplayFast.packedGroup 1 0x140038009003600040058005000e0024000803103ca3ae2004c01b001217fc13b85bb00210026004801b000201047ca8f5f053a36ea004c001210e) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31485 : (runProg 6 (evenMask 217) (s31485,get4 s31485 0) p31485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h44 h63 h64 h78 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z804 78),Z4934,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1880,(R Z6230 u64 64),Z1880,Z1880⟩,⟨Z2677,Z7190,Z2677,Z2677⟩⟩,⟨⟨Z167,Z4100,Z167,Z167⟩,⟨Z1031,(R Z5214 u86 86),Z1031,Z1031⟩,⟨Z2057,Z6718,Z2057,Z2057⟩,⟨Z2881,(R Z7347 u16 16),Z2881,Z2881⟩⟩,⟨⟨Z335,Z4484,Z335,Z335⟩,⟨(R u87 Z1234 87),(R Z5446 u86 86),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2228 107),Z6897,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 Z3244 127),(R Z7482 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u43 Z516 43),Z4743,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z5768 u96 96),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R u113 Z2512 113),Z6979,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3517,Z7668,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4963 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1936 109),Z6306,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2750,(R Z7247 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z188,Z4222,Z188,Z188⟩,⟨Z1101,(R Z5273 u96 96),Z1101,Z1101⟩,⟨Z2077,(R Z6763 u64 64),Z2077,Z2077⟩,⟨(R Z2942 u125 125),(R (R Z7376 u16 16) u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4562 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R Z5476 u86 86),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u107 Z2275 107),(R Z6920 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3317,Z7548,Z3317,Z3317⟩⟩,⟨⟨Z567,(R Z4784 u86 86),Z567,Z567⟩,⟨Z1754,Z5798,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z7018,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3613,Z7719,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z967 87),Z5021,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1982,Z6434,Z1982,Z1982⟩,⟨(R u127 Z2818 127),(R Z7300 u16 16),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4274 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1184 87),Z5303,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2093,Z6814,Z2093,Z2093⟩,⟨(R u107 Z3033 107),Z7412,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z396,Z4600,Z396,Z396⟩,⟨Z1398,(R Z5664 u96 96),Z1398,Z1398⟩,⟨(R u109 Z2324 109),Z6939,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3372,(R Z7587 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z614,(R Z4839 u96 96),Z614,Z614⟩,⟨(R u43 Z1789 43),Z5843,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R Z7053 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3656,(R (R Z7762 u28 28) u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1008,Z5043,Z1008,Z1008⟩,⟨Z2034,(R Z6562 u28 28),Z2034,Z2034⟩,⟨Z2852,(R (R Z7322 u16 16) u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z288 78),(R Z4336 u86 86),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1201,(R Z5375 u96 96),Z1201,Z1201⟩,⟨(R Z2176 u44 44),Z6865,(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨Z3096,(R Z7434 u28 28),Z3096,Z3096⟩⟩,⟨⟨Z459,Z4678,Z459,Z459⟩,⟨(R Z1464 u96 96),Z5694,(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨Z2480,Z6960,Z2480,Z2480⟩,⟨Z3439,(R Z7633 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u78 Z708 78),Z4876,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1856,Z6054,Z1856,Z1856⟩,⟨Z2648,Z7159,Z2648,Z2648⟩,⟨Z3708,(R Z7839 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z812,Z4945,Z812,Z812⟩,⟨Z1885,(R Z6246 u16 16),Z1885,Z1885⟩,⟨Z2681,(R Z7201 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z175,Z4108,Z175,Z175⟩,⟨Z1035,(R Z5218 u86 86),Z1035,Z1035⟩,⟨Z2061,Z6725,Z2061,Z2061⟩,⟨Z2885,(R (R Z7352 u16 16) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u87 Z346 87),Z4494,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1254,(R Z5450 u86 86),Z1254,Z1254⟩,⟨(R u107 Z2233 107),Z6902,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7487 u64 64),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u43 Z531 43),Z4747,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5774 u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),Z6985,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3547,Z7674,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z906,Z4995,Z906,Z906⟩,⟨Z1956,Z6334,Z1956,Z1956⟩,⟨(R u126 Z2768 126),(R (R Z7256 u28 28) u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z192,Z4229,Z192,Z192⟩,⟨Z1108,Z5281,Z1108,Z1108⟩,⟨Z2081,(R Z6767 u16 16),Z2081,Z2081⟩,⟨(R u26 Z2962 26),(R Z7383 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z380,(R Z4567 u96 96),Z380,Z380⟩,⟨Z1360,(R Z5483 u86 86),Z1360,Z1360⟩,⟨Z2294,(R Z6926 u16 16),Z2294,Z2294⟩,⟨Z3322,Z7567,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4793,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1769,Z5808,Z1769,Z1769⟩,⟨(R u49 Z2532 49),Z7023,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3617,(R Z7743 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z979 87),Z5025,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1993 u110 110),Z6462,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u87 Z2823 87),(R Z7304 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z247,Z4292,Z247,Z247⟩,⟨(R u87 Z1188 87),(R (R Z5317 u86 86) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2097,Z6823,Z2097,Z2097⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7419,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z400,Z4624,Z400,Z400⟩,⟨Z1409,(R Z5668 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2331 45),Z6944,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,(R (R Z7596 u28 28) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z618,Z4844,Z618,Z618⟩,⟨(R u107 Z1815 107),Z5863,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3672,Z7803,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z139,Z4074,Z139,Z139⟩,⟨Z1018,Z5051,Z1018,Z1018⟩,⟨(R Z2044 u111 111),Z6638,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2864 u64 64),(R Z7330 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z304,(R Z4348 u86 86),Z304,Z304⟩,⟨Z1215,(R Z5379 u96 96),Z1215,Z1215⟩,⟨Z2201,Z6871,Z2201,Z2201⟩,⟨Z3101,(R Z7447 u28 28),Z3101,Z3101⟩⟩,⟨⟨(R u26 Z473 26),Z4694,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R u29 Z1487 29) u30 30),Z5702,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R (R Z2484 u110 110) u111 111),Z6965,(R (R Z2484 u110 110) u111 111),(R (R Z2484 u110 110) u111 111)⟩,⟨Z3464,Z7641,Z3464,Z3464⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4890,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R Z1862 u44 44),Z6078,(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨Z2659,(R Z7174 u16 16),Z2659,Z2659⟩,⟨Z3715,(R Z7851 u64 64),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z821,(R Z4954 u86 86),Z821,Z821⟩,⟨Z1889,(R Z6266 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2708 113),(R Z7226 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z179,(R Z4194 u86 86),Z179,Z179⟩,⟨Z1040,Z5252,Z1040,Z1040⟩,⟨Z2065,Z6729,Z2065,Z2065⟩,⟨Z2889,(R (R Z7357 u16 16) u28 28),Z2889,Z2889⟩⟩,⟨⟨Z356,Z4502,Z356,Z356⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5466 u86 86) u96 96),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2240 107),(R Z6907 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7497,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4774 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5780 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6994 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3569,Z7683,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u90 90),Z4999,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,⟨(R u126 Z2777 126),(R Z7289 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4236,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1176 87),Z5289,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2085,(R Z6775 u16 16),Z2085,Z2085⟩,⟨(R u126 Z2984 126),(R (R Z7391 u16 16) u64 64),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z386,(R Z4573 u96 96),Z386,Z386⟩,⟨Z1388,(R Z5490 u86 86),Z1388,Z1388⟩,⟨(R u45 Z2301 45),(R Z6930 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,Z7572,Z3337,Z3337⟩⟩,⟨⟨Z604,(R (R Z4803 u86 86) u96 96),Z604,Z604⟩,⟨Z1774,Z5823,Z1774,Z1774⟩,⟨(R u113 Z2552 113),Z7031,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,(R Z7750 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,(R Z4012 u96 96),Z88,Z88⟩,⟨Z992,Z5031,Z992,Z992⟩,⟨Z2017,(R Z6494 u28 28),Z2017,Z2017⟩,⟨(R u127 (R u87 Z2831 87) 127),(R Z7308 u16 16),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R Z268 u14 14),Z4300,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1192 87),(R Z5321 u86 86),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2101,Z6833,Z2101,Z2101⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7424 u28 28),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z404,Z4636,Z404,Z404⟩,⟨Z1447,Z5676,Z1447,Z1447⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6948,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3394,Z7619,Z3394,Z3394⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4861 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1833,(R Z5990 u28 28),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z7097 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3682,(R Z7826 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z158,(R Z4083 u96 96),Z158,Z158⟩,⟨Z1022,Z5199,Z1022,Z1022⟩,⟨Z2049,Z6694,Z2049,Z2049⟩,⟨Z2869,(R Z7336 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z323 u23 23),(R Z4356 u86 86),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1219,Z5392,Z1219,Z1219⟩,⟨(R Z2206 u110 110),Z6878,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7452 u28 28) u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z489,Z4710,Z489,Z489⟩,⟨Z1572,(R Z5756 u96 96),Z1572,Z1572⟩,⟨(R u49 Z2495 49),Z6969,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,(R Z7647 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z748 u16 16),(R Z4922 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1867,Z6110,Z1867,Z1867⟩,⟨Z2665,(R (R Z7178 u16 16) u28 28),Z2665,Z2665⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4959 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),(R Z6282 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),Z7234,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z184,(R Z4214 u96 96),Z184,Z184⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5268 u96 96),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2069,Z6744,Z2069,Z2069⟩,⟨Z2893,(R (R (R Z7361 u16 16) u28 28) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z363,(R Z4555 u96 96),Z363,Z363⟩,⟨(R u26 Z1315 26),(R (R Z5470 u86 86) u96 96),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2271 107),(R Z6916 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3301 126),(R Z7511 u64 64),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4778,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1742,Z5791,Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R Z6998 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3575,(R Z7693 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z958 u23 23),(R Z5015 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1972,(R Z6410 u28 28),Z1972,Z1972⟩,⟨(R (R Z2811 u23 23) u63 63),(R Z7295 u16 16),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4244,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1180 87),Z5295,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2089,Z6800,Z2089,Z2089⟩,⟨Z2999,(R (R Z7397 u16 16) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z391,(R Z4578 u96 96),Z391,Z391⟩,⟨Z1392,(R Z5499 u86 86),Z1392,Z1392⟩,⟨(R u45 Z2310 45),Z6934,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3353,Z7576,Z3353,Z3353⟩⟩,⟨⟨Z610,(R Z4807 u86 86),Z610,Z610⟩,⟨Z1780,Z5829,Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R Z7035 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,(R Z7757 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4032,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,Z5037,Z999,Z999⟩,⟨Z2025,(R Z6542 u28 28),Z2025,Z2025⟩,⟨Z2843,(R Z7318 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4330 u86 86) u96 96),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1196 87),(R Z5353 u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6844 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3083,Z7430,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z440 65),Z4660,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1460 u90 90) u96 96),Z5687,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6956,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3433,Z7628,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z699 78),(R Z4865 u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1847,Z6034,Z1847,Z1847⟩,⟨Z2642,Z7114,Z2642,Z2642⟩,⟨Z3688,Z7834,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z163,Z4090,Z163,Z163⟩,⟨Z1027,Z5205,Z1027,Z1027⟩,⟨Z2053,Z6714,Z2053,Z2053⟩,⟨Z2875,(R Z7340 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z331,(R Z4476 u96 96),Z331,Z331⟩,⟨(R Z1224 u23 23),Z5408,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2223 43),Z6886,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z7475,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨Z500,(R Z4736 u86 86),Z500,Z500⟩,⟨(R u29 Z1584 29),(R Z5762 u96 96),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2508 113),Z6975,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,(R (R Z7651 u28 28) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z773 u111 111),Z4930,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1875,Z6186,Z1875,Z1875⟩,⟨Z2673,(R Z7185 u16 16),Z2673,Z2673⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u78 Z805 78),(R Z4937 u86 86),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1882,(R Z6234 u16 16),Z1882,Z1882⟩,⟨Z2678,(R Z7192 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z172,Z4102,Z172,Z172⟩,⟨Z1032,(R Z5215 u86 86),Z1032,Z1032⟩,⟨Z2058,Z6719,Z2058,Z2058⟩,⟨Z2882,(R Z7348 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u87 Z336 87),Z4488,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1237 87),(R Z5447 u86 86),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2229 107),Z6898,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 Z3246 127),Z7483,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u43 Z519 43),Z4744,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5769 u96 96),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2513 113),Z6980,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3524,Z7669,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4992 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,(R Z6310 u28 28),Z1939,Z1939⟩,⟨(R Z2755 u62 62),(R Z7249 u28 28),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z189,Z4224,Z189,Z189⟩,⟨Z1102,(R Z5274 u96 96),Z1102,Z1102⟩,⟨Z2078,(R Z6764 u16 16),Z2078,Z2078⟩,⟨Z2946,(R Z7377 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z377 u16 16),(R Z4564 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),(R Z5477 u86 86),(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u107 Z2276 107),(R Z6921 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z4789 u96 96),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1755,Z5802,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z7019,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3614,(R Z7729 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z968 87),Z5022,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1988,Z6442,Z1988,Z1988⟩,⟨(R u87 Z2820 87),(R Z7301 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4276 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1185 87),Z5304,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2094,(R Z6817 u64 64),Z2094,Z2094⟩,⟨(R u107 Z3035 107),(R Z7413 u28 28),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z397,Z4604,Z397,Z397⟩,⟨Z1399,(R Z5665 u96 96),Z1399,Z1399⟩,⟨(R u109 Z2326 109),Z6940,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z615,Z4840,Z615,Z615⟩,⟨(R u43 Z1792 43),Z5844,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R Z7056 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3658,(R Z7764 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1011 u28 28),Z5044,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z2038,(R (R Z6565 u28 28) u64 64),Z2038,Z2038⟩,⟨Z2853,(R Z7325 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z291 78),(R Z4337 u86 86),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1212,(R Z5376 u96 96),Z1212,Z1212⟩,⟨(R Z2177 u44 44),(R Z6868 u64 64),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨Z3098,Z7440,Z3098,Z3098⟩⟩,⟨⟨(R u26 Z462 26),Z4680,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R Z1465 u90 90) u96 96),Z5695,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨Z2481,(R Z6961 u28 28),Z2481,Z2481⟩,⟨Z3460,Z7636,Z3460,Z3460⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4877,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R Z1858 u44 44),Z6058,(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨Z2649,(R Z7162 u64 64),Z2649,Z2649⟩,⟨Z3710,(R Z7842 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z814 78),Z4946,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1886,(R Z6250 u16 16),Z1886,Z1886⟩,⟨(R u49 Z2682 49),(R Z7214 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z176,Z4110,Z176,Z176⟩,⟨Z1036,(R Z5219 u86 86),Z1036,Z1036⟩,⟨Z2062,Z6726,Z2062,Z2062⟩,⟨Z2886,(R (R Z7354 u16 16) u28 28),Z2886,Z2886⟩⟩,⟨⟨Z348,Z4496,Z348,Z348⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5451 u86 86),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u107 Z2234 107),Z6903,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7488 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R u107 Z542 107),Z4748,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5775 u96 96),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),Z6987,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3550,Z7678,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z930 u86 86) u90 90),Z4996,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1959,Z6338,Z1959,Z1959⟩,⟨(R u126 Z2771 126),Z7279,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z193,Z4230,Z193,Z193⟩,⟨Z1111,Z5282,Z1111,Z1111⟩,⟨Z2082,(R (R Z6769 u16 16) u28 28),Z2082,Z2082⟩,⟨(R u126 Z2973 126),(R Z7384 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z382,(R Z4568 u96 96),Z382,Z382⟩,⟨(R Z1383 u28 28),(R Z5484 u86 86),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2297 45),(R Z6927 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4794,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1770,Z5817,Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z7027,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3618,(R Z7746 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,Z5026,Z986,Z986⟩,⟨(R Z1994 u110 110),Z6466,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u127 Z2827 127),(R Z7305 u16 16),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z251,Z4294,Z251,Z251⟩,⟨(R u87 Z1189 87),(R Z5318 u86 86),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2098,Z6825,Z2098,Z2098⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7421,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z401,Z4626,Z401,Z401⟩,⟨Z1410,(R Z5669 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2334 45),(R Z6945 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3388,Z7608,Z3388,Z3388⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4845,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u107 Z1818 107),(R Z5966 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z7070,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3675,Z7818,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,⟨Z1019,(R Z5193 u86 86),Z1019,Z1019⟩,⟨(R Z2046 u111 111),Z6646,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2865 u64 64),(R (R Z7331 u16 16) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z307,(R Z4350 u86 86),Z307,Z307⟩,⟨Z1216,Z5384,Z1216,Z1216⟩,⟨(R Z2202 u110 110),Z6872,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3102,(R Z7448 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u26 Z475 26),Z4696,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5753 u96 96),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R (R Z2485 u110 110) u111 111),Z6966,(R (R Z2485 u110 110) u111 111),(R (R Z2485 u110 110) u111 111)⟩,⟨Z3465,(R Z7642 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z724,Z4891,Z724,Z724⟩,⟨(R Z1863 u44 44),Z6086,(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨Z2661,(R Z7175 u16 16),Z2661,Z2661⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z828 u96 96),(R (R Z4956 u86 86) u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1890,(R Z6270 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z7227,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z181,(R Z4196 u86 86),Z181,Z181⟩,⟨Z1042,Z5253,Z1042,Z1042⟩,⟨Z2066,(R Z6730 u64 64),Z2066,Z2066⟩,⟨Z2890,(R (R Z7358 u16 16) u28 28),Z2890,Z2890⟩⟩,⟨⟨Z357,Z4504,Z357,Z357⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5467 u86 86) u96 96),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6910,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7500 u64 64),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4775,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5783 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6995 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3570,(R Z7684 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z934 u86 86) u90 90),(R Z5012 u96 96),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1967,(R Z6398 u64 64),Z1967,Z1967⟩,⟨(R Z2783 u86 86),(R Z7292 u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u1 Z206 1),Z4238,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1177 87),Z5292,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2086,(R (R Z6778 u16 16) u64 64),Z2086,Z2086⟩,⟨Z2986,(R Z7393 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z387,(R Z4574 u96 96),Z387,Z387⟩,⟨Z1389,(R Z5494 u86 86),Z1389,Z1389⟩,⟨(R u45 Z2307 45),(R (R Z6931 u16 16) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3339,Z7573,Z3339,Z3339⟩⟩,⟨⟨Z605,(R Z4804 u86 86),Z605,Z605⟩,⟨Z1775,Z5824,Z1775,Z1775⟩,⟨(R u113 Z2553 113),Z7032,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3633,(R (R Z7753 u28 28) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4016,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z993,Z5032,Z993,Z993⟩,⟨Z2018,Z6506,Z2018,Z2018⟩,⟨(R u127 (R u87 Z2833 87) 127),(R Z7309 u16 16),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4322 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1193 87),(R Z5322 u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6838 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3076 u28 28) u44 44),Z7426,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z405,Z4640,Z405,Z405⟩,⟨Z1448,Z5681,Z1448,Z1448⟩,⟨Z2435,(R Z6949 u28 28),Z2435,Z2435⟩,⟨Z3395,Z7623,Z3395,Z3395⟩⟩,⟨⟨(R u109 Z657 109),(R Z4862 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z6006,Z1837,Z1837⟩,⟨Z2628,(R Z7108 u28 28),Z2628,Z2628⟩,⟨Z3683,Z7827,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z159,(R Z4084 u96 96),Z159,Z159⟩,⟨Z1024,Z5202,Z1024,Z1024⟩,⟨Z2050,(R Z6698 u64 64),Z2050,Z2050⟩,⟨Z2870,(R Z7337 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z328,(R Z4358 u86 86),Z328,Z328⟩,⟨Z1220,Z5393,Z1220,Z1220⟩,⟨(R u43 Z2216 43),(R Z6880 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7464,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u78 Z492 78),Z4712,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1573 29),(R Z5757 u96 96),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u49 Z2505 49),(R Z6970 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,(R Z7648 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z749 u16 16),(R Z4927 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1869,(R Z6170 u16 16),Z1869,Z1869⟩,⟨Z2670,(R Z7180 u16 16),Z2670,Z2670⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4960 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),(R (R Z6290 u16 16) u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2726 113),Z7236,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z185,(R Z4216 u96 96),Z185,Z185⟩,⟨Z1096,(R Z5269 u96 96),Z1096,Z1096⟩,⟨Z2072,(R Z6747 u64 64),Z2072,Z2072⟩,⟨(R u49 Z2902 49),(R Z7371 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z365,(R Z4556 u96 96),Z365,Z365⟩,⟨(R u26 Z1316 26),(R Z5473 u86 86),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2272 107),(R Z6917 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3302 126),(R Z7527 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4779,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1743,Z5792,Z1743,Z1743⟩,⟨(R u49 Z2525 49),(R Z6999 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3578,(R Z7695 u28 28),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z959 u23 23),(R Z5016 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1973,Z6422,Z1973,Z1973⟩,⟨(R (R Z2812 u23 23) u63 63),(R Z7296 u16 16),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4254 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1181 87),Z5298,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2090,Z6806,Z2090,Z2090⟩,⟨(R u43 Z3009 43),Z7407,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z392,(R Z4580 u96 96),Z392,Z392⟩,⟨Z1393,(R Z5500 u86 86),Z1393,Z1393⟩,⟨(R u45 Z2311 45),Z6935,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3357,(R Z7577 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z611,(R Z4808 u86 86),Z611,Z611⟩,⟨Z1781,Z5838,Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z7036 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3652,(R (R Z7758 u28 28) u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,Z5038,Z1001,Z1001⟩,⟨Z2026,(R Z6545 u28 28),Z2026,Z2026⟩,⟨Z2846,(R (R Z7319 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z275 78),(R (R Z4331 u86 86) u96 96),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1197 87),Z5358,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6847 u28 28) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3087,Z7431,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z446 65),Z4664,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1461 u90 90) u96 96),Z5688,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6957,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3434,(R Z7629 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z4868,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1849,(R Z6038 u16 16),Z1849,Z1849⟩,⟨Z2645,(R Z7117 u64 64),Z2645,Z2645⟩,⟨Z3691,Z7835,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z164,Z4092,Z164,Z164⟩,⟨Z1028,(R Z5210 u86 86),Z1028,Z1028⟩,⟨Z2054,(R Z6715 u16 16),Z2054,Z2054⟩,⟨Z2877,(R Z7341 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u87 Z332 87),Z4478,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1226 u23 23),Z5409,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2224 43),Z6887,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z7477,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R u78 Z503 78),Z4739,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u87 Z1615 87),(R Z5763 u96 96),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2509 113),Z6976,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7663,Z3505,Z3505⟩⟩,⟨⟨(R Z774 u111 111),Z4931,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1876,(R Z6194 u28 28),Z1876,Z1876⟩,⟨Z2674,(R Z7186 u16 16),Z2674,Z2674⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z807 78),(R Z4942 u96 96),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1883,(R Z6238 u16 16),Z1883,Z1883⟩,⟨Z2679,Z7195,Z2679,Z2679⟩⟩,⟨⟨Z173,Z4104,Z173,Z173⟩,⟨Z1033,(R Z5216 u86 86),Z1033,Z1033⟩,⟨Z2059,Z6720,Z2059,Z2059⟩,⟨Z2883,(R Z7349 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u87 Z340 87),Z4490,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1246,(R Z5448 u86 86),Z1246,Z1246⟩,⟨(R u107 Z2230 107),Z6899,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7484,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u43 Z521 43),Z4745,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5770 u96 96),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6981 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3545,Z7670,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z883,Z4993,Z883,Z883⟩,⟨Z1943,Z6322,Z1943,Z1943⟩,⟨(R Z2756 u62 62),(R Z7253 u28 28),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z190,Z4226,Z190,Z190⟩,⟨Z1105,Z5277,Z1105,Z1105⟩,⟨Z2079,(R Z6765 u16 16),Z2079,Z2079⟩,⟨(R u26 Z2950 26),(R Z7379 u16 16),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4565 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R Z5478 u86 86),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u107 Z2277 107),(R (R Z6922 u16 16) u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3319,(R Z7563 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4791,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1756,Z5803,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z7020,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3615,(R Z7732 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,Z5023,Z970,Z970⟩,⟨(R Z1990 u110 110),(R Z6446 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u127 Z2821 127),(R Z7302 u16 16),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4284,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1186 87),Z5307,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2095,Z6818,Z2095,Z2095⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7415,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z398,Z4608,Z398,Z398⟩,⟨Z1407,(R Z5666 u96 96),Z1407,Z1407⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z6942,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,⟨Z3375,(R Z7592 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z616,Z4841,Z616,Z616⟩,⟨(R u43 Z1801 43),Z5853,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2602 113),(R (R Z7058 u16 16) u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3660,(R (R Z7765 u28 28) u64 64),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,Z5047,Z1016,Z1016⟩,⟨Z2041,(R (R Z6566 u28 28) u64 64),Z2041,Z2041⟩,⟨(R Z2861 u64 64),(R Z7327 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4338 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1213,(R Z5377 u96 96),Z1213,Z1213⟩,⟨(R Z2178 u44 44),Z6869,(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨Z3099,(R Z7443 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z463,Z4682,Z463,Z463⟩,⟨(R u29 Z1477 29),Z5698,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2482 u110 110) u111 111),Z6963,(R (R Z2482 u110 110) u111 111),(R (R Z2482 u110 110) u111 111)⟩,⟨Z3462,Z7638,Z3462,Z3462⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4883,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R Z1859 u44 44),(R Z6062 u28 28),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨Z2651,(R Z7166 u64 64),Z2651,Z2651⟩,⟨Z3712,(R Z7845 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z816 78),Z4947,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1887,(R (R Z6254 u16 16) u28 28),Z1887,Z1887⟩,⟨(R u49 Z2688 49),Z7215,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z177,Z4112,Z177,Z177⟩,⟨Z1038,Z5249,Z1038,Z1038⟩,⟨Z2063,Z6727,Z2063,Z2063⟩,⟨Z2887,(R (R Z7355 u16 16) u28 28),Z2887,Z2887⟩⟩,⟨⟨Z353,Z4498,Z353,Z353⟩,⟨(R u29 (R u26 Z1261 26) 29),(R (R Z5464 u86 86) u96 96),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u107 Z2238 107),Z6904,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7489,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4769 u86 86),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5776 u96 96),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z6988,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3563,(R Z7681 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z931 u86 86) u90 90),Z4997,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1962,Z6342,Z1962,Z1962⟩,⟨Z2772,(R Z7282 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z194,Z4232,Z194,Z194⟩,⟨Z1114,Z5286,Z1114,Z1114⟩,⟨Z2083,(R Z6773 u16 16),Z2083,Z2083⟩,⟨(R u126 Z2978 126),(R (R Z7387 u16 16) u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z383,(R Z4570 u96 96),Z383,Z383⟩,⟨(R Z1385 u28 28),(R Z5488 u86 86),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2299 45),(R Z6928 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,Z7570,Z3327,Z3327⟩⟩,⟨⟨Z599,Z4795,Z599,Z599⟩,⟨Z1771,Z5818,Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z7029,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,(R (R Z7747 u28 28) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z5029,Z989,Z989⟩,⟨(R Z1995 u110 110),Z6486,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u127 (R u87 Z2828 87) 127),(R (R Z7306 u16 16) u64 64),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨Z257,Z4296,Z257,Z257⟩,⟨(R u87 Z1190 87),(R Z5319 u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2099,Z6826,Z2099,Z2099⟩,⟨Z3052,(R Z7422 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z402,Z4628,Z402,Z402⟩,⟨Z1411,Z5674,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6946,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3390,Z7614,Z3390,Z3390⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4859 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u107 Z1819 107),Z5970,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z7078,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3679,Z7819,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z150,(R Z4081 u96 96),Z150,Z150⟩,⟨Z1020,Z5196,Z1020,Z1020⟩,⟨(R Z2047 u111 111),(R Z6650 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2866 u64 64),(R Z7332 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z309,(R Z4352 u86 86),Z309,Z309⟩,⟨Z1217,Z5385,Z1217,Z1217⟩,⟨(R Z2203 u110 110),(R Z6873 u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3103,(R Z7449 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u26 Z479 26),Z4698,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5754 u96 96),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R Z2486 u111 111),Z6967,(R Z2486 u111 111),(R Z2486 u111 111)⟩,⟨Z3467,(R Z7644 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R Z746 u16 16),Z4894,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1864,Z6094,Z1864,Z1864⟩,⟨Z2663,(R Z7176 u16 16),Z2663,Z2663⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4957 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),(R Z6274 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z7228 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z182,Z4206,Z182,Z182⟩,⟨(R Z1065 u23 23),Z5254,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2067,Z6736,Z2067,Z2067⟩,⟨Z2891,(R (R Z7359 u16 16) u28 28),Z2891,Z2891⟩⟩,⟨⟨Z359,(R Z4553 u96 96),Z359,Z359⟩,⟨(R Z1304 u90 90),(R (R Z5468 u86 86) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2269 107),Z6912,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u127 Z3295 127),Z7501,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4776,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5789,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R Z6996 u28 28),Z2522,Z2522⟩,⟨Z3572,(R Z7687 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z5013 u96 96),Z936,Z936⟩,⟨Z1969,Z6402,Z1969,Z1969⟩,⟨Z2787,(R Z7293 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z218,Z4240,Z218,Z218⟩,⟨(R u87 Z1178 87),Z5293,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2087,Z6787,Z2087,Z2087⟩,⟨(R u126 Z2989 126),(R (R Z7394 u16 16) u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z389,(R Z4575 u96 96),Z389,Z389⟩,⟨Z1390,(R Z5495 u86 86),Z1390,Z1390⟩,⟨(R u45 Z2308 45),Z6932,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3351,Z7574,Z3351,Z3351⟩⟩,⟨⟨Z607,(R Z4805 u86 86),Z607,Z607⟩,⟨Z1778,Z5825,Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z7033 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3635,(R Z7754 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,Z5033,Z995,Z995⟩,⟨Z2020,Z6518,Z2020,Z2020⟩,⟨Z2840,(R (R Z7310 u16 16) u28 28),Z2840,Z2840⟩⟩,⟨⟨Z270,(R Z4324 u86 86),Z270,Z270⟩,⟨(R u87 Z1194 87),(R Z5323 u86 86),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6842 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7427,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z406,Z4652,Z406,Z406⟩,⟨Z1449,Z5682,Z1449,Z1449⟩,⟨(R (R Z2456 u44 44) u64 64),Z6954,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3399,(R Z7626 u64 64),Z3399,Z3399⟩⟩,⟨⟨(R u109 Z659 109),(R Z4863 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1840,(R Z6026 u64 64),Z1840,Z1840⟩,⟨Z2633,Z7111,Z2633,Z2633⟩,⟨Z3684,Z7828,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z160,Z4086,Z160,Z160⟩,⟨Z1025,Z5203,Z1025,Z1025⟩,⟨Z2051,(R Z6710 u64 64),Z2051,Z2051⟩,⟨Z2871,(R Z7338 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u87 Z329 87),(R Z4360 u86 86),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1221,Z5403,Z1221,Z1221⟩,⟨(R u43 Z2219 43),(R Z6883 u64 64),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u126 Z3195 126),Z7470,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z496 78),Z4734,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1575 29),(R Z5758 u96 96),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2506 113),Z6971,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R Z7649 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z750,Z4928,Z750,Z750⟩,⟨Z1870,Z6174,Z1870,Z1870⟩,⟨Z2671,(R Z7182 u16 16),Z2671,Z2671⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4961 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),Z6298,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z7237 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z186,Z4218,Z186,Z186⟩,⟨Z1098,(R Z5270 u96 96),Z1098,Z1098⟩,⟨Z2073,(R Z6748 u16 16),Z2073,Z2073⟩,⟨(R u113 Z2928 113),(R Z7372 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z366,(R Z4558 u96 96),Z366,Z366⟩,⟨(R u26 Z1317 26),(R Z5474 u86 86),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2273 107),(R Z6918 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3304 126),(R (R Z7530 u28 28) u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z559,Z4780,Z559,Z559⟩,⟨Z1746,Z5796,Z1746,Z1746⟩,⟨(R u49 Z2526 49),(R (R Z7000 u28 28) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3589,(R (R Z7696 u28 28) u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z960,(R Z5017 u96 96),Z960,Z960⟩,⟨Z1975,Z6426,Z1975,Z1975⟩,⟨(R u127 Z2815 127),(R (R Z7297 u16 16) u28 28),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4256 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1182 87),Z5299,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2091,(R Z6808 u28 28),Z2091,Z2091⟩,⟨(R u107 Z3028 107),(R Z7410 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z393,Z4592,Z393,Z393⟩,⟨Z1394,(R Z5503 u86 86),Z1394,Z1394⟩,⟨(R u45 Z2312 45),(R Z6936 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3359,(R Z7578 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z612,(R Z4809 u86 86),Z612,Z612⟩,⟨Z1782,Z5839,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z7037 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3653,(R Z7759 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,Z5039,Z1002,Z1002⟩,⟨Z2028,(R Z6550 u28 28),Z2028,Z2028⟩,⟨Z2847,(R Z7320 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4332 u86 86) u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1199 87),(R Z5373 u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2155,Z6863,Z2155,Z2155⟩,⟨Z3093,Z7432,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),Z4674,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1462 u90 90) u96 96),Z5689,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨Z2478,(R Z6958 u64 64),Z2478,Z2478⟩,⟨Z3436,(R Z7631 u64 64),Z3436,Z3436⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4870,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1850,Z6042,Z1850,Z1850⟩,⟨Z2646,Z7154,Z2646,Z2646⟩,⟨Z3696,(R Z7836 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z165,Z4094,Z165,Z165⟩,⟨Z1029,(R (R Z5212 u86 86) u96 96),Z1029,Z1029⟩,⟨Z2055,Z6716,Z2055,Z2055⟩,⟨Z2879,(R (R Z7342 u16 16) u64 64),Z2879,Z2879⟩⟩,⟨⟨Z333,Z4480,Z333,Z333⟩,⟨Z1227,(R (R Z5444 u86 86) u96 96),Z1227,Z1227⟩,⟨(R (R u43 Z2225 43) u44 44),Z6889,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z7478 u64 64),(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4741 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z5764 u96 96),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u113 Z2510 113),Z6977,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R Z7666 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R Z775 u111 111),Z4932,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1877,Z6206,Z1877,Z1877⟩,⟨Z2675,(R (R Z7187 u16 16) u64 64),Z2675,Z2675⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z4943,Z808,Z808⟩,⟨Z1884,(R Z6242 u16 16),Z1884,Z1884⟩,⟨Z2680,Z7198,Z2680,Z2680⟩⟩,⟨⟨Z174,Z4106,Z174,Z174⟩,⟨Z1034,(R Z5217 u86 86),Z1034,Z1034⟩,⟨Z2060,(R Z6721 u28 28),Z2060,Z2060⟩,⟨Z2884,(R Z7351 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u87 Z343 87),Z4492,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5449 u86 86),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2232 107),(R Z6901 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7485 u64 64),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u43 Z522 43),Z4746,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5771 u96 96),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R Z6982 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3546,(R Z7672 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z894 26),Z4994,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1955,Z6330,Z1955,Z1955⟩,⟨(R u126 Z2762 126),(R Z7255 u28 28),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z191,Z4228,Z191,Z191⟩,⟨Z1107,Z5279,Z1107,Z1107⟩,⟨Z2080,(R Z6766 u16 16),Z2080,Z2080⟩,⟨(R u26 Z2961 26),(R (R Z7382 u16 16) u64 64),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4566 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R Z5481 u86 86),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u107 Z2278 107),(R Z6925 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3321,(R Z7566 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4792,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1768,Z5807,Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z7021 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3616,(R Z7742 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5024,Z971,Z971⟩,⟨(R Z1991 u110 110),(R Z6454 u28 28),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u127 (R u87 Z2822 87) 127),(R Z7303 u16 16),(R u127 (R u87 Z2822 87) 127),(R u127 (R u87 Z2822 87) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4288,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1187 87),(R Z5315 u86 86),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2096,(R Z6819 u28 28),Z2096,Z2096⟩,⟨(R u107 Z3041 107),Z7416,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z399,Z4612,Z399,Z399⟩,⟨Z1408,(R Z5667 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z6943,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3384,(R Z7593 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z617,Z4843,Z617,Z617⟩,⟨(R u43 Z1802 43),Z5857,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),(R Z7060 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3671,(R (R Z7768 u28 28) u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4064 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1017,Z5048,Z1017,Z1017⟩,⟨(R Z2043 u111 111),Z6630,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2863,(R Z7328 u16 16),Z2863,Z2863⟩⟩,⟨⟨Z300,(R Z4346 u86 86),Z300,Z300⟩,⟨Z1214,(R Z5378 u96 96),Z1214,Z1214⟩,⟨(R Z2179 u44 44),Z6870,(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨Z3100,(R Z7445 u28 28),Z3100,Z3100⟩⟩,⟨⟨(R u26 Z469 26),Z4684,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u29 Z1484 29),Z5699,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R (R Z2483 u110 110) u111 111),Z6964,(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨Z3463,Z7639,Z3463,Z3463⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4889,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R Z1861 u44 44),Z6074,(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨Z2652,(R Z7173 u16 16),Z2652,Z2652⟩,⟨Z3713,(R Z7848 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z818 78),Z4948,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1888,(R Z6262 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z7223,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z178,Z4190,Z178,Z178⟩,⟨Z1039,Z5250,Z1039,Z1039⟩,⟨Z2064,Z6728,Z2064,Z2064⟩,⟨Z2888,(R (R Z7356 u16 16) u28 28),Z2888,Z2888⟩⟩,⟨⟨Z354,Z4500,Z354,Z354⟩,⟨Z1296,(R (R Z5465 u86 86) u96 96),Z1296,Z1296⟩,⟨(R u107 Z2239 107),Z6905,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7491 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4772,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5779 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6991 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3564,Z7682,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z932 u86 86),Z4998,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1964,(R Z6346 u64 64),Z1964,Z1964⟩,⟨(R u126 Z2774 126),(R Z7286 u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1175 87),Z5288,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2084,(R Z6774 u16 16),Z2084,Z2084⟩,⟨(R u126 Z2983 126),(R Z7388 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z385,(R Z4572 u96 96),Z385,Z385⟩,⟨Z1387,(R Z5489 u86 86),Z1387,Z1387⟩,⟨(R u45 Z2300 45),(R Z6929 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3335,Z7571,Z3335,Z3335⟩⟩,⟨⟨Z603,(R Z4801 u86 86),Z603,Z603⟩,⟨Z1772,Z5819,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R Z7030 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,(R Z7748 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,(R Z4010 u96 96),Z87,Z87⟩,⟨Z990,Z5030,Z990,Z990⟩,⟨Z2006,(R Z6490 u64 64),Z2006,Z2006⟩,⟨(R u127 Z2830 127),(R Z7307 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z263,Z4298,Z263,Z263⟩,⟨(R u87 Z1191 87),(R Z5320 u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2100,(R Z6828 u64 64),Z2100,Z2100⟩,⟨(R (R Z3073 u44 44) u64 64),Z7423,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z403,Z4632,Z403,Z403⟩,⟨Z1412,Z5675,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6947,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3392,(R Z7617 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4860 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1828 107),Z5978,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z7095,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3680,(R Z7822 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z152,(R Z4082 u96 96),Z152,Z152⟩,⟨Z1021,(R Z5198 u96 96),Z1021,Z1021⟩,⟨(R Z2048 u111 111),Z6658,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2867,(R (R Z7333 u16 16) u28 28),Z2867,Z2867⟩⟩,⟨⟨Z315,(R Z4354 u86 86),Z315,Z315⟩,⟨Z1218,Z5391,Z1218,Z1218⟩,⟨(R Z2204 u110 110),(R Z6877 u64 64),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3104,(R Z7451 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z486 78),Z4700,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5755 u96 96),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u49 Z2490 49),Z6968,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R Z7646 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z747 u16 16),Z4895,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1866,(R Z6098 u64 64),Z1866,Z1866⟩,⟨Z2664,(R Z7177 u16 16),Z2664,Z2664⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4958 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),(R Z6278 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),Z7232,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z183,Z4208,Z183,Z183⟩,⟨(R u87 Z1084 87),Z5255,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2068,Z6742,Z2068,Z2068⟩,⟨Z2892,(R (R Z7360 u16 16) u28 28),Z2892,Z2892⟩⟩,⟨⟨Z360,(R Z4554 u96 96),Z360,Z360⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5469 u86 86) u96 96),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2270 107),Z6913,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u127 Z3298 127),Z7508,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4777,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1731,Z5790,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z6997 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3574,(R Z7689 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z957 u23 23),(R Z5014 u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1970,Z6406,Z1970,Z1970⟩,⟨(R Z2810 u23 23),(R Z7294 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z221 65),Z4242,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1179 87),Z5294,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2088,(R Z6792 u64 64),Z2088,Z2088⟩,⟨(R Z2996 u90 90),(R (R Z7396 u16 16) u64 64),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z390,(R Z4576 u96 96),Z390,Z390⟩,⟨Z1391,(R Z5496 u86 86),Z1391,Z1391⟩,⟨(R u45 Z2309 45),Z6933,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3352,Z7575,Z3352,Z3352⟩⟩,⟨⟨Z608,(R Z4806 u86 86),Z608,Z608⟩,⟨Z1779,Z5828,Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z7034,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,(R Z7755 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z996,Z5036,Z996,Z996⟩,⟨Z2021,(R Z6530 u64 64),Z2021,Z2021⟩,⟨Z2841,(R Z7316 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4329 u86 86) u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1195 87),(R Z5324 u86 86),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6843 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z7428,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1459,Z5683,Z1459,Z1459⟩,⟨(R (R Z2457 u16 16) u44 44),Z6955,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3432,Z7627,Z3432,Z3432⟩⟩,⟨⟨(R u78 Z698 78),(R Z4864 u96 96),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1841,(R Z6027 u64 64),Z1841,Z1841⟩,⟨Z2640,Z7112,Z2640,Z2640⟩,⟨Z3686,(R Z7829 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z161,Z4088,Z161,Z161⟩,⟨Z1026,Z5204,Z1026,Z1026⟩,⟨Z2052,Z6713,Z2052,Z2052⟩,⟨Z2873,(R Z7339 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z330,(R Z4474 u96 96),Z330,Z330⟩,⟨(R Z1223 u23 23),Z5404,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2222 43),Z6884,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R u94 Z3197 94) 126),(R Z7473 u64 64),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4735,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1578,(R Z5761 u96 96),Z1578,Z1578⟩,⟨(R u113 Z2507 113),(R Z6972 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,(R Z7650 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z772 u111 111),Z4929,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1873,Z6182,Z1873,Z1873⟩,⟨Z2672,(R Z7184 u16 16),Z2672,Z2672⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4962 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),Z6302,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2737,(R Z7238 u28 28),Z2737,Z2737⟩⟩,⟨⟨Z187,Z4220,Z187,Z187⟩,⟨Z1099,(R Z5271 u96 96),Z1099,Z1099⟩,⟨Z2076,Z6758,Z2076,Z2076⟩,⟨(R u113 Z2934 113),(R Z7373 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z372,(R Z4560 u96 96),Z372,Z372⟩,⟨(R u26 Z1327 26),(R Z5475 u86 86),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2274 107),(R Z6919 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3307,Z7546,Z3307,Z3307⟩⟩,⟨⟨Z565,Z4781,Z565,Z565⟩,⟨Z1748,Z5797,Z1748,Z1748⟩,⟨(R u49 Z2527 49),Z7012,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3591,Z7710,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z962 u23 23),(R Z5018 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1976,Z6430,Z1976,Z1976⟩,⟨(R u87 Z2817 87),(R Z7299 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4268,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1183 87),Z5300,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2092,Z6812,Z2092,Z2092⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7411,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z395,Z4596,Z395,Z395⟩,⟨Z1395,(R Z5663 u96 96),Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z6938,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3363,Z7584,Z3363,Z3363⟩⟩,⟨⟨Z613,(R Z4810 u86 86),Z613,Z613⟩,⟨Z1784,Z5840,Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R Z7052 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3654,(R Z7761 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨Z2032,(R Z6554 u28 28),Z2032,Z2032⟩,⟨Z2850,(R Z7321 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z284 78),(R Z4334 u86 86),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1200 87),(R Z5374 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2175,Z6864,Z2175,Z2175⟩,⟨Z3094,(R Z7433 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨(R Z1463 u90 90),Z5693,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2479,Z6959,Z2479,Z2479⟩,⟨Z3437,(R Z7632 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4871,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1853,Z6050,Z1853,Z1853⟩,⟨Z2647,Z7158,Z2647,Z2647⟩,⟨Z3707,Z7837,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z166,Z4096,Z166,Z166⟩,⟨Z1030,(R Z5213 u86 86),Z1030,Z1030⟩,⟨Z2056,Z6717,Z2056,Z2056⟩,⟨Z2880,(R (R Z7343 u16 16) u28 28),Z2880,Z2880⟩⟩,⟨⟨(R u87 Z334 87),Z4482,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1233 87),(R Z5445 u86 86),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2226 107),Z6894,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 Z3242 127),Z7481,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z512,Z4742,Z512,Z512⟩,⟨(R u127 Z1617 127),(R Z5765 u96 96),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2511 113),Z6978,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3512,Z7667,Z3512,Z3512⟩⟩,⟨⟨(R Z776 u111 111),Z4933,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1879,Z6218,Z1879,Z1879⟩,⟨Z2676,Z7189,Z2676,Z2676⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31485 ok31485)

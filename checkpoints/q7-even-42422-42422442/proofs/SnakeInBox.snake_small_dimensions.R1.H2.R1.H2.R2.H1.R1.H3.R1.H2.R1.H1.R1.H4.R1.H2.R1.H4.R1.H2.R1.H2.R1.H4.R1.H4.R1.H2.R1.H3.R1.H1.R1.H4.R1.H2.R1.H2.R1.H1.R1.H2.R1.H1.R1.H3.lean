import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s15850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927847088569040950) (lf 57349) (lf 57349)) (node (lf 133603213631667) (lf 1153055656434892842) (lf 133603213631667) (lf 133603213631667)) (lf 1663131) (lf 3424599)) (node (node (lf 13624270987) (lf 639585917098639368) (lf 13624270987) (lf 13624270987)) (lf 12819325111) (lf 15369543845) (lf 12886311075)) (node (node (lf 1302683) (lf 129749620228108) (lf 1302683) (lf 1302683)) (lf 8560262142083443769480) (lf 62129856946281) (lf 123156846215264)) (node (node (lf 8486322021408760414342) (lf 747687708834709540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1728659) (lf 14093884496544902398014) (lf 918828892587393054))) (node (node (node (lf 1089541) (lf 954875283671515212) (lf 1089541) (lf 1089541)) (node (lf 303125) (lf 1062963868517138480) (lf 303125) (lf 303125)) (lf 778319) (lf 3309933)) (node (node (lf 10671480971) (lf 7231862342004387381256) (lf 10671480971) (lf 10671480971)) (lf 1630403) (lf 108807456308923179341512744) (lf 123158390063200)) (node (node (lf 10551960965571011592206) (lf 738668407435853838) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1062970472298815690) (lf 141303419347177) (lf 109964048859208)) (node (node (lf 57727112224777) (lf 1071986464424575084) (lf 57727112224777) (lf 57727112224777)) (lf 1777875) (lf 3293449) (lf 102266125484072))) (node (node (node (lf 9597689991) (lf 116561118478420) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 1153049060304551992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9445746397716005126304) (lf 3383707)) (node (node (lf 12013723795) (lf 140746615554056) (lf 12013723795) (lf 12013723795)) (lf 8412634141899923931268) (lf 15906726091) (lf 112163273293900)) (node (node (lf 10805780625) (lf 1153035863346249742) (lf 10805780625) (lf 10805780625)) (lf 53331750412365) (lf 16443662549) (lf 819749700382408728)) (node (node (lf 1044928033423917192) (lf 9002812838871671652388) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6510288921) (lf 3309861) (lf 954863188104085558))) (node (node (node (lf 110512261111943) (lf 140752454975524) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524441) (lf 1153055658985029712) (lf 12416524441) (lf 12416524441)) (lf 8929278100447367282850) (lf 131954482741360)) (node (node (lf 1253401) (lf 1071934784021839884) (lf 1253401) (lf 1253401)) (lf 57729259970569) (lf 1080994218402152620) (lf 105563720646686)) (node (node (lf 95119098552453) (lf 140748494503956) (lf 95119098552453) (lf 95119098552453)) (lf 123709085556937) (lf 17248886969) (lf 900825488791502872)) (node (node (lf 12819194023) (lf 1044926379994775590) (lf 12819194023) (lf 12819194023)) (lf 1007699) (lf 3342661) (lf 918844286689706056)))) (node (node (node (node (lf 1106053) (lf 8855337975369133785142) (lf 1106053) (lf 1106053)) (node (lf 1089973376418857106) (lf 1044936275599491120) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 6510321741) (lf 3408225)) (node (node (lf 1207006482449645572) (lf 87970057191432) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 864796144299327646) (lf 15638257831) (lf 123158389948512)) (node (node (lf 10671579283) (lf 140750239547404) (lf 10671579283) (lf 10671579283)) (lf 7181295691) (lf 62129856913457) (lf 105565331259446)) (node (node (lf 22542605918217) (lf 855774099891798052) (lf 22542605918217) (lf 22542605918217)) (lf 102762089264516544363790356) (lf 17248952545) (lf 1080958479173025822))) (node (node (node (lf 4630585349) (lf 954873085050912840) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 140753058463792) (lf 1499191) (lf 1499191)) (lf 1827023) (lf 3482023)) (node (node (lf 13892837519) (lf 747672308155727880) (lf 13892837519) (lf 13892837519)) (lf 55531042054213) (lf 15638257865) (lf 112163273834572)) (node (node (lf 105014166282383) (lf 7010510423617259749390) (lf 105014166282383) (lf 105014166282383)) (lf 100949364644900102929465414) (lf 1153054011731837160) (lf 123158188392544)) (node (node (lf 57728185999369) (lf 7231871364596804927524) (lf 57728185999369) (lf 57728185999369)) (lf 1777815) (lf 3293453) (lf 954857690277511208))) (node (node (node (lf 10134610055) (lf 8265096220299510841420) (lf 10134610055) (lf 10134610055)) (node (lf 1515577) (lf 1153029269497610302) (lf 1515577) (lf 1515577)) (lf 106994141370981130044981282) (lf 3506559)) (node (node (lf 1237015) (lf 1153022668803866632) (lf 1237015) (lf 1237015)) (lf 5302198343) (lf 16040943787) (lf 756688309945958424)) (node (node (lf 15100813457) (lf 90170691190804) (lf 15100813457) (lf 15100813457)) (lf 62128917192783) (lf 8523800691) (lf 918828892184739864)) (node (node (lf 1342130965958639626) (lf 1153022670682914852) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1777877) (lf 3309863) (lf 109963646435400))) (node (node (node (lf 92919001391241) (lf 140752455336016) (lf 92919001391241) (lf 92919001391241)) (node (lf 1126004372998078634) (lf 1153052362329145452) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 7315693637) (lf 918841536568459288)) (node (node (lf 10330573028832560988168) (lf 747687700647411724) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 99135754527527676485877768) (lf 1080994217999302828) (lf 105564391735336)) (node (node (lf 8412490009117514285188) (lf 855781789896425492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 132505178579089) (lf 1153056760913395896) (lf 1008911879848591384)) (node (node (lf 16040419471) (lf 1153022670817132582) (lf 16040419471) (lf 16040419471)) (lf 1007643) (lf 3539273) (lf 927853684967718988)))) (node (node (node (node (lf 1597573) (lf 8855446061760190873654) (lf 1597573) (lf 1597573)) (node (lf 417829) (lf 1044939574134423600) (lf 417829) (lf 417829)) (lf 761933) (lf 3514795)) (node (node (lf 43432789794827) (lf 738678308946083848) (lf 43432789794827) (lf 43432789794827)) (lf 140750441922744) (lf 16577781927) (lf 107215270101046)) (node (node (lf 12550627467) (lf 1044949469739221004) (lf 12550627467) (lf 12550627467)) (lf 44535388872717) (lf 62129722499121) (lf 1080963975791640630)) (node (node (lf 57727649128487) (lf 107762877497392) (lf 57727649128487) (lf 57727649128487)) (lf 1098999269854716114) (lf 3195139) (lf 900825489194156062))) (node (node (node (lf 4630683653) (lf 954875284074168396) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091763) (lf 140753863868464) (lf 105015777091763) (lf 105015777091763)) (lf 12986944728738600517712) (lf 3449251)) (node (node (lf 114909770817679) (lf 7231889363602151653384) (lf 114909770817679) (lf 114909770817679)) (lf 97926681115941660810297348) (lf 16175145161) (lf 131954483134576)) (node (node (lf 8191210140627843072142) (lf 936826793187737614) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 114912858267791) (lf 1153054011597586640) (lf 954875280852942924)) (node (node (lf 128105521160359) (lf 828752495148138532) (lf 128105521160359) (lf 128105521160359)) (lf 1630359) (lf 3408153) (lf 105565599891496))) (node (node (node (lf 7305658333200028598407) (lf 122604673695752) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106115288719529) (lf 1153051259730493502) (lf 106115288719529) (lf 106115288719529)) (lf 1876163) (lf 107214598701110)) (node (node (lf 10671562903) (lf 1153035862943596552) (lf 10671562903) (lf 10671562903)) (lf 15503843527) (lf 13429734148749317144652) (lf 105563317993496)) (node (node (lf 303139) (lf 114359947362324) (lf 303139) (lf 303139)) (lf 62128917192777) (lf 2023655) (lf 94568201568280)) (node (node (lf 129205167038635) (lf 8781532974780047196196) (lf 129205167038635) (lf 129205167038635)) (lf 15101272217) (lf 3244337) (lf 12483657854))) (node (node (node (lf 7379454317793297612932) (lf 738665108095467528) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1564735) (lf 16443580645) (lf 107215269904414)) (node (node (lf 828750302635278472) (lf 1044925280483049484) (lf 828750302635278472) (lf 828750302635278472)) (lf 114912455614601) (lf 69826572574799) (lf 1008898685172187176)) (node (node (lf 10846928731713944436742) (lf 140749836845076) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 132506252353681) (lf 2056315) (lf 918817895323631640)) (node (node (lf 130854635782310) (lf 140748897255466) (lf 130854635782310) (lf 130854635782310)) (lf 2056413) (lf 3359055) (lf 1008922876307046484)))) (node (node (node (node (lf 1204363) (lf 116561118969940) (lf 1204363) (lf 1204363)) (node (lf 466981) (lf 1062957271447273520) (lf 466981) (lf 466981)) (lf 14832804045) (lf 3309923)) (node (node (lf 9731956871) (lf 140748226887688) (lf 9731956871) (lf 9731956871)) (lf 140750441873568) (lf 62129454243913) (lf 1080971125167358006)) (node (node (lf 14765260954) (lf 140753461166092) (lf 14765260954) (lf 14765260954)) (lf 130305886871749) (lf 132507192107241) (lf 116560715972692)) (node (node (lf 26940786647049) (lf 1098979474886524984) (lf 26940786647049) (lf 26940786647049)) (lf 974937) (lf 3514795) (lf 1008911880251244574))) (node (node (node (lf 13221798021) (lf 1008919579114340430) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091735) (lf 1153049059901898802) (lf 105015777091735) (lf 105015777091735)) (lf 141302345375905) (lf 3391869)) (node (node (lf 114358941237384) (lf 855758700152225800) (lf 114358941237384) (lf 114358941237384)) (lf 125908377247941) (lf 1925227) (lf 109964250038344)) (node (node (lf 12953329823) (lf 8781505941087655018510) (lf 12953329823) (lf 12953329823)) (lf 8781650092566125265038) (lf 16846315699) (lf 123154967019616)) (node (node (lf 128104447385737) (lf 1098968476816900132) (lf 128104447385737) (lf 128104447385737)) (lf 6510288981) (lf 3490079) (lf 105565331488822))) (node (node (node (lf 40134926082057) (lf 17181597856) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639145) (lf 1153049061915164752) (lf 12416639145) (lf 12416639145)) (lf 1892515) (lf 109964250185800)) (node (node (lf 10671546503) (lf 1153055654153191432) (lf 10671546503) (lf 10671546503)) (lf 1646665) (lf 132507057823949) (lf 1080947483117223960)) (node (node (lf 1368227) (lf 801730896981164052) (lf 1368227) (lf 1368227)) (lf 114912858284177) (lf 17248985321) (lf 918836588766134296)) (node (node (lf 11611226276) (lf 1153049058962374692) (lf 11611226276) (lf 11611226276)) (lf 761931) (lf 3506487) (lf 116561118855252))) (node (node (node (lf 1006739467) (lf 936823494652559368) (lf 1006739467) (lf 1006739467)) (lf 106115691405471) (lf 15906676933) (lf 1080971123556745246)) (node (node (lf 7969822190145161576584) (lf 1044926379994693644) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8560262142083443769540) (lf 16175194319) (lf 109962706681928)) (node (node (lf 15503532199) (lf 140753058463764) (lf 15503532199) (lf 15503532199)) (lf 696403) (lf 138004951548090) (lf 774711505487986718)) (node (node (lf 20401496104) (lf 8560226092389193351210) (lf 20401496104) (lf 20401496104)) (lf 1728715) (lf 3391829) (lf 123156846067808))))) (node (node (node (node (node (lf 90117) (lf 954868686333313078) (lf 90117) (lf 90117)) (node (lf 837769598262853778) (lf 1098976173398310960) (lf 837769598262853778) (lf 837769598262853778)) (lf 2056347) (lf 3490135)) (node (node (lf 13624500363) (lf 8559928836122088685576) (lf 13624500363) (lf 13624500363)) (lf 105015911309471) (lf 1892455) (lf 12886310979)) (node (node (lf 1269907) (lf 130849266073612) (lf 1269907) (lf 1269907)) (lf 8560262142083443753096) (lf 62129856946257) (lf 131952939237488)) (node (node (lf 1384489) (lf 90170691289124) (lf 1384489) (lf 1384489)) (lf 1744981) (lf 14093884496544365527102) (lf 927836091842150430))) (node (node (node (lf 872488965) (lf 1008918479200059468) (lf 872488965) (lf 872488965)) (node (lf 958501) (lf 1071971067906097200) (lf 958501) (lf 958501)) (lf 1040479) (lf 3285391)) (node (node (lf 13892706443) (lf 8560027915313891016712) (lf 13892706443) (lf 13892706443)) (lf 1663171) (lf 13282160193960348811304) (lf 131954483085424)) (node (node (lf 10551960982613777399830) (lf 7231862345302922264590) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1062970472097464516) (lf 132507057856721) (lf 112163072114764)) (node (node (lf 31339370061833) (lf 140753864228980) (lf 31339370061833) (lf 31339370061833)) (lf 1827033) (lf 3178765) (lf 105564660367400))) (node (node (node (lf 10134560903) (lf 1080987068757049440) (lf 10134560903) (lf 10134560903)) (node (lf 9076626847213796245654) (lf 1153051259327840312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9445746397715736690848) (lf 3408255)) (node (node (lf 945853788618670227) (lf 1153019370268934152) (lf 945853788618670227) (lf 945853788618670227)) (lf 8412670170696942895236) (lf 15906726059) (lf 1080987068958376032)) (node (node (lf 12953329817) (lf 8781695092272004923406) (lf 12953329817) (lf 12953329817)) (lf 62127843434573) (lf 16443547861) (lf 102266125352984)) (node (node (lf 1044936279962468488) (lf 1153019372147982372) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 5973286937) (lf 3326245) (lf 1008906383632629814))) (node (node (node (lf 84122371432581) (lf 122607894986800) (lf 84122371432581) (lf 84122371432581)) (node (lf 864792845495894168) (lf 1153051262549065832) (lf 864792845495894168) (lf 864792845495894168)) (lf 7852597349) (lf 13087408254)) (node (node (lf 31337759285257) (lf 134148203380748) (lf 31337759285257) (lf 31337759285257)) (lf 57729796874249) (lf 8855504637150434525356) (lf 954849992085504030)) (node (node (lf 125905692598437) (lf 140748897206292) (lf 125905692598437) (lf 125905692598437)) (lf 114912724066449) (lf 15638143161) (lf 918839887301017624)) (node (node (lf 11476983951) (lf 1098969576328527910) (lf 11476983951) (lf 11476983951)) (lf 679963) (lf 3375433) (lf 927851485944463432)))) (node (node (node (node (lf 1138821) (lf 7822338321638029361206) (lf 1138821) (lf 1138821)) (node (lf 466995) (lf 1098979471933243440) (lf 466995) (lf 466995)) (lf 794717) (lf 3440993)) (node (node (lf 147339658502154) (lf 74770012078088) (lf 147339658502154) (lf 147339658502154)) (lf 141300197744825) (lf 16577847527) (lf 131954482970736)) (node (node (lf 10671579275) (lf 936856480001851404) (lf 10671579275) (lf 10671579275)) (lf 13893214411) (lf 62129856716849) (lf 918834389206007862)) (node (node (lf 57727112241189) (lf 882795697656070180) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726248130400632852) (lf 17248952513) (lf 864791194616905758))) (node (node (node (lf 1409392645) (lf 1008916280579457096) (lf 1409392645) (lf 1409392645)) (node (lf 65425170178103) (lf 1071986461069115440) (lf 65425170178103) (lf 65425170178103)) (lf 1826975) (lf 3506545)) (node (node (lf 7600770206283894702214) (lf 7010510420318724866056) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 55531042086981) (lf 15638257833) (lf 113262785462350)) (node (node (lf 8191075032088930599054) (lf 7231871352502177021966) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 100948774286038799349235726) (lf 1085498367919587536) (lf 131954281414768)) (node (node (lf 101716168335525) (lf 7674593222366639472676) (lf 101716168335525) (lf 101716168335525)) (lf 2023635) (lf 3326221) (lf 1008900885806055464))) (node (node (node (lf 13355835527) (lf 954875279644983372) (lf 13355835527) (lf 13355835527)) (node (lf 3825655833) (lf 8707908142365311565886) (lf 3825655833) (lf 3825655833)) (lf 1892581) (lf 13087752227)) (node (node (lf 2080579607) (lf 1153025967338799112) (lf 2080579607) (lf 2080579607)) (lf 13893181639) (lf 15772246187) (lf 94568201715736)) (node (node (lf 15101075617) (lf 97867272699924) (lf 15101075617) (lf 15101075617)) (lf 53331750395977) (lf 8523800631) (lf 954857689203769368)) (node (node (lf 12550774955) (lf 9002866882067200196644) (lf 12550774955) (lf 12550774955)) (lf 14564368537) (lf 3162411) (lf 116560716202068))) (node (node (node (lf 110511187435657) (lf 140753059438696) (lf 110511187435657) (lf 110511187435657)) (node (lf 1126004372998078618) (lf 1153055660864077932) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7852564549) (lf 1080971123154092056)) (node (node (lf 101715631349911) (lf 90163174998028) (lf 101715631349911) (lf 101715631349911)) (lf 99135754527527676485861384) (lf 1957999) (lf 900812294115098664)) (node (node (lf 1026913085091496068) (lf 1098976173398310932) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 132506252353737) (lf 1108019664322756792) (lf 1080969473886650392)) (node (node (lf 16040386703) (lf 1153025969352065062) (lf 16040386703) (lf 16040386703)) (lf 1827037) (lf 3375437) (lf 1008918478260535372)))) (node (node (node (node (lf 1138823) (lf 109964049203272) (lf 1138823) (lf 1138823)) (node (lf 417813) (lf 140750239547440) (lf 417813) (lf 417813)) (lf 15101305045) (lf 3539297)) (node (node (lf 43432789794823) (lf 87970057420808) (lf 43432789794823) (lf 43432789794823)) (lf 1153027620231119008) (lf 15503777959) (lf 918841538581725238)) (node (node (lf 1310874) (lf 1071971067906097164) (lf 1310874) (lf 1310874)) (lf 59928551661581) (lf 62129454063665) (lf 100065222836278)) (node (node (lf 57728185999399) (lf 127554087092272) (lf 57728185999399) (lf 57728185999399)) (lf 1098997070630109380) (lf 3252619) (lf 918839887703670814))) (node (node (node (lf 4630814725) (lf 1008918479602712652) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 1153022671622438962) (lf 101717107957927) (lf 101717107957927)) (lf 1585320401457348696) (lf 3187075)) (node (node (lf 114909770817673) (lf 7674611221371986198536) (lf 114909770817673) (lf 114909770817673)) (lf 117111747322053) (lf 16175145129) (lf 13087801470)) (node (node (lf 8191210140077751713934) (lf 1044913185855242254) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8781650092566125297862) (lf 7986913395) (lf 1008922874427998292)) (node (node (lf 128104447402121) (lf 882795691481890852) (lf 128104447402121) (lf 128104447402121)) (lf 2023575) (lf 3424537) (lf 918839888374759464))) (node (node (node (lf 1122313) (lf 1004403881100640264) (lf 1122313) (lf 1122313)) (node (lf 106115288719513) (lf 1153035866970128452) (lf 106115288719513) (lf 106115288719513)) (lf 1925351) (lf 13087752336)) (node (node (lf 12282175639) (lf 1153049057083326472) (lf 12282175639) (lf 12282175639)) (lf 13893165191) (lf 132507057873101) (lf 918817896531591192)) (node (node (lf 319523) (lf 129753110380564) (lf 319523) (lf 319523)) (lf 114912858317001) (lf 2023607) (lf 864791194214252568)) (node (node (lf 15772115115) (lf 8707800041680603316260) (lf 15772115115) (lf 15772115115)) (lf 1777865) (lf 3309873) (lf 109964049088584))) (node (node (node (lf 7379454317793767399558) (lf 747672307484426248) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 69823216672799) (lf 15638241477) (lf 900827138461597726)) (node (node (lf 972865490711134344) (lf 1071946878649925644) (lf 972865490711134344) (lf 972865490711134344)) (lf 114912455598217) (lf 16175194347) (lf 100067102031926)) (node (node (lf 10847144904496058220550) (lf 140750239547412) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 8855446076609906966728) (lf 1040507) (lf 8855392002071987912728)) (node (node (lf 130853293572238) (lf 7674728333653995716650) (lf 130853293572238) (lf 130853293572238)) (lf 1810587) (lf 3457359) (lf 1080980470345105492)))) (node (node (node (node (lf 1597579) (lf 123158188736608) (lf 1597579) (lf 1597579)) (node (lf 466965) (lf 1098986069003108400) (lf 466965) (lf 466965)) (lf 1810645) (lf 3342691)) (node (node (lf 113809185431687) (lf 6125057697579801018376) (lf 113809185431687) (lf 113809185431687)) (lf 1597507) (lf 62129454227529) (lf 13087801530)) (node (node (lf 1802394) (lf 738678309348737038) (lf 1802394) (lf 1802394)) (lf 130306155323589) (lf 141303419363565) (lf 123157785739360)) (node (node (lf 57727649128485) (lf 140750240350270) (lf 57727649128485) (lf 57727649128485)) (lf 974919) (lf 3547567) (lf 1080969474289303582))) (node (node (node (lf 1006706695) (lf 113262583595086) (lf 1006706695) (lf 1006706695)) (node (lf 101717107859607) (lf 1153055656971763762) (lf 101717107859607) (lf 101717107859607)) (lf 9445746397716005191888) (lf 3416479)) (node (node (lf 114359947894926) (lf 882780298319101960) (lf 114359947894926) (lf 114359947894926)) (lf 117111747289221) (lf 7449960491) (lf 927853686511222860)) (node (node (lf 15100813471) (lf 8781532962685419290638) (lf 15100813471) (lf 15100813471)) (lf 8781650092016033906830) (lf 9224480056519836713138) (lf 774706007527112728)) (node (node (lf 128105521160329) (lf 140748494602276) (lf 128105521160329) (lf 128105521160329)) (lf 5973385289) (lf 3522847) (lf 900819992575541302))) (node (node (node (lf 9740205152082650513412) (lf 122606552743972) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416639129) (lf 8781713142954398154832) (lf 12416639129) (lf 12416639129)) (lf 1990891) (lf 112163273441356)) (node (node (lf 12282224791) (lf 738668406630367244) (lf 12282224791) (lf 12282224791)) (lf 40136939708425) (lf 132507057823917) (lf 94568604368926)) (node (node (lf 1400995) (lf 828752495148040212) (lf 1400995) (lf 1400995)) (lf 132506252353743) (lf 17248985273) (lf 927843788020891672)) (node (node (lf 129753983303844) (lf 1153051257985663012) (lf 129753983303844) (lf 129753983303844)) (lf 1007709) (lf 3350935) (lf 123158188621920))) (node (node (node (lf 2885787659) (lf 1044909887320064008) (lf 2885787659) (lf 2885787659)) (lf 12953575607) (lf 15906676901) (lf 107212987940894)) (node (node (lf 972878685320454280) (lf 107756703318028) (lf 972878685320454280) (lf 972878685320454280)) (lf 7969930299079227113608) (lf 16040911055) (lf 112161729937484)) (node (node (lf 100616656707719) (lf 140753326931988) (lf 100616656707719) (lf 100616656707719)) (lf 1745107) (lf 958573) (lf 102266125402142)) (node (node (lf 167133284016168) (lf 8781587021274110623786) (lf 167133284016168) (lf 167133284016168)) (lf 2056403) (lf 3473749) (lf 105565600006198))))) (node (node (node (node (node (lf 90119) (lf 1008911881861857334) (lf 90119) (lf 90119)) (node (lf 1089973376620322978) (lf 140749434142768) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 9224371956932425629850) (lf 3318163)) (node (node (lf 909820593553129611) (lf 8781289765007005958152) (lf 909820593553129611) (lf 909820593553129611)) (lf 12819325087) (lf 7047274535) (lf 13087801516)) (node (node (lf 1269899) (lf 17180262412) (lf 1269899) (lf 1269899)) (lf 1663051) (lf 62129856946225) (lf 11543904382)) (node (node (lf 26940786663461) (lf 801730904363253796) (lf 26940786663461) (lf 26940786663461)) (lf 64327135043605) (lf 14093884494345342271550) (lf 954857689606422558))) (node (node (node (lf 1409359877) (lf 1080987068354396256) (lf 1409359877) (lf 1409359877)) (node (lf 958485) (lf 1098992666072973360) (lf 958485) (lf 958485)) (lf 778271) (lf 3375473)) (node (node (lf 10671480967) (lf 8781388844198808289288) (lf 10671480967) (lf 10671480967)) (lf 1613893) (lf 13282160193960214593576) (lf 13087752318)) (node (node (lf 10551960982613777367054) (lf 7674584203072756809742) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1695823) (lf 141303419347153) (lf 113262583742542)) (node (node (lf 57728186064937) (lf 747687701318516772) (lf 57728186064937) (lf 57728186064937)) (lf 1777863) (lf 3195149) (lf 918828893258481704))) (node (node (node (lf 11208302727) (lf 123158188245088) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 1153055657374416952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 843877) (lf 3441023)) (node (node (lf 46730922074131) (lf 7674674271766769500168) (lf 46730922074131) (lf 46730922074131)) (lf 8412670172895966150788) (lf 16846282987) (lf 123158389571680)) (node (node (lf 15100813465) (lf 1153052356020912142) (lf 15100813465) (lf 15100813465)) (lf 53331750412361) (lf 134706416615636) (lf 105564660236312)) (node (node (lf 1044936279962452104) (lf 8560118002699601379364) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 15101272277) (lf 3162407) (lf 1080963977670688822))) (node (node (node (lf 92918464454789) (lf 127558314950704) (lf 92918464454789) (lf 92918464454789)) (node (lf 105015911276715) (lf 1153052362060709992) (lf 105015911276715) (lf 105015911276715)) (lf 7047258181) (lf 107214867202072)) (node (node (lf 10330573011789929414664) (lf 90170691190796) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99135754527527676485877828) (lf 1080994218401956012) (lf 94569275457576)) (node (node (lf 774711505958748292) (lf 17180262420) (lf 774711505958748292) (lf 774711505958748292)) (lf 132506252353741) (lf 1153056760913527000) (lf 927847086555775000)) (node (node (lf 16040419495) (lf 140748628820006) (lf 16040419495) (lf 16040419495)) (lf 1007691) (lf 3408201) (lf 1008916279237279816)))) (node (node (node (node (lf 1204357) (lf 8855355989767643299894) (lf 1204357) (lf 1204357)) (node (lf 3825623077) (lf 140749836845104) (lf 3825623077) (lf 3825623077)) (lf 6241820749) (lf 3473761)) (node (node (lf 147339658502148) (lf 936823494652624904) (lf 147339658502148) (lf 147339658502148)) (lf 141300197695649) (lf 16040911047) (lf 13087637630)) (node (node (lf 12550660251) (lf 1044942872669356044) (lf 12550660251) (lf 12550660251)) (lf 15772262603) (lf 62129722695761) (lf 954863186225037366)) (node (node (lf 31339370061863) (lf 1044925284241702948) (lf 31339370061863) (lf 31339370061863)) (lf 9003002018649834406084) (lf 17248821441) (lf 105565599809566))) (node (node (node (lf 2483134469) (lf 109964048711752) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 140753326932016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843297) (lf 3252619)) (node (node (lf 88520417992841) (lf 8560036922513145774088) (lf 88520417992841) (lf 88520417992841)) (lf 46734412128261) (lf 16175145189) (lf 116561320345684)) (node (node (lf 8191210140627843104918) (lf 8560036925811680657422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100949364644900102929465358) (lf 1153054011731837136) (lf 12886081662)) (node (node (lf 92919941079177) (lf 8560036937906308562980) (lf 92919941079177) (lf 92919941079177)) (lf 1827015) (lf 3162383) (lf 1080958479844114472))) (node (node (node (lf 11208417415) (lf 1080980467258097748) (lf 11208417415) (lf 11208417415)) (node (lf 31339772715033) (lf 1153049060707205182) (lf 31339772715033) (lf 31339772715033)) (lf 1925349) (lf 107212585435160)) (node (node (lf 3691192343) (lf 1153029265873731592) (lf 3691192343) (lf 3691192343)) (lf 15503794375) (lf 1941613) (lf 819738704729260056)) (node (node (lf 106113677861009) (lf 101165807632404) (lf 106113677861009) (lf 106113677861009)) (lf 62127843418185) (lf 13798732086116386390070) (lf 1008900884732313624)) (node (node (lf 11611234443) (lf 1153025969217847332) (lf 11611234443) (lf 11611234443)) (lf 15101272265) (lf 3178801) (lf 123157785968736))) (node (node (node (lf 110512261177481) (lf 140753461993582) (lf 110512261177481) (lf 110512261177481)) (node (lf 1126004372998013082) (lf 1153055660998295662) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 6778560549) (lf 107213927727134)) (node (node (lf 101715631349897) (lf 882795691481792524) (lf 101715631349897) (lf 101715631349897)) (lf 114912455614661) (lf 62129856929871) (lf 918826692624613416)) (node (node (lf 1026915284114751620) (lf 140749434142740) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 123709085524113) (lf 1153056760108089528) (lf 105563317846040)) (node (node (lf 16040583311) (lf 1153051258119880742) (lf 16040583311) (lf 16040583311)) (lf 1810643) (lf 3391821) (lf 1080976072298594380)))) (node (node (node (node (lf 1204359) (lf 112163072458828) (lf 1204359) (lf 1204359)) (node (lf 958515) (lf 936856480001851440) (lf 958515) (lf 958515)) (lf 15101305037) (lf 3228003)) (node (node (lf 1216014781350232070) (lf 936836692550746120) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 140750441922720) (lf 9076870068535266164902) (lf 1008913531129298998)) (node (node (lf 14765260954) (lf 140751447654412) (lf 14765260954) (lf 14765260954)) (lf 100344827939109294114947140) (lf 13577312605488510992464) (lf 12886425744)) (node (node (lf 57727112241161) (lf 828760198708920370) (lf 57727112241161) (lf 57727112241161)) (lf 1098999269653364932) (lf 3293443) (lf 927847086958428190))) (node (node (node (lf 11074084997) (lf 112163071967308) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957911) (lf 9002866889763781591090) (lf 101717107957911) (lf 101717107957911)) (lf 1585320401457348688) (lf 3219847)) (node (node (lf 87970662170760) (lf 8560054936911655288840) (lf 87970662170760) (lf 87970662170760)) (lf 112713432342661) (lf 15638012073) (lf 918844288233209928)) (node (node (lf 10805829785) (lf 1062927584633159694) (lf 10805829785) (lf 10805829785)) (lf 8191291231262545068174) (lf 16846332147) (lf 1080980468466057300)) (node (node (lf 101716168319113) (lf 936838887815643172) (lf 101716168319113) (lf 101716168319113)) (lf 9076798002143725928598) (lf 3522841) (lf 954868685393788968))) (node (node (node (lf 40133852209159) (lf 1044957718224109576) (lf 40133852209159) (lf 40133852209159)) (node (lf 12953526455) (lf 1153051260133146692) (lf 12953526455) (lf 12953526455)) (lf 1990887) (lf 12886237328)) (node (node (lf 10671546515) (lf 1153051256106614792) (lf 10671546515) (lf 10671546515)) (lf 15503777927) (lf 132507057873069) (lf 954846693550620696)) (node (node (lf 352291) (lf 134151156957204) (lf 352291) (lf 352291)) (lf 114912858316945) (lf 16577880247) (lf 8855256894083166552088)) (node (node (lf 8633913990596238000266) (lf 8781587017975575740452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14564270233) (lf 3326257) (lf 112163072344140))) (node (node (node (lf 7379454317793767399556) (lf 74770012012552) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 106115691405495) (lf 15638241445) (lf 918841536971112478)) (node (node (lf 972878685320454294) (lf 91262686642188) (lf 972878685320454294) (lf 972878685320454294)) (lf 128106595131529) (lf 132507192058063) (lf 12483657872)) (node (node (lf 12282306727) (lf 1071971067906097172) (lf 12282306727) (lf 12282306727)) (lf 8265082710607389065360) (lf 16846315707) (lf 954846692342661144)) (node (node (lf 130854635782286) (lf 8560172049193664806954) (lf 130854635782286) (lf 130854635782286)) (lf 2056415) (lf 3490127) (lf 116559776301140)))) (node (node (node (node (lf 1597587) (lf 131954281758832) (lf 1597587) (lf 1597587)) (node (lf 958521) (lf 140750642249776) (lf 958521) (lf 958521)) (lf 1810637) (lf 3309929)) (node (node (lf 10671497359) (lf 738665108900970504) (lf 10671497359) (lf 10671497359)) (lf 565315) (lf 62129453998121) (lf 109964250529864)) (node (node (lf 1802400) (lf 87970460073998) (lf 1802400) (lf 1802400)) (lf 130306960629957) (lf 132507192107217) (lf 131953878761584)) (node (node (lf 31338833158153) (lf 936856485370658884) (lf 31338833158153) (lf 31338833158153)) (lf 974871) (lf 3178761) (lf 7822338308443889827870))) (node (node (node (lf 2617319431) (lf 1008922877649223764) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 1153025970560024632) (lf 135802102669479) (lf 135802102669479)) (lf 8302034753247350751392) (lf 3506557)) (node (node (lf 936836693155233928) (lf 936823494652854280) (lf 936836693155233928) (lf 936836693155233928)) (lf 8412670172896167502018) (lf 16040960235) (lf 1008918479804039244)) (node (node (lf 106113677910169) (lf 1153029266276384782) (lf 106113677910169) (lf 106113677910169)) (lf 1712209) (lf 2007157) (lf 864778000074522648)) (node (node (lf 828755251310133384) (lf 6789203550022498926628) (lf 828755251310133384) (lf 828755251310133384)) (lf 5973385241) (lf 3178789) (lf 918834391085056054))) (node (node (node (lf 84122371432583) (lf 1004403882979688484) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953526441) (lf 1153051260938453072) (lf 12953526441) (lf 12953526441)) (lf 1925315) (lf 113262785069134)) (node (node (lf 12282159239) (lf 747675606019325964) (lf 12282159239) (lf 12282159239)) (lf 57729796874309) (lf 132507057627309) (lf 819742003264143390)) (node (node (lf 1466531) (lf 855774093314916372) (lf 1466531) (lf 1466531)) (lf 123709085573265) (lf 16443580601) (lf 1080966175351767064)) (node (node (lf 15839109290) (lf 1153055656032239652) (lf 15839109290) (lf 15839109290)) (lf 761883) (lf 3547567) (lf 131954281644144))) (node (node (node (lf 2885804043) (lf 6051171642093026263048) (lf 2885804043) (lf 2885804043)) (lf 106115691372703) (lf 16443547845) (lf 107215269986344)) (node (node (lf 1269787) (lf 114354578391052) (lf 1269787) (lf 1269787)) (lf 8560226109437932765320) (lf 1080995317913796814) (lf 113261241565262)) (node (node (lf 12282290311) (lf 140753461166100) (lf 12282290311) (lf 12282290311)) (lf 1728707) (lf 1711434936395595868) (lf 105564660285470)) (node (node (lf 20402012209) (lf 1153049059365027882) (lf 20402012209) (lf 20402012209)) (lf 1728667) (lf 3490133) (lf 1080966177365033014))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080969475899916342) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089971177395601554) (lf 882806686598234160) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6510321749) (lf 3375457)) (node (node (lf 147335430619140) (lf 9002650693891923230728) (lf 147335430619140) (lf 147335430619140)) (lf 12819292319) (lf 16040927463) (lf 113262785298510)) (node (node (lf 1532059) (lf 1044939574134423564) (lf 1532059) (lf 1532059)) (lf 5302231115) (lf 62129856913489) (lf 102266796376118)) (node (node (lf 31338833174565) (lf 828752502127525924) (lf 31338833174565) (lf 31338833174565)) (lf 102762974726248130400632900) (lf 115457101795695841518534718) (lf 1008900885134966814))) (node (node (node (lf 2483101701) (lf 927851487286640712) (lf 2483101701) (lf 2483101701)) (node (lf 7852040213) (lf 140751447654448) (lf 7852040213) (lf 7852040213)) (lf 1843423) (lf 3457393)) (node (node (lf 13892706439) (lf 1153011673687425032) (lf 13892706439) (lf 13892706439)) (lf 46734412161093) (lf 16175145191) (lf 109964250579016)) (node (node (lf 105014166282391) (lf 8781388847497343172622) (lf 105014166282391) (lf 105014166282391)) (lf 61028197523471) (lf 9445818464107210014928) (lf 116561118625876)) (node (node (lf 57727649128457) (lf 6789149506826970382372) (lf 57727649128457) (lf 57727649128457)) (lf 2023641) (lf 3244301) (lf 927836092513239080))) (node (node (node (lf 13355786375) (lf 131954281267312) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 8560172060188781084734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876647) (lf 3473791)) (node (node (lf 5704458261) (lf 8560117987306438590472) (lf 5704458261) (lf 5704458261)) (lf 1630279) (lf 16040943819) (lf 131954482593904)) (node (node (lf 12953329809) (lf 1153055654555844622) (lf 12953329809) (lf 12953329809)) (lf 62127843434569) (lf 2023543) (lf 900814493675225112)) (node (node (lf 163830118498314) (lf 9002839860469435924516) (lf 163830118498314) (lf 163830118498314)) (lf 14564368585) (lf 3227943) (lf 12886425772))) (node (node (node (lf 110512261111941) (lf 1044957721445335096) (lf 110512261111941) (lf 110512261111941)) (node (lf 855786745484361882) (lf 1153055660595642472) (lf 855786745484361882) (lf 855786745484361882)) (lf 7047258149) (lf 107215269855256)) (node (node (lf 10330573028832560988180) (lf 10737811468) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 99135164195684672269221896) (lf 1067481769849749676) (lf 819747500822282280)) (node (node (lf 1026915284316102818) (lf 828760191729549332) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 123709085556881) (lf 1153056760913526968) (lf 954868684320047128)) (node (node (lf 16040583339) (lf 8560118003799113007142) (lf 16040583339) (lf 16040583339)) (lf 614427) (lf 3424585) (lf 1080973873275338824)))) (node (node (node (node (lf 1335429) (lf 8855392018564662329398) (lf 1335429) (lf 1335429)) (node (lf 3825623061) (lf 882809985133166640) (lf 3825623061) (lf 3825623061)) (lf 761941) (lf 3490145)) (node (node (lf 1171471) (lf 140746615324680) (lf 1171471) (lf 1171471)) (lf 106115624272032) (lf 16040911015) (lf 107214867447862)) (node (node (lf 12550627475) (lf 140750642249740) (lf 12550627475) (lf 12550627475)) (lf 8634004080183119200394) (lf 62129722695729) (lf 1008906381753581622)) (node (node (lf 26940786663433) (lf 1071946882005975076) (lf 26940786663433) (lf 26940786663433)) (lf 990910679573217476) (lf 141303352131776) (lf 1008908581716361246))) (node (node (node (lf 4630618117) (lf 927853686309896268) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730988573316399126) (lf 140753461166128) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 12986944728738600517712) (lf 3277175)) (node (node (lf 114908697059465) (lf 1153012773199069192) (lf 114908697059465) (lf 114908697059465)) (lf 97926681079912863791333380) (lf 15638241449) (lf 123158390112352)) (node (node (lf 8191210140627843104910) (lf 882783596853985294) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 114912858300615) (lf 1153054011731804368) (lf 954873081829687368)) (node (node (lf 101716168335497) (lf 1153012775078117412) (lf 101716168335497) (lf 101716168335497)) (lf 2023623) (lf 3293455) (lf 94569275310120))) (node (node (node (lf 13356032135) (lf 1004392885984198664) (lf 13356032135) (lf 13356032135)) (node (lf 3825541145) (lf 8781713133058793504830) (lf 3825541145) (lf 3825541145)) (lf 1990885) (lf 107212988088350)) (node (node (lf 3691241495) (lf 9002947931467330224136) (lf 3691241495) (lf 3691241495)) (lf 13490512007) (lf 7584194637) (lf 102264783110168)) (node (node (lf 8265006124671624741008) (lf 107762877497364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 62128917192781) (lf 2023667) (lf 1080958478770372632)) (node (node (lf 15772000427) (lf 7674728330355460833316) (lf 15772000427) (lf 15772000427)) (lf 1843417) (lf 3211569) (lf 131953878990960))) (node (node (node (lf 7379382255801213173892) (lf 639585914816921608) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1126002723126591642) (lf 15906709733) (lf 107214867251230)) (node (node (lf 119309428072601) (lf 936838887815544844) (lf 119309428072601) (lf 119309428072601)) (lf 110514274869385) (lf 62129856897103) (lf 954855489643642920)) (node (node (lf 1368103) (lf 1098979471933243412) (lf 1368103) (lf 1368103)) (lf 132505178546321) (lf 1153055660596461752) (lf 7822338305145354944536)) (node (node (lf 104465014505614) (lf 1153055656166457382) (lf 104465014505614) (lf 104465014505614)) (lf 1810635) (lf 3457357) (lf 1008919577772163150)))) (node (node (node (node (lf 1597575) (lf 113262584086606) (lf 1597575) (lf 1597575)) (node (lf 3422855189) (lf 1044942872669356080) (lf 3422855189) (lf 3422855189)) (lf 1843421) (lf 3260771)) (node (node (lf 9731956875) (lf 1044923083607834632) (lf 9731956875) (lf 9731956875)) (lf 1153027620231119008) (lf 1908841) (lf 1080963977066709046)) (node (node (lf 14765260954) (lf 140753058463756) (lf 14765260954) (lf 14765260954)) (lf 100344827939109294114947084) (lf 13577312605488510795824) (lf 112162669461580)) (node (node (lf 31339370061861) (lf 936849888300892216) (lf 31339370061861) (lf 31339370061861)) (lf 729159) (lf 3350935) (lf 954868684722700318))) (node (node (node (lf 13221568645) (lf 954876383585796174) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091751) (lf 1153035865762168882) (lf 105015777091751) (lf 105015777091751)) (lf 1585320401457315920) (lf 3375485)) (node (node (lf 936836693155233928) (lf 828737101985349640) (lf 936836693155233928) (lf 936836693155233928)) (lf 117111478853765) (lf 8855486620552901755048) (lf 927851487487967304)) (node (node (lf 10805829777) (lf 140747018207246) (lf 10805829777) (lf 10805829777)) (lf 8781650092566125297806) (lf 16443662515) (lf 116557897252948)) (node (node (lf 128105521160357) (lf 1044925280483147812) (lf 128105521160357) (lf 128105521160357)) (lf 1777753) (lf 3359007) (lf 102266796605494))) (node (node (node (lf 40133852209157) (lf 140752454746120) (lf 40133852209157) (lf 40133852209157)) (node (lf 101717107875993) (lf 1153052359644790852) (lf 101717107875993) (lf 101717107875993)) (lf 1892547) (lf 13087801488)) (node (node (lf 12282159251) (lf 1153052355618258952) (lf 12282159251) (lf 12282159251)) (lf 8486430125394151096454) (lf 130307900154029) (lf 1008889889079164952)) (node (node (lf 1351843) (lf 90163174998036) (lf 1351843) (lf 1351843)) (lf 132505178595529) (lf 16577896633) (lf 105565599760408)) (node (node (lf 130303739125925) (lf 1153035864822644772) (lf 130303739125925) (lf 130303739125925)) (lf 1777817) (lf 3424567) (lf 113262583971918))) (node (node (node (lf 1138699) (lf 882780298318807048) (lf 1138699) (lf 1138699)) (lf 12953575611) (lf 16443613413) (lf 1008913529518686238)) (node (node (lf 972878684850667656) (lf 855775192826560524) (lf 972878684850667656) (lf 972878684850667656)) (lf 128107132035209) (lf 16175194343) (lf 12886311056)) (node (node (lf 11342766215) (lf 140751447654420) (lf 11342766215) (lf 11342766215)) (lf 8855446076609906933904) (lf 16846250171) (lf 1080947481909264408)) (node (node (lf 130854635749518) (lf 1153029268155433002) (lf 130854635749518) (lf 130854635749518)) (lf 1826971) (lf 3375445) (lf 1080987067414872160)))) (node (node (node (node (lf 7158066364012550996100) (lf 12886425726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825508373) (lf 1044949469739221040) (lf 3825508373) (lf 3825508373)) (lf 794719) (lf 3342697)) (node (node (lf 13892722831) (lf 6789140484234552836104) (lf 13892722831) (lf 13892722831)) (lf 1614019) (lf 13282160193960349040680) (lf 112163273785420)) (node (node (lf 1302559) (lf 6125057700878335901710) (lf 1302559) (lf 1302559)) (lf 990906280989769924) (lf 132507192074449) (lf 12483428478)) (node (node (lf 57728185999397) (lf 140751448309840) (lf 57728185999397) (lf 57728185999397)) (lf 103367511432038938879508502) (lf 3211529) (lf 819749701456150568))) (node (node (node (lf 2617368583) (lf 1080980471687282772) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 1153035866164822072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9445746397716005191840) (lf 3359103)) (node (node (lf 114359947894920) (lf 1044909887320358920) (lf 114359947894920) (lf 114359947894920)) (lf 7822338331541218279556) (lf 16846266603) (lf 1080976073842098252)) (node (node (lf 106113677910161) (lf 9002947934765865107470) (lf 106113677910161) (lf 106113677910161)) (lf 44535523156041) (lf 958549) (lf 774711505085333528)) (node (node (lf 1044936279962468516) (lf 7010564478907416199204) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 6510288969) (lf 3227941) (lf 927841590339813430))) (node (node (node (lf 92918464454791) (lf 1044957720103157796) (lf 92918464454791) (lf 92918464454791)) (node (lf 12953526425) (lf 1153052360450097232) (lf 12953526425) (lf 12953526425)) (lf 1990851) (lf 123158389719136)) (node (node (lf 6715326495144419672198) (lf 78068546912268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 44535120437257) (lf 1080994218402152652) (lf 102265185763358)) (node (node (lf 10773348921001831055364) (lf 1098968476816801812) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 132505178595473) (lf 16443449529) (lf 102264782962712)) (node (node (lf 15839109284) (lf 828753594659766310) (lf 15839109284) (lf 15839109284)) (lf 680011) (lf 3227973) (lf 12886311038))) (node (node (node (lf 11476787339) (lf 6124958618387998687240) (lf 11476787339) (lf 11476787339)) (lf 12953575583) (lf 16443547813) (lf 12886310947)) (node (node (lf 2080595987) (lf 127550328537100) (lf 2080595987) (lf 2080595987)) (lf 8560262138234951729288) (lf 1974385) (lf 116559776448596)) (node (node (lf 15503646887) (lf 140753863868436) (lf 15503646887) (lf 15503646887)) (lf 1990867) (lf 14093884496544902529118) (lf 900814494077878302)) (node (node (lf 1466419) (lf 1153052357899960362) (lf 1466419) (lf 1466419)) (lf 2056395) (lf 3359063) (lf 918839889314283574))))))
set_option maxRecDepth 524288 in
private def p15850 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x109c1b24aef8bca0b92576c41f08652bae21280cb02452ba61a285948bcf18c42f34ae780b21be2572c33f0fd52b8e32084230c7e1602563c55304b615b2182c5150652133418245e38be2178a1c4c3790711165616482e886a70d3c1a883490faa1f4c1a987d6800f001c30285948b7310942dc4abd8196039a53ac42504e629d253fc1a9114d17f630885fc8be319042f8438d86f60e3253ec37b0b89189e314862694ef0ea44d1c3b30ad11ebe2a884a70ac91eae1da856509620b5a372c4230f5516de20f840b0ae61b92120c5b70c7e048c1f48580847f08fc1d982408f5729fc09147a981a60f2c07a428388560a0a02ec06300ba007a316c37b0c5917fe32085ff073d1e8e1f48ac88f3f18c43cf47a1884e0dac1e6843a8f3f182c21947798c8e17ce31485f284d3109413982688dcb160453e843288830dc422045dd813a04ba07dc0fb0f561e943d143b7884e04ec3d440fb8f461b9407d428b818e039207dc7a30f5e03ec20583b70c0e190431f85730bba1de4564879f0f420a2c2ef47ad883a04622efc275051d177607d85df0f46102c1db86070c8218fc3d785730b161eb409c85dd0f3e04b6080812c885f0efc1a8842e933b0dfc2024859880e14fc55e47a981b60a1c53b45df8f461b942ef47a786be0ce220ac57315910d9620a83650875177621584230a9616042bf827109e21e9a2ddc2a7133909a62b9826914e916e656380cb0c26048c2ee85ba851b10541b3843c85171ebc21180fb0f4609543cf854b0f4a1eac2dc828d0b160a2c3d6857308160edc30386410c7e2b242bf877909e210ac3d3c101025e02a43d345b98f461e943d582550f3e1ebc2ef81390ef209cc2dc45df81f6268c42c853f0bbe1ea2570c2231385175e31885d695bf182c56ec6310b652b662a8854f08c116e63d7842301f62b64564863f0c92190430886070b720edc1ee8a7484d309a45644adb86f6177e1e485de95b31ebc21180fb07d20f6c53a827d076d29ee21580d1050a29ea13ec27d0b6d0e4e1bd839295af0dec20c839095ab0dec1c8438d85660e321dbc41f14f210cc3d483b715a70dec2ef4ad1883a0d54185831e860b0c141914acf86f60e32307c6110c1d2b2e0a4843e80eb04dc53b407380e6002403a4ac1820e046a55fc0c7071503ee07d87ae95730f5c07a427d8c82181a096c42b04fa036c09640fb81f61e8255bc3d7156d03ee07d87a28e7f0ef41bc8ab881f703ec0a1873f15961ea43d287ab0a7a2aea31cc3d3096215b207dcacb0f52103c3d287ab077203ec3bc83790a7a18e4124825f0e7e032c56047a5884e0f3c55f463995961ea420781070a7a0a4c2c58a790f5a18242b9863b0c7215f42678117083a1e92149c27705252b362b98a79159229f6303858d8c8218fa07dc0fb0b1a04ec3d5458d81f62b2c3d4853d080e163409a873e8b1b031c55e40fb959a10ac53e80db0f3e1e8c2a5810d025e15cc56587a901521e9c14a84230b1a162c3d587ad14f213c430780fb0afd2b3613c87a29597106c08381190dca1e8a564c4230a9609cc2c042838506036c53e4abf82962afa563c3c108652b160838114958718ec31c4ac1818e2ae255dc3bd06f2101c55d46e5828e1b9255dc0c715752afe20b858d087d17962fc863b0bc904f61eb825f02792af61bc83b915770e2c2518a7895730e2c07385b18bf218ec2d8413d827a034407a45f58bea18e255bc0d301e913161bd8543098a118255ac6110b7113a621384e882bf0f242b440338066057a559c3c708360e3a2e2c41905660e3a249c05b0b8a18cc2ce4491892612441da404f82b2124c02745a583fa173c31a85a515552ac602483b4955f057429c8206955b186c2de42b1853a0e141584aab80f2021a2b7c4ff09bd159e1e383b4809f013c0c041118ace0e9c2b7410f8222043c00f4aa984ee099a2dac6350b4916462c88006863b0c7418c84048b3703a42cd85b482d7055c23a816a954f11ec552c15702d52a8e02583b4858b0a7c162416782ae059a30dc6330b89171e0ab8039090205aa2c9c5930b8d165e22485970c3523162ad852e911b23144464aa189be12fc260840491a3171431985cc919f037412248c58436231411288cf0ab6234254fc07b038d2a76083826a82db055c0b64a9b8b96168a54cc29f007212041604a97853e00e424082c287270f241c945cb8c66172a54ac4a50235188631085a98c0a16a2316c3c70bbf106c1c845bf8b4e132e31685de841314dc104416582ae05920eac62d0b7d020e265808303a918562c98615089113a620983c508791396272844d09d12a4e32085b695230574081810704112a3e01e848502e52a36252811489c7118427a84e29517109c1e6836d08792a26213837b078a0ed2543c191030a228a095c10102552a0e2148a82950b09bc181c5770aea118217ec303074a0bf2263c157090205b2262c4c7098a1012252c103020a007a251c609088b18ec2fc410b894a11142514085821602122fac63b0c1116662cc85f486a710a4165830b06a60cd2541c2cb06712a062138361082a10ea53fc58104d316e407dc6110c9103c607d83a901e1099e134840304cd29f6086812c94f704d453b4a79883e0ee4203843294ef04040964a75819e048a539c3c1085d29c60a8815e94df29bc016802710ed29be47680231141) (q (ReplayFast.packedGroup 6 0xdc03682c085b71d140a487db07920c7420d83c100ea0b6c056806d05ce0e3a18ec3c10bce182c15742e7854a1f4c30f82e706420b2418587d685b705243ed813705b61df2145c74502921f6c1e081370efa032c3ec809b880e17143058add0515024e3a281490fb604dc3be807500a6026c25980930fb2106c1e482db0faa10242e286070c1217c42f6831d071e1f4c1e4841b00ea12cc3a280cb0d021a1454c8591038a1f5c56a847d0a82156c29884e30a5d0c761e4852a85b70f2420d838f01721d141e080cb05661f4c16d8607055d0b6e2c88b0881271d141e080928137014c3a281490fb60f0409b877d0fba0b6c20d83c90c0a0abc30485ed1586026c1c787d508121f741528a99099e139418a89d307ca088c2be409b82921f6c3a283c10fba0abc30386050fa604dc3be80cb0136164456887d6813705243ed87dd0c0a1f4c3a281370efa032c34086850c0e16443eb841b06160c8421482b905760dec27084bf01720c7404d84a48b2317c454982c90b2118161e480750e8a12d417e82b30faa10242e286090bda181216dc74507821f64049c4070b8a181c3048a930be2111404987d305b61f54317c2a70c53031c1c442db8e8a024c3e98053019603141c482a505b62b443eb85918242023c05c40c5818e1d12049c0530e8a032c03a81830d0619fc16c83d3096a2c3418082fd0fae0b1c1528121071202440498025804a031402d85910b3d188e16582f88c3f1f4c152803708f20b9c16082c705920c6419a87d68c3300dc1c74617808e0ed2309c2b9159d14ae18082fd161a0b1c15282b30fae1f541838341062a0ca426684eb0a55035e06b801e8c230c5419485f10bd5181617e8b0d054a0acc583430588420c12262c54109890486210812089c712f4271446d88521e9a019c46d0065180e2138aca886f063c543441f832a2a3a0aac155153d05c60a98170855f107c21b417382a605ca0e3c155038d07260aa81c8853b0a74157432b88420caa1c5c37907150e1e1bc8386886b107c21a458188461602092c4250249160e21185828aff108c2bf45878846161a194c42106510cb6210832c8bf318442fc45918c6a16422f7c6290bdd0e7e318839e8bdb18ec2f645db8bb6187a2f0c5db0bc116be30285ae8b4318142d0454d8c4615322d6c6330b591536317854c8893185c22446018c3211221cfc601073d17e6301839e885f107c21745e3819e048e21281228b8b0f04218c41f086116ce29b80c1046a081a1c6c3c708320e322c2c4230b090a36213828c8a770f5c563444384b62ada095c42b025508260ae8208857b0a7c15e42c3853e0b0a220c37f0a75030e1c080c282d3055c0b4418182b2060221fc427087d10f6213843c8877109c21d439586f60e521c7c37b071d0c3e151830e857f0a7c15f42c1853e0b0219ac429066910ce213844285af0a8416b433788520cda199c42906650ce62148338867710a419d420782ba081a101c15d040508160ae8204826310ac098412f885604ba096c1390259020e0ad8082856b0f3454040b780d6050405b80990f5a100425282b5063d0a0e58587dc80eb0a0c03a42e9882e109c0a484408507105c21383cf0506162456586f685071d1407d87dd05061bda15bc037063d0a0e1e7841702921f7c2118427087a0cf41468a8b06ba1f543e987d70786016424e82e880eb0adc3a280750ded090606d8287026710ac09940758fb603ec12087d300b2093c1e0841f0fbe102c3cf83c101920e7406585b70efa09c4215807484830a0c1b784b10fbe09043ec83e788362b043e342418fb603ec12783790782107c20584330c1218ec30386410ae60f4c120877d020204dc1f387b90aa6178c55f424186f20f0420f84330c1218ec2fc86070c820f4c06582410c261ee4029855305fa15ac152853d070d0a0e1e987db01f6163c14187d9049e0dec3ee85c50faa13942678a4285070f0407d8a790c1618c42d9824f018e0a0c2eecaf101cd09062a582730481149e16683b487cf18fc215854b0b0209c42ee42b78fb6102c12487450782107c07d84330c1618c42d982630aa60a0c3ec841b056e1f4c02c80e901961df408086f7072304dc08a42b78fb61d141e0840b083e10cc30586310b66182431d85ed15fe0f9c37b841b06f609241e083910b8a2acc2ad87d5054a0adc293805305de03a406480cb15ea0ed2293c54106de12c420d86810d0a2c3418087d7075a0b3c1668307068212942628315099a149a1f3c7db0dee1f7420d837b0782102c20f84330c1218ec2f683910b8a2acc1f3855b0faa13941798b05869e133c52e43e788360dec20583910b8a2acc2ae87d5054a2c341a78b04824304841f3832a96072c343eb830105fe0d8c1528b030fa92c36165835906012c2e1a483531613027c3eb4b078faa2c163eb8b03899e2c06183831494e70f0420f80e915be29ca309c3c10c2629e257fc3c90fb21d14124828304c5184e2cd861285070f0453c80c70c1618c42d980e701961df437b813705061f1a57ec09d021a0a142158137025d2bee0bf849495f302cc0394abf8bf22afa57bc41b02292bd6215877c8f3f03a43cf85b295e710a416583b48bc714f42b542eb81ea03c41d980530ad6125c17542e985920c1c27882e90bc60ca2126c24d019a1cfa578c0cd0f7117f62fe863c86cb) (ReplayFast.packedGroup 6 0x936003852b000e153412682ab081e14fc3a68a790c122b0c3a181070ea215cc2be84cf0bbb1d24163c41d0235026e156817501350aae207800706a604e429f80c70f0e032c39f82c7049e092c02980fb0f8612d415545bb8b7e0a722d8c4b50ad9074e0e9826c8b33051c3824597828e1bca2c8c14702721b6a2c0c199141915362a6874b07821fc22a6c3bd07721d32299c1470e010d4e1a98a78849b095412e80fb0a56051c36587010de6101c063853f049914ae0a386fe89eb12cc088444988f20b021f3c2d70769001e2248007082e04721cfc4150a960e7c322433385960cca003c3e7000d13960a0806b01e111062a7844089c70ecc07a44e1859208aa263c3d7096609842b640e3880e0ee41a582a701c50b9e173838a85070b0c23c8320814b0284052801e800f001c3e987db0fb2101c1dc82830faa0d2c15384310c121114263446d89f211b226cc06901e1134e03480f8898f14fc1c344c584021102257c54b012510ce2578460816f12041624007800e02dc219806b0ded128e2f9860c88fb0d041154433889210cc1b786f68867001c1ea80f3076210ca141c2830893001c0a086f6886712c41804283883a047205bc7d90fb61bdc14187dd000e01ac0a083d5080e0ee43408685086218242f680b701e603c43ea84e50762133c581855d0ac214fc53540b786c6107405b44258be6191c2c243e58bfa15f21bcc423019a152c2fc86490afd0dc627c833286ab0ca43bc857e858f0b1c1c543538c1211141a8c40f018e14fc1c54337896a12bc160430d8ae615fa185c49705fd0bb61f2857e857f2a4c2c682bb8f4629d2146c5e5070d03fe13980ff1591001e00386f681cb00dc15f4025861a1012003c007067a03941468025079e1624219428d804a001c072828d0faa1f741a687d3082e2a2a146c02501ca0f3c14640ff8c922ad409240e582920092062c3cf0b1210ea05ec09f066d024604f80bc80eb128c1c3402580ea001c3ed86810d0a0094048805f00ca01b43e9834b0faa10745464091800e0cf405f40258fb6102c3a283c1000e0cf403a80250fae024406287dd096603fc3e9834b0faa0c2c15d8053015a0cdc27587df0ae62bb4303860b0b1a2b742bf839d01c90aee3ed840b004a1f5c003833d013e02e2062c35306a202b43e983d3096a2c32048c429000e0cf403a86810d0a02443ee84b301fe1f4c1a587d50616107456880c5064202b402f806509b20cd419b84a505860e9416884c515ad031618580750966001c19e86810d0a1074568832109b2134c06287d907922b5c15d854102da11840e284f5118903fe03683d3161902460038351069e1f4c07f87d4804b1d141e08007067a01d41a283410fa61f54036802501220a943ec80ff07120b9e222860915d903fe03a806d000e0cf404880fe85530aa40fc40e7854e0e2418a85ef0bf5038e1c484450c1210c206bc40d054e2bbc1c44055865214542cc862a800f038c02a83710fba0d9c3ea800709ca133c173895281ab035400f409b81ae0912049c5730b0101563ed82e7000e01d4340868500aa017c032806d094a1f4c08a87ad08361f543ec82bf054e253a02ac0e70126001c44487450782038c03a840708621824222838b071214f4152809b0fa60a9c3ea87ad020201543be409b87a612d404d82fe8127024c07342e7818a039e3ec80e70836001c08a40e7820e1f1a071c2ed00ea001c3a280e701c62254036806500be0b9c3ec86810d0a0f2420d84a5071e2b543d6831d88fa0b02173c2e705db001c4a842e78706039c00380750e8a1a0434280e3112a017c032806d094a1f4c3d682e681cf001c16d80e685cf1f5415f85ba85b70f3c20b843c81cf039c3ed40c381aa030a049c7450782101c063843115be024a073c74500ea001c4cb82590f7203341e0840b0862182c56e80e7018e1f6420d83c915aa156c4cf42c78b62039215cc17503ed0ab60bd88ce855705d40e142a98b2e1752145c039098d08ae183832881ff03143ec409b875e15aa049c0750e8a092412c85dc81230acc012405789e20ca2012c4b505f9001e3a2813702921df43ed80cb0782024c05980250fb2001c04d4025812602cc3a281490fb604dc3be80cb08360f24012838f0e8a1f5420485c50c1217b430385f10792106c03a82a500ae1f4c54c80910fba12cc1af81c50fae0b241838329062a2b5427584cd0ab614a2048c4090b8a182c56e8609158617b41e084cf062a0f942be8225043a039a02bc3c900ea0dbc25a82ed16061f72012c3c90836024c059874502921f6c1e081370efa0d8c1aa87d30fae0b2415786070c1616342f3838f0e8a0f0403a82a505760ae4172816d092e07040ba87b9082a1f7a003c74507821f6420385c50c0e1824305844515ba01543ea8057000e18bc3e940078be22a4c1bc87450196109403a81830d0619fc16c836f06b20f4c25a82ff0fba1f5c1638307024217fc194803b012200941c4838b01ce0aac1568533000d015e3ec8745054a18a202ac745080e171430686270c162b7430484450c0e17c454983790782032c21286830cfe10741b1835506d21f4c3eb87dd00aa015c16481210bfe024406283890716039c15282a905c214cc182800789de13c427684490a9a1804115800701fe2baa049c07501260a2c20d83c905b62b541c7888d0a86))) (q (q (ReplayFast.packedGroup 6 0x2b3a15bc41d08020adc252404b80962ac218fc369017d0a0e141831e8f8b133c3e2468b862a1a2c2be44e1867e1382586c1070f592c2e2058aec9613032c30f4b0786de14c2581c2730ff52bfe20d811a85730a0415c4af788f20af257ac28107012bc62c985a695df105c0a48ac495cf08d41da4ae3815607ba541c5b50b3d1a2e152853d0d15271e2b9881e8927054c01e849288070fc420146bb86b22a0a201c4030235117e11089c688a7112c22942ab88be117415186ba821301ac08440b7807202da116c2ab04e608b2505ca0b044626c2570c2f30c320b0256fc15702b60762569c21314652b2e12e828e898311e426084de958f130c26f445388a6137a55fc57b14c52ae629a8578956f1c7c1398706956705dc0e14aad82fa091254fc17503dd113e227845b09bd2a3e1a087c682db11ec0b64a8d88fe2a92316c41b072b18b41ca4a8b84ee19fa543c2d30675101620d84049503072c0fa40bd86be13e405e4a7d839607c2053c0a7003d290e0a38112892b0b3424a4a3b89aa11824e9c27b051d01d61a582a700ea10c21caca99072926f61e58ad28c5f09ec271c147051d0e0608385f8803300641c0862e85cb0e9c271409186be0242146c28d05c903e6069806904ae03e2097c285025d0e262068388912b050457b461f8a7e187a07fc0cf01fd035e1dd80d69113067c44a4351898622220a8c3bd06a100ce0a8803287a305141e8456786f6159a4d1c34505920ca2308c3070c210cae183832a8c7f04dc080863e915b04043ec44d9853e1a340a3845f08ae11442a283d709ca136445680f5096e0ecc2b5499f8b160a624cbc147130b09dc14748ad87ae162c4564969853e0a8c20e8369063d1ade20e86b692a72b0c2be468d883625a2345c3c508262b3a343c6870d1a13c434548ad93462ae235dc57908091ade14f82a3064510de1b1831e873b1f5c4a98437135a06644564123873a048a35ac6b506820d2c35b46b58d760d1435a496987960e3a18bc40906820c1c18b82ba92a71f5c45f89b703122782125c29f0542092a431c3c910bf106c1c7462387920e3a1f2c3d706fa0a842a980d30769037e06f83b48717103c1f2838a86af0d5c311485d89d6125c294485b82ea0a041224433895610ca1e8c41707a121463e882690f6d16e61ed83e90b7109360a1824c883f13dc2798460845f152c117415382a6107a244c851091121562e1849e836706cc4b448538b4217021fac3f707ea17e2428c85110aa066442f48518336254a247c48f0301109618385730849213e429884f10b60674428484f8346065c427485390c621740cc885290cb00bc555448990b621440d08864808b12240c04041808a01040f949698912259e022818092a7069c427437385b20dca4a8c3bf105107560ea80868bdf0fdc1fa842b0bde0a224a7c2730f1912ee25d81c884cb099414448cf89fe191a462c03f115312140b942bb87720aea433c8a910ce218c0cd885c87a30f4421f422f819e09cc155822e916f0f5c2b648a9915221940cf885a9153065c0d2885e912b066c0d088b6811300bc14e85bf0111222623d81d709cd1f7e0168a708fbb1f744b3822113791f76109821112b51f6613f87d88fb7050c089432b85920d1419547d9827e18fa323c4bd09bd17ce23784770ac911ce1df82ae884b0d2427882f50afe0e641cd843109460ca217ac6470c9217cc3078329072e10c202bc4f100ae152c2124037806e11cc17a82c082cf075c0b347d78fae066c0c881a711351f5e3eb81a1031622a23ebc89d032a26920b3c47b02cd1f5636c834f0da51f4e09c86808f8f102421847b988120d3c21847a780720e3a1a9c35315d90c5e18b8608826304c420083b106751e8e1f883f304d91e7e0bc84948efb0f1c53e411d883604723bcc41b0d011d1e082810300ca017c00f411382260fcc08e474587822bb239fc44f0409170e2ed85c28c6704fc31946f7827e09e414a412f821a04ba342c46714e22ab40b946298d0a084c3144685929608844c245b78a9616da173c40705cd1a0e10a822c82130dbc05f40c38212030a340c101022d19fe0a382948c83051c562461d83960772250c4a100b6168430e432d86820c1c196461f818e187a06cc1cb04cd035606c80d480af0d3418382c900ad18fe04e812e8c7708444b4463584ee0a52319c27f013a04c2318c0a9025d033606380cc8c5f040c18784048c5308444a4461f881e1cfa0eac1d50b4d181623f816c864f0c9c2c34603880e0e2a18bc5ed062d1806300821515c1180630089dc8bb317642184389854e0e22066c40f019901f603e81c68c03084451d45fd882e180a2fdc2770bf3072c13645ef839609ba0e8c1d108c1179616583570601177612a85530b2d176657186068b332b9c07d424b87a612c417c40cd819a14fc12540e78776039a2c8c07f003d1536054833a849b001c0a5824c8497092c39f4353857e181a128c25105210936003824d0a9a0d4c0a387030dea14ce2c582550a550d4e003859106a614ca2cbc58b0c7114ce3f887c10fea152c13985b686a70d4c003452b84ee0a421a9c5330b2e2b342cc42bb880e10c2126c007029609342998006849b09342a683530e8e1d2c2038a790c12111415d4353800e15341a9852a85771d0c083853f070e0a9c2ee42ab8bb2175c55a86450575) (ReplayFast.packedGroup 6 0x92c35386ad09c2128c15d42f58d3e1a741df84e10be2134a13cc29b04f10a56204830705ea08ac2bf8607073210c213ec3450cf509e6329838f0cc2195c2c5827d04f20a5213ec65b0cba0d04204827d0cb60e3c33086570cba0d0432986630c9e162c204843709d61264328854b04e6178c1f4852b0b0e097c324864d0c1e171224cc3410bba11f432c44378ca609dc00b801b015610960fb83d98b16115c00b852b0a6609740c0438f8cba196c33183458812109214dcb1d05350c162c5899a85db152c17642938b160a4a08cc10d0272046214dc29b0ca50aa6278854b0afd0a6e4b48b1d053610dc34e429b8cba2c743518349068a1994352829b0be20e3a14dc6b7099a1074164849906920f04325829f0536268c1ec84310c0e182c306858d0bce189c17683050a2e152424d82a8893313c435242ed89e20bb21a2cb1d10221a6a184c49d0b2901d61dc807485530aa427684ef0a12185440785d100b207e2154c3450592268c1828309093a12641544437853e0a8c20e843689a7181c54744c78ab22ce207cc3d701f201742c5825f07ae131c1d984d2855710ac1be841702020aaa1e8c58907a10d961e7858906c9092e1b7824a8cbb19743554943820e0a22315c1b90c551976521865c91670a7c431481184be1362407c3bf15d12036228845d09bd202626d8a3a88c7118c1708030900f06d454642e584be0b92301c53f0c05024e5858399012516de1e085b68e7f1cfc55247fd832e27923f9c4f104551f960c38a088fc3154c12c85828fa7106c5604583879e16242c1429784aa0a5a317c2550c5d18163d280068257034409543bb8f4e1812146c3bb054e0cfc164828c8ef31544253856c89a705342694755879215b21f3c9e70336277a14ac139052908f609c8778847708ec11e83e689cf139c1a28ae489cf1f941a087e0856317cc273403180620ac239bc03502c90ebe1d785648bef050408943e782fa0f9a12bc0d304ad16c61e9855304b216c21c4c5f707111cd606a83b485db0bb44d145f78bee17c427042e585ca2cba388c09d1675017602e8806822b105c08a412f813a04ba34cc13b082e1a0202ec7fd00ba1d543d2881107822c2c304844502a2203c20d86410e211a5e22584870a8a1592272c3d315e5017602e8710820b10743e9405d8e6a041412f805d0836203c29f880f07722034204807509ca2022082c7a5102101760a181150d2e1a64081810500ba097c59247358d2e1a6420e825f0e6a040c082805d16491cd60a1811482b305740ac823e825704d40954733928624ec17088848e63235c53282e114ad1cbe4f982e111651c9e0148a6e8e3311bc26f470d8aa6096c1eb8b0c8dff02ac0f942f185e2011c16b445f957e299a1cdc95b044a117a0d8c1b1008903be07780eb076908ae2f8858d04560e6c2bf46e3899e1fca36ac2530286177a2b5ca3d043625ca074c72701d21f6c36a42518a8a15aa074c7190e4e03a43868251158a0fc408385fb0dfd094659f87330e4e1cdc09c85b90dc503a63938b3d162a182c56e80cb167e1ccc2a9872704aa0f0407087190e6e15cc55e8251163a1bbc398824f099e03a439a85970e5d0946393871904ea2c7439884cf0e6a162c1284b15967e2c543994b3f8f4a1c9a4cdc27f05290a3e13f8139051d0d6e1ad80c4804b0094230443f882e04ec21f4287829e266a06dc28701b52cf609686e2933311bc08849559332253410e89549333086c11289988e5f1b5437780590e5d27061d4823b009b013c0c0804d076925ae4e08221044608444b549c1967a084c11289c0967b256410a895e806700a4019805a88770f3421d463184fe18c259dc1370255036e06d80a9045b0404099421f8a9608b2106c20d043e085c519420d92e208344b64189831206644f24b399672258410989c296730884108896c964b050c07842cd859a0bfa429c5090a1e29a203fc00b00fe2c92019c85300652cde55381dd02c92cd613f829696672ccc5148507144d2cce285850914b1081629b820490b7154c12c885a8f53050c12987a896630f3c20b843a965f0f5c2b446238c461512315c03502d500ae0158086892326c44e28191134d0f9e24883e6872f107c29443298c4a18ac2f8860f086a0abc1ec8397065125be1bd837f0a8905b60eb816c8533097414c495b92de088c4ad40f9829a03e2586c53b0ad211c459646138a860f2430946038772180a1c3c3b9070d13160a38b0c898315542624319863213021c4c3bb07111eae3d787aa965b14dc2a24abd88160f043058add0c122b0c2be8b1f044a2af2595c609088a054258dc0cf16350b9e1dc821b043a0b9a591c2bf16452ca616682f88b0b0f241da4583896615b2091ca930b1a160c2c283e902452c9e29b847f0a892c960ee8aa703b12c8e303843484fb09f421a4b2188ee151258fc21d0af92c7620e8ac08dcb15cc2c145b98782032c139854b06a616e41ee86e49637152c3724b1989620bf258bc40b08692c561e08b0a96270d14392425784ae216a1c3c407070d029e2bd8a5c8147028c0534323883a1004191499d875e0142468c46106062672239c4070e8906f60ba81bc871f181c239417183f623440b8431d871e0c7456a447d859211cc30385f108f92a061408a80962305740ad826688db027c2364b0f846607da558c47908ee)) (q (ReplayFast.packedGroup 6 0xcac01f82b8898303b4089408985ba0c442328088894312842d144bb899a0772251c5cd0943172c0aa449b839609dc224c1070f46046a20cc84504e620121ccc3cf0bf9016602c86d0871b2a6c25d43618fee133c3f5418f831e26ba078c73701e10d561398b1a80b31ba402c872083a30c0c0e8427f868e0f0c2a5827e84570d0c115427f89e20b241aa413184fe18c405481308523162c148426d8892077a0c6c179031907460e8826c852b0d0414a42f3804e0e6214ec31305390ad61d982f285670cc41da424381ba05ec1214025879e0ad41b082b3071a15042ac8b2906f6097420c8303004912661bd8ab115410e5e4048396892715442a7880889230ea41d9856486af12c41e9835684af154c12b410d821a0a142fc40d785920cfc06b406780ce0702184c30900b2166c2f443ff87fe1004135448d8222153c2a2412f825e03a20c3c25b0aa62cba090c1870241053612f814d133d11f626b81cf03b90f7e26e852883df208441881ef01d108be2c5863483df041c0f787d90f3907be42583df109207bc3b785b90c5e202a0f7c25f132d05be07f822f011e05bc0f7446b943a0b8446043df8f4a20c21bcc5730a96033c1398ac90c86191456185d70afa2c7c341435586aa0f7c1bc422b89e215cc20884cf060e08ac2f586370d150c261e180590611115e3d38a8d072910de0ad815d1551109601a8aa687e70fcc137438f8416086c4b642a3807a121425041b385c20e3a0c6c3ed03e1061e0c682a30366061c506818513d1061e0c387fc831b27244dd81a3031a229c0d989ae86e30a8c4e489bb0346229a151c2a31192065c46042a3833a1602150c2a1054600441af8370875f0e941d7442187da14a220fc52d090e14c2202c4e70fde1fa41a587e287db13e4008841e83230fb40c8818f10f50fb643981a711f10eee1dd892d034e21fa1ddc191031e220a14bc87511ea065447f416584f60a5a031c06302c909161dd8ace841f154c53b8244841b0834107896087cf031c07143d9860e039a1dfc10704d90e6e1de839b07b2082c1df43d9932a084c4a643bf932a086c4a5426784ce2abc13643bd877a261c110894c877b086410d894887372554104800d1519018e0a6806301e103ce079819d034626da079ca0903322712068c0d1026a03ca049c58d0c1e024a14ec469005e0a721ccc467034229c21c7c1950046124a1c5c96f0ac9083e4e4820f13850df62fa857c85e70ea453b84710ad90b5e24682d681cb0bcc072432b83222312194c19115e22312193c5e10b560232190c1b702d50c2e2378523096d0bd61fe83ed02350b1601d805a857f107419042b98b9216bc04a42af877a0e2a155c37b08090a6e4f78a67032a2362141c41d05050a661cd821b043208744af428d881a0a3213ec58b053101d6204807480a7014c393403188d600c213cc035100d097620c8612849700443d540bb826e02ea10fc0cf043d039e20680e6834b04dc0894193889611542a884ab0eaa15120b4c575098104fe20e841b0589049637786c9019a1b9a090c125024212440c68193136d049609283e7032e067c4f04125934e26940d289ac824306140c587e480e31f5436b401b8b5a168a00bca6d14ae0e144be4011802e004400d8aef0cad006e3d28010802f00443d2869a80230044362801100e219dc350845d0036115c22880170d5e04fc0b486c309fa092c090825d0156131427186bd09be0954267869504e6293a090c6c308ba1144092865f0d2a131413986bd09be048212ec93904e61a5412a89970cbd092e00886af04ee1a820b4c0110d5e1a8413b80110d5e162c33f865e827f004435786a100e2197400d801709d613c4361858b04ee0f6433f80ab03ed04960478a810d1101c603881250f4a195a092c01100e2197a090c4cf149d01c609b8071025e0aaa038c137002204bc350401184f200440388afd0d4901c614d8279002201c4090865d06821a6c09285730529049609f842b06fa115c27584f10d4609fc2c5809d0c662cd40fb83b304ba2702090c27915fa0042038cafd0d3d004613c829b0cba004409081250d7e0d2436086a900e2181c15f862f0d2501c615783c100e1049614d82790022197409081690d8e1ac409288110cd504963588341081210841e080cb0b8a181c549858d0c5e01741398a750a9604941f183e9064e17fa0b4c16904962034352861d0d0d092e22e845709fa05a4228865d06820a7c150847d09be1ae426783d314b60ca44d0851501660c2a0b4c3450cb9048633a867904fa1972008c2790536197412582f5002219d43378673077e2a3c30385f10656023c3388277084901c635488110cd1004632e829b04f2092c35a82f508420e3c34d80110d4e1aa4359869105920efc06782730a962a3c3038a930bfe0f8c2f1401184960e6406583c101c2004422880170d4e1aa41648409151e181c3058a930be2179c090808f05722a0433e807102d201642ca8a7307cb06940cf889c8733092c00884510d4e1aa433383bf07ca034c12d8a8f10b6182c33e85e7154a213c4338053092e16521c7c58b04960e3c545869c871f162c21082c9077e0e6434f86a5151e181c54988110cca032c33f827104f62bac34783e30a9617fa17ac24b0cba13ac17a838f07321aa21c7c24b0d6a19741c783998b162a2a1c7c8b309d6) (ReplayFast.packedGroup 6 0x3e603482550bbd01a637a806384160464203800f085e182422286070b1a22b403184150ef6265c12f81510e75018e3db8119098a265c3de825f01c6031c3a0400f85b204e400780630b1609f403986cb0b322262031c0630272003c08c858b00d2131437b878107ce1cea034c8ad0ef5018e09c81190b16059431a8acd0f6d003e12f8139029a15cc09e82d902320ee42038383085a13644cb8063045209cc2a580690bb2003c20240638b160f5c07c81650ef2018c09080fa829b097c14986f4827b04f416c838302321b6c336800f0f0201d429e858b05c9003e1b4800f063d04e608c83b9080e04e43f680e306960a9c03a84310a7a182c2f380c70e9e0f5c12f82ea8273107456287ce823318143fc814d0f861c0408c8787000e051c3e684c50fd610441bc822f06c1046609c874d0ff21f3408c8006848b13b40c441398bee1c0208cc1390232106c20e8573025e03041828360841709544e9414d800e09543e689970e0104be09786050fe104be0a68785025e04dc074412f8f9605340978784829b1f2c3fa820b0f8216e43a580070286102c0838379029a1eb40f7414d8dc60534074420b8f96001c12a899701d107fe5998a2f14ca144c52f41d183a214342838a2a83a3139c510416f8a4e161a0acc2550521052e14582448127102c2b980930af90076521801c825b05440f7410586860eac27886250a29004614f8ad10021036625581c2819b1f7410c821b0416256204dc38f0bc102061ed8354803b0414040801d0296274a040c01d04f61124040812d0dbd0206040871b003a09d422440818816007408280810e8a033413d829101361c7c2b985b71579026e20e815908161d1430484450aa6054407483c904ba1c7c2b98abd0ca613340ee81df039a1e9c04d8aa4819b020400e827503960e042b8840b0e8a12ec55e4081803a041404089d302861b3a040c40b003a041413a8b1d05220e0436a85710da61b643ea84cf162e1824561857d0a7e1f4c074407181020aaa00ec7a5051e0074038870e818314fc06382ae80e3007403880c10b1614ac38340c1818201741e08b0b0ae61c1c58e870b099e159a060c7db0d9901c6389801d851e0074038858b0a561c6a038c01d01820334038849b0f1d01c62b9807104ee072c06c81ff02dd033600e87388183007458e871a80e320942b08822803b0a3c24d86df00e200740708ab70b5900760838b1d086e14ac13b85fb039603642c583f507e20fec2b8857504ce16e4006801d018203342a883c915aa0c7424f81d08aa3102c3a281ef109a133c55e407180e215422f1c53f12a515463ed86ce80e304140838b1d130a14ac2fd81430b160fc42b88071163a102c58b8b230c121dc43bb8ac3099e15f429e853f05320e543ba428f820a0a3a1bec4cf06fa1ee2128c4550956154412845e195a625c2246c48d0ad90e5e10d897e852f0a5c2a183968a57041429545c587a6127a0cec9d91482067446945b78e3a133c38b4105820a171409c83048b5b1c6c367871f0b6e1c1a082c5c5115a041424d87a50e3504162e28105093617841e085ad0c1211140a8823d01d1178608081050272097c24d875d0eb21d7c1a286310eb5171608981470f4a095424d85c50e0e1c6c36f85b90e3d171612f86ce8b5b1c743dc87168b37166c39f4199842628120c7c5e1033222440d3898c831317142d68189031d177646c88cd070a223a2e2c5ad114e061445745ad918206244dd45778636077a224c1cb0891159e55e86dc833317840cd8199112d158626785dc812b12f427e401b803602522a7c38910ba035a293cb130e4113b62b0839c89cf1404511449f8aa2149a0e8c54303a111b62588b0684db2a6413643ab86861fca1c8c18b093d064e255819283230eac0c840e595c2039215bc33f056d0e2e20984ec8613008c55542a38a9e16b214bc54f09cd0096213802483a70f0c1844195832a0a8a0c8c3a1071502f60c88296814b02a400880a4812315dc0e9408382020e42034c091017a11b404f84f900d2020c02781f2824304844b38370812718dc049863c82cb162c0b2440f813e1aea206c3b912a10f161e48564856f0a9c20682c90c210a0e20785c4801f1eb4007840100120a0a021c3c50c32010c037400f8f5a100415b800f0505011e27d879e8087010c0238a8885df0bbc2b345e19126264c0d089828bbb10441bc45d78dc203a458486d08b93207c581894f0f15171620881ee8b87161456c86388b0f20cc2c3834b0682209a2ddc0c1040516be01a8aa48b5b0f242a085648b5704044a1459b801a080a2cac4b302cd16062c081128b0f20ac19f88388b0b11dc4cc4581823604040a741b1864200240d843b3876626722bfc0430c2d155601a8a8c8a930f241e98a968a670f5c131449f890a119c24f85c30fbd145e23381a110aa0bca277c37b0b0913b61e2845689cf15040af44e182ae1382245c45509161a5a0c9c19302210b3640280cd107903561e980d500720f4c166803501a9091e38480cd0da104ce215873481ab2a343d7408d81aa04ca045c2470aaa0fb2001c08b00060232271c55304c501260558aa3009202aa160c2d90581138623f83ec89af009c0ea82f2892b0fb424a44d395562a0c1624327800a016a044c07901110c4601783110b76023214ec02f06260c9c14e42b980f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1be192807d0e2a05d412c8553076e0f3c32a810702ca095c133828101220ba427e80ab01e2112c06c82510016114c012806e80fb1cb43958729068a0e4439140778e5a1cac27883250ae601dc394858f0562102c21a8a5f0c0e0ddc2c685b105521c2203bc4270e2a060c396872b09e20c942b983cf071604ec06986e110da059451789ff03f217342e5807d038e03fc4a28077025e1c22069c71503061cb439584f10ae6051421c833f02ca03c438a8165082e109c083872b0caa133406080e901a600943908347144627ec48984a303f10e4658e8714848f1c541c58145048d0e2e20b8ac48147028c543801e8703030419f434b8dd60d2c3784365874e0e9457d435b8b56046a0b7c9db044629aa02cc16f00e6016444643558aca138c088433f803a1b4214bc3fd0afe07720e9c24f03a50a4e2648528846b158c1da82350b7506a60d483e483b70b8c16f890c80a30e941d4805082fb0d04580407f85020a4c14b817502fa01fc05540f781ee076a174c281153d033e06782e88087104c0214147889a051a06ac4a901a9063659b81d881ef11640c64029805203da133c0dd04cd0a4619f83d884d70074148420185022c440ed826b012208040de415d82ba14dc0de4109828204220e9c34703a50c2e153835a85d30ba41f183e106a90ba6211839e851b105c06283cf0f420ba41b285690ef215b429e849706160a34074838b03bd0df61f883f2831b1154225818c843f1cb4370821f0e110d860b081de821f043c137435b867e294a1a9c54308410d261a4850b0a2229a21a4ca5d0a0a297a182c9cd060a293218fc1110a66159218ec9d105c22292186c0e90e420a9c391430593d60e444844197832e22fa0eac1d514e1089e4dd8965044e28c210bc0f3042e06844d8430381de2cba177c233046207c2157c2af04c50bb607680b3029d0abe15781f4846f08dc13142eb8162053a10bc1a701e507ae4eb8977042e28da045c1eb01150b9629c8578859b1ca41a7872a81df03bc0a742b18e520d2439242af846e07ca073c30701ce13342a7420d8032080a0cac2cd0ed102ee12984ee813b027405d40f788ca0b840ca40d38792126201bc277006e1dcc3ed883e806f004421687a90b1e26f41e5868d01a614ec12d854101ee00dc315820d15220b1a008c01d0ed5001e0088006855715dc003426d84da001a150c3df000d095612a8006821b0434003429f88fa001a126c24d000d01fe03f8006852f29f400342939502001a148c5ef000d05860b0800683af075c00341cf839e001a0e6c1cd000d0a3e26a80068517137400341df83be001a0b1c163000d09f626d800683b30764003427784ee09d4395827b8292044a13bc7a504eb0074421427395ea001a133c2811559097e0a28112808b123c022401180220a5a051c0110145097600885c282670044099408d8022023212ac01109250096008802484a7004456c424d80222022124c01111a108f60088746845f0044219410f8022043a105c0111529077600884a483b7004418141cb80222a120dec01108c1007e008801e833b06740de819f034223220deca7f13910136244804c808b011429441658396001a0adc05d099e1ffa0acc2d9096d053623b8b2c829728044b1838513ed051e22d88630a89050e1e4886305de0c7209ec0c3014904e60ed800682632b7c003412f8aa6012208cc381000d03d6008815b0b21004607a80110232117422884df003a1a6c090c61d000d046615080f481f7105c1ad40db81b6053a07ac657003b007400340f183ba001a007c1410239001e0038705001e17dc3a8406984b206f2031c36f1631003e00387d102320f045858609088a05443e9812e800f001c078800f025e106c03480630f5203ea031c069000e003c097841b0792052c03180f101ea092412f874104e6087c3a1821104ee262207ac00f025e106c1e4814b01e20ef2034c007001e04bc20d83c90296018c0788069023216e437982550779018e03180f481e3018c07880f580d21b6a078c00702860464205857300d21bd43658b1d0b721d1437d86f3157a09d426781590e0501a6003806300d2003c097841b0c821dea034c11900d203c42dc87b7000e051c007812f08360f2412a814b077903c6034800f025e1d0c0a08443112a03f44284069801e04bc20d8641000d018e003800f047a04ba007c00707060934031800f01ea1f2413a8acb04aa05941de87e700d203c409040f580c604c412980d307aa03d2098c0630aa609542cb80690e9e048608c85730a7e03e43a4841d01f72b143a140f98772101c1be406380c6152c07c86070b1a03ec0908415095e0c3413884eb081e04c427881390b1619fa09cc8ad0f1104c645687828243018c08c83b9080e0d4c36d80630a9603e4303858d061a13ac09886fd060a13c438140fb801e1be407c86070b1a018c00788ad082a1dfa07cca790231018e379800f0f76018c02e81090e8201a659584730231018e0348063098a1ef400787bb02320ee43dc86070b1a04641a2830d0f7e13ac207406980c613143de800f0f7604641dc84070a8e15cc034805d0f8a1ee42f1860880d30f4c1b7858b096211b429784bd0561018e3db81190dea22b4566877a801f01a40318119080e003c21786070b1a17c408380f9082a0bb436d86310df903e607c80630de5) (ReplayFast.packedGroup 6 0x7a40f3816500e208b42dd8b3880e3007427f8264808f01c402381c080e30a2c28e84f909d6065400e8283016e01c41e08aed0c0e18242f8844502a207bc074808f065a20da038c01d05fa1d8401fc01d0ece1d8c18587648003077c000800387320ac2000c007036a12cc2988131003213cc12c84f9000212440b182530aca0f4c2a4800305660dd2001c53101e2048438881e9010a02d2000c0f106c2006427085410a6a13cc27b847f02ba001c0d581b5096614c4098826104b2060c27f816503d207340f3800300ce0dbc1618000800704040464001803a18fc182881301c607ec2e885cf0b2616d403880030002001401e803f010e21ba001c1731152111c52589070006291a038c2511155001e00c84f7096604c427a8071000e037c23f813b0105037e0df81e50271020e00c84f7026213d42598071000e051459383d30a9203c429884f9026207940e182b301060dd2038c01909ee13cc27a858502ba026a023c1e503b1006625981310a5200642c28047038e160a023c019026212cc27a8193000e12cc294852f003204c427a8047029a0a840128083038a05840384083816608f408b832302ca0df2038c4b3003214a409884f505422c8429a814d008e07140e181d702ee043c1914025803a0092033c01d0b920a2403840478b0a0f4c2464019896614a42978259008e00641d283a907920f3c1e9806707de0a8457b808302260214388854d06e9021600e85c905120bb41864083803a12cc294852f04c2011c00c8131079e09f40b280df03b206ac073811280cf007409884b30a5214bc0238019074a1e7c1d083a3079e09f414782a100ce041c06f8249022e03bc1af812680cf007425985290a5e096402380190746157c14782a100ce0d7c04180850b920a240eb804305ca0832033c4b30a5209840238019079e019a061c223044225fa050c9dd044a2582042c01d03b206ac0f881f3022604a41444067803a1602023c13104a9006612c84b30a5e14a409885650be60064150828f0322037c1028ab9008e2c8422a80f7021a021403380a906760b4c061801f02c22ce2033c52f054214a4147810d010a10fc09885290a5e0a8403381d90356058409e81f280cf075c0f081c105e204cc032806706e9021605081cd010904361f7810d024f004c187410d87de0404215832f076a049c08b40f78966159429485f3003204c406f8259040a03dc0eb8b3881ef07c40d581d881bf0a140b280f70219006600e8403096614a42f9856504b2011c596801902c207640b285c905120ba200cc01d096614a42b28403008e2c8422a85f3165a064415082590a5e00640d581d902ca07842e482e880e300741434019803a0964098801902da07c42d581cb0511006600e826104b212cc09881c10032105c1768628803300642bf83f701bd006600e828f03ba037c00c80fb00e10066178801881bf0074213807185da045a00cc01901bd011e2598529051e0a842f9813108360a8c0de8257008e0b540bc83b1075a006403881c10c32050a038c41b02621e9c0b681dd003e01c40f943418a3a03c219fc1070395065600e8194864700744098313003a206c03a88148627007440c430d803a293452488cb05c2204a0e3c255038e094a182c01d153a1722026c37f08aa01341ce42d1803a098a071ca1111720b8450740138262004c005820a80eb01d411280e2833306644b2424f8f62093c3ab404785a2011a174c2e912ba084c4df42e9844218ea159c323058d068e4b2888f034625c2158c7a500490aa6238815c852b04c40de429386961bb2028c17700a103a605c80e880ff01fc074428d802a080a10bc83d106e0d040f740d3842e034a13bc38d004701ec011402991aa2954531802913d909a60da85ae84cf01e40ea4247848e299453185051451075601681d482e3251c51889ef007e05c2132c5c90609095e1f682530f3e06f2128c8f7061224a2123c853145a14042878a2e843f10b413b421b8a6e131a10ac55315cd071e14980f0828b12cc246847f09e904ee1e7848c825f29141128970820b0a24571404182ee01040e140ff8a822b6a07ec829018e1d8207cc4290565039e0a780b103e503661188b0e81a7231c444889e81032c8c1ee8080800711a418984d10c42000a067c5c7096a2a5a011c023010d03161188264817715cc267810480ff031c19f407d869228b45178503144d01de09885410a8602ec16a81bc80df001401940438086272c10a89be8087088c1088a34804b009402180e8804b00943948a790c12111403780250e521c540838a790c1211141c1872d0ae6216429f821304360e1c16382a5061a1c8c07c872b06ae1c9414a84eb14f601fc10f4025808603a401280fb0e560e4439184cf0e5a15cc12f838080871f4c38a40258e4a00941c8872500ee03a4089813b0dc2097c19f837b079e1c8c20b84270e5a16243d0872105920f0c06787090aa61f8414680430dd2115c11d824480ef0e443918417004a162406283d10f420cf419f8721018e039a037c151067d0096395806f0dd201f434c86e1004a1c2403b814504b60e2c1cd40778dc21cb419f80cb03a6093c39085d704561df4391406f80de1b8434c807c80df01f4012870900de01da012c72b0e5a09a407e85730e2a08a432a8247071603a40a2822b067e1c8c13f80250e41)) (q (ReplayFast.packedGroup 6 0x205a06cc01d0f29035e00e880081ab007441c40d1803a2102066c01d0ecd032600e8802818b007441e40c3803a1ed205ec01d0ec502ae00e8768815300743a940a7803a1db2050c01d0ff5027600e8814813700743ab408f803a206a046c01d0b1d022e00e8798810f00743cd4085803a1e5a041c01d0f1901fe00e873c80e7007441f4071803a211a035c01d1089019e00e881e80c7007440e4059803a201202ac0a714c1013e0358018809b0a441c4850101ad012617e8018808b0c1c1a182c9093a0152021c333003100a607881d9004311ec26f4019803a008400c8043083620a453c8609088a00a40a88761026a044a021c01d004200a40218135026e1602021c68100530074390801d0f2200a400e8021003220a4203840d15da182422286030bee03f2014c01d004200640078761078220b42b98b0b157a204c26681208043007420b872102922b144094019803a20aa005c58900010026000852503bd001e0ae81ca8007030c0504001803a0004098801904aa0a3c13e802100060f4c12e85650012098c0038b390a6e05741198494800f000400c828f0262000c004825500420f4c2b282d904fa001c27f85c701aa218c031815d033200a4005803f9472084c4bc40299186084c447400b834e042c2ed85d500fe07ec4b240098262006412a802100060f4c2b280070bca0a3c12e827d000213fc29d810901a200a42e38aa702ce035417f80090016011402786fe80530f4c2b2896f167205742d984830b8a21ac430851710ad000e010801904fa0a3c09882550516001c0008043000613dc27c851d07da057459882a3007e0f5c29d8029008a013414981ea808b00740ae8131154e059c004800b067e03442478104807f00741458af7026209f414784f702ba147427c804502ce0cfc04d838f04c6016405c81ed0116032440983130c3e00fa022c1d903d202e402c4003808a0004098800700320a2c12a8021008609f44b7852f0092019c0ec8165000601cc038835f008e0e74244819d0abe08ea038c07106e901ce00e8263033a011a038c01d01b6063c0234045803a0004098801905160954010804304fa25bc297804900ce14dc1518aa702ce002c0388399027601141574071803a044c0388375016207cc0fa8237013501c600e811306be036c131809a80cf14dc22a825f07ae14ec45b8b39154e059c0898009028203ac0c0837501f207ca024c01904fa010c14580010a8a106c1e4845710c609b4560800d04122ce2021c021003209f409882550002010c1f680730499010e00e80010262001c00c825500420f1418f811102d2100c22082330626011c29f829a8043006409884a7049a03fc00e80190262129c1268519000e0004010855d0086098c0b480490b2a0bbc04240498c0208cc0c48047803a1ec2021c0190a46001c0128029828202fa010c021025e08741cb40218032053404d4019803203c40e78021094e1574154809a8043000401085c703bd008600e8131008e0004003801901e2059429481e903ca13fc3d8839d151a2c9c05e8021033216941dd4019803a00642948007000213fc078812103ca077c2e387b1005215ec14d4019803204c400084b1095a129c28f80f1039e05940e68253037a0dfc0388043008a012408080a9058e0dd2024c00101e2073409884ad039e094c25381bd06fe006428f807102ca010c022804908520cc4089801d06060baa024c0ab001205ac0ef4045884e0f3c21f80fb0091010e00e837f09620004021842704be0f3c21f80fb0ad2098c033823b03ee08e41258009064225aa021c01d0002020c043808d030e172414481f7036201141468042811b0074043814f0225021e00e812b020209041314083965e020c08082410532166c042c4030881020e00e814f073501c600e80f102ca0e640ef816b001a044c0d2840302820bac220820300ce0074127812e80cf00740628b0e8033001c09880010a6214b425884ad01e213cc27c83ed03d2094c00c80b901e2079c0f4816503ca2cc4033807103bd016600e805880e300741bf816b08060024006844105ae080c11a825b07d61602033cb2f041e29dc11680668033007429680010a6203c40f381e902ca04c425683ed03ca13cc20f80070aba0aa42a0823f0ad61724095809d024a01fc0d14007800e006404185308033001c00c80710106130408840838c56077a038c001000e020a00cc001000e006425883d300e2020e2aa81de80e300741aa404785460d4c1c940078262095400080070a4601c42b683c9008d01c6003851d0a4609f4098825505160004038824d00e62c842af841b01ca188a039c01d0f5e0d9418f4071800e00042608523054609f4134813104aa00641e980710ac9006657c8112800f09f4098800109fe001c11480190a320fb4151804704d201cc59c823303b207a404182230141020e050822713de06140b84073854601c60a68b38808f04440a6855501990066098852f094e18ac12680190436061a00cc62b0962000403980190aba044c4b580ad01b100663158046800f007409882550002001c29784a70c56093400c8263008f086c14c40198c56130410d8b2e800f007413e813104aa000428c83ed063e0a8c0a68555019a098c0768628800300042598131003213dc003825904c21474598824d0546011c0da81af03b2) (ReplayFast.packedGroup 6 0x6b421281d8820f28c42bd8a2c812b045c0b9405789fe025201cc4ff00ad007e27f80388023007c008410589fe0dca081c1990021002e0a6800a820313fc09940ff89fe049a014c4ff0051001e003800a80030004008402189fe008207dc201001503d61df800a81cf09cc00540dd89fe0422048c0910015036e1ff800a81a713fc55040cf849a004205bc4ff0e310296560800a814713fc22940a189fe0c6204ec4ff089d026608c800a812f15d4005408f851e0042046c5250021021e28d801080ef129c008406d89fe13f2033c27d0021018e083800a80c313fc046405f8502002a02ec881125e0b844994051963a002a025ca1d11820b8451440418166044a01cc48703720562012c55d04462982009c52f0025007e29080008033003c03481d88013003c15581df08f2049c0078008802b003c0ef401383fe0042007c03900a2171c19b8025002601441a881570072120409f80b70582003c2e382f5003e0054020811d014a043400c80668083191c22781f303ea05dc0ba81dd040e09ac550401f804a004c028835102ae00e4240813f016e0054160800f0b8e0474020801f012e04ac03680b8808305dc00c814f014a0432012c051004a00e419b85c6804b004c01c8481027e014405b82c100c6171c17a802500a2120401c813f05821624085401980ba01840bb8018804b109c1a881570c8e2a840ee817700820e540f985570095004e240803900a20b0405b8013029204ea009c0f102ae00e4240813f002a023c2e380f1030e017c0ab8039090204fc02880b7002a0b0405c812b0022073c0e68165003e05dc1d9808d0026009200ac0150415017e028848100720b0409f85c702ae018410540518b8e04d402f82c70802027409a8481007204fc2e3809901420afc043817900ee014456b407782ae01dc2ac855b156501de58e82c702020a7c0088013802603fc03b822f01ba043c0828a13149a143c52840a1863602e204cc0990269027609a80990b8e04d402f8191017100961e2832102bd003e01c8481001e050405b81790049023e04c80f48093023c024409b867e002a047c16902c5020e0f480b880d305940054025809e0092033c097003d0096043802480cb091c29480108033006402481c100c602da02bc48702b1002e0898149011e002c53c8609088a054404d4047824a01cc073400b80160c4a009c3eb0285002e00581830792064c20d809b01c2004c0ad81df1562011c168824502fe03fc14a40478016060c1e481930026106c1b880d30ab22b52009c3c908361864098800b0306064c0ec81df09862ac412980da8017011c005805f00ca04c402b820a8017002c02b80128017002c02bc41d0836020a005c04700d203c40338161001609642a98131026e015c08d820b0802040c0bd82ad048608240e181e715b612cc06780a301320acc1b980b88107011c09b808f00ae026c04e83e7062501a62668047026e023c04d80570786061c0418b0b01f62af2005c00b0141019e023800b00d2028202bc00b02e20282005c1870106026c033800b0b72023a005c00b00ae061c04140db830a046a02bc09b00ae023c2dc806680af047c0088229082e04140c4814902d60b6c0c7806701b6015c04e410b82da042a0c9c5c710bd05c60b8825902ea01b40e1416b822e064a09dc13b09d1026e0b5809a8313052420b83cf031210f20ccc12b0091065e0928338832704ec21e4011830e004205fc1250669009605f8024810f021c012407380e60092095c12b004901b60368024809f013c012419186d200920c7c367004906261ae8024816302c401240af815e0092059c0b300490196032802482930524012405f80be009204cc0990049025e04b8024815b02b40124187834a00920c2c3f7052d051624b814482fb10240be418185b20af20bcc2d905850066180801882e70be400c40e785f60062043c363003101ce1ac801880db01b400c407185ee0062031c3c7003101761678018806f0f4c00c4011843e0042007c00f00490046043808d04ea102c03880110e8a018c304844502a21f4c0394011802209d40738063006e0e0c42c8acd00ba084c12d870d1465039e008827500c60b9c01bc073006e003c02e8b1d01ce02020b8c4b5003105b61b5801882d717dc01241418282009206ec0dd041502e605c802482d31cbc16e82e31161058e4fc89f505be22d209ec2fd0032058c0b4813d117905a616e82e31175058e17e8019143e058c45f41678252076c43d416385be285a0aeca6311aa0b8452a4129921621e448882fd0251056e0e781d8829f0d040f940f391e2236c19588e881a7034c0d480f3032e228a0a6c10704dd05160ed82dd10ed050e1fb811a827b28541708a1e827700641b6802482730bfc00c413784f6009209ac039090204c409f820a8267077c23b8126813f027c01240b5816a0092097c48503161a12095c36f003104a61708018824f077c56381d880c3018400c412585960062090c4e50031045e1e68018821710ec00c40e78216039a088c4a10045007600e8216821f00741ad410d803a0baa085c01d0599042600e815a820b00742e440fd803a106207dc01d138d03e600e883481ef00743d940ef803a20ba076c01d0f2503ae00e87fe81d3007441940e7803a1c8a072c01d106d038e00e883a81bf00743b240db803a))) (q (q (ReplayFast.packedGroup 6 0x11c0218118802f01a402f80910051005600a81370132102c3a28609088a04b4009c41b0149003620180e68003000400e801304be105c0c38149031205ac0068017014e038c56d80d1018e013200bc25f001a03dc00b80df02120adc08e80cc802f15cc12f800d082203dc060801704b2006406b837901b100662b9811f023a032200bc0f715b603940618109008900360768049017a03a42b980cb023e02e412c812b01d5000600c8017002605bc00c800d002607640008a670446276200cc00d0026006422f847b03ae045c134891713fa2994469807b04ed0066009800d001e042c23d81d70042045c13484b90032008c0128a308047043c48c89ff11ae01ec01185a30b96072200cc46b021e1cc200bc00d0026133422f8103020d0036009800d099a03dc083809701f201540ef800908ea06dc315811b01e2158c0678017003200e4023400d8026009c0068a6a804f004c013800d8146027405b846f098612fc098809b01ea08c41038003001a06dc5524027844a25ea012c90513e2259450e807b006216fc0154013804a156c2ae8477022e004c0048477028e03ba012c1df001e156c2ae82790abe019442f848b164e051c01380250096040c01f40258ab61574032855f0049009e2ad855d145a298c0468a5d0012156c2ae827900ca157c42f814702ba122c012c139024a019a00fc47701dd006e03c801b0611006624384c900cd00560898141009100160208015000a077c13c8054802b0054020800500322964237801f03ae00944eb401f8b5e076200cc00103b211ec1344015808200140da81bb03b2000452c4005944e245400281df00fa2974007810314a6296414e8475003d0016002803b1281001651f80050432275a002c915144e003c0eb803514a621942d485d303f2060c0c640018002075c08040018002088c00c40018032119c00a819b0002099c11088e2800300140208000800b000400480150032066c087804f005e001401382e105e616f430d81e502a624aa013c001009e075c08080190446221a002c015021e00640cd80010012013c017846703ca009c437887f005a0754002812e804f119c17980270b82168402b805b007a2372017c497110a24ec39988e100de135a000c02f002a00640878001010608844ba402f8032075c000803b0202088c49f40198986028400a810f03ae000401989d511de273c0f289ab003200bc4924019803200ee05681128067006400a810f03ae02cc4c780190166130c05081d71316079400c80b3002a075c0198981005e2392019c1d7003202cc057891a8033005408781d7003200cc004831d009e0794029401b8076006a029c0b502920144192805305c221f443882b91135014e4d488ed0572248a019c015021e075c00080328033005408781d700020064019c08313a9006600a81d70012013c00c81e50fae00cc43e88a110e2226c017c02f06522aaa019c49700a600cc46d891f0366248a019c2c50b3a167c30d85b5155603ca00cc10f13a2229449388f3005e069c269401583ae000400a89b50032013c00489b3113a04044dc88eb12420c242d384cb08c6255a00cc01503ae00044da80b31305005600a800111fa006443a80b311cd006600a800111fa002447d82e1034200cc01d88df0162239a00ac497002a017400c813c80bb005402e84d70442222a02ec015001201e4030805d125e02c44c8406183ae125c0d0839d03c6220202ec079000a125c00a800900c20b8402e80b1112501860198881009f02c4089401583ae040423381d7002a01e40ea818300c2062c0cf804f14160b44111821113c608cc50140158002005449880b3123900560578223144900060468001002a130c0eb80a1143a26cc11182191436156c5034015811a00040438015143100060468087067a000409481e9126a0224480400185ba119404680770622240c16e82a5067a125c0f48105012a028c0004105811a24140448936812b049404a801c814311e40774057864e0752021c4790142045c021400180ae000201cc0390001007e00f800080fb01f4000405180020144082413380a20602080c00100a2040207fc00100a203fa014c05100520002022c045000101360268000804300040288020825b014409640bb81760002095c1d300010376000805101b904a60e88000824f0eac000411f84fe000208ec22b0001034e000805101a502de02880b70001028e0008051014502860508000813b014404e8000823701443164119960a000208bc00100a2233a087c5090001042627880008207143c00040f98a0a000207bc4cf000103be028856f000103b602880f881d7014407b40e980a203ba067c05103dd02f602880ec81730144075409980a203a204bc5110001024e1a18000811f0d34000408d8a260002043c50d000101de283800080db0d3c000406780da0002030c49d0001012602880bc803b0184000c001022500462b98abc800f050405540018292050403b808700c604c403480f103b21334067808f00ce003c04b800701f60264138800100220e4c04680490172043c04f8051032a007408480931576029a03bc0770002021c00c8069020603c4046813d0092043c0fe85cd0b9605540a28166821f223408881288213014429f801c810f0004056810b010e01a4084410b80d203c2084c1d903e6) (ReplayFast.packedGroup 4 0xc5c0a581110bb90006226801d10c600dc000848c800710b400e801f0042000a006c015085a01b4002800910c60344085809d003a25dc529838516422982004c015000e042c266842d00da018c00282a50012003406882bb0c12010c2f6817d01c50036004847905ea106c00e886901a5001e031800715fe003a003c015000a218c03a80d0800b044c0a48141030e00140038063015601fc04080170151001e00a806d000d001600a8137000a023c03681870116024c06a8063067a027c05f819709f600440068649156a2bac1f483dd09d6048c31b8037003a03dc2be853d00260de402c40138aa600042b4401187f20494214803704e203f406d855301f6085400e82b50241003600a800500da04dc04980d5067a023c04f819709d61b92002c01500260f043e380050b72018c00b80dd002100160098137003a00140c3800d0032009a009c015001a04dc01b801d000a03dc01280d500e6011c0218a5c801b04dc0c3801b0026021406285b9001a032200dc137004600541538187026e044c0708029021a00240288325003a24f4466801b121d00a600a82a7070604dc007801d14a5003e007813308f2077a013c0d9004b00542b9841101ee00dc18380bb024e125c2f58637062a15f4152853d075e04e2011c01d0009006600a803700e6)) (q (ReplayFast.packedGroup 1 0xc002811500d5000e0008005029201aa000c015021613342168005000e002443180d1001a0074001844d097e073c005800100e2006407f80e3164e) (ReplayFast.packedGroup 0 0x100c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15850 : (runProg 6 (evenMask 217) (s15850,get4 s15850 0) p15850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h74 h78 h87 h88 h90 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u26 Z1526 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1532 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1537 26) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s15850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5665 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1293,(R Z7632 u64 64),Z1293,Z1293⟩,(R u109 Z2326 109),Z3719⟩,⟨⟨(R u65 Z233 65),(R Z6736 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u87 Z1609 87),(R u113 Z2558 113),(R (R Z4330 u22 22) u32 32)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z6978 u70 70) u88 88),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1888,Z2841,(R (R Z4808 u8 8) u22 22)⟩,⟨⟨Z986,(R Z7293 u16 16),Z986,Z986⟩,(R u109 (R u107 Z2141 107) 109),(R Z3234 u64 64),(R Z5214 u22 22)⟩⟩,⟨⟨⟨Z35,(R Z5726 u29 29),Z35,Z35⟩,⟨(R u30 (R u26 Z1324 26) 30),(R Z7674 u88 88),(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3816⟩,⟨⟨(R u87 Z340 87),Z6786,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u113 (R u65 Z1720 65) 113),Z2651,(R Z4536 u29 29)⟩,⟨⟨(R Z746 u16 16),(R Z7070 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z1993 u70 70),Z2877,(R (R Z4859 u8 8) u32 32)⟩,⟨⟨Z1005,(R Z7392 u16 16),Z1005,Z1005⟩,(R u107 Z2226 107),Z3357,(R (R Z5316 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5778 u32 32) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1408,(R Z7762 u64 64),Z1408,Z1408⟩,Z2485,Z3881⟩,⟨⟨(R u65 Z446 65),(R (R Z6828 u64 64) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1780,(R u113 Z2713 113),(R Z4648 u127 127)⟩,⟨⟨(R u78 Z814 78),(R Z7162 u64 64),(R u78 Z814 78),(R u78 Z814 78)⟩,Z2051,(R u124 Z2975 124),(R Z4954 u22 22)⟩,⟨⟨(R Z1038 u88 88),Z7442,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u43 Z2249 43),Z3495,(R Z5448 u22 22)⟩⟩,⟨⟨⟨Z177,(R Z6348 u64 64),Z177,Z177⟩,⟨(R u124 Z1459 124),(R Z7842 u64 64),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u113 Z2521 113),(R Z4036 u8 8)⟩,⟨⟨Z565,(R Z6898 u70 70),Z565,Z565⟩,Z1853,(R Z2782 u126 126),(R (R Z4774 u8 8) u32 32)⟩,⟨⟨Z921,(R (R Z7201 u64 64) u74 74),Z921,Z921⟩,Z2086,(R u124 Z3096 124),(R Z5012 u32 32)⟩,⟨⟨(R u87 Z1185 87),(R Z7507 u88 88),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2307 45),Z3641,(R Z5473 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5676,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1305 u90 90),(R Z7647 u88 88),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 Z2331 45),Z3759⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z6748 u16 16) u74 74),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,(R Z1621 u127 127),(R u113 Z2605 113),(R Z4352 u22 22)⟩,⟨⟨(R u109 Z657 109),(R (R Z7015 u64 64) u70 70),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u45 Z1904 45),Z2847,(R (R Z4839 u8 8) u32 32)⟩,⟨⟨Z992,(R Z7299 u16 16),Z992,Z992⟩,Z2177,(R u124 Z3307 124),(R Z5218 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5755 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R (R Z7681 u64 64) u88 88),Z1360,Z1360⟩,(R u109 (R u107 Z2419 107) 109),Z3830⟩,⟨⟨(R u87 Z346 87),(R Z6794 u88 88),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1745,(R u124 Z2662 124),(R Z4560 u32 32)⟩,⟨⟨Z758,Z7087,Z758,Z758⟩,Z2017,(R Z2888 u88 88),(R (R Z4863 u8 8) u32 32)⟩,⟨⟨Z1009,Z7404,Z1009,Z1009⟩,(R u107 Z2230 107),Z3378,(R Z5321 u22 22)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1413,(R Z7802 u64 64),Z1413,Z1413⟩,(R u49 Z2505 49),Z3885⟩,⟨⟨Z512,(R Z6847 u64 64),Z512,Z512⟩,(R u43 Z1789 43),(R u113 Z2720 113),(R Z4735 u8 8)⟩,⟨⟨(R u78 Z818 78),(R (R Z7173 u16 16) u74 74),(R u78 Z818 78),(R u78 Z818 78)⟩,Z2057,(R u43 Z3011 43),(R Z4958 u22 22)⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z7452 u64 64),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R u124 (R u107 Z2271 107) 124),Z3505,(R (R Z5455 u22 22) u29 29)⟩⟩,⟨⟨⟨Z184,(R Z6672 u64 64),Z184,Z184⟩,⟨(R Z1514 u94 94),(R Z7850 u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u49 Z2528 49),Z4092⟩,⟨⟨(R Z590 u16 16),(R Z6932 u70 70),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1862,(R Z2786 u126 126),(R (R Z4789 u8 8) u32 32)⟩,⟨⟨Z932,(R Z7240 u74 74),Z932,Z932⟩,Z2091,(R u124 Z3101 124),(R Z5016 u32 32)⟩,⟨⟨(R u87 Z1190 87),(R Z7530 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 Z2311 45),Z3660,(R Z5481 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5698,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 (R u26 Z1312 26) 30),(R Z7662 u88 88),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,(R u62 (R u45 Z2337 45) 62),Z3763⟩,⟨⟨Z315,(R Z6764 u16 16),Z315,Z315⟩,(R (R Z1673 u88 88) u94 94),(R u113 Z2616 113),(R Z4476 u32 32)⟩,⟨⟨(R u109 Z664 109),(R Z7022 u70 70),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1956,Z2856,(R Z4845 u8 8)⟩,⟨⟨Z996,(R (R Z7336 u16 16) u88 88),Z996,Z996⟩,(R Z2204 u74 74),Z3319,(R Z5268 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5762 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1387,(R (R Z7687 u64 64) u88 88),Z1387,Z1387⟩,(R Z2457 u16 16),Z3861⟩,⟨⟨Z388,Z6811,Z388,Z388⟩,Z1755,(R u124 Z2671 124),(R Z4576 u32 32)⟩,⟨⟨Z775,(R Z7112 u88 88),Z775,Z775⟩,Z2029,(R Z2892 u88 88),(R Z4877 u8 8)⟩,⟨⟨Z1024,(R Z7424 u88 88),Z1024,Z1024⟩,(R u107 Z2239 107),Z3433,(R (R Z5363 u29 29) u32 32)⟩⟩,⟨⟨⟨Z139,(R Z5984 u88 88),Z139,Z139⟩,⟨Z1444,(R Z7814 u64 64),Z1444,Z1444⟩,(R u113 Z2509 113),(R Z4004 u8 8)⟩,⟨⟨(R u107 Z545 107),(R Z6873 u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u107 Z1827 107),(R Z2757 u22 22),(R (R Z4741 u8 8) u32 32)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7182 u16 16) u74 74),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2066,(R u124 (R u107 Z3033 107) 124),(R (R Z4965 u22 22) u127 127)⟩,⟨⟨Z1077,Z7471,Z1077,Z1077⟩,(R u107 Z2275 107),Z3547,(R (R (R Z5463 u22 22) u29 29) u127 127)⟩⟩,⟨⟨⟨Z191,(R Z6716 u70 70),Z191,Z191⟩,Z1572,(R u113 Z2550 113),(R Z4216 u32 32)⟩,⟨⟨(R Z612 u74 74),(R Z6941 u70 70),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1870,Z2795,(R Z4794 u8 8)⟩,⟨⟨(R Z957 u23 23),(R (R Z7256 u64 64) u74 74),(R Z957 u23 23),(R Z957 u23 23)⟩,Z2095,Z3105,(R Z5035 u127 127)⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R (R Z7577 u64 64) u88 88),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u109 Z2316 109),Z3680,(R Z5494 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5711 u29 29) u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 (R u26 Z1318 26) 30),(R Z7669 u88 88),(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,(R u109 Z2360 109),Z3773⟩,⟨⟨(R u87 Z332 87),(R (R Z6778 u16 16) u64 64),(R u87 Z332 87),(R u87 Z332 87)⟩,(R (R Z1677 u88 88) u94 94),Z2634,Z4500⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R Z7035 u64 64) u70 70),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,Z1975,Z2867,(R (R Z4853 u8 8) u29 29)⟩,⟨⟨Z1001,(R Z7360 u16 16),Z1001,Z1001⟩,(R u43 Z2213 43),Z3337,(R Z5272 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5769 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1392,(R Z7726 u64 64),Z1392,Z1392⟩,Z2481,Z3874⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z6821 u88 88),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,Z1774,Z2681,(R Z4620 u127 127)⟩,⟨⟨(R u78 Z806 78),Z7149,(R u78 Z806 78),(R u78 Z806 78)⟩,Z2047,(R u113 Z2937 113),(R (R Z4897 u8 8) u127 127)⟩,⟨⟨Z1031,(R Z7432 u88 88),Z1031,Z1031⟩,(R u43 Z2243 43),Z3465,(R (R Z5444 u22 22) u32 32)⟩⟩,⟨⟨⟨Z161,(R (R Z6290 u16 16) u64 64),Z161,Z161⟩,⟨(R u124 Z1448 124),(R Z7836 u64 64),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2514 113),(R Z4016 u8 8)⟩,⟨⟨(R u107 Z556 107),(R Z6883 u64 64),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1837,Z2772,(R Z4747 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7191 u74 74),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2082,(R u124 Z3089 124),(R Z5004 u29 29)⟩,⟨⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R Z7482 u64 64),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,(R u45 Z2299 45),Z3578,(R (R Z5467 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6725 u70 70),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1601,(R u113 Z2554 113),Z4240⟩,⟨⟨Z616,(R Z6954 u70 70),Z616,Z616⟩,Z1884,(R u87 Z2823 87),(R (R Z4804 u8 8) u22 22)⟩,⟨⟨(R u87 Z969 87),(R (R Z7286 u64 64) u74 74),(R u87 Z969 87),(R u87 Z969 87)⟩,(R u45 (R u43 Z2103 43) 45),(R (R Z3153 u126 126) u127 127),(R Z5193 u22 22)⟩,⟨⟨(R (R (R (R Z1222 u8 8) u22 22) u23 23) u32 32),Z7618,(R (R (R (R Z1222 u8 8) u22 22) u23 23) u32 32),(R (R (R (R Z1222 u8 8) u22 22) u23 23) u32 32)⟩,(R u109 Z2322 109),Z3708,(R (R Z5502 u22 22) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5666 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1301 u90 90),(R Z7641 u88 88),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u109 Z2327 109),Z3722⟩,⟨⟨(R u65 Z239 65),Z6743,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1610,Z2575,(R (R Z4331 u22 22) u32 32)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z6979 u70 70) u88 88),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1889,Z2843,(R (R Z4809 u8 8) u22 22)⟩,⟨⟨Z989,(R (R Z7295 u16 16) u88 88),Z989,Z989⟩,Z2155,(R Z3235 u64 64),(R Z5215 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5727 u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R Z7675 u88 88),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3823⟩,⟨⟨(R u87 Z342 87),Z6788,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u113 (R u65 Z1723 65) 113),(R Z2653 u60 60),(R Z4540 u29 29)⟩,⟨⟨(R Z747 u16 16),Z7075,(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1994 u70 70),Z2878,(R (R Z4860 u8 8) u32 32)⟩,⟨⟨Z1006,(R (R Z7397 u16 16) u64 64),Z1006,Z1006⟩,(R u107 Z2227 107),Z3372,(R (R Z5317 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5779 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1410,(R Z7765 u64 64),Z1410,Z1410⟩,Z2486,Z3882⟩,⟨⟨(R Z455 u74 74),(R Z6838 u64 64),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1781,(R u113 Z2714 113),Z4696⟩,⟨⟨(R u78 Z815 78),Z7164,(R u78 Z815 78),(R u78 Z815 78)⟩,Z2052,(R u124 Z2986 124),(R (R Z4955 u22 22) u29 29)⟩,⟨⟨(R Z1040 u88 88),(R Z7443 u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u43 Z2251 43),Z3496,(R Z5449 u22 22)⟩⟩,⟨⟨⟨Z178,(R Z6456 u88 88),Z178,Z178⟩,⟨(R Z1460 u90 90),(R Z7845 u64 64),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u49 Z2524 49),(R (R Z4048 u8 8) u127 127)⟩,⟨⟨Z579,(R (R Z6915 u70 70) u74 74),Z579,Z579⟩,Z1856,Z2783,(R Z4778 u8 8)⟩,⟨⟨Z922,(R (R Z7226 u64 64) u74 74),Z922,Z922⟩,Z2088,(R u124 Z3098 124),(R Z5013 u32 32)⟩,⟨⟨(R u87 Z1186 87),(R Z7510 u88 88),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2308 45),Z3652,(R Z5474 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5681,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 (R u26 Z1308 26) 30),(R Z7650 u88 88),(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,(R u62 (R u45 Z2332 45) 62),Z3760⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R (R Z6752 u74 74) u88 88),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,Z1658,(R u113 Z2612 113),(R Z4356 u22 22)⟩,⟨⟨(R u109 Z659 109),(R Z7016 u70 70),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u109 Z1918 109),Z2850,(R Z4841 u8 8)⟩,⟨⟨Z993,(R Z7300 u16 16),Z993,Z993⟩,Z2178,(R u124 Z3308 124),(R Z5248 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5756 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1367,(R Z7682 u88 88),Z1367,Z1367⟩,(R u109 (R u107 Z2421 107) 109),Z3831⟩,⟨⟨Z348,Z6798,Z348,Z348⟩,Z1748,(R u124 Z2663 124),(R Z4564 u32 32)⟩,⟨⟨Z772,Z7088,Z772,Z772⟩,Z2018,(R Z2889 u88 88),(R (R Z4864 u8 8) u32 32)⟩,⟨⟨Z1017,Z7405,Z1017,Z1017⟩,(R u107 Z2233 107),Z3380,(R Z5322 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5827 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1416 26),Z7808,(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u113 Z2506 113),(R Z3930 u29 29)⟩,⟨⟨(R u43 Z519 43),(R Z6862 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z1815 107),(R u113 Z2726 113),(R (R Z4736 u8 8) u22 22)⟩,⟨⟨(R u78 Z819 78),(R (R Z7177 u16 16) u74 74),(R u78 Z819 78),(R u78 Z819 78)⟩,Z2060,(R u43 Z3018 43),(R Z4960 u22 22)⟩,⟨⟨(R u87 Z1070 87),Z7466,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u107 Z2272 107),Z3517,(R (R Z5458 u22 22) u29 29)⟩⟩,⟨⟨⟨Z185,(R Z6688 u64 64),Z185,Z185⟩,⟨(R Z1515 u94 94),(R Z7851 u64 64),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u49 Z2530 49),Z4108⟩,⟨⟨Z597,(R (R Z6934 u70 70) u88 88),Z597,Z597⟩,Z1863,Z2787,(R Z4790 u8 8)⟩,⟨⟨(R Z933 u90 90),(R Z7246 u74 74),(R Z933 u90 90),(R Z933 u90 90)⟩,Z2092,(R u124 Z3102 124),(R Z5017 u32 32)⟩,⟨⟨(R u87 Z1193 87),(R Z7545 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 Z2313 109),Z3671,(R Z5483 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5708 u29 29) u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 (R u26 Z1313 26) 30),(R (R Z7666 u64 64) u88 88),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,(R u109 Z2356 109),Z3764⟩,⟨⟨Z318,(R (R Z6767 u16 16) u88 88),Z318,Z318⟩,(R Z1674 u94 94),(R u113 Z2617 113),Z4484⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94),(R Z7024 u70 70),(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z718 u70 70) u74 74) 78) u94 94)⟩,Z1962,Z2859,(R (R Z4848 u8 8) u127 127)⟩,⟨⟨Z998,(R (R Z7338 u16 16) u88 88),Z998,Z998⟩,(R Z2205 u74 74),Z3322,(R Z5269 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5763 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1388,(R Z7696 u64 64),Z1388,Z1388⟩,(R (R Z2458 u16 16) u64 64),Z3866⟩,⟨⟨Z397,Z6812,Z397,Z397⟩,Z1768,(R u124 Z2672 124),(R (R Z4588 u32 32) u127 127)⟩,⟨⟨Z776,(R Z7113 u88 88),Z776,Z776⟩,Z2043,(R u49 Z2895 49),(R Z4889 u8 8)⟩,⟨⟨Z1025,(R Z7427 u88 88),Z1025,Z1025⟩,(R u107 Z2240 107),Z3434,(R Z5374 u32 32)⟩⟩,⟨⟨⟨Z141,Z5992,Z141,Z141⟩,⟨Z1445,(R Z7822 u64 64),Z1445,Z1445⟩,(R u113 Z2511 113),(R (R Z4008 u8 8) u29 29)⟩,⟨⟨(R u107 Z548 107),(R Z6877 u64 64),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u107 Z1828 107),Z2763,(R Z4743 u8 8)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7184 u16 16) u74 74),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2076,(R u124 (R u107 Z3035 107) 124),(R Z4992 u32 32)⟩,⟨⟨(R u87 Z1083 87),Z7475,(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u124 (R u107 Z2276 107) 124),Z3550,(R (R Z5464 u22 22) u32 32)⟩⟩,⟨⟨⟨Z192,(R Z6717 u70 70),Z192,Z192⟩,Z1591,(R u113 Z2551 113),Z4220⟩,⟨⟨(R Z613 u74 74),(R Z6943 u70 70),(R Z613 u74 74),(R Z613 u74 74)⟩,Z1876,(R u87 Z2817 87),(R (R Z4801 u8 8) u22 22)⟩,⟨⟨(R Z959 u23 23),(R (R Z7271 u64 64) u74 74),(R Z959 u23 23),(R Z959 u23 23)⟩,Z2096,(R u62 (R u45 Z3108 45) 62),Z5043⟩,⟨⟨(R (R u87 Z1197 87) u88 88),Z7612,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u109 Z2317 109),Z3684,(R Z5495 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5712 u29 29) u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 (R u26 Z1319 26) 30),(R Z7671 u88 88),(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,(R u109 (R u78 Z2362 78) 109),Z3774⟩,⟨⟨Z333,Z6779,Z333,Z333⟩,Z1678,Z2640,(R (R Z4516 u29 29) u32 32)⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94),(R Z7053 u16 16),(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z722 u70 70) u74 74) 78) u94 94)⟩,Z1981,Z2868,(R (R Z4854 u8 8) u29 29)⟩,⟨⟨Z1002,(R (R Z7376 u16 16) u64 64),Z1002,Z1002⟩,(R u43 Z2222 43),Z3339,(R Z5273 u32 32)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5773 u32 32) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1394,(R Z7732 u64 64),Z1394,Z1394⟩,Z2482,Z3875⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z6822 u88 88),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,Z1775,(R u49 Z2694 49),Z4624⟩,⟨⟨(R u78 Z807 78),Z7155,(R u78 Z807 78),(R u78 Z807 78)⟩,Z2048,Z2942,(R Z4922 u22 22)⟩,⟨⟨Z1035,(R (R Z7433 u64 64) u88 88),Z1035,Z1035⟩,(R u43 Z2244 43),Z3467,(R Z5445 u22 22)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6304 u88 88),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u124 Z1449 124),Z7837,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2515 113),(R Z4020 u8 8)⟩,⟨⟨(R u107 Z557 107),(R Z6886 u70 70),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1841,Z2773,(R (R Z4769 u8 8) u22 22)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7192 u74 74),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2083,(R u124 Z3091 124),(R Z5005 u29 29)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z7485 u64 64),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,(R u45 Z2300 45),Z3613,(R (R Z5468 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6726 u70 70),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u87 Z1603 87),(R u113 Z2555 113),(R Z4252 u127 127)⟩,⟨⟨(R Z617 u74 74),(R (R Z6975 u70 70) u88 88),(R Z617 u74 74),(R Z617 u74 74)⟩,Z1885,(R u87 Z2832 87),(R (R Z4805 u8 8) u22 22)⟩,⟨⟨Z970,(R (R Z7289 u64 64) u74 74),Z970,Z970⟩,(R u109 (R u107 Z2129 107) 109),(R u62 (R u30 Z3176 30) 62),(R (R Z5211 u22 22) u29 29)⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z7620,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,(R u109 Z2323 109),Z3712,(R (R Z5653 u29 29) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5667 u32 32),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1302 u90 90),(R (R Z7642 u64 64) u88 88),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u109 Z2328 109),Z3756⟩,⟨⟨(R Z244 u70 70),Z6745,(R Z244 u70 70),(R Z244 u70 70)⟩,(R u87 Z1612 87),(R u49 Z2579 49),(R (R Z4332 u22 22) u32 32)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z6981 u64 64) u70 70) u88 88),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1890,Z2844,(R (R (R Z4812 u8 8) u22 22) u127 127)⟩,⟨⟨Z990,(R Z7296 u16 16),Z990,Z990⟩,Z2175,(R Z3236 u64 64),(R Z5216 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5743 u29 29),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z7676 u88 88),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3826⟩,⟨⟨(R u87 Z343 87),Z6790,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1731,(R Z2654 u60 60),(R (R Z4552 u29 29) u127 127)⟩,⟨⟨(R Z749 u16 16),Z7076,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1996,Z2880,(R (R Z4861 u8 8) u32 32)⟩,⟨⟨Z1007,(R Z7399 u88 88),Z1007,Z1007⟩,(R u107 Z2228 107),Z3373,(R Z5319 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5782 u32 32) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1411,(R Z7768 u64 64),Z1411,Z1411⟩,(R u49 Z2490 49),Z3883⟩,⟨⟨Z463,Z6842,Z463,Z463⟩,Z1782,(R u113 Z2718 113),(R Z4708 u127 127)⟩,⟨⟨(R u78 Z816 78),(R Z7171 u64 64),(R u78 Z816 78),(R u78 Z816 78)⟩,Z2054,(R (R Z2997 u90 90) u126 126),(R (R Z4956 u22 22) u32 32)⟩,⟨⟨(R Z1041 u88 88),Z7448,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u107 Z2269 107),Z3498,(R Z5450 u22 22)⟩⟩,⟨⟨⟨Z179,(R Z6476 u88 88),Z179,Z179⟩,⟨Z1503,(R Z7847 u64 64),Z1503,Z1503⟩,(R u49 Z2525 49),(R Z4080 u29 29)⟩,⟨⟨(R Z587 u16 16),(R (R Z6917 u16 16) u70 70),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1858,(R Z2784 u126 126),(R (R Z4784 u8 8) u22 22)⟩,⟨⟨(R Z930 u90 90),(R (R (R Z7237 u64 64) u74 74) u88 88),(R Z930 u90 90),(R Z930 u90 90)⟩,Z2089,(R u124 Z3099 124),(R Z5014 u32 32)⟩,⟨⟨(R u87 Z1187 87),(R (R Z7511 u64 64) u88 88),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2309 45),Z3653,(R Z5476 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1309 26),(R (R Z7651 u64 64) u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u45 Z2334 45),Z3761⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z6758 u74 74),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,Z1670,(R u113 Z2613 113),(R (R Z4368 u22 22) u127 127)⟩,⟨⟨(R u109 Z660 109),(R Z7017 u70 70),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u109 Z1924 109),Z2852,(R Z4843 u8 8)⟩,⟨⟨Z994,(R Z7302 u16 16),Z994,Z994⟩,Z2202,(R u124 Z3309 124),(R (R Z5258 u29 29) u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5760 u32 32) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1383,(R (R Z7684 u64 64) u88 88),Z1383,Z1383⟩,Z2435,Z3854⟩,⟨⟨Z384,Z6801,Z384,Z384⟩,Z1749,(R u124 Z2665 124),(R Z4568 u32 32)⟩,⟨⟨Z773,Z7090,Z773,Z773⟩,Z2020,(R Z2890 u88 88),(R (R (R Z4867 u8 8) u32 32) u127 127)⟩,⟨⟨Z1018,Z7406,Z1018,Z1018⟩,(R u107 Z2235 107),Z3382,(R Z5323 u22 22)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5859 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1421,(R Z7811 u64 64),Z1421,Z1421⟩,(R u113 Z2507 113),(R Z3976 u8 8)⟩,⟨⟨(R u43 Z522 43),(R Z6868 u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u107 Z1818 107),Z2734,(R Z4739 u8 8)⟩,⟨⟨Z820,(R (R Z7178 u16 16) u74 74),Z820,Z820⟩,Z2061,(R Z3021 u60 60),(R Z4961 u22 22)⟩,⟨⟨(R u87 Z1071 87),(R Z7467 u64 64),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u107 Z2273 107),Z3545,(R (R Z5459 u22 22) u29 29)⟩⟩,⟨⟨⟨Z186,(R Z6706 u64 64),Z186,Z186⟩,⟨(R Z1516 u94 94),(R Z7852 u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u49 Z2532 49),(R Z4196 u22 22)⟩,⟨⟨Z608,(R Z6939 u70 70),Z608,Z608⟩,Z1864,Z2790,(R Z4791 u8 8)⟩,⟨⟨(R Z934 u90 90),(R (R Z7247 u64 64) u74 74),(R Z934 u90 90),(R Z934 u90 90)⟩,Z2093,(R u124 Z3103 124),(R (R Z5020 u32 32) u127 127)⟩,⟨⟨(R u87 Z1194 87),(R Z7563 u64 64),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u109 Z2314 109),Z3672,(R Z5484 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5709 u29 29) u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 (R u26 Z1314 26) 30),(R Z7667 u88 88),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,(R u109 Z2357 109),Z3769⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z6773 u16 16),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R (R Z1675 u88 88) u94 94),Z2626,Z4496⟩,⟨⟨(R u78 (R (R Z719 u70 70) u74 74) 78),(R (R Z7026 u64 64) u70 70),(R u78 (R (R Z719 u70 70) u74 74) 78),(R u78 (R (R Z719 u70 70) u74 74) 78)⟩,Z1964,(R Z2861 u64 64),(R (R (R Z4849 u8 8) u29 29) u32 32)⟩,⟨⟨Z999,(R Z7343 u16 16),Z999,Z999⟩,(R Z2206 u74 74),Z3325,(R Z5270 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5767 u32 32) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1389,Z7710,Z1389,Z1389⟩,(R (R Z2459 u16 16) u64 64),Z3868⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z6813,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,Z1770,(R u124 Z2674 124),Z4592⟩,⟨⟨(R u78 Z804 78),(R Z7114 u88 88),(R u78 Z804 78),(R u78 Z804 78)⟩,Z2044,(R u113 Z2924 113),(R Z4890 u8 8)⟩,⟨⟨Z1029,(R Z7428 u88 88),Z1029,Z1029⟩,(R u107 Z2241 107),Z3439,(R Z5376 u32 32)⟩⟩,⟨⟨⟨Z150,Z6012,Z150,Z150⟩,⟨(R u124 Z1446 124),(R Z7829 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2512 113),(R (R Z4010 u8 8) u32 32)⟩,⟨⟨(R u107 Z551 107),(R Z6880 u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1830 107),Z2764,(R Z4745 u8 8)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7186 u16 16) u74 74),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2079,(R u107 Z3041 107),Z4998⟩,⟨⟨Z1093,Z7476,Z1093,Z1093⟩,(R u107 Z2277 107),Z3551,(R (R Z5465 u22 22) u32 32)⟩⟩,⟨⟨⟨Z193,(R (R Z6719 u70 70) u88 88),Z193,Z193⟩,Z1599,(R u113 Z2552 113),Z4224⟩,⟨⟨(R Z614 u74 74),(R (R Z6947 u70 70) u88 88),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1879,Z2819,(R (R (R Z4802 u8 8) u22 22) u29 29)⟩,⟨⟨(R u87 Z967 87),(R Z7280 u74 74),(R u87 Z967 87),(R u87 Z967 87)⟩,Z2097,(R u109 Z3150 109),(R Z5046 u127 127)⟩,⟨⟨(R (R u87 Z1198 87) u88 88),Z7613,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u109 Z2320 109),Z3686,(R (R Z5498 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5713 u29 29) u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 (R u26 Z1320 26) 30),(R (R Z7672 u64 64) u88 88),(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,(R u109 (R u78 Z2364 78) 109),Z3799⟩,⟨⟨(R u87 Z334 87),(R Z6781 u88 88),(R u87 Z334 87),(R u87 Z334 87)⟩,(R u49 (R u1 Z1688 1) 49),Z2647,(R Z4520 u29 29)⟩,⟨⟨(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94),(R (R Z7056 u16 16) u88 88),(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94),(R (R u78 (R (R Z723 u70 70) u74 74) 78) u94 94)⟩,Z1986,Z2869,(R (R Z4855 u8 8) u29 29)⟩,⟨⟨Z1003,(R Z7377 u16 16),Z1003,Z1003⟩,(R u43 Z2224 43),Z3351,Z5286⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5774 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,(R Z7747 u64 64),Z1395,Z1395⟩,Z2483,Z3878⟩,⟨⟨(R Z404 u88 88),(R Z6823 u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,Z1778,(R u113 Z2708 113),Z4632⟩,⟨⟨Z809,(R Z7157 u64 64),Z809,Z809⟩,Z2049,Z2946,(R Z4927 u32 32)⟩,⟨⟨(R Z1036 u88 88),Z7434,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u43 Z2246 43),Z3488,(R Z5446 u22 22)⟩⟩,⟨⟨⟨Z172,Z6312,Z172,Z172⟩,⟨(R u124 Z1457 124),(R Z7839 u64 64),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u113 Z2516 113),(R Z4024 u8 8)⟩,⟨⟨(R u107 Z558 107),(R Z6887 u70 70),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1849,Z2776,(R Z4772 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7194 u74 74),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2084,(R u124 Z3093 124),(R Z5008 u29 29)⟩,⟨⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R Z7488 u64 64),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,(R u45 Z2301 45),Z3620,(R (R Z5469 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6733,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1604,(R u113 Z2556 113),(R Z4276 u32 32)⟩,⟨⟨Z618,(R (R Z6976 u70 70) u88 88),Z618,Z618⟩,Z1886,(R Z2834 u127 127),(R (R Z4806 u8 8) u22 22)⟩,⟨⟨(R u87 Z979 87),(R (R Z7291 u64 64) u74 74),(R u87 Z979 87),(R u87 Z979 87)⟩,(R u109 (R u107 Z2139 107) 109),(R (R u62 Z3179 62) u64 64),(R (R Z5212 u22 22) u32 32)⟩,⟨⟨(R (R (R (R Z1225 u8 8) u22 22) u23 23) u32 32),(R Z7626 u64 64),(R (R (R (R Z1225 u8 8) u22 22) u23 23) u32 32),(R (R (R (R Z1225 u8 8) u22 22) u23 23) u32 32)⟩,(R u109 Z2324 109),Z3713,(R Z5659 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5668 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1304 u90 90),(R Z7645 u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2330 45),Z3758⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z6746,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,(R u87 Z1615 87),(R u113 Z2602 113),(R Z4344 u22 22)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z7011 u70 70),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u45 Z1892 45),Z2846,(R (R Z4838 u8 8) u29 29)⟩,⟨⟨Z991,(R Z7297 u16 16),Z991,Z991⟩,Z2176,Z3237,(R Z5217 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5754 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1327 26),(R (R Z7677 u64 64) u88 88),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u109 (R u107 Z2409 107) 109),Z3829⟩,⟨⟨(R u87 Z345 87),(R Z6792 u64 64),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1742,(R u124 Z2659 124),(R Z4556 u32 32)⟩,⟨⟨Z756,Z7079,Z756,Z756⟩,Z2015,Z2887,(R (R Z4862 u8 8) u32 32)⟩,⟨⟨Z1008,Z7401,Z1008,Z1008⟩,(R u107 Z2229 107),Z3375,(R Z5320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5785 u32 32) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1412,Z7798,Z1412,Z1412⟩,(R u49 Z2495 49),Z3884⟩,⟨⟨(R u26 Z475 26),Z6843,(R u26 Z475 26),(R u26 Z475 26)⟩,Z1784,(R u113 Z2719 113),(R Z4720 u127 127)⟩,⟨⟨(R u78 Z817 78),(R Z7172 u64 64),(R u78 Z817 78),(R u78 Z817 78)⟩,Z2055,Z2999,(R Z4957 u22 22)⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z7451,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u107 Z2270 107),Z3501,(R (R (R Z5454 u22 22) u29 29) u32 32)⟩⟩,⟨⟨⟨Z183,Z6552,Z183,Z183⟩,⟨(R Z1513 u94 94),(R Z7848 u64 64),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u49 Z2526 49),(R Z4084 u32 32)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z6920 u16 16) u70 70) u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1859,(R Z2785 u126 126),(R Z4787 u8 8)⟩,⟨⟨(R Z931 u90 90),(R Z7238 u74 74),(R Z931 u90 90),(R Z931 u90 90)⟩,Z2090,(R u124 Z3100 124),(R Z5015 u32 32)⟩,⟨⟨(R u87 Z1189 87),Z7526,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 Z2310 45),Z3654,(R Z5477 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1310 26),(R Z7660 u88 88),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u62 (R u45 Z2335 45) 62),Z3762⟩,⟨⟨Z300,(R (R Z6763 u64 64) u74 74),Z300,Z300⟩,(R (R Z1672 u88 88) u94 94),(R u113 Z2614 113),(R Z4472 u29 29)⟩,⟨⟨(R u109 Z663 109),(R (R Z7021 u64 64) u70 70),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1939,Z2853,(R Z4844 u8 8)⟩,⟨⟨Z995,(R Z7304 u16 16),Z995,Z995⟩,(R Z2203 u74 74),(R (R Z3314 u126 126) u127 127),(R Z5263 u29 29)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5761 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1386,(R (R Z7686 u64 64) u88 88),Z1386,Z1386⟩,(R Z2456 u64 64),Z3855⟩,⟨⟨Z386,(R Z6805 u64 64),Z386,Z386⟩,Z1754,(R u124 Z2669 124),(R Z4572 u32 32)⟩,⟨⟨Z774,(R Z7111 u88 88),Z774,Z774⟩,Z2023,(R Z2891 u88 88),(R Z4870 u8 8)⟩,⟨⟨Z1023,(R Z7410 u64 64),Z1023,Z1023⟩,(R u107 Z2238 107),Z3388,(R (R Z5326 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5972,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1427 26),Z7812,(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u113 Z2508 113),(R Z3984 u8 8)⟩,⟨⟨(R u43 Z531 43),Z6872,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u107 Z1819 107),(R u62 Z2748 62),(R (R Z4740 u8 8) u29 29)⟩,⟨⟨Z828,(R (R Z7181 u16 16) u74 74),Z828,Z828⟩,Z2063,(R u124 (R u107 Z3028 107) 124),(R Z4962 u22 22)⟩,⟨⟨(R u87 Z1072 87),Z7468,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u124 (R u107 Z2274 107) 124),Z3546,(R (R Z5460 u22 22) u29 29)⟩⟩,⟨⟨⟨Z189,(R Z6713 u70 70),Z189,Z189⟩,(R Z1517 u94 94),(R u113 Z2549 113),(R Z4212 u29 29)⟩,⟨⟨Z610,(R Z6940 u70 70),Z610,Z610⟩,Z1867,Z2793,(R Z4793 u8 8)⟩,⟨⟨Z936,(R Z7255 u74 74),Z936,Z936⟩,Z2094,(R u124 Z3104 124),Z5030⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R Z7566 u64 64),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u109 Z2315 109),Z3675,(R Z5489 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5710 u29 29) u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1315 26),(R Z7668 u88 88),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 (R u78 Z2359 78) 109),Z3771⟩,⟨⟨(R u87 Z329 87),(R Z6774 u16 16),(R u87 Z329 87),(R u87 Z329 87)⟩,(R Z1676 u88 88),Z2628,Z4498⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R Z7030 u64 64) u70 70),(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,Z1967,(R Z2864 u64 64),(R (R Z4851 u8 8) u29 29)⟩,⟨⟨Z1000,(R Z7356 u16 16),Z1000,Z1000⟩,(R u43 Z2212 43),Z3328,(R Z5271 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5768 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1391,(R Z7722 u64 64),Z1391,Z1391⟩,(R (R Z2460 u16 16) u64 64),Z3873⟩,⟨⟨(R Z401 u70 70),(R Z6819 u88 88),(R Z401 u70 70),(R Z401 u70 70)⟩,Z1772,Z2677,Z4596⟩,⟨⟨(R u78 Z805 78),(R (R Z7117 u64 64) u88 88),(R u78 Z805 78),(R u78 Z805 78)⟩,Z2046,(R u113 Z2928 113),(R (R Z4893 u8 8) u127 127)⟩,⟨⟨Z1030,(R Z7429 u88 88),Z1030,Z1030⟩,Z2242,Z3460,(R (R Z5443 u22 22) u29 29)⟩⟩,⟨⟨⟨Z156,(R Z6028 u64 64),Z156,Z156⟩,⟨Z1447,(R Z7831 u64 64),Z1447,Z1447⟩,(R u113 Z2513 113),(R (R Z4012 u8 8) u32 32)⟩,⟨⟨(R u107 Z554 107),(R Z6882 u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1833,Z2770,(R Z4746 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7190 u74 74) u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2081,(R u124 Z3082 124),(R (R Z5002 u29 29) u32 32)⟩,⟨⟨Z1128,(R Z7478 u64 64),Z1128,Z1128⟩,(R u124 (R u107 Z2278 107) 124),Z3575,(R (R Z5466 u22 22) u32 32)⟩⟩,⟨⟨⟨Z194,(R Z6724 u70 70),Z194,Z194⟩,(R u87 Z1600 87),(R u113 Z2553 113),Z4236⟩,⟨⟨(R Z615 u74 74),(R Z6951 u70 70),(R Z615 u74 74),(R Z615 u74 74)⟩,Z1882,(R u87 Z2820 87),(R (R (R Z4803 u8 8) u22 22) u32 32)⟩,⟨⟨(R u87 Z968 87),(R (R Z7282 u64 64) u74 74),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2100,(R u109 Z3151 109),(R Z5053 u127 127)⟩,⟨⟨(R (R u87 Z1199 87) u88 88),(R Z7617 u64 64),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u109 Z2321 109),Z3707,(R Z5499 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5716 u29 29) u32 32) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1321 26),(R Z7673 u88 88),(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3800⟩,⟨⟨(R u87 Z336 87),Z6783,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u113 (R u65 Z1714 65) 113),(R Z2650 u60 60),(R Z4524 u29 29)⟩,⟨⟨Z724,Z7068,Z724,Z724⟩,(R Z1991 u70 70),Z2872,(R (R (R Z4858 u8 8) u29 29) u127 127)⟩,⟨⟨Z1004,(R (R Z7387 u16 16) u64 64),Z1004,Z1004⟩,(R u43 Z2225 43),Z3352,(R Z5315 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5775 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1407,(R Z7758 u64 64),Z1407,Z1407⟩,Z2484,Z3880⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z6824 u88 88),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,Z1779,(R u113 Z2712 113),Z4636⟩,⟨⟨Z811,Z7161,Z811,Z811⟩,Z2050,(R u62 (R u26 Z2965 26) 62),(R Z4937 u22 22)⟩,⟨⟨(R Z1037 u88 88),Z7436,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u43 Z2247 43),Z3491,(R Z5447 u22 22)⟩⟩,⟨⟨⟨Z173,Z6332,Z173,Z173⟩,⟨(R u124 Z1458 124),(R Z7841 u64 64),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2518 113),(R Z4032 u8 8)⟩,⟨⟨Z559,(R (R Z6889 u70 70) u88 88),Z559,Z559⟩,Z1850,(R Z2781 u126 126),(R (R Z4773 u8 8) u29 29)⟩,⟨⟨(R Z906 u22 22),(R Z7200 u74 74),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2085,(R u124 Z3094 124),(R (R Z5011 u29 29) u127 127)⟩,⟨⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z7502 u88 88),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,(R u45 Z2306 45),Z3635,(R (R (R Z5472 u22 22) u32 32) u127 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6734,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u87 Z1606 87),(R u113 Z2557 113),(R (R Z4329 u22 22) u32 32)⟩,⟨⟨(R u45 Z631 45),(R (R Z6977 u70 70) u88 88),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1887,Z2840,(R (R Z4807 u8 8) u22 22)⟩,⟨⟨(R u87 Z980 87),(R (R Z7292 u64 64) u74 74),(R u87 Z980 87),(R u87 Z980 87)⟩,(R u109 (R u107 Z2140 107) 109),(R Z3232 u64 64),(R Z5213 u22 22)⟩,⟨⟨Z1254,(R Z7631 u64 64),Z1254,Z1254⟩,(R u109 Z2325 109),Z3716,(R Z5664 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15850 ok15850)

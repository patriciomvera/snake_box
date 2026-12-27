import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s19495 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650862661696) (lf 57349) (lf 57349)) (node (lf 12886417576) (lf 134153036005436) (lf 12886417576) (lf 12886417576)) (lf 6510288981) (lf 9408965512754617893054)) (node (node (lf 1006739465) (lf 90169080578056) (lf 1006739465) (lf 1006739465)) (lf 35738356260921) (lf 7852630117) (lf 3457359)) (node (node (lf 15101075617) (lf 855787287454646284) (lf 15101075617) (lf 15101075617)) (lf 114912455598217) (lf 132507057873069) (lf 123155906297886)) (node (node (lf 33538124898317) (lf 6936741473815424745508) (lf 33538124898317) (lf 33538124898317)) (lf 62127843434569) (lf 16577880243) (lf 112160789856286))) (node (node (node (lf 4630683653) (lf 8264979114614571089974) (lf 4630683653) (lf 4630683653)) (node (lf 9224227824150620029098) (lf 17181769832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2056415) (lf 3375377)) (node (node (lf 2080563219) (lf 17180983304) (lf 2080563219) (lf 2080563219)) (lf 1153027620231151800) (lf 7047274535) (lf 3514795)) (node (node (lf 1324114369164140550) (lf 7674701296663068655630) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 7181279307) (lf 62129856897103) (lf 1572928)) (node (node (lf 16040583339) (lf 8707709969688055742500) (lf 16040583339) (lf 16040583339)) (lf 132505178595533) (lf 17114783987) (lf 8855301933377975222302))) (node (node (node (lf 11208351879) (lf 8855365009061525962828) (lf 11208351879) (lf 11208351879)) (node (lf 35738356244535) (lf 1153029269094957112) (lf 35738356244535) (lf 35738356244535)) (lf 778319) (lf 3211559)) (node (node (lf 1532059) (lf 855761998686830604) (lf 1532059) (lf 1532059)) (lf 954875284611965060) (lf 108807456308923179341512744) (lf 3506545)) (node (node (lf 57727112241161) (lf 12617777212) (lf 57727112241161) (lf 57727112241161)) (lf 100344827939109294114897932) (lf 16040943823) (lf 109963645616186)) (node (node (lf 133603213598867) (lf 1153035864956862502) (lf 133603213598867) (lf 133603213598867)) (lf 1744981) (lf 17114816755) (lf 9371783751342576058408))) (node (node (node (lf 13624270987) (lf 14966816828) (lf 13624270987) (lf 13624270987)) (node (lf 140200686117047) (lf 1153051259596275772) (lf 140200686117047) (lf 140200686117047)) (lf 1153045214564909264) (lf 3506497)) (node (node (lf 34636696870935) (lf 11140382732) (lf 34636696870935) (lf 34636696870935)) (lf 57729259987013) (lf 16040960235) (lf 3383707)) (node (node (lf 1044936279962452104) (lf 855787294031331388) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 100949364644899552838074382) (lf 141303419363537) (lf 131955086458956)) (node (node (lf 9076653869361651925158) (lf 1153029268155433002) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 581655) (lf 14093884496544902398014) (lf 116560447045686)))) (node (node (node (node (lf 1204357) (lf 116561923440716) (lf 1204357) (lf 1204357)) (node (lf 33539064487979) (lf 17181425726) (lf 33539064487979) (lf 33539064487979)) (lf 729161) (lf 141303419248833)) (node (node (lf 149538950201356) (lf 1153011673687425032) (lf 149538950201356) (lf 149538950201356)) (lf 175926223028284) (lf 6778560549) (lf 3490133)) (node (node (lf 10773348923201055662084) (lf 936853181466918924) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 128107668971721) (lf 132507057627309) (lf 102265856147496)) (node (node (lf 59927477723173) (lf 101166076067876) (lf 59927477723173) (lf 59927477723173)) (lf 53331750395977) (lf 958579) (lf 131951999451166))) (node (node (node (lf 13221568645) (lf 7527136375461634375738) (lf 13221568645) (lf 13221568645)) (node (lf 9224227823600260169882) (lf 17181818990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1728667) (lf 3293461)) (node (node (lf 12282159251) (lf 7674674271766769500168) (lf 12282159251) (lf 12282159251)) (lf 46734412161093) (lf 15638257863) (lf 3309923)) (node (node (lf 127005875314855) (lf 103364025614356) (lf 127005875314855) (lf 127005875314855)) (lf 13893214411) (lf 13503521126143666995278) (lf 1736788)) (node (node (lf 16040583311) (lf 1153035864822644772) (lf 16040583311) (lf 16040583311)) (lf 123709085556937) (lf 16577781943) (lf 94569274638376))) (node (node (node (lf 7305658333200028598407) (lf 1826828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 69823350956087) (lf 1153051259327840312) (lf 69823350956087) (lf 69823350956087)) (lf 1827023) (lf 3195179)) (node (node (lf 12550627475) (lf 93469226123276) (lf 12550627475) (lf 12550627475)) (lf 1630279) (lf 132506789388489) (lf 3408249)) (node (node (lf 57728185999369) (lf 15570567272) (lf 57728185999369) (lf 57728185999369)) (lf 130306155323589) (lf 9372026984762366017742) (lf 123157785346106)) (node (node (lf 1089973376620322962) (lf 114360618450986) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 119311307415701) (lf 16846250171) (lf 9371846801737359360040))) (node (node (node (lf 5167489029) (lf 15839420524) (lf 5167489029) (lf 5167489029)) (node (lf 12819325111) (lf 1153052360450097232) (lf 12819325111) (lf 12819325111)) (lf 876645) (lf 3195205)) (node (node (lf 10551960982613777367054) (lf 1062942977795899404) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 57729796874249) (lf 16846282987) (lf 3506559)) (node (node (lf 12550774955) (lf 1098992669026058320) (lf 12550774955) (lf 12550774955)) (lf 131405532717199) (lf 141303419314385) (lf 123159530176596)) (node (node (lf 9076653868811560468630) (lf 114361557975096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1777863) (lf 141304358985975) (lf 105565599039546)))) (node (node (node (node (lf 80273610948740) (lf 116562057658446) (lf 80273610948740) (lf 80273610948740)) (node (lf 94905178115550791936065562) (lf 17181474884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1007709) (lf 1157564758318907584)) (node (node (lf 12013723795) (lf 8560036922513145774088) (lf 12013723795) (lf 12013723795)) (lf 106115691389089) (lf 15638241445) (lf 3359067)) (node (node (lf 125905692598437) (lf 1153011674090078222) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443769540) (lf 8855504637150434525356) (lf 139649252048936)) (node (node (lf 103365704237220) (lf 127554355527716) (lf 103365704237220) (lf 103365704237220)) (lf 6510223437) (lf 16443654372) (lf 8264961087021922041886))) (node (node (node (lf 882795696851320965) (lf 8855355991966666555450) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 4362575917) (lf 1153025970157371442) (lf 4362575917) (lf 4362575917)) (lf 1126021966727823514) (lf 3473695)) (node (node (lf 819742003734659206) (lf 1153022668803866632) (lf 819742003734659206) (lf 819742003734659206)) (lf 117111747322053) (lf 16577781927) (lf 3178861)) (node (node (lf 127005875298439) (lf 140748495519780) (lf 127005875298439) (lf 127005875298439)) (lf 13893197963) (lf 140203907735783) (lf 102266795671606)) (node (node (lf 130854635782286) (lf 103365233573926) (lf 130854635782286) (lf 130854635782286)) (lf 1080987069898670284) (lf 1693418338862825528) (lf 109962437656616))) (node (node (node (lf 92368171745412) (lf 134151156957267) (lf 92368171745412) (lf 92368171745412)) (node (lf 69823216705567) (lf 7674728343549600366652) (lf 69823216705567) (lf 69823216705567)) (lf 12986944728738600517712) (lf 3178809)) (node (node (lf 12684845205) (lf 17181179916) (lf 12684845205) (lf 12684845205)) (lf 13893181639) (lf 1080992019110461608) (lf 3187075)) (node (node (lf 101716168319113) (lf 2097312) (lf 101716168319113) (lf 101716168319113)) (lf 129756131049668) (lf 62129856913489) (lf 113262583201856)) (node (node (lf 101717107957911) (lf 134151828045866) (lf 101717107957911) (lf 101717107957911)) (lf 1098997070630109332) (lf 7852630077) (lf 109962706092076))) (node (node (node (lf 2080497671) (lf 140751649882174) (lf 2080497671) (lf 2080497671)) (lf 17114325179) (lf 1990885) (lf 3424585)) (node (node (lf 105014166282383) (lf 13959299084) (lf 105014166282383) (lf 105014166282383)) (lf 99135754527527676485861384) (lf 15772246187) (lf 1294366)) (node (node (lf 129205167038635) (lf 1099008062188847212) (lf 129205167038635) (lf 129205167038635)) (lf 8781650092566125297806) (lf 1153054011731804368) (lf 139654083887216)) (node (node (lf 4362543145) (lf 134152767569976) (lf 4362543145) (lf 4362543145)) (lf 2023635) (lf 141304358953151) (lf 116560715481146)))) (node (node (node (node (lf 1409392645) (lf 131955623329876) (lf 1409392645) (lf 1409392645)) (node (lf 138001528610987) (lf 134154378182736) (lf 138001528610987) (lf 138001528610987)) (lf 614427) (lf 3293443)) (node (node (lf 14295408787) (lf 107761266884616) (lf 14295408787) (lf 14295408787)) (lf 141300197728441) (lf 16443547845) (lf 3408225)) (node (node (lf 125355601207428) (lf 127552879132686) (lf 125355601207428) (lf 125355601207428)) (lf 8560262142083443769480) (lf 1957999) (lf 131952938975276)) (node (node (lf 12819194023) (lf 6936804524210208047140) (lf 12819194023) (lf 12819194023)) (lf 7583965257) (lf 2023543) (lf 8264979101420431556638))) (node (node (node (lf 10134560903) (lf 7822320312737077985344) (lf 10134560903) (lf 10134560903)) (node (lf 12685107373) (lf 1153024871048380472) (lf 12685107373) (lf 12685107373)) (lf 6241820749) (lf 3195173)) (node (node (lf 3959676955) (lf 1153024867827154952) (lf 3959676955) (lf 3959676955)) (lf 117111478853765) (lf 7047274569) (lf 3408241)) (node (node (lf 22542605918217) (lf 846770199171924010) (lf 22542605918217) (lf 22542605918217)) (lf 59928820162629) (lf 17114734831) (lf 116560447045686)) (node (node (lf 1378164161762451474) (lf 6936804525309719674918) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 942163) (lf 2056315) (lf 139649252048936))) (node (node (node (lf 109962438189188) (lf 14161362986) (lf 109962438189188) (lf 109962438189188)) (node (lf 12953575611) (lf 8560226102284798001212) (lf 12953575611) (lf 12953575611)) (lf 141302345441489) (lf 3350935)) (node (node (lf 12617777306) (lf 882795691481792524) (lf 12617777306) (lf 12617777306)) (lf 13893165191) (lf 1925227) (lf 3416479)) (node (node (lf 828755251310133384) (lf 855785095008075832) (lf 828755251310133384) (lf 828755251310133384)) (lf 100949364644900102929465414) (lf 1657386792662138960) (lf 131954818023496)) (node (node (lf 135802505322675) (lf 7674692304856976687146) (lf 135802505322675) (lf 135802505322675)) (lf 729111) (lf 1711434935858593852) (lf 139649520484396))) (node (node (node (lf 10671480967) (lf 78074452492296) (lf 10671480967) (lf 10671480967)) (lf 140200551833759) (lf 133056612319460) (lf 3490125)) (node (node (lf 8191210140627843072142) (lf 16375513100) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 128107132035271) (lf 62129722466349) (lf 109961766567966)) (node (node (lf 1417261) (lf 6789149506826970382372) (lf 1417261) (lf 1417261)) (lf 44535523156041) (lf 16577896691) (lf 9371702681051725103134)) (node (node (lf 105565532897448) (lf 114361826410556) (lf 105565532897448) (lf 105565532897448)) (lf 1630359) (lf 9445881521099734106334) (lf 112163071557696))))) (node (node (node (node (node (lf 1161938600137375748) (lf 113263120072776) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1531963) (lf 17181409340) (lf 1531963) (lf 1531963)) (lf 729173) (lf 141304358904033)) (node (node (lf 5435940877) (lf 6789140484234552836104) (lf 5435940877) (lf 5435940877)) (lf 1441187619047702584) (lf 7315693637) (lf 3490127)) (node (node (lf 123158188531870) (lf 936852081955274764) (lf 123158188531870) (lf 123158188531870)) (lf 128107668906181) (lf 130307900154029) (lf 131951999451166)) (node (node (lf 59927477723179) (lf 7674611236765148987428) (lf 59927477723179) (lf 59927477723179)) (lf 5436465225) (lf 16846315699) (lf 113260301500446))) (node (node (node (lf 4630814725) (lf 9371783759039157452854) (lf 4630814725) (lf 4630814725)) (node (lf 9224227824150620029082) (lf 130857722298476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1826971) (lf 3522833)) (node (node (lf 2080563207) (lf 6936804508817045258248) (lf 2080563207) (lf 2080563207)) (lf 1153027620231151776) (lf 7449927719) (lf 3539297)) (node (node (lf 12282306727) (lf 8560226076996030562318) (lf 12282306727) (lf 12282306727)) (lf 5167996939) (lf 69826572574799) (lf 1638472)) (node (node (lf 16040419471) (lf 9002857874867945439268) (lf 16040419471) (lf 16040419471)) (lf 123709085573321) (lf 16577880247) (lf 9371810767442782191646))) (node (node (node (lf 13355835527) (lf 8855446073854818779212) (lf 13355835527) (lf 13355835527)) (node (lf 35738356244511) (lf 8560226100085774745656) (lf 35738356244511) (lf 35738356244511)) (lf 1040479) (lf 3227943)) (node (node (lf 10671579283) (lf 738671705165299724) (lf 10671579283) (lf 10671579283)) (lf 1026932878649892996) (lf 132506789404873) (lf 3506547)) (node (node (lf 31338833158153) (lf 12751994942) (lf 31338833158153) (lf 31338833158153)) (lf 114912724082885) (lf 140203773452495) (lf 112162668904506)) (node (node (lf 102266796662930) (lf 103365502009386) (lf 102266796662930) (lf 102266796662930)) (lf 64327135043605) (lf 17114816747) (lf 7379562412976084877352))) (node (node (node (lf 11476885643) (lf 14161674320) (lf 11476885643) (lf 11476885643)) (node (lf 12953575583) (lf 1153049061915164752) (lf 12953575583) (lf 12953575583)) (lf 1013431976446263456) (lf 3522881)) (node (node (lf 10551960965571011592206) (lf 11408850956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 57729796874309) (lf 16846266603) (lf 3408255)) (node (node (lf 1400875) (lf 1062952876890751036) (lf 1400875) (lf 1400875)) (lf 131405666967755) (lf 141303419347177) (lf 139651667968076)) (node (node (lf 9076653869361651925142) (lf 17181327410) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 974871) (lf 14093884496544365527102) (lf 123157516910646)))) (node (node (node (node (lf 1138823) (lf 123158993305676) (lf 1138823) (lf 1138823)) (node (lf 34638576115755) (lf 114362363281476) (lf 34638576115755) (lf 34638576115755)) (lf 15101272277) (lf 141304291786976)) (node (node (lf 3422724115) (lf 91268592222216) (lf 3422724115) (lf 3422724115)) (lf 175926223028280) (lf 15906709733) (lf 3359063)) (node (node (lf 1315106069458231300) (lf 140753326931980) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 119311039013001) (lf 130307497500845) (lf 105564391079976)) (node (node (lf 59926403915789) (lf 103365099356196) (lf 59926403915789) (lf 59926403915789)) (lf 62127843418185) (lf 958565) (lf 139648580960286))) (node (node (node (lf 11074183301) (lf 7822284280641524072506) (lf 11074183301) (lf 11074183301)) (node (lf 1548349) (lf 17181868148) (lf 1548349) (lf 1548349)) (lf 2056395) (lf 3359007)) (node (node (lf 10671546503) (lf 8560117987306438590472) (lf 10671546503) (lf 10671546503)) (lf 46734412128261) (lf 15638257831) (lf 3178857)) (node (node (lf 12282290311) (lf 129752305074196) (lf 12282290311) (lf 12282290311)) (lf 15772262603) (lf 140203907735787) (lf 1835104)) (node (node (lf 104465014505614) (lf 1153049058962374692) (lf 104465014505614) (lf 104465014505614)) (lf 132505178579145) (lf 1144050111280365750) (lf 100066832859176))) (node (node (node (lf 1122313) (lf 122606956314666) (lf 1122313) (lf 1122313)) (node (lf 69823350956063) (lf 1153055657374416952) (lf 69823350956063) (lf 69823350956063)) (lf 2089183) (lf 3244331)) (node (node (lf 12550627467) (lf 1310732) (lf 12550627467) (lf 12550627467)) (lf 5302198343) (lf 132506789388457) (lf 3424633)) (node (node (lf 101716168335525) (lf 15839002732) (lf 101716168335525) (lf 101716168335525)) (lf 1062963875027697860) (lf 1974385) (lf 131953878499386)) (node (node (lf 1499191) (lf 127554758180906) (lf 1499191) (lf 1499191)) (lf 134704470204565) (lf 1144052310303654074) (lf 8265060171711282511912))) (node (node (node (lf 5167751181) (lf 2097363) (lf 5167751181) (lf 5167751181)) (node (lf 105015911309471) (lf 1153055658985029712) (lf 105015911309471) (lf 105015911309471)) (lf 1594336947366314084) (lf 3227973)) (node (node (lf 86441664369572064459407374) (lf 12616957964) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 99135754527527676485877828) (lf 16040943819) (lf 3539327)) (node (node (lf 11611234443) (lf 140751448309840) (lf 11611234443) (lf 11611234443)) (lf 131405532684431) (lf 1153054011731837160) (lf 131955623329876)) (node (node (lf 1515577) (lf 127555697705016) (lf 1515577) (lf 1515577)) (lf 2023641) (lf 141304358985967) (lf 109963645616186)))) (node (node (node (node (lf 1089541) (lf 123159127523406) (lf 1089541) (lf 1089541)) (node (lf 103916399583387) (lf 127557308317776) (lf 103916399583387) (lf 103916399583387)) (lf 761883) (lf 141303352131776)) (node (node (lf 1220629) (lf 8707610875103090622472) (lf 1220629) (lf 1220629)) (lf 141300197744825) (lf 16443613413) (lf 3391835)) (node (node (lf 94569275629700) (lf 101164599672846) (lf 94569275629700) (lf 94569275629700)) (lf 7969930299079227113608) (lf 1080994218401956012) (lf 1409068)) (node (node (lf 129754989961386) (lf 129753378816036) (lf 129754989961386) (lf 129754989961386)) (lf 7583965261) (lf 16443654356) (lf 9371765731446508404766))) (node (node (node (lf 2617319431) (lf 9371864826031473524794) (lf 2617319431) (lf 2617319431)) (node (lf 1423172670715281452) (lf 1153029268692303922) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 6510321749) (lf 3490079)) (node (node (lf 1269787) (lf 7231970428395444469768) (lf 1269787) (lf 1269787)) (lf 125907840344261) (lf 15503777959) (lf 3244399)) (node (node (lf 1035927981128999046) (lf 11141382182) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1053955576194228362) (lf 132507192058063) (lf 109963377180726)) (node (node (lf 130854635749518) (lf 114360350015526) (lf 130854635749518) (lf 130854635749518)) (lf 1080987069898670280) (lf 1693418338862694456) (lf 112161460944936))) (node (node (node (lf 109960357789828) (lf 14161313828) (lf 109960357789828) (lf 109960357789828)) (node (lf 69823216672799) (lf 8560172059089269456956) (lf 69823216672799) (lf 69823216672799)) (lf 1585320401457348696) (lf 3359035)) (node (node (lf 12684894357) (lf 765702099425329164) (lf 12684894357) (lf 12684894357)) (lf 15503794375) (lf 1049465172316979368) (lf 3219847)) (node (node (lf 128105521160357) (lf 846774597218435122) (lf 128105521160357) (lf 128105521160357)) (lf 129756332400836) (lf 62129722695761) (lf 139650862661696)) (node (node (lf 135802102669491) (lf 17181261866) (lf 135802102669491) (lf 135802102669491)) (lf 1098995421161226388) (lf 1711434936395595868) (lf 112161729380396))) (node (node (node (lf 5301854223) (lf 140751649931332) (lf 5301854223) (lf 5301854223)) (lf 140200551866527) (lf 1925351) (lf 3457353)) (node (node (lf 8191075032088930599054) (lf 15570108428) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 114912455614661) (lf 1941613) (lf 100066161770526)) (node (node (lf 12550758539) (lf 140753327358060) (lf 12550758539) (lf 12550758539)) (lf 8781650092566125265038) (lf 1153054011597586640) (lf 92369580261406)) (node (node (lf 1405158271937331240) (lf 17181376568) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1728663) (lf 141304358887615) (lf 123157785346106)))) (node (node (node (node (lf 2483134469) (lf 139652204838996) (lf 2483134469) (lf 2483134469)) (node (lf 102816351084699) (lf 17181573200) (lf 102816351084699) (lf 102816351084699)) (lf 1007643) (lf 3318163)) (node (node (lf 14295408773) (lf 114358336749576) (lf 14295408773) (lf 14295408773)) (lf 141300197728417) (lf 16443547813) (lf 3440993)) (node (node (lf 125355869642884) (lf 17181032462) (lf 125355869642884) (lf 125355869642884)) (lf 8560262142083443753096) (lf 69826572574827) (lf 139649520484396)) (node (node (lf 11476983951) (lf 7010591500505180471332) (lf 11476983951) (lf 11476983951)) (lf 7584096337) (lf 1040503) (lf 8855274911780210950174))) (node (node (node (lf 11208302727) (lf 9371864829330008408128) (lf 11208302727) (lf 11208302727)) (node (lf 12953559213) (lf 7674701319752812838968) (lf 12953559213) (lf 12953559213)) (lf 761941) (lf 3309861)) (node (node (lf 1302683) (lf 7674701293364533772296) (lf 1302683) (lf 1302683)) (lf 125908377247941) (lf 7584161865) (lf 3441009)) (node (node (lf 57727112241189) (lf 855777398426681386) (lf 57727112241189) (lf 57727112241189)) (lf 59928551661581) (lf 16175194319) (lf 123157516910646)) (node (node (lf 102816619585683) (lf 8560118003799113007142) (lf 102816619585683) (lf 102816619585683)) (lf 1745107) (lf 1040507) (lf 7084369471799921393704))) (node (node (node (lf 2885787659) (lf 14966669354) (lf 2885787659) (lf 2885787659)) (node (lf 140200686117051) (lf 9002947960054632546364) (lf 140200686117051) (lf 140200686117051)) (lf 123709622460577) (lf 3375425)) (node (node (lf 12617728148) (lf 936838887815544844) (lf 12617728148) (lf 12617728148)) (lf 15503777927) (lf 7449976939) (lf 3473789)) (node (node (lf 1044936279962468516) (lf 1062950677867495480) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 100948774286038799349235726) (lf 1657386792527921232) (lf 139651399532616)) (node (node (lf 105015642742935) (lf 8707709972986590625834) (lf 105015642742935) (lf 105015642742935)) (lf 680007) (lf 1711431637323710524) (lf 102266795671606))) (node (node (node (lf 13892706439) (lf 7010402333927667777544) (lf 13892706439) (lf 13892706439)) (lf 17114325151) (lf 7852597349) (lf 3539277)) (node (node (lf 8191210140077751713934) (lf 2097164) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 114912455614601) (lf 7315497005) (lf 112160789856286)) (node (node (lf 33538124898341) (lf 6936723459416915230756) (lf 33538124898341) (lf 33538124898341)) (lf 53331750412365) (lf 16846332147) (lf 100066161770526)) (node (node (lf 12886417590) (lf 127555966140476) (lf 12886417590) (lf 12886417590)) (lf 2023575) (lf 9445881521099733975230) (lf 113262583201856))))) (node (node (node (node (node (lf 1106053) (lf 131954818023496) (lf 1106053) (lf 1106053)) (node (lf 34638710399027) (lf 129755123646526) (lf 34638710399027) (lf 34638710399027)) (lf 6510288969) (lf 141304358904001)) (node (node (lf 5435940873) (lf 6936714436824497684488) (lf 5435940873) (lf 5435940873)) (lf 1441187619047702584) (lf 7852564549) (lf 3391829)) (node (node (lf 1351717) (lf 1062952873400696844) (lf 1351717) (lf 1351717)) (lf 119310502109321) (lf 132507057823949) (lf 139648580960286)) (node (node (lf 59926403964941) (lf 8707628904894762926116) (lf 59926403964941) (lf 59926403964941)) (lf 6510223439) (lf 9224480056519836713138) (lf 116558836432926))) (node (node (node (lf 10000343173) (lf 9371810780636921724982) (lf 10000343173) (lf 10000343173)) (node (lf 9224227824150619963546) (lf 134156257230956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1728715) (lf 3178773)) (node (node (lf 3691241495) (lf 7010591485112017682440) (lf 3691241495) (lf 3691241495)) (lf 1153027620096901280) (lf 16040927463) (lf 3162467)) (node (node (lf 11342766215) (lf 7231862348601457147924) (lf 11342766215) (lf 11342766215)) (lf 7181295691) (lf 69826438291535) (lf 1671244)) (node (node (lf 12819161231) (lf 1153024869706203172) (lf 12819161231) (lf 12819161231)) (lf 132505178595529) (lf 17114783975) (lf 9371954882630858309662))) (node (node (node (lf 11208417415) (lf 8855446074954330406990) (lf 11208417415) (lf 11208417415)) (node (lf 69823350956091) (lf 8707800052675719594040) (lf 69823350956091) (lf 69823350956091)) (lf 778271) (lf 3326247)) (node (node (lf 10671579275) (lf 9932275724) (lf 10671579275) (lf 10671579275)) (lf 1026937276696404100) (lf 132506789404841) (lf 3252619)) (node (node (lf 57728185999397) (lf 13154648132) (lf 57728185999397) (lf 57728185999397)) (lf 130306155323595) (lf 17114718439) (lf 113262180548666)) (node (node (lf 133053122240658) (lf 104465013653546) (lf 133053122240658) (lf 133053122240658)) (lf 102762974726248130400632900) (lf 17114816699) (lf 7527136365566029725736))) (node (node (node (lf 13624500363) (lf 14966980688) (lf 13624500363) (lf 13624500363)) (node (lf 17114341567) (lf 9003074071839315427408) (lf 17114341567) (lf 17114341567)) (lf 1153045214564909216) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 846770192460890124) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 44535120437257) (lf 15906726091) (lf 3441023)) (node (node (lf 1342130966025822218) (lf 1098982773421408318) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 131405666967695) (lf 132507057856721) (lf 116562057658446)) (node (node (lf 9076626847213796245654) (lf 103366441533496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 103367511432038938879508502) (lf 14093884494345342271550) (lf 131953610063926)))) (node (node (node (node (lf 1204359) (lf 131955086458956) (lf 1204359) (lf 1204359)) (node (lf 94905178124558541550665754) (lf 127556503011396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14564368585) (lf 141304291786944)) (node (node (lf 10134659219) (lf 6789149491433807593480) (lf 10134659219) (lf 10134659219)) (lf 175926223011896) (lf 16443580645) (lf 3424599)) (node (node (lf 1315106069726666756) (lf 10738581518) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 128107132035209) (lf 1080994218402152652) (lf 109962437656616)) (node (node (lf 59927477723149) (lf 104464611000356) (lf 59927477723149) (lf 59927477723149)) (lf 5436448841) (lf 958549) (lf 6863008537417445982238))) (node (node (node (lf 13221666949) (lf 8855301948771138011194) (lf 13221666949) (lf 13221666949)) (node (lf 4362575931) (lf 8707709977384637136946) (lf 4362575931) (lf 4362575931)) (lf 1663131) (lf 3408159)) (node (node (lf 12282224791) (lf 8707691939896383438856) (lf 12282224791) (lf 12282224791)) (lf 11953940561512800755716) (lf 16577847527) (lf 3211625)) (node (node (lf 15503646887) (lf 17181081620) (lf 15503646887) (lf 15503646887)) (lf 13758980235) (lf 132507192090831) (lf 1966192)) (node (node (lf 130854635782310) (lf 1153051257985663012) (lf 130854635782310) (lf 130854635782310)) (lf 132506252353741) (lf 7852597305) (lf 102265856147496))) (node (node (node (lf 4899282953) (lf 1728672) (lf 4899282953) (lf 4899282953)) (node (lf 34638576148511) (lf 7674701321951836094524) (lf 34638576148511) (lf 34638576148511)) (lf 1826975) (lf 3227955)) (node (node (lf 10805797013) (lf 103364830920716) (lf 10805797013) (lf 10805797013)) (lf 6912860231) (lf 132506789159081) (lf 3449251)) (node (node (lf 92919941079177) (lf 15973220462) (lf 92919941079177) (lf 92919941079177)) (lf 114362968260804) (lf 62129856946281) (lf 139650460008506)) (node (node (lf 105015777091763) (lf 129753781469226) (lf 105015777091763) (lf 105015777091763)) (lf 1098997070630109380) (lf 8255348845) (lf 100067101294636))) (node (node (node (lf 9887797121270128132100) (lf 2097375) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 140200551866551) (lf 1892581) (lf 3293509)) (node (node (lf 88521357582479) (lf 12751192076) (lf 88521357582479) (lf 88521357582479)) (lf 99135754491495030974873608) (lf 16040943787) (lf 92369580261406)) (node (node (lf 15772000427) (lf 1062977066146562152) (lf 15772000427) (lf 15772000427)) (lf 8781650092566125297862) (lf 1085498367919587536) (lf 139652204838996)) (node (node (lf 4362543159) (lf 129754720993336) (lf 4362543159) (lf 4362543159)) (lf 1777815) (lf 141304358985919) (lf 112162668904506)))) (node (node (node (node (lf 872488965) (lf 131955220676686) (lf 872488965) (lf 872488965)) (node (lf 138001394393259) (lf 129756331606096) (lf 138001394393259) (lf 138001394393259)) (lf 680011) (lf 3162371)) (node (node (lf 151734014066692) (lf 101164197019656) (lf 151734014066692) (lf 151734014066692)) (lf 141300197744801) (lf 15906676933) (lf 3318163)) (node (node (lf 125355869667493) (lf 103363622961166) (lf 125355869667493) (lf 125355869667493)) (lf 8560226109437932765320) (lf 1067481769849749676) (lf 112161729380396)) (node (node (lf 1062952877763674276) (lf 130852890460196) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 62128917192777) (lf 134706416615636) (lf 7084387480700872769566))) (node (node (node (lf 2617368583) (lf 9371954898024021098554) (lf 2617368583) (lf 2617368583)) (node (lf 106115557187757) (lf 1153055656971763762) (lf 106115557187757) (lf 106115557187757)) (lf 6510321741) (lf 3522847)) (node (node (lf 2080595987) (lf 7674692286165279014920) (lf 2080595987) (lf 2080595987)) (lf 112713432342661) (lf 9076870068535266164902) (lf 3342703)) (node (node (lf 1384489) (lf 11409817642) (lf 1384489) (lf 1384489)) (lf 1679437) (lf 16175194343) (lf 112162400469046)) (node (node (lf 1466419) (lf 127554489745446) (lf 1466419) (lf 1466419)) (lf 1080987069898653896) (lf 1693418338057388088) (lf 113260972589096))) (node (node (node (lf 900812293645844612) (lf 14966620196) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11732696719620923932726) (lf 9002893916859104002108) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 1585320401457348688) (lf 3244349)) (node (node (lf 10738679956) (lf 11006148620) (lf 10738679956) (lf 10738679956)) (lf 13490512007) (lf 1080992019110232232) (lf 3375485)) (node (node (lf 128104447385737) (lf 855781796473192498) (lf 128104447385737) (lf 128104447385737)) (lf 1695823) (lf 13577312605488510992464) (lf 113263120072776)) (node (node (lf 105015777091735) (lf 8707664936990316838954) (lf 105015777091735) (lf 105015777091735)) (lf 729159) (lf 1711434936395595836) (lf 116559775957036))) (node (node (node (lf 10671480971) (lf 9126903816) (lf 10671480971) (lf 10671480971)) (lf 12819292319) (lf 1990887) (lf 3490121)) (node (node (lf 8191210140627843104918) (lf 15838576652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128106595147973) (lf 7584194637) (lf 102265185058846)) (node (node (lf 15772115115) (lf 140753864228980) (lf 15772115115) (lf 15772115115)) (lf 8781650092016033906830) (lf 1990771) (lf 7084306415907579953182)) (node (node (lf 106115288719529) (lf 104466221613116) (lf 106115288719529) (lf 106115288719529)) (lf 2023647) (lf 140204578889919) (lf 131953878499386)))) (node (node (node (node (lf 4630618117) (lf 139653010145376) (lf 4630618117) (lf 4630618117)) (node (lf 138001260109995) (lf 129757942218856) (lf 138001260109995) (lf 138001260109995)) (lf 104576584825608356753915930) (lf 3514795)) (node (node (lf 116558232961156) (lf 127552476479496) (lf 116558232961156) (lf 116558232961156)) (lf 141300197695649) (lf 15369543845) (lf 3473761)) (node (node (lf 1324114368224616454) (lf 6936804512115580141582) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 1663051) (lf 62129856929871) (lf 1490998)) (node (node (lf 16040419495) (lf 8560118002699601379364) (lf 16040419495) (lf 16040419495)) (lf 114912858317001) (lf 974903) (lf 9371783745845017919518))) (node (node (node (lf 13355786375) (lf 9372026958916594040896) (lf 13355786375) (lf 13355786375)) (node (lf 105565801365676) (lf 8560145035292481929272) (lf 105565801365676) (lf 105565801365676)) (lf 761933) (lf 3326245)) (node (node (lf 1269907) (lf 1153035862943596552) (lf 1269907) (lf 1269907)) (lf 117111747289221) (lf 7584161833) (lf 3457393)) (node (node (lf 31338833174537) (lf 1062942981286101034) (lf 31338833174537) (lf 31338833174537)) (lf 100344827939109294114947140) (lf 140203773485263) (lf 139650191573046)) (node (node (lf 133603213631667) (lf 8707691956389057855526) (lf 133603213631667) (lf 133603213631667)) (lf 1990867) (lf 1007675) (lf 7084387486198430908456))) (node (node (node (lf 10403045515) (lf 14966784056) (lf 10403045515) (lf 10403045515)) (node (lf 12953575607) (lf 9003056046445689634876) (lf 12953575607) (lf 12953575607)) (lf 141302345441441) (lf 3408193)) (node (node (lf 12617777300) (lf 1062939679260966924) (lf 12617777300) (lf 12617777300)) (lf 1035941177416278150) (lf 7449960523) (lf 3506557)) (node (node (lf 1044928033423917192) (lf 1098979474886524984) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 100949364644900102929465358) (lf 141303419363565) (lf 113263388508236)) (node (node (lf 135802505322663) (lf 8707718980185845383210) (lf 135802505322663) (lf 135802505322663)) (lf 679959) (lf 2089087) (lf 112162400469046))) (node (node (node (lf 13892837519) (lf 10738532360) (lf 13892837519) (lf 13892837519)) (lf 9371810785588751548574) (lf 7047258181) (lf 3359055)) (node (node (lf 12953329823) (lf 855785088431357964) (lf 12953329823) (lf 12953329823)) (lf 128106595147913) (lf 110016382146554406048989228) (lf 113260301500446)) (node (node (lf 24741897609229) (lf 8560036937906308562980) (lf 24741897609229) (lf 24741897609229)) (lf 5436465229) (lf 16443662515) (lf 102265185058846)) (node (node (lf 12416630952) (lf 129754989428796) (lf 12416630952) (lf 12416630952)) (lf 9076798002143725928598) (lf 9445881521099197104318) (lf 116561118134336))))) (node (node (node (node (node (lf 1138821) (lf 113263388508236) (lf 1138821) (lf 1138821)) (node (lf 34638710399019) (lf 134153170223166) (lf 34638710399019) (lf 34638710399019)) (lf 794713) (lf 141304358772929)) (node (node (lf 5435924489) (lf 8560027915313891016712) (lf 5435924489) (lf 5435924489)) (lf 1441187619047702584) (lf 7852564517) (lf 3473749)) (node (node (lf 1315075283132653572) (lf 140750105313292) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 128106595131529) (lf 132507057823917) (lf 1376296)) (node (node (lf 33538124849165) (lf 1153014974101405732) (lf 33538124849165) (lf 33538124849165)) (lf 7583965263) (lf 2007157) (lf 123155906297886))) (node (node (node (lf 11074084997) (lf 9371954895824997842998) (lf 11074084997) (lf 11074084997)) (node (lf 9224218816401005428890) (lf 17181802604) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056403) (lf 3227925)) (node (node (lf 10671546515) (lf 7231952413996934955016) (lf 10671546515) (lf 10671546515)) (lf 1613893) (lf 16577798375) (lf 3228003)) (node (node (lf 15503532199) (lf 93468420816916) (lf 15503532199) (lf 15503532199)) (lf 5302214667) (lf 13503584177088541573222) (lf 1687630)) (node (node (lf 16040386703) (lf 1153029267752779812) (lf 16040386703) (lf 16040386703)) (lf 132506252353743) (lf 17114783927) (lf 9372026940224896368670))) (node (node (node (lf 13356032135) (lf 1728524) (lf 13356032135) (lf 13356032135)) (node (lf 35738356211743) (lf 1153049060304551992) (lf 35738356211743) (lf 35738356211743)) (lf 1843423) (lf 3162411)) (node (node (lf 12550660251) (lf 882786895388639244) (lf 12550660251) (lf 12550660251)) (lf 1026937276964839556) (lf 128108608430249) (lf 3375481)) (node (node (lf 57727112224777) (lf 13959954512) (lf 57727112224777) (lf 57727112224777)) (lf 130305886871749) (lf 17114718415) (lf 116560715481146)) (node (node (lf 133053390676114) (lf 107763548586026) (lf 133053390676114) (lf 133053390676114)) (lf 102762974726248130400632852) (lf 16846315707) (lf 9371810772940340330536))) (node (node (node (lf 909820593553129611) (lf 15571083368) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 140200686117023) (lf 1153051260938453072) (lf 140200686117023) (lf 140200686117023)) (lf 1153045214564843680) (lf 3178821)) (node (node (lf 10551960982613777399822) (lf 936842186350477324) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 57729259970569) (lf 15906726059) (lf 3473791)) (node (node (lf 10994736881380184383498) (lf 140750643003460) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 113813078204559) (lf 141303419347153) (lf 139651802185806)) (node (node (lf 9076653869361651826838) (lf 104465953177656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827033) (lf 115457101795695841518534718) (lf 139650191573046)))) (node (node (node (node (lf 1204363) (lf 139651667968076) (lf 1204363) (lf 1204363)) (node (lf 94905178124558541550600218) (lf 129755526299716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15101272265) (lf 141304291655872)) (node (node (lf 12013707411) (lf 6936723444023752441864) (lf 12013707411) (lf 12013707411)) (lf 141300197744829) (lf 15638241477) (lf 3490135)) (node (node (lf 95119098552453) (lf 1062937482520002574) (lf 95119098552453) (lf 95119098552453)) (lf 128107668906121) (lf 1080994218402152620) (lf 112161460944936)) (node (node (lf 130303739125925) (lf 114360215797796) (lf 130303739125925) (lf 130303739125925)) (lf 62128917192781) (lf 134706416615636) (lf 7084369466302363254814))) (node (node (node (lf 13221798021) (lf 9371810782835944980538) (lf 13221798021) (lf 13221798021)) (node (lf 4094124077) (lf 8707718984583891894322) (lf 4094124077) (lf 4094124077)) (lf 2056347) (lf 3440927)) (node (node (lf 12282159239) (lf 9002839845076273135624) (lf 12282159239) (lf 12282159239)) (lf 11953940565910847266820) (lf 16040911047) (lf 3342697)) (node (node (lf 15503515783) (lf 11007164452) (lf 15503515783) (lf 15503515783)) (lf 15772278987) (lf 16175194347) (lf 2080894)) (node (node (lf 130853293572238) (lf 101166210285606) (lf 130853293572238) (lf 130853293572238)) (lf 132506252353737) (lf 1693418338862825560) (lf 105564391079976))) (node (node (node (lf 110512261111943) (lf 122608164274236) (lf 110512261111943) (lf 110512261111943)) (node (lf 69823216705591) (lf 8707718990081450033212) (lf 69823216705591) (lf 69823216705591)) (lf 1843297) (lf 3309875)) (node (node (lf 12684894363) (lf 129753110380556) (lf 12684894363) (lf 12684894363)) (lf 5302181895) (lf 1080992019110461640) (lf 3506553)) (node (node (lf 128104447402149) (lf 16375873652) (lf 128104447402149) (lf 128104447402149)) (lf 129756332400842) (lf 62129856946257) (lf 109964048269376)) (node (node (lf 101717107957927) (lf 130853293113386) (lf 101717107957927) (lf 101717107957927)) (lf 972894631594852500) (lf 8255348797) (lf 102266124582956))) (node (node (node (lf 1171471) (lf 140751649783858) (lf 1171471) (lf 1171471)) (lf 12819325087) (lf 1925349) (lf 3342661)) (node (node (lf 105014166282391) (lf 13153894412) (lf 105014166282391) (lf 105014166282391)) (lf 99135754527527676485877768) (lf 16846250155) (lf 94568603549726)) (node (node (lf 102815948431499) (lf 140753058922600) (lf 102815948431499) (lf 102815948431499)) (lf 8191291231262545068174) (lf 1153054011731837136) (lf 139653010145376)) (node (node (lf 3825655849) (lf 130854232637496) (lf 3825655849) (lf 3825655849)) (lf 1728711) (lf 141304358953199) (lf 113262180548666)))) (node (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (node (lf 105015911211163) (lf 130855843250256) (lf 105015911211163) (lf 105015911211163)) (lf 1007691) (lf 3252619)) (node (node (lf 151738241949714) (lf 103363220307976) (lf 151738241949714) (lf 151738241949714)) (lf 106115557171361) (lf 15906676901) (lf 3375457)) (node (node (lf 1026915284316102788) (lf 114358739402766) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8560262138234951729288) (lf 1080994217999302828) (lf 116559775957036)) (node (node (lf 129754989961380) (lf 17181212708) (lf 129754989961380) (lf 129754989961380)) (lf 6510223433) (lf 16443539668) (lf 7379535385880762466334))) (node (node (node (lf 9597689991) (lf 9372026955618059157562) (lf 9597689991) (lf 9597689991)) (node (lf 12953559227) (lf 7674692312553558081592) (lf 12953559227) (lf 12953559227)) (lf 794717) (lf 3178789)) (node (node (lf 2080595979) (lf 8560136001704948105224) (lf 2080595979) (lf 2080595979)) (lf 125908377215173) (lf 1908841) (lf 3375473)) (node (node (lf 31338833174565) (lf 801734202898137130) (lf 31338833174565) (lf 31338833174565)) (lf 59928551710789) (lf 140203907735759) (lf 113261912113206)) (node (node (lf 1378133375436873746) (lf 17181229094) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 696403) (lf 1693417238545760312) (lf 131952670539816))) (node (node (node (lf 109962438189190) (lf 14966636582) (lf 109962438189190) (lf 109962438189190)) (node (lf 106115691405495) (lf 1153029269363392572) (lf 106115691405495) (lf 106115691405495)) (lf 1585320401457315920) (lf 3244351)) (node (node (lf 103364831690900) (lf 846766893925957644) (lf 103364831690900) (lf 103364831690900)) (lf 15503843527) (lf 1080992018976014504) (lf 3391869)) (node (node (lf 128105521160329) (lf 846777895753318456) (lf 128105521160329) (lf 128105521160329)) (lf 61028331806735) (lf 1657386792662171728) (lf 116561655005256)) (node (node (lf 135802505339063) (lf 1153019372550635562) (lf 135802505339063) (lf 135802505339063)) (lf 974937) (lf 1711434936395464764) (lf 131952938975276))) (node (node (node (lf 13892706443) (lf 855758700151930888) (lf 13892706443) (lf 13892706443)) (lf 17114325175) (lf 1990891) (lf 3391821)) (node (node (lf 8191210140627843104910) (lf 15972810764) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 110514274869385) (lf 7584194605) (lf 105563719991326)) (node (node (lf 1053944578930204810) (lf 91270471270436) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1712209) (lf 111830139851395719213236274) (lf 8264898036627138740254)) (node (node (lf 105565532897448) (lf 107764756545596) (lf 105565532897448) (lf 105565532897448)) (lf 2023623) (lf 140204578824383) (lf 139650460008506)))) (node (node (node (node (lf 2483200005) (lf 7084387493895012302902) (lf 2483200005) (lf 2483200005)) (node (lf 7010609527555859234970) (lf 130857453863016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1827019) (lf 3244301)) (node (node (lf 1237015) (lf 129751499767816) (lf 1237015) (lf 1237015)) (lf 869299194305118368) (lf 7449944167) (lf 3490145)) (node (node (lf 10847144912192706764806) (lf 7674674275065304383502) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 5302231115) (lf 69826572574823) (lf 1523770)) (node (node (lf 12819193999) (lf 7674692301558441803812) (lf 12819193999) (lf 12819193999)) (lf 123709085573325) (lf 8523800631) (lf 7822284265248361283614))) (node (node (node (lf 10134610055) (lf 8265069198701746569292) (lf 10134610055) (lf 10134610055)) (node (lf 1564735) (lf 8781505964177399201848) (lf 1564735) (lf 1564735)) (lf 794719) (lf 3162407)) (node (node (lf 1269899) (lf 9529573388) (lf 1269899) (lf 1269899)) (lf 1026937276964864197) (lf 7047028777) (lf 3482023)) (node (node (lf 57728185999399) (lf 12349341752) (lf 57728185999399) (lf 57728185999399)) (lf 100344827939109294114947084) (lf 17114718443) (lf 105565599039546)) (node (node (lf 133602945163411) (lf 9002857875967457067046) (lf 133602945163411) (lf 133602945163411)) (lf 1728659) (lf 8523833403) (lf 8264979106917989695528))) (node (node (node (lf 11476787339) (lf 14161510460) (lf 11476787339) (lf 11476787339)) (node (lf 106115691372703) (lf 1153049060572987452) (lf 106115691372703) (lf 106115691372703)) (lf 141302345375905) (lf 3440961)) (node (node (lf 1302559) (lf 140748494503948) (lf 1302559) (lf 1302559)) (lf 1646665) (lf 7449960491) (lf 3359103)) (node (node (lf 1044936279962468488) (lf 140749837697080) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 100949364644900102929432590) (lf 132507192107217) (lf 123158993305676)) (node (node (lf 7010591510958326464662) (lf 1153025969620500522) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 974919) (lf 14093884496544902529118) (lf 113261912113206))) (node (node (node (lf 927828394254614662) (lf 6125057697579801018376) (lf 927828394254614662) (lf 927828394254614662)) (lf 1581121) (lf 7047258149) (lf 3408207)) (node (node (lf 15100813471) (lf 936849882931986444) (lf 15100813471) (lf 15100813471)) (lf 128107132035269) (lf 132507057873101) (lf 116558836432926)) (node (node (lf 59926403964965) (lf 93469494558756) (lf 59926403964965) (lf 59926403964965)) (lf 53331750412361) (lf 16846348531) (lf 105563719991326)) (node (node (lf 105565532897448) (lf 130854501072956) (lf 105565532897448) (lf 105565532897448)) (lf 1777753) (lf 9445881518900173848766) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p19495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dde1358b7684bf03f412f4b2b8b422caa544c40f1511030e22680c2972702b413a80fb889a03ea5c8c0e308320d6a5c7c00d01392e36194834e971711d42684b8988920b441fe4b87888e0ea42314b858dba19e635086788ccb199436e4b47888e2d1a585c44b0b8a2c2a229c43f08a52e0e36485ae850b197c14246718d9a19c25b3c4430b7e2d9a5c0c5b50d8e1b7e37084430dbe1782599c44b16652da658285b4961b16fc221824f0b3e1782580c4070b7e09445864af183de16742da4511889a144234ac44d04f22bc2288c27b01e90f361e68b41056e144230cc4451601000e00186950c3129c6222825314e11a262258b688ccb1a8434446238cca188a33ec6e10cf92dfe252854896830eec5a04af787762bda5bec4bf08120134165838305dd1afe351866305191af635f86bc960704e444a4a7f936a052453f46d7888a2c0a0f0c1e10dad2dee589865c950b09b40638a8516ed2de61288a7d888629f25b1cb630b652c6e2218b1a96ef113405680c701f52bce2d3844b15e52dd6194843095e709b457985c516de18025b9c20103cd2dc618e843096df14e43094b59887e10dc2dd8b588d0b10ec34241e18db21b220efc1df07f60782342c5bb0b360edc201858d0d092d2e5a585ae94fb29f40724b6d876e16341e34b1f889a2c7a5b5c22d050d2da61368af296cf166c1228b1a96030394580828a95ff2bfc1444685878e1a1434486d90d421b2437186dd0b5e177c5b2c54d0ba52d8e54b86c896c3166c57e4b09887e101c21b8b088cd70eec3354b5f876e0aa41e2453f8a7e2cfa345c6e10d160f9259fc5a10b4a11e2315c2470c562cfa591c41b16452c6622383af081e1182315c62b045a2c62331c6650cc52d7637386818d7e1a02110c44504a608825adc43f0b3a16fc1278b598bc22ca42294a79889a09cc53c4b5788122d5625d85b4969f111c07f8b4e96432a7c590425f8176097a5a9c3bd08612c861348223044a06f45904b51953603625a7c0ad04ea29ca5a6c07500212d2e1ef82ee969316ec5914b47875a1182110c5bb044229c231ac6650c6908861108b2296072c0c072469f8db21b5c2ec46618cb6198437086a10c561a7c072841308a52bfe57f86de968b170c2e0847896570ef42e085848c6718cc59582889687112c2e282730c010f461dd83d096830ac41e64b3f814a2c4259ec48b0a1d2cee1dd83cc96731a8434f4b37811e070a02cc44b04f614e42ff405780ae001402c4b358a7e151423c4b338a7217e2598c5bd045a175a597c52b0a6211e2586c4431619097e226825f015a03d2586c4530d2e1b8431586df16192cb634f8b2b8d421982587cb0f0d092ca634b8b278dc21b7a592c4430b3e09242f04b238886167c12985e0964305d423c4b1f84d602b453c4b1d825a07a258dc5e10dbe2c66370865b050d2c5e1688318962b2a4c2eb4b138db21b5a588c445048602e40724afd888616ec57e85e10dae2c3e36c86e2961b03941f185e0961709c42fd4b098bae114c549ca930dad2c1e3508632960b1a7c35086ce96070a1c580c62b15ff1b8432d4afd8b76175a28bc4470a2d2bee011810895f310341e74af785620f3a57ac4b309620ff2579c5c515e3169c2fd40478966011a577c4990796165a576c48b09a12bae0bc850e95d311d42c84ae788ee1642572c06308612b8e01f83fc8ce70fa41f5867295c315f40e24adf8b060712336c6950cd918de31f863695bb124c2c84adb894e11e256cc3c3055d195632a823295af10341fe4047808e04ca54ec02d15392b56270850e8193032c06480108c2b185400146c5892e143a313c6270d8a1952569c34708611936215834e8c971934362864a95a3124408c4acf892e0462566c04307f92ae602383fc8d63023c55c463f8da218fa321c02f093a046227ec6b109f9185e30b864286d7010c1b584af05b92b2e2868ac989c61394218413188f200440988479002216a405781e68c9319043698648836f022c0db4ac78182088a562c02f093a0b0a561c4770a1d2b062f986108c5300bc24e82c48c37186c31446478da2191a55fc3ed03cd2af6196834e95772a6c06d466b881a0f4230fc61f0d8a19aa55cc57d038d2ade017849d022d2ad6278806502ed1a9e30b86a708d5145e20584628a27144c237851695671b843154ab1817a03040e34aaf817e2ab603284309557166c2da828b0cbf1b2c366865e8ce7111c22e845b0bf210ac1b644d78d7e19ca26ac4d708da1352554c4470776102c1fe4aa7888e0e7c194836e81e702ec0794a8f88922a3a552c9eb0aa627b2551c4e90a912a861fe84310afe11e42e185aa953f17242e384788637030c07d80c5818a004218ac31b07d20c5254ec3cb09320b1a275c49d023513a627584e908612a6e05e80bf00212a6634c8a978db21a1254ac0c500cd2a4e36c86988d070cc41ba45f588960ff42fa84308c3b18743414a9182d206c2547c2d106e52a36168844707460dba545c5c50bf92a2622383a908c12a1e194834a950b112c2d385c50c02068c1124a838b8a2a062c181c694ff222c44a813f113929f62f082218c661a8437442138426018c0bb421f844210bc10f40c3814e030c07d4a7b891a133a53cc0c701e929de1238a7094eb10fc200843308a529ce05d80f494e302940724a6f8056046a536c08f0389) (ReplayFast.packedGroup 6 0x30462d4b4d814e30ac53980bb01ee026c0558b4c993f164424c83ce993b14e42ff85fd07d616941e783d109322d1264dc0c3193603ec18d842d05b20dba64dc3f901560dbc64cc33100212bde2068af6992f13941994c95813603725edc22517b6087a062c0a701f203dc05580c499272cfc2ff4c918b7a175a611c537065215c41b684c509960fdc6114c7f968a14fe2fd853f0bf930ae05d80d48d27174c0358c008c7b1304349863c871331fc0fa81eb0e561ca438e83090b3a163461585b286f70ddc1bd83890e4e1c8c29b84cd0ae1323e2df8c488cdf19bc15640a7814e29ca63fc10118fd30262078c08951702945f580e30e3e01cc54585470e4d323621585fc975f02ac5d74c8b880610243ab468f8d1e16d2644c2670bf52d8e2c68b62990f14e42b54c8189ea16f42ec4c7f990231fc3944c858b1a25d25b1cb630789320e05e8333086131fe06e82990b1a31fa06bc0c1046e035a640c1f50e3a024c394859d03d62f7263fc59312e931f613282a298f7170c3004c7989f6176263bc58d102d319e63b8c670fcd31de63a87f7049a1e2a63ac24f04a61df2633cc670fb531ce6398c751386061c4714c7582f605f44754c73931623540c0897e98e3023405849d1940223e40c089d0971f00145c74c6f805631b624d811a98d702ec06c4c69800e003c04e4c6784a21dea184c40706111da601682c68613100c3b442f986120be41fe4c658952129c1fe4c63813a02f406c4c4998921142630c0c101b1314e2cd8c5298bf171462785fb0b0229b262ec3a708cd29f6209841114f9316e12c8c5982d2089262bc169044d05c60b8847898ab0a642324bdd8806163421d8bdc98a716743f34c51875a119a330c247014a19841434c4f8182305a626c2b901362be2625c37307d2118261acc350621312636f8696988f16342d94c45800e014a621c1eb0541310602f80108d8b139c3624c3f874e14ec2b84c3d8b4e30c261dca710d2d30e61d08370986f29b406d4c3580520b1a619c1f5054130c629c85fe972b2e542294c2f84b630b629c8a8a98572c1453a4c29854e0d32613c25316b130961fd80fa98472d142fc4b95849a02e434b8ab31729308606080da983f024c06d4c1d824a056260dc6910cda0ab260cc0071575305e2e28222982b16ec2cd85d30b5e15342ef4be980e62fa41ae4c1386560d32608c4f50fa5303e156810d0cdf19bc31e454394220f0c496453d8a8614f423c4c0d85ba0ff25d0c0a517411b3e0398bb48d1f1a3c3674bed97da038a553c2d900f62a9a605cab301cd302626683af0631301e2bd8590980b17143004c0385a20db2600c417067d2ffe216834e97fb01cc0734bfb858a12541a74bf981f62fde03a807900212a1e165844089fb0e84543446b88d613f25fac26d0c012fce092804897e3167c5d54bef893a0b1a5f6c3e106b52fae12680b917292fa620c80e297cf16ec29185df07be0d7a5f2c03b02b52f8e153858716752f861fb837497bf09e407a4bdd96c60f1a5edc58314d9199633285d297b30ebc207846297af04a42d484b497ab00a40294bd38b4e09e43004ba181722e825e6c5bb0b362f32220c07308812f4613d85c50bf52f3e3408630979b148c2ef4b2382e60892538cab3164e2c8c5384bcb881611825e4c479065e14b41b64bc78b762f162cd85de978700940294bc188ea163a5dfc5bf177b166c2f0436989d20da41994bbb855210ca5dcc32d06992ede2cd8b58976b0b2c1ad4bb38b1a164c5354bb18926143a54cc32b08611ad605786b4886710cc2c68a7515320f1230ec61d0d8129ee2468ae914f52ebe0538010975b166c5d5c5bb0bc12ea627a8556974f0fb40794ba589320b0a5d1c32906d9165e165835e8b27165c2388592974316fc1268a7c8007000c3484b9f8b4e17ea5cec48f05852e6e09181b297232e442d74b998246057a275c02f09d52e5e582845697230f7c1754b0195661a5c22b4afb863e0d62370c02d05851b6609181de8da70d1421846d1958a0582366c2d106211b2e0128029079d1b0e01e83fc8d6b02a4008444188822e421e6c3bb0799198621f86608637113418d46af81722c02354c40716b51a862448afa81cf11140734457887e115a1adc44106b50f1e1db83c6878b0edc1e24455887e11522f0c4430bc103ae22280ea81c7111407140e9888a03a22f1c4430bc5177e22185de8bcf110c2f3436188820d821afc44106bd0d66220835886bb11041ae468f8d421a3a33ac6a10ce919a636986688c731b4c31c43e58d9a0f92352c6cd0d951a3636c868c8cef1b6433b441d8dc21072329c6e10ca5196632c86b48d271964357466f8cb219ba235c6d108d5185636886148aef1b0c2bb446b8d4a11aa348c6a908d51076348841c8d1b1a4c20e43e58d1a0f92347c68f07c92de62cd85bf01722de25cac0a501cb11140724451887e11425a0c40d1681179622185e494ef111453b4af987762be2079c44d01e52a2e2258a8a8d0711243414585877a1612233c44708cd1196223846488c7111c2314461888e11821e9c3bb07a50f3e1dd83ce86df11241b7437188920dc21b6c44906d90dce224837286eb11241ba4601889618022fcc44b0bf117f622585fc81f3113407c4a73889a29ca07ac44d01e903de22680f68bf7112c2fd45ff889617fa5c3c40f170d)) (q (ReplayFast.packedGroup 6 0x2d125b7c2710b8a2772527c58d0ff928be1178bba945b06ac0d88125024e2a6c55149dd818208e462c49db817e03624eac9d513ba28bc1048a4e93ab28b44ed820513a928b610582071459244e0bb846f023523e600783bf1905231647c83c311890d5e4f4891306ae27ba500c46f08e6134a494c9f714020f0c494479384861e4a2d8c27116162dbc6024439876e10e434643d78b620f5c2db4ccf8a76300a1e3c403078d333603b8682999309141168cc89997166c1258afc951f14ec5474cc98b3610e42c68afc998f103c1d1846296c710f41548b62998b0fa423147b1897a1ec23c9c241048a1e4a640c2a719592a9655289e8977710f46404405880a2eea3cac2490f2918f601280508aef139c31e4433880210ca1dcc3b90aed2c962dd8b2497bf00e46384685815a2f7a221c4430d09330e20583ce998316fc1228bbc997f148c1ac85e2997b18cc0734c9986e60dc416c8c9899771af42ad4b2f8c0a0a822fec5a50b422d1459785fc95af0eec56b4cb9956611142de8b1101720f7420e4cb788620da60308368996b08b46404cb392860a0449f4cb1846e030412d8c16995f1b8c58985d2995b102c59d4c8f91ba235a1e3c58d078d23962cd8c8e82f705ec4724cab820a235c0c488dc842f085c2184bfd84ba0a8a5d4c25117f9222e445889d132204e44da4665815a079a1e3c43b0cca0f1a3e3c3931751176e091826903cd17562ea84110bb5155e27b85568f771f1c3ba82530f7514be29a852f08f132a609181e4994f112c2238610994b00ec0284855909221540c38860994714642b64ca18922055401381169913108c2108c58974305b40b58479025e0042433c03b006e06ba417c82f0f45207e128881e90af2154433813b10ad167e2cf8ba0806b18dc01a4c5b824e056a3c6c24b049209143c64c5788461084225844d18ae09f2580c2510f8d1e56129824f0f292a460198a90905f0934417411f8066047a01ac03515211f0612587c09523128c08e49d98a9626324ddc50308f1268601b807e90bb2174433814510a9267e00b81088c7b125c0c785148037127c23f863d003604224cec073070a2c04073437f85960dfc1ad498d89c21432299c53305ae0db24c2c3290742141415d834a93070c1c2478029058925f62028456915723ac4c5818b13f92246014848f060e0b0a443c891133a25f409e8886912322ac09b8143112122ae45581391375260635e869c91d30b7c26747b78f6e1ec625d87b0911723a40a3813b111524164738a0291d32a4444048e7932e061c47d48db93f623cc0c3899082f705ec4cf817d120505ee0c0817b11b523964ec88e7030e260a46bc8e9120a23940bf88d6920b06144c048e9920a26840be89da91bb23740c0818713092376474817b11b9231e4c68a05031227d200fc01f0046006c46349df8412277a611c6230d452f361cf84609303062c4c04389871207f2586c05903f92a460a089768c5f101c25e8b6908a514c624b81148a57102c2324415894e16aa1bdc39107361d8202cc059052618bc378829d169a0e2202cc62f0de22a443978267082a1cac21b81f50e3a1674203838903d614c4396852b09960dec228869b0d4a16cc2c38c87092a01621bdcc2306f514c621b84070a621a6434d867716261a942d98b570b0e1c8c2068b4116761c94153838f09ea0cf420b85d90456309a548c4150e5607d438e859d080e18bc37881eb0b76316c34b869b164e1a9458685df0bc216d438f8519047e32243968bcd16ae15442a687270e46286c513839d00fa2a442894c8983ea1c742ce84150e5616ec62d8697164e178431786f103d6101c34d86a50b6a12dc11f85df0a321a6458984370ad613cc2ec822b01fa0a8a62dc41518ab1cac61dc4371857101c2294c2781fa31aa298c39b08a1016659d83eb00b114ae29585fd0bfe16945a2452b8a5614c459f8b451911304601583d296ab00ac01783ce8c5f18bc20a872b18222a2e53e872e8c5f309c39684150e5610dc608859d0c5e101c1c481eb08a62d5434b86990d361c8c55986770d4a10345f585b30e3e161c12d8b410e4a13d41c78a8b08320cf41538b3a984f07ac20a872b080e304421b862f184e114434b8ab317d630bc38f437b86f61c92613c3770b3a101c229869b0d4a16d425b85390ae1308e61183850e4d308e1d08c2294fb02942ce840704a629f461d8452972b2e5438f4c1183ea1c725cbc43708a518be0fa862f0e392d562038395172e2d52363c4f7182118be2ce862f0a960a64149829d082a1cac203838903d6250c129824d0e5e1c7c2e2843708a61a6c35285b316ae161c3918b410e4a13d46158513129518be20a872b03ea1c74203859d0e5a1814613872e882b040436343e58c621a04317844500e60b2c1f2841506b51b1e1c4840b08ca1824396838908161194303872f0712145c0f5840b08ca0a4c0fa871d18aa0e7c39284f5087a16ec1c4851703d6102c14b8465052607d438e8c5507460e7c1bb8c5b0d8e1b24593867716262c342e9858716760f441538ac5005a0d04161806b092a065c63087ce98b7167c5ab872298ab31543918b870e4e1c945f1c43d17c531562cf8b570d8e2c9c62a4359882e0d6262acbcd16922d343c14be38b7613d4205851706ee0c7c5e686e30cee2c4c19e8be30ba50a5e14b8c549857) (q (ReplayFast.packedGroup 6 0x18406b84e50e550a3e14784950862172428644e5866a026c08085170b0e32b4516852b0c0e33dc27a87cf09ca25b425e87b1198e1ed2272c643066a152c2898495047613923dac7b917c61ed23e7c3350136040428b8587195a28b404c8cf709ea152c02c87d90f9e2752516c2ff1739275619a8cf70a96026c04c81010a2e01643ec837714591f66289823b19dd1f3e2d6896c8cf304ac0f4406180c21cac2c98101129d0a5e08089748297100c5b640d181821714112406181ae33dc27a872b0202102c2958061052e0a4c068814b12e2026c6308cf5032e1ac467a8ae709ea036405f8177191e27543e7414b80b20182068c1010a560a4c20582970a960cd42898caf195a12544c6850d09ce0644321814b035901860808cf709ea19e44b886790776026c22381010a56181c28b837700c2034467b84f514f6096467a81970fb129ee1dd8447020214ac303851706ee034414f47d999ea2b9c21e87d9080a094406c80bf02ee323c3e746798776026c22381010a56181c28b837700c2034467b854b066a144c6578acf195a1254272c50d09ce0642068ccf709ea152c19a822b046e08ec06885d50a261b7433c84e50af625c2272c4f5087a10c418e833f14f61014128806b0f9d0a3e24a84e50a1901860308101051e14aa677c49513b60b0c17f830119de0042147c60719ee13d421e828f047e10143974a2d89ea256a3eccae718de036405f8177191e1f62147c101053d0186080852b0c0e33dc27a854b066a08dc11d828f0a2625c42a5833501a2111c04d83bb15ce15ec6378431156a28b4663806094f701ac3ec4a2d94f60582030c33300c228b25a5c54718090e2e20484bb07162d2a67ec4e70a1933ee239850c99f300ac04e4ce58c120a92647c4fb191d3386092815c95cf11bc5734caf972a2b725f2c6090e5915ee2bd85cb08de301a06bccaf0e56338406b8cf6945f00dc02840d781ae040406e44058b762f9206bc10101ae101419a823b0a2613d4517860712e528be67c858d10361f543f88ce5145d33e627a8970973f1db4154875a84c3181c1308b9e99ef1014396458f88de11dc2c74cef824a057a054c1df03ce02a40e34ced8256079a670c593195f1cac08080dd080a08ec6578ccd89ea3382657c40b02020f446618335080a32bc28b837719a932be24c8b950b21317e2d385fe97cb32bc5d64bdd8afa33a25cac47108ee1432202c27f01be152c2028b5f82021824295859312ea16d62c6872889931d945af8754880b1bc4119c72d080a08cc39585b50396132454545b5880e10d45ca44c9846e181412d8c5e8683125c08d42338e3a1cb4202872b046633ba098c131099613145904131824604c45f2815a8467030411b8407086a024c3968cf70b3608cc0f581f517ba1c1c39484530d361a942da85b3097e161c264872284671cb412b823719ee16ec2cd8ced080e10d4119809b0722114c34b8699164e177c28c83410e2605a40c98191035a141c0918118868319dc27d806b0d261da41a08587063a0c7c153872716760fa41f583ed199a0dd40f380410dbd33de676872e99df10d46778c3d0e5d14d638f8c7d0e25132629a84c909862c8229ac40d16760adc59085a905a604b429a84b48263176c0918b3b03be056c0de849d026214be29781ac99eb126c08c4cf385b20dd2202c4050e550a8e1308605054533760b481ac993f327c1e84c9d80be06ca5a4c07b002110163788cdd0e5a33cc20384350722114434b8b2716921cbc2028605193933ce203843519ea33cc2294cf58b0e1634335872899e71a5c5938b4915661a6439783910d262fac678c71316de1c7a64ec265193933763788cdd0e592f9624d8cda82c32f940b04cdd886a1c7461e872f0d5e337438f44058e5210143914cef8d5e1c7a547c3a5151d08ce39782330e5133b630286888bfb17f46184ceb8b1a1f8263ec5bd18f914062808478957f0fac55f4be597ca014a66fc23f053d2efe1288bbe999f097414f4c7d845e31e261ec2610c0a30f2119c58d046531263028c7c8ed313ec035833e8c4f0e94667443f84ca0a82155c391189108ce2dd8407086a10fc229843319be2c2434c82ab152e2c4c19b8b6d0ba602d427d82330c4e025221cc4950ed10cde5898a97087a100c2c683c5066e10e2674c49b0b21339e2a3860108560dc41ba82d1076931ee4c68c7b0a19339636a8ce384a22c9c5d64aad88961714556822499c313ec3eb48198b1a206266fc43d080e114c1db84330b1a1a645898697088a10f405c85bd083a0cde19b85d299bb08dc6104693962619dc21e84fb0d25336e6038591037a088a5ccc1f51731208e21780da826305d40b98130879b10341e645db87d60fb42ed479d818208e406c4793848e090c411478d8f1a1e4c3ce4b7b96f6175266cc24b0b762eb437186e70dd62c4c35e86630ba6156c2d6828a99af10f41168cb5162f2dec1444aab881e0e8c58b495992b2117c51d4619849618641ec8aaa979f0c7c03980e3179e0d6a66aca39144d28de51b8956980328ac4a7845f143128e64a5845f1429256e51c895a882310446004cd3838e07a236fc0990136004230cc59b04960a2c30c865b08361b7a522c9411406117c4fc4a399492117c5224621811218845598b2701ce106c5de4a37946e117c51c4cd183c2174a641c4c50996) (ReplayFast.packedGroup 6 0xe440608431063a1da41ed45cd889e01822dbc6bd0db516d613f8af284db1ca4030826d086a101c2298699191e1c7a136c26d0e510d760f687e084db164c13f858d04da07ec4ae833983da1c72136c44f0b1a25d4309835d089e1634219896912ea0ce430789710b4e09b42ae8c0489af101c0f68660880b094c40f43db96de1f321e2c8fb1142020448d43a384d22e6a1c5c23901b50d763078561067b169c1368c04851f1024147433784d22772038c43d046231e2030c06100e21caa15bc40f07461182154c5a704ee2f3a147c3c50d0e2a5c26b86c9172101c614785b5051e01c42c9872706fa3002038c071051e1c84154840f087a0b441d1833708c2183415b81ed066a164c38f872d0e3a0e4c27a85a704da29946858c7a856f1c8468980710552103c1d184610c1a10f419b8cf080e30aa4682828f0e421ca4397840300e10a3e39082a9087a0a3c15b8587195a1c9c15383db063e01cc1be871f06ba1cbc682872d09ea0cf433d8b6f0c462754389435d80e60c7c125862d0dce1ba43408b071a3a0f8407442b787160d7414782a907761c84223833507b61c7c06085c5080a07b4393872d0e3a01cc27a85a704da343c6028239056e32dc28980d3121d10161dd872106ba0a3c1ed871f0182111c1c585c508620cd420282710b8a2ab411284c989e20cca202c22b047233345bd43db87b61c9a1c5c35d0e421cbc21e862108090d7615483af1a0a0a3c21e8721071607c4393872f0e0e0c7c039837d0c5a101426686e709e61a04651835c87170aa4682828f0e421c9c397831f00e6166c31686e50dce1a9434085b307aa3472147c2a9081e31341dd8721088e0cd466383a317960e2c2c3866b195a0334264860d0e5a17345c4839309ea07ec4ad85b7051e1c7a264c5871a3619aa1c5c2a907462f2c62683bb0e420e2c30685cd0992188627a872c8b9b103c0f68b890e39132621e83370e3e132467f82310a6b2dbc38944c9847e091c38e85a716950cde05c824316621b5455983371971104654f843087171c8421e82a90a6e0e2c397871f199608ac68f438b96621b54313831d19710cde18e8a8d01cd0aa6390841105521c8a038c58d087a111412585bb080a18b43718a97066e052c1e280b5016e008404a833b0672189431080710c290aa629a84c905520e2a264c38d087a16343b2831f0d9e0f6c33f86810e8e19dc37387690c5a1c5c5b7876c8553322c21e85cd099218b43468c2d0e8e1d14154867489931b8c3738a970d021b3c264468d8eda1d9c5cf86758d9e33bc1e245cd887a173459845358a6a16d41c5c38b0e5918b61258bac8a6b14dc2da8c8b087a1ca439782a91a41104639084110a6a1c8a1edc073063e10f422280b9048616f407383db0c5a0f743464535871a14d439684f50976156c39386b70cfa1b3a29ac5350cea30b438f46758e4e1cbc367824b16ba2eb229ac38d081610f419a82031a463204279872f0c0614ac2e68b310b0e32b41e88ac501a6065c29a45cd845a090c58b441188221c8a2dbc24319ad10461dd8721087a111c1c685cd09ea12ec66c8d230ab61ae433b838b0b0e1c7c65680c1054e1cbc19e85c516e10e2e1c684f50976156c35d86a50d8219d435c8b130cee1adc5598409087a17542e9838b0b6e106c20880810502039a2e6c72d1a4e0e3420583350a6e0e9c28b871b0b0e17442e68cad07a21cbc01682c301a6166c125848f163616b452c471b874e14dc6938d25071a1c7c060871b045634a238dc0c109f610f419a8ccb0e3608e452d80db153a294419d89029a4f3494396840b1a4e161c68d83d09a4f14dc21e8d27080a1d3438d80c1047234a668d80da880b092c2024d27887a08c4665872e9a4b0e3421e8c811a4a1cb2640c5bd045a090c204859b1982332c58d8b790dca161c2d683e10ce23202692c5370e5d348e2de822d048610f458b85d89a43092c5d68b0f0789347e68d8c209a3b0df41ad4d1b8132026c1d3853b193201ec03b86de8d9f0e3418f86ce9a3307441fe4c2d8c0609c46164d1788160f4268ac40f05a20e8c1894b7b96f60a32689cd11046213ec5bd4d1184620a3215bc3bb0182111c3358cc315ce2ba415b8479180e15f4218822902e60cca640cc8105d5343e06085c5088e0eec2188c4d081e169c1368b890c022ab411284ed066534363018688986b0e8c168840f186a2aaa685c49509160c42684c5a704ee1802683c5a704ee30c25e7c603186119ce1d3853b0ad914de3018537074e3174339846087b7111418f807306fa2f3c07183db0d1a18b25c4c5a7088e2e2416883a3015e1ad42308a9b066210c42f5836c9a0b180c58c4a8d80de2a32681c5a704ee17fa680c59d03da16ca36bc1ed014a1b5a63ec43d18f933fe5bd82868d3f197420d869e99f710b406d4cf7817e10c2677c6810d0d02a62d38539024618042e080a895d311b457448218d6a2082099caf5026532ee2368cfa899f3194267481b8b1a206a647c445017216f419b4bef83ce077c2d181c697c700bc5f74b9d8b3616fc1288b8094f711bc23984d089f313e42ad49d580d602224b6c02b068120d604781c6904f102c1e88ba51985208616a8ad68fb32ad421847cf89ce05da3dac23b0a2517262e48251049a209a2e4c83504a6208206bc4bb14c5018603080d70b69139665d86da81af)))) (q (q (ReplayFast.packedGroup 6 0x29f438e413183ea095c09181310376077a166c32918710ace1dd844906520e84299841081c7038c397425b88922dd2071c0690c0a038c6178407172e1a5c559871f17d61c7212ac44906520e8429984fd0a0a13fc3f041e380b22cba071cc3d00d31cb4034844f0c161b3c21b84070736115c34b8b270e5e166c5df8b59047e1c7c11b87ed0e0e310c317407780ee2d2205bc0db016b10b41a8406980d21cb204fc6690d5901a62038b970d3219dc34b867d00d20e6c12a809f0e4a1a4c29a409f880e01a42e2825b172e1a6c35286970cfa1a6433b8255016e030411b8c4f0896027c1dd80b50862101c38e81e30f9615f42c88ae109361264246870714da002457c8160813f101c5cb86970cfa1a6433b825507361a7435e809f0b8a1c5428c80e284ab0e6c21b85c50182112c2c3858d0e520eec218831d03c61c943b4853483c70c745a083290e461c9c039837e837b186c34840e38aae14d204fc39b080e2e5c34e86bd0d361a9434c8b130d2e2acc21b80c1046e027c39c80a50b3a16bc25d8b6f0eae1c4c27b85570ba6146420d839d01c601cc3b240b783d60a742d985990bf502d662781bd0b8a1c542d380c1044a0eec556819d03ce0fb405786df193d027e2038b970d322a5c21b8c1f16d901a604f80690e3e101c1bd84570d2e2acc5f58265089e078c227840706f6115c34c869715662c4c05b8beb0172039c11f80b50e4a323c5dd822b0e3a1ca42a38d0900ee01ec36f882283c701bc05a40b784fe037c05b40b58e3a169c6734069813e02d403440b784661d8205ac0b9080e1c9c3ef872480d309fc22780df00d208cc4184069880e0e6c22b8699162619dc34b867d1566177413f84370e861d1427a87df063e078c2208be9083602dc05a833f059e0b3428e85d300d216242c58002813f027c38f421189ee156a0f1c073086e101c1cd84570d361a9434c8b130d2e19f41f083e3014a0d6c1af8419082e0c94290899d03c609542c4858b0d4e195a04fc09f0e5904ae2858197093a0d4204fc4070736115c34b8ab317d61c740958547073a0ca405c8265080e0e6c22b869b0ce21a5c55985a70bfe0a7404f80e300de0dd40d982c90246084204fc39b013e0f8419082118f62101c39182ef009a1c1a095c44f02560b7c1d987270976101c1cd84570d3619c434b867d00e60b2c1bf82eb063a30a2095c4070736115c34b8ab317d602e434d86a50d322c4c33e812b0e6e1ccc03984370b7a038c1f083e306be078c2c3858d16821ce20f1cb650b5d04ae05c84070736115c34b8ab30256038c0dac0730e4d04ae391872704ca169c04f83e10172101c1cd84570d2e19f432980df00e626741ad835f082e0c7428c8d090bfe0a7414d832103ce078c095812d036a0acc213851908961fbc17c8210856701fc0078a82842306c40b18211045e1fd43d48b450566142c1a847f5897a24623f7c91713f2066c10389c8873b0ca41ce8c028fdb097461947eb889214cc3f047df870a10d42288697156619f43ef4411930a10423f0c479153e2d4a3efc31f00e62fb230ec3ab0c391f7667d834c8f9b032459180108f9712f457847c184d22c723c9c12302b11c562d38bf48cb3018438a46458cb219123aac2430f811d1e1e78ba507a11c6e03087ca8e2f190c0cb46e78b362e02372c24304961fda371c02b022507c60f887068db7092c3c946cf95161c72364c28112811b0665989608d7300ac67a468f892a124c59d468d892a143a239c4730a1d052e5d68b0f02951a1e21680d88cff010c571464f8806311a2eac40916c5139627285d4836f2fec1a6409788761634598408b836e022c327861b012e025401084328cf717142e64675875a118a335c0b91751192e1188288821b122408646338a320cf215ec073048632f2018c2bd006118ae15c80318d962d5401840e58c66039226bcb351a110c8609185a704ee079a0dcc62b037218b43748b3918a906e60dc862a829710ec0a541b98c5a1b8c5898a970496166c19081b904fe1c9426b8729087616340a58afd1662024c1158c210e3d18ae190872e8c4b2e3c5e144d78a2e14ac1d6860c87b70fbc218435d84e2313a190c3db0642192c1ae866b0e390d763f987db080e2e5c26b869704562acc53b80b301b10c861ed81b90c4a192c33a83210b2619ec2c68ceb0fe20d74315467b970e25d44b288510c0617cc330867b088a1fd43f587ef0fb612ec20482cb0b3a07b4052868e86432e1c28b8377073e0c8433dc0b9045a19ac31387de86431fac3f783210fb519d63f687dd0cd707b43154661873e33145d1464b87b6189413b89428c4f01cc65e462584861c7a2dac39f08c50f6e1ed827112850f6e123871d0b6a091c38e8625047e169c60285191a1a151c39684bb0e4e0e041ed462583721c945c387228c47313441086de8c4314241a7461d96820ac42c8848d0621173629c8d0887cb302c32d43db859601cc191c5590c3a0d7a190c0730812167412380a507ca03a2136c38707321d52106c6af0e5d06e621e8061080e114c34b86991566194c58981b904da1c7a0dcc0b9048608b42de8cb916222fac5988c7d041a083c1908323014216240dc864b02c909b621e826d00c2101c2298697164e18b4397426d84da08ac630426d887a1734030840708a61a6433b85c5089609b41dd84d70b6a) (ReplayFast.packedGroup 6 0x23aa0c2c18d030a270a477c8f5139a06044fe401b85d2006a46ec3bb0861192622483ef06ce10c226fc72504330184378411f8946047a0b2c4df00b62a443248164842f086410b48c58b462b6a3e9c8c511dd19ee0638c16815319ec054466f804619ba3b4c43d0ed11b1608087d28c37102c30d452d831e1b12242c32f0a590c3e0ab830e804312140104369884a0da2264c02711b9019603284c8815309dc05444f9872613e23e0c5a90f811a860f88720880b092c202466f891219bc35045438a8628aa49dc9b3131e04ec5094939927229fc4d78939927222540a089ea927304fc09e889c8c6324e43188989027e264249cc977135e05144da4631827618c208ac44d08620fcc07a40c5800e017c0624113822a044c237800702ed1da61be87688fbf25344a5854d129118762388b8a8bd329e41fd8b4286b709ec2a3807d06b61f7c2f4861c8b6f16dc1774925828a2202487c58d121d24666618c6f19590c860f58320921f175c5898b828217258408589548ba732ac2e9401f82aa007a228c42708420ff2044c08908a120de12188368a03141c280490395922cf246ec15119e91f4e11d8ce485830b0406a465f8b7e2ef45948c2a83e716740f68b570cbe07ca1acc2cb0702148c1ac8bc48c6304dc4f540e7870e039a170cb270cfa148c1c382e081cf092c291863100e6039a3e8c7d111ba103c5c387d30a96144c231837709ea33522f1caff0bc523765ec87d691b309e462f48d796aa31b220ccab90831234e4f4898f026e26ca467c36b01f5233621480d8858300b4160426381fa098c5a643e588ea134a141c3e505052326080852a8043008456c48c382f213aa31ac4f30c691d563aa8772917322e446688c90306233a31bc637152122e645c893d0302258a45cc18d030a24e2455c96f0b5a257a375cae70a291a0616f80528c6b232c4a5818512690ee6201858d0772197c68046318c6a1bac318868100e62f9a428cbc301a920c60178c10904f1a142178bd290432ebc1fe47c784961f1a3b4c31f0ed10d6e646835a903f01bc2a380e2900b1a1c1a847f5818e171413982248fdf000c03047ed89161432045c44901151f7e13d807d0c0210ac217837507f203ea3e5c43b0b1a2d823e3c5bb04622bfc5de47b7956a139c57281768f6308b43be47a9877a071a3c6c0bb0d091d863fc80610efd1d0e2f981ae8c3f232c040887c80db187c0364715830a25fa239c46d08e51b762c78bb085bb0bec01e82dc8db716343c2433389d20d8c19945df8046303a296c52d1805047e00b811f0c6e04221efc523070e16ec3e386b70cfa2c9c57d83df0bbd0b3e16786dc8d9f182462846c984c603f414f46c180fa0cca348c407176d1a3654c847881c70e7c071468b81fe2c7a33bc0ff08c919a613c8650834f069c5bb4657800606e2328c0ad07b9164613a85908c57023404e461d984a180230dc6cb104d18563608cb30d92255a2f3c25902ed082e0858961040a082c49c410b840a082449d4035806a042a2f2c00b000e01422e9c8d711ba06340c188d2861f0c3c02b45b3891e134a2d7c23b184d16563048c5c8b2302b403e8557817603ea299c139136d149645c82e714ad14862e2860a8a3b32ec57640899846022227ec7b10f6e12fc40244dd9442154450d441d8c72042a20dc41d0835127e64e817689331034315444589de05da220c6070a55007e0138ad08033007c00c88c30042236200cc019003a2492219c0bb01ed107620e88f5030e22aa20ec189031623aa20dc99311aa0634455441995ea303220bc435072211521f0cb9f0ec504c61dd813086c32c340fd40e781d2039c1f083e30832106c1b08b5d0bcd1046080846487bb03fc53943db84922bfc59243b984822daa1dbc58d16110e8601f8c7087130e240fd43978db61e321b4c42d06d10e2e5588c3686ff32545a8437b887a32d21afc68d06990d6e5f085fe867f15c41a4856a85770aec6034327872e25f2192c50902d208e40c9431d83262b3c0c842f9811e33e2177c5bb0bb10b862f283df197d0b3e59c8b9685932ee436f42b3865233ca145c43708a90a0652082e7148d08ce1f681e883e707b4123828a837b0cb403341bb8302274a098c3bd0b29038e194837081c30e6c22b40a381820e2a050c5bd086e2e5c04aca930bb1022e19483db06e901a61408a028007037c2278103089e037c13f80690a9608cc39280e30006004e2cd84070e3e09445ac400380d2038c0dd82c9000602841ee820301c629f42cd8407088a10dc5cb85bb16b21a5c0708b27083a177c26e8407172e1a6c3528699152e2ce421b872916da10cc2c6808b004216bc1dc8095093e11f40de40038142028c1ee8a7d0b36101c2228437172e16ec5ac869701c210742cd85bb080e2e5c34b8b270bbe1a6c33886a50d322c4c21b82370182146415984dd0b76166c3938525064e07cc2c385890b162d04001872300262df4098870683e70acc393827f0b6616bc2e984b709e615b41d5872316fa07cc38386510262004c30a42c980d2038c0dd8257046e1114164859b080e2e5c2dd8697164e177c28c8407172e1a6c352869916261a5c21b8729076e10cc2c6868b0ba616bc17084f3096e1c8c1d5856c8593101c0608b970d2e2acc33e82b301821c9c1c28a8708821c8c1648b41081a18742388cda8377)) (q (ReplayFast.packedGroup 6 0x14c0b08039099d076e0ed82148c4f018439241db84760a6c0ed86270f6a196439646858e0a01843b146598d8e252a319c6590ddd189e11d86070536076c5c3822b0422102c2da872d0e461cbc2ac872684232e1c396872904220e6439142118e461cbc38984bb042117a6250861e842b085439045b7885219fa25fc77516021ef2202c405105e2092108c4f7087616dc10844138f3e09444154405880a1e543c7428f88760a3a072c4f70c960394209869e87b71d8c1ed8b4f0e69085613f81db0456183410a84bf08be03fc06985e90de203a6074871f0172090c3138cbd103e1c9a074c27f0c1a08e40748727070e18cc3918af70b261ca42c68a188c6701cc1c384bb03e60b2c19186330e3917a607f86f10fde1c9225fc27f03b6297c05d860d0d0a12fa2f1c339127d08560ed872c83af085442d40e98182111c1cf81d681c713d439f40718b761e243eb824b0512178c32d865d0a322acc5938b13175601c41f1880d01d201bc03980e3102908f60bc823c83af0ca45c6834d121e11cc1af84950d1a13841f78ba283ab075c0ea43698176171413985e9022a0da421942bd81720af2328c32d0c41076e0ed86090e41175643e894505ce25220edc1db0c061cba0edca5314b22f64304822b149a0eb41d3856908b2076c58f84bf867207ec49f44098b361c9439485d50e45076e2238a77077610240f586a10672057c0ed865088131c9421e8a770b76166c38f8723048a10243738afd097e161c5a78707167607ec3684a778e4a1ca4664871e949b145c526823f14e71f2c39446f58dea09143e586fe94cb10f44044a5f83721bc252cc0ff14a7180c115872f0de222fe12587d89077245c04388be850b1e8c030883a812f08fc3b6858d012e0a143a6826b0e79293607f83dd07da118a523c0ff174e118a3e4c23f0f951c4638887c88ad70fac2b5498b8c560ff2048c0910385241e48388ea922b009c08c4833891620ca483c915010627e2480c00b188923be44b88eb010e27e2419cb3f106520f62bc8ce8906f262c44b814713f5139626d84e49067320c2fc482d949a021c48043b585be0ed2361c0390d8520a64148a5305d222ca414c2e305ca22da410c1a10a7d148e29188ea8f4f2e3456246ad889a2082079cbaf01e51aae5d780fa839308742c181c883cb1ad40f2463f933a0fa45e64639805e0d42260c05f094301fc23f8acc85ff2f8c17f8bca88ff00fc03f42ad81e2040a04fc48900460ab404f84c085870b7c161411d894623bc5484109953e1112036c2ff1589000623f84a109821aac356863f0c7204740008108803b007403682ac868305e41a0479782f2144a3a9c18b120d14962928a5e8e9f02ec1ad470b8e9e013438546ed8df20134376473f887a0bba384c73f0dee1c241228a468e131c243cb473f8e7e092c523473f8ea6094439f479b8f3620b441b883c8f4320a441d824310651e6e3d087a7048a1e6a416c24b04a220b2414c24b04a220a2528c75f00c21c02487c47115851ade27785ca8c8b166c2dd890e82e32a7c0b8455987320d62293c4d30ad9148e44b808112291396251811d0c8a149a1acc4bb06b10d2e093852e850b07b41428d00851f163425d8399051e0a9c1a584f309c90d6629185590d6e19f4593835882e305c41124711809a1c42384c04d0e110cce2128332921b002c60c4485874a12121b4c41f06d11bae24986ea8c3f187c4864a418b522902094c12903bd291e3a682430e0929061fb85a317912756065832d0fc1133e4b484ce939b13ac48c49cb8b422cca2e1c27b0a7d0de65698cac863f0c7c1bc453f8b8614fa4e1caa70192096a1bcc379176926ee063826f17f126e65958b348d1b2a7c346450f9592143a4dac53b133b0e7c5d14991818e09bc62c48d98c062d1a467c50b1375030e06181c48ccb169c13c86648bff184c2ff4827962a2e5a34ac695085e1a12310c3ad0c410dae58583eb08c103e613c80ad0b4e112c1d488cf0d0a209c07c8429085e0dac34a845907f9233e13c80ad0b4e0ea422f845b0d2a236421788cf08a124e6215842d044523ce2a889fa91c710ac1a648618a0605b40c9476994f20fec5e8446781fe119a20cca1105ce22820eec769170a01c20edc1db03ba106242dc06508611b3e08086ce8f4b18c449c8027159d1e6609d89b88b5715e42d543e588e20f923c8c3e907d612d20ddca03037623ea2e4c9cb11e606044fd424f8b921e443cc824f0f4900d6244803490932184424818110b523562d188d50021235e0df81e891ab06fc2c2471588ea16a4669417f91ae2cea0bec17d02fe062c38a417f91aa05fc471498598ca134a4bfc46d178125f6060822492a714ac04e4937843e2b7c112420b805620d423881188217042c1058953040e24da2fbc42b0bee0dd2240c9eb02862642235c48108d505f64c989cd02fa23d23eccaff1759084e10987d892e302b413a8bf88dc332b43708d168cf709cc33d41d583aa0ff24b7cc7f0a910c261ff8c9f0611170e2e085c3166a324a4a9c20b12a51a3e3028c868ad71a3c2b58969891e123459d49658816327a1afc35f0a251ea61df87a892c70e7c5c64961833e18024aec1cb03fd256e01580da92af054c56844c188fe04ec25084c092ab0b7c02b493d8852036a3eac58d0fa923be3228528830b23bc0c288e30306) (q (ReplayFast.packedGroup 6 0x2acc5f58c490fcd0c7611a871e85e704d40fe42bd8a121c5c40242618476309c13042a984be07f2149c09903ea190c67a801104162cec05783eb04ba19e2130c6f10552040411a8261088214ac149871f0e5e09444a1426185522c3411a871f0e5a07d43838101047607ac25e8729080603645ce842f04c21cba154c72b0de207ac11a8b0d03ea1c7c21b82bd0476000c4ed87070e5a0bcc25e862f0e5e0aa42cc844b0c3a13542068623193d0af658681f503d61cac39687070e5212f42c682bd14e90bfe4ef8a3085e716fc39686f1097a094437383d916f10bbe216834c85c32284299899684230d240cb40cb8196003c10842cf8e361dda11ac23502d20164160c0a3063a00ac0c842bd960a0f5a15dc59b0b761634668864e8553252414e8a2085370c943af429789c21522147cce314e21f6a144c77d0ef62d6c3c5421384b2084a136c4510c0108a62a68a16842b0fac2d08c9e842708d4150421182de24da0f9cbc7182a147c28d858b0b121a9a09dc18711c102261c88088812b10dc04a4001827600020f6c053146d078619c872083bb0bfc56241db80a629120ebc1350f49047e09c811e837331cc3e7841a81f324ac50783c3144903d621b882681cf10dc1678c90811310d4035808881cb30ec067cb2d1a21025604a8c3a812f181429c8265186215ac29f407189961a3a029c09701ce014c0728071088e0eec5e5852b081603fc06780d3193e0f3c23b85a10b8217e42fd843106c60ccc47c800b000e1d1c1798aa904ee02c2074c44f09bd039e02980e500e2113c07381fb01d21c8439283390b26018436d8a4a81d3014c03880e501ce03fc1b4872106721c7438f83b90e51039e22784df01fe1a52061cb770185039607280531192039c074876c81cf039c0728053089e08ac0748411047601841f680f50daa2c9c5d6823f07ba1e1207ac43d0b760bbc2eb84fb0fa903a607280530b26163414b40e780e2039402981010b26321440440e58e4203940388053089e039c40780610e0a19dc07f80bb0816103c16083e112cd039e0388053089e039c33b84de81cf102c53b40e581ca014c038844f01ce0184074852b01fe1dfa074c44f0ec2293c2c980ff12e9039e03887f881cb08e4072807100a608ac073854b0a261cbc22787d9049603a427a897301fe137a074c3db0df5039e396844f0e4a018439383a708ce1bc2072c23900e2014c397844f01ca19dc345840b081e0ce420440e58b7618cc3e381dd0df501c603880978202014c4a840718e42014c5448071012e039c072872304da08ac07480f50e4e07cc25d82cb00e60c8c28c82bd1a061cc207ac0e70de103a6029868903c2164c19c81fb14961b6c0f98cea81cf014c33b80ff01760fb4288409780e2014c544822b012e039c074839901ea03e4029839f143503e645f876681eb1bf41cf832917960a3c37f40e98eb622fc37c40e7870e014c54480e901ce0d6438240e781ce1cba074c75b01ce1be204bc07100a608ac233867701fe02ec1cf83ed07fe102c07a823f012e1d9c3e58764812f08ac11f8289047e196c32e82e11626025a038c07103721cb4115805301d2039454480f903ae0eb414d87450172090c36b82a90e6d075e3ac87410172090c36b82a90e6506e6029807103c206e41d6836a81f3014c54486f90e061bf41d6838317962ecc37f40e988ce19dc07f80f90ed20eb420587e50e961dac2ce81ed03b501c61158053045201c41cf8bcb01d21dc4109876a80e3014c038852b0816075c06983cf0576345a038c229045601c43b382130ec901c61158053042a0844038829b075a1dc43cd87cb0ed501c610882290456014c10a823900e20eb414d40718ee201c438c429b8706014c50d42298456014c378821588ce19dc07f80bb075a0fb420580f50ee21f243b5421180a62a24115875b0eb20eb45e584670eae084c37c41e180a614ac0eb80d30b8e25920edc58d0876193c0f08c9083af014c2238bcb0a56102c06780d311ba0d0c1e740e580a603920dcc6890b2620640fd8339149505f62158b3281e70e5c20240e980a62f341f489b481cb151c31f405380a605f439040d588762992029c44f01ca137c07980e500a6035411586f10372117c06980e881e7035439640e581fe014c3c6817d03f61e342f140d58c06014e029872e80e3092c2dd864b0cb62c9c2f083e301ca01c2029c0f314be035407981db089e08ac22e80d303ae1b2c68b8c9f0af20a640298af709bd075e539824b0de903562ee817d03b6111c060860d04222f6442880d50776102c28b8675074e15840eb886681ab076c060821102fa17743068bd90c4a0352108c17d0bba183411c80f303b61174069821507761b2c68b83cf193e2b9c2e3857d0af20a640298af7060e084437580c1088e19cc0eb88f9045209a40584299807200f4554421584561bc4394821384961f2a079c5dd01fe05f40ed80f317b21832079c0bb10a22404002803701e5084657b84471986186c17b8ad682fb2f940be86070e5d05f611d82370c12181c14c829b03b608ac1088213170e331c3da817d10120f7c4084213888e191439442118782164c26782110a2505f622383bb0816145c4e6821505be0c043e88cad15ce15ec109817c8c8b102c4e68214899f100c21d858d0c8a12ec3e884f71449085636583bb00ae) (ReplayFast.packedGroup 6 0x1c437880fd0026099c0628407012608ac31a80a080e3034c00180b9080e004c049822b0b7a30ec050869709e613dc31a86530e5a058c302820f047e03a42fe80710225004e04a86f1041a025400987f6812b034c07e825f012608ac2038c5301c21fdc2dd8b59012a08fc28a40e181a6024c070826306390386069825f080e024c21b865f0d520944675829a81a702d43f480d30de202d411585bd076e146c3fe40d381be0a3a05ac0b501a61c7c072823881a708f411580b5080e03843968b6701ce163407a8728816b0b2c39780b50e3e091434840b5847a0b2c39781f104fe07840f5822b163e034c05a85db0b0e16341e88728859708f413f81e1015a0c840f8423d8cae1bc207ac0f5169a09ec39740f58e5e034c13180bb00a608ac132827b06b614e410a823d0c0216e42e08309193e03d41f6840d0b0e03ec1e9806f054e10dc30085b904562e5c34c8b130bb21a6c33886970cfa03d42a585890e4e1c8c1c2859705960c7c17584db097211aa28dc2630e41145606286348803100439440b5880e02d2147c6f10e42000c52f401380261c84348824b0de1004e378823700250a262ee8407086e30ec144828f0d2d041e00b81068a27245c04088f08a23125c575433993ea0ce4502450f892e140a285c55b1302115a284c1a10d55141e248856c86c712d423c406782d6019a0bcc17906c50c6e0bc831a8a0705e456a42a382f20a8a0dcc179037103ae0bc80ea8193032438942c185821c4a108c2110e25024e049871288e705e423945018ca21c4a27dc179121d04260bc810889d7233c38944df82f2143a26ec9910e25133e3108712897b2184389449f82f2246224cc1790f6d119e0bc8b3c86bf05e41af444582f21f3a089c1790225110e0bc890288831404389443b82f21b8a21ac1790db910ce0bc85e688231e74389440982f21112202ccdd0e25100e0bc8bb0864b0c9438940a381461c4a095c12b0e250ffe0bc896c87c705e448943e182f232821efcc570e250f6e5d0871287b3322438943d782f214c21e7c17918dd0f360bc83cc878705e453743c182f22ada1dcc17915690e5e2818712821f043c389411b82f2046a0c7c18f0e2505b60b6871282d705ac389411782f2045a1c8c5090e250df60bc851482ef05e40bb4197832e1c4a1b5c50b0e250446088871286d3141c389419183221c4a0b7c16f0e250d8e24f81ac866f0cdc38943598462280a134c2690f9a09a4676433d8c0617f219cc183138903e607c8928836b27440da892881f303e40c687d2836b06d43e942538f0e207412987e2866708bc38f43238b260f2c164431d880e206c14d87f6828720a445a41378312050c45681371125050e0a181391379051618e81450f310c764bd813f13310c6e08982a282d305a438942518fb61f9c12882630ef50bce56e83d2822b04544d288df031a26b208ac1150ea6298208ac18902290b3e03180d8822b061c48540c5846e024c05d8433018a0452155c2bd05560df41c28842857b0e1c1c9839b107d0aae422839110810aa61f583f7062e0d2418c4115956a067c222811481c31afc07042a593ba1c4a151c531030908e611c8712853708bc0734293817603fc0c9428d8302232a0c9c05301b106160c281930e2509ce21683a9069906560ca85d30e2509961398237169a16c40698214847708b4146423583f6057a114c40711c9088e2a6854f14c5088626e8a288427084c5098a1d0a9e287a109c2130aa615445114213845228520dac181124e0f0c4e3418b86560d3a0bfc18d144d052e0c089c481d713ac0bf40e9926225cc0c588d0816b16ec07a40a58012023c0f24093816a0294049823b0202333a052c72b014a000c049825f0de10296049823b0469024e2d78213014a113c04986f300c21cd2049c213014a040405a86c50fca08ec06e809301d2110c075809b0e7103ae11d810101b202f45c380b50d8a1f944ed873300221564553873681d3084c05282230e7902962d7821301d2084c1118101016a08ec06e872f01260364059829f047e2fc40a586e9160e088420585b50de202940da80ea8443088437f4223820208ec30380b50549084e2d782650e76088c13287010ede01842cf87490536084a132c265044608ec05a86f30e7a000c66f869084cb1bc454582238e5608ec05a826503820a7a0f7c72b0383000c378417183de1c72065c08d07f903260658a9f0192004411181c102e10a4614883f905b20c6a148c68306ea10b435542138c1602d410941a7834e1992130c057145e18f424c41a7834e0cf211ac0b5199d082e2e280c9044907d64f1820913a502d602c82a904162c340fa877304c22c3411d80b502020cca05ac23504162c340fa826105260a4411d82cf0f7e02d415e429383ea08ec151810105e60b3c0018772852310dc3d686af0f71082e155831d04c20ce414881010416000c5284291820204d405a820b86461e1a05ac23b0a12065c148829d020208d400181fd0c860d4405a832d01b61ae4015820b0526280c5048c77040a28d219cc26105560a7409a8d0703f90bce148829d047614240cb85fd09221a3a155c31d026a098411d8235057a0aac17986270f0e0cce3048bfc85570aac15183238de2083621b820c855710dc2de8407064631243c5859b0ef61e0463a82aa864710dc3578c3b0d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x236436783350a96141427f856318e620dc42f890700be066c0cf81b9000211fc074809f105a1c2c388824b0dd903a60298447068e2b4c3f0821d0f821a840fd89e481cf243407a80da81cb0f041eb835281ab087435b409f916622dc4478143013e2212069c037188102e60878196802f031444d80d310f1000600b83a70a760004625860906e20cc4278842d08560dcc16b82d907ee014c05c81fb17360e8c0e6817702ce16142c986df01b502e60298001151e0e9c29d837305b20dc421680d5002e291c6258609066213c416b83f707f214dc05c83b9074607840628894817305a40b380b9018b031441d40d59786036a05cc0b90f2632a408781bf002102e6079827d03c2229200bc0170e0d02ce02988a303da021448e40178a760e9c0008a47189618241b982d707de0fe41f482cd151e14dc223844f026a015c00b80b3096e2614073896904021a1409a86a113e21b6c30c8a4e816704d405c8201026a02ca05cc163031e149a00bc001151e0e9c29d813500ae312c304837109e210b41b982d705b20fbc1fc83e9059a014c22383b9002e134c590837d026607fc05c895b022d02e64438145017204dc0a0814912f102e609b8887110604fc43f4017874e14ec000837107722a3c09a8057189618241b982d907de0fe41f48053088e058c00b888b033204cc49c81cf01671a84035c0b91129005e1d3853b02c6014c0724001874e066c03580170166000409a820111a502ce0808594800314ec0358001016601ec074811b002e0e9c44d807d0336017c02980d5098a132c0ac8109023a19241b683b9164207ea08ec05301eb03040dc40d5874e28040bb80c101aa2e8c07a825481ab0354387411b80a62c64072c5630835035622780610dd902ce00b83a70a760004035807d033601ec02f844f0ada30fc49d84e7088a030406a80b302ba2aac44d86ed00c21c3a00bc3a70a760004035819b00f6017c02980170ada30fc27384450c12030406a815d11162aac059837d092a03943868231105103963e1838d0f8902ce19485050fd5005e08d853b000202cc072853b00f601ac00080e906aa014c08e8017113e062444b411d93fe062451140178272005c2a58a91023a1904234841c823714ec03d806b000203a405983550a9622044ca80330946265c30485631326136c294811d0d6604d409e86171312257409040e980be014c0dc841b0182158c06d82b7178503962738563091618fc1be40b3800201ac0cd80b281ab139c06a8bd5092a0e741be40d581820e9c02980db03262f0c22e86cc8167014c4bb813b1361006e4658941030e24ba000c16900fa00040cf80930a6e03cc0f081fb13cd000600d816d0a760e9c08d81670b4614ec00d811b074e05b40b38471033e05a4035807d033614dc07483f905a20d9c0f481e701ca15f40f584cf0dc20afc029819709e60d9c267809300de0e9c29b844f0a9619240e880b30002077c50381f1050a104c06a82ba83e31b943d841df8c4e1b6a000c09300a6113c00086db149e0a0c03087a0800329744d18a5b14aa00044df40e9833e066c03581d101d1075e02f8c410d6a235a0e8c3a700a6065c2b18461157e0c3c0bcc8fb143605d604388a081d314ec1d3836d0856006c08d816d02ce067c035819b00f6017c61f815d02b605d407481e90b0a1ad4365859282eb0ef40298447037e074462083fd004a117406e411b85ae046a0b3c44108f2132c2b6411b898a2f5a00dc169012601ac03e819b033e01ec02f853b074e006c0b383691482046c22082d7096a158c2308201157d046e1d383691482024c08d83f916e5046e049853b074e0e4429b80530a960db421680db0c7a1b7c21c8d1507ca30fc10086a102361c244f5889b1106229c446800185c600020b3c053032d03d616b85b28037024c0b4853700fa03cc035819b033e01ec29d83a70a9607e407a856d03ae0e441b4816700ae1a844cd88fd114a28f451d801b147d059e5558261186903d602981970126158c15b83a703f21a8402b817480d701f40cd819f00be14ec1d3853700a6058c07a80f90ade15b4304816706da10b4035895b15a101ae29d83a70a6e01ec0cf819b00fa058c07a805f01f215bc2b6860900d605b40878153098a0554620847902f206fc0ef417981e607840bac8fd114a021c51d4167888e0fa41fc83ef05a226140a9815507ee0fe40f380f303c2046e4ac88fd010e2292035c3a70a76017c07a80f90ade18242b6819b033e05e41f0848500be03e43d3849f0b1e017c07c896300d60f8a07cc445031d03d61d3853b02c6017c0b4817501ea0df40b4853b074e15b41f0856f0c12017c07a817502c6067c029816712722f7408d806b80a600ac017883101f2345440488ef00d623c41c682311071059e1d380c10fd5058e24b85068237046c1a0850681eb2e8c4b1832907de0b5c24b834d021200bc4e140e987d608ca073c48d13090246056809081cb160c2e5405585be0152070cb450c01037e50882e31435034e0418874818b021428940b98902051c4c440b58b0220d204ac64702cd01c62d381e88027004c029872a802702d40388013100208ac2dd8b09149e025428d86f0802702d4038801300a6025437880c706b61fec1c2828b0d361a9413285b115e61ff42cc81e10c9d025606f828f00e308dc009c71f01a6) (ReplayFast.packedGroup 6 0x56442a80db04b61b4c6348b8f013a01fc0128016812f07ac0498013077601bc0f6809707a62cec047809b07ce0fac1f680d9053a07c424c8269038a024c0fcc00309f507c654180d4812f024c0f684e702420eec009834706922154218821d0b06025c1af41ed885e108c214821b093107ae00980e683d305ac36f41e787de0ef41b141e3834614220efc5630a590746060868c839f2cfc30041cd8556251a0e0c0030e5906ee0018612836f15b4109872c834f0fac07541978b5212d41fc8714832320842fc4189833e068c2ff41878d6a07a20bfc4e30b9504ce09988f082ef11bc0bb417d904625f20b8c0771931059e05d897081a309c406840fb8492091c3bc40c381f6030c048416393122c0c4d74159908e217c0c38852829310a43618a9a828b004c49e4143908e217c0c68868828310a409b813f87760efc67c413d8026036209dc859108e060442f40978776024c24c80970d6d028611780a0826727e40c3898e8243024c08ec0030f2d044e09784b482130524492409f813e2502081c381072a204a074c4e715d5039601580dc819f0304290843080d3037406c80251535014e24b802b022d011e44f818d10e9000e0298b5f008e01a400180530126027e146893480d3033c009800300d2087c04f897d0b8e0e2a067c0530006024c00981bb052a2502034c0cf0026000c02980930376014c049806907fe0394009829501b9039603480530126004c06783d70682016401382a10ace0ccc47740cf800601be00980f480d3033c001806f013e014c0498013032a0ce41518059023a0a7c127828900d1033e00180530126004c06782951171033e02980030126022600981ba80f3004c00d400380a6024c00980030036011e03781ee800701bc0098053000601640f78093053e067c12c861f004e0b3c1f1400380a6024c0098003022610ec610400380a6027c00980e709ce011c08480030111011e029801301ce024c02f85e5002e148c2b388e68007027c03780790e0e014c00981fd053e033c318804703360674072856706e61cac04f800302e20d5c3c140e580de027c02980930026231c0e08252819f014c037809f0126004c25b8563118e094c2038c53187605c45b440a9940605fc47d406f80de014a04fc05304be014c5af872b0de2014c009825d013e000c14f409f80a6016437880930026000c04f408983fa0a8203cc053002618141b0843e80e3004c630405380a61c82037c25f00260d84364406980061e2a029c0a9089e01c413f860f00a6040c4a84053824209fc054844f00e2004c029860f04ea01a4504405382421644038872f01520484009806f00a601e4044841680f3004c090806f00a602a420380bb172601e407480898d2e2c9c660871e80a709d419b816900a60392037c0a9080e048405d8b9300f201bc04480cf01d30c9c53a845706ee0e14403881101d2200a090c071015209fc22781e106c2183c4f940e582d20b02054c0e50e55027e06e843b003501c6038872b013e01c60548361047a004c542827f015208f41008279015a02ec00985cd0246170409980708153048438f80a9047e08f409d80ad0aae19942038013045a0284279819b030904ee13f8407172e1a8c331812103c208ec38f4139817604de00980da81530484054822d0e3d02a62038b970d46198c143827f03c202a43504133906a036a090c44f04fe004c11e867b0242069c2d885a114da0852090c23d086e113c13f840108a616c4351866300261fd413f85a703c234440b440a5801e029208ec01303c5046e04983de81ab160c06a410d80460432084c433012503d6639819081e715f423c40e78836065a04fc09f00c20a4c37840538b8e048c029852f088204440ca40e58526027c059c44f0431027e392800185260002029c47508da0d2a000c09f075a0ca402984cf069a00044618c72813f1bc404f80b30d9e1c82059c62d0f8e1ba41928b070e3e19ac393409f875a014c079809f0a022434118890700be039204fc0f301660eb404f80530ece03d4483807f1342010c0ed8c0901cd03d6118822d064a1d32079c0b30d9e2002074c2b105922bda073c3830eb503960c283ff18e502ce46c83eb075a180c5e58d0500a602cc07280e701d206dc0168823166503a61a3841a81cf0eb4301809f182614e42b788330ae103961d68d050c062f2c46c83eb0c5205f41a640b38722039c3148196813f0eb404f840f081602cc31480e501cf0e441a940b38d9e0804367805301ce03cc04f840f00ae102c07480b3033e03d2059c6a1046202ca07ac40f081603a4029861508ba0d62079c05318e6039a074c6a10b26015c527870b115d027e1d6809f07220d4c3218053013e039e1c88196813f0eb402980e50836027c33a8053075a039407380cd01fe1b3c07480570d42080444a82310e1503a60298b4718e6158c2ae84ff0a0a0eb4223839d01e60d1c07485e50c7a0bdc01d89a1037206cc3f0821707e212d2074cb470aba0e740298c730ac60eb4223831905520fbc2608016813f19d402983ad168e039407380cd01fe027c074850509fe15742b1839d18e6217c079834701ea06e402f890681eb111c3f082d3063218f401d82170bca26840d940f3862a0c4401e863c81d3014c20d409f80a60eb4072841b075a015c33a8053168e039407380cd01fe)) (q (ReplayFast.packedGroup 6 0x2272120c241049a0aa218bc1fd03810b9e0d382870dbd097e072825e8503080416d8281116109ce50582e7142509a6110872c84bb080c41a42398c3a0a7453d8238839b109c210842f09bd062618b8722823306240e680eb023209a40edc37703b507360e680ea831303ac0c481cd800605f411e845f050506263cb80eb0ace08f208cc3490aca159c08c415987561c8a08cc3ab04ba1c8a07ec5eb0539039e073815901f900ce01984e50bba07ea075c0e701ea021c07540538006014c15b820105b6257a08bc1eb09260c3a059c53d06e901ee2b3829c80ef187c03b83b10399015e59f818880a7064c08c81eb00a60374012807b00ae02cc08b830e80af0d24139805681672f6402b407b88c6103c02b40538326046403780bf052601ec059805300de187c03f81a30006198418740b3833e187a029c11903d6122c037819300a60b5c445825302560aac112809701661eca16bc19b0c3d01ee08c81eb000a01ec08bc493092a045a03dc19300a602f40028119085203042178293017e03744a9806f088e187c0cf894300f6068c0f584e706421284300840f05ae21f2190c3eb167e118c15685670a190c7e0b68177967e0a7a08cc0dd01ca1ae408c80e5093a045e65681f080a7030405f80dd03720394029811702ee061218ecb3f03f50566173815882bf145c0af431b87760de2187c1eb19fa01ba027c04f0e450b461688722843b13dc10e4309881e1c8a179c1a300dd0ab61c8829e8037006c156422b803608aa11cc01b047106ee00d81ba85d7006c3dd41898036062216dc01b0d41091600d824483c3006c0f042d780361c22167c01b0bfd0b3600d8ac08597006c65342c98036293a160c01b0ff10aee00d8750856f006c30942ab80361eba154c01b0ee9080600d82008547006c3fe42a180361c8214fc01b0c190a7600d86108537006c3d1429580361bda13ec01b04f908d600d8800808b006c01c804504690a3e2c988d4851b164c46a83888517230c0f542899236020c50d428782d6061210ec23104390a1618a87228507006c3098089041a14b4109427f865209e6601872281af0e6406b4275830a01bc138c4970a1909a600d86130479044e16d811284cf0e440f541f782d601ba0c6c15b033a01ba03ac07502d62a52080c01b0ffd025e00d81f68127063450a40638016001c63481a680b310b409b401b80c6024c04b801b0202016465881fb8006182a049c063012507b62a482208127084c04941818302273a031c1ed00c5004e00981fa84cb004c3ee40d9802603620c1c013030505f6009817c83e3004c0f842638026172209dc01302750986009884884bf004c5a840d180260342034c01300d102e600980b881cb004c072425d8026149212cc01309b9095e00989da8417004c105425580260d72129c0130d0d06e600981b88193004c064421180260842128c013120d092e00984bc82f7004c0bd410b8026042a124c013119908be0098804844f004c411412b802604aa112c0130c29046e009811a843f004c1ec420f80262f6a0dac01306fd069e0098aba82c3004c52b4159802627da0a1c013109d037600980dc8243004c11240fd802627ea07ac01313f103ce009894081d7004c47540e78026225a06dc013044d033e009821e8153004c4f240638026024c02c80c100c6050c054820f0492028406d8939158e108400180ce81b70f0c238843b005629b4047809d0bb603aa050c0131841018e009809307fe036a02cc0130126028407a806311860c6c02c801b01fa08f4124816102420ffc07381590fba03cc2b3824b09f6069c17981b5102d058607a821d09ee07020acc01301260ffc486844480c7004c0498063120903d611787f2814309440318093038213dc0508333043902860098093038213dc00188c30a5a0ffc27d82f319d210040da80a10fe1018e0098253041e024c03781eb088a139c0ac8855000e018c486800301ea31a422183cd02c1094e0098093063601bc0f5844509ce056442a8063121a000c07a8c6908860f3427e88da84a3004c049871f045e280a127c013059e11120a7c14f0781063600989f9031a23c20a1c0130285069e049851109c6143c1248601034e10d2125c6d9049d092614a801a818f004c063826f0449091e1968cf684732cd411c42458eaa12fa11ec013140506f605f81bc84770b6c1fe8045096908e659f85fe846f004c63540b7802602da119c5c1139508ae5a2860e843b004c4fe421b834606160098184842b000c268419580260652109c013120903d600983cf01ea139c00184028267004c09941e787e2079a107c29d003504560098114841b004c05441ff82a224520c8cb3f032107f65108a270a9a28a20fdc9f911e627fa059cb4f016507e64d989b708be24ca0f8cc6301b907b6080801a83bf068c1e241839392060c4fc414b9392060447840f9824a052a04fc013013d006e0498013013e004c049817d0036036606c8c61017e03e20bec94b12820634465415f97c62e1c314414b90ce057a079c9f5029623b2073c09303f2025c049834100120ffc00981c7038a095c0be80930682009c1eb81df1731025e009809701ea039c273849315d203ca04bc06f0126004c04b821d0812160c41a890c812f025c04981eb03da004c04780da812f024c0f581ed012e048400980d901fa) (q (ReplayFast.packedGroup 6 0xfcc05d844d000601bc0c2849715950196004811f0122019400480ad011a0fec1fc83f307da02ec22684310392030c11e83c513c6282401282050d5a1c7c0b780030f2e0832061c2930375024600480ad011a0fcc05d844d01ee0a4c11b80ed02ae2ebc01580250122030c1078471032e05a400180e90229055e12381c9037903de00483fb07f20fcc1f680f7046e03b411e8157078a278c5048025040a1ab40b9871e82af055c1b841c3892a2baa0cbc1eb002e159c15b40f7817605d407b80ff037505d6004811f81da08da06ac065192e0612067c22d0541002600483dd0375002605d8557019e001c004802b01aa047c0ba8003044205a20bac0cf005601ba08fc44d032e08f408f81750862071c23b86c0832f2a0411e817582061c7a0abc17505fd03560678025005600242ab80bb01aa01ba08fc71f0f52055a06ac44d03d6084c1b5823d034605a40cd853f0e3e040c35880d503861ea40e586d30252047a067c55703a61c7c0f88197019d07c60b4820d07fe084a0e9c23d141208144f18197811e2fda0bac207040a275a0abc86f040a21c20a1c36103c22a92094c17511f5040e504820513c5035e05d809901362fe2064c003015d03163618016815f07c41e482b103a6026c04c83bb02fa1cb406b82cb056e0a7c06482930b4a033405783990bd617142f68a8302060d54632812902a6055c1b0806f1136031402f86b4825304a40f08bdf0742050a081c3990476040c0cb81e106c212ec521410395ea04b405840d783e20f24230872d0562035c25484a51746040c50d40d783e20ac406b872c83e3074c59d8331195a000c39682b703b70e6450d411f94d6270445e8a69023e26a20e9c17d08ea2b720bec35302fa07aa0a1c14311fd05f60e984a502fa0ce4001872d08da230c0a08153021e05941628bff069e078409b841f065a0f2435a8c6483a707ac461817d021e05042368bff069e04f409b832d03a606dc25684af03b60f241628305034a06120edc4610d5a07ba0e9c1b70006151414f41a9830a06dc0d2c1a3002d0626184840b058905f61ae835282cb27b417289e8828722a4040891e80af05b402b410b82d21c7a083c07d0635019e1df84250852019c00840f383420652064c0dd0a2e027e01681f08107020c174407985a60c6202ec231057500ce1018118802b0b8c0298079002a027c0be8111021e00cc18a8001058617542b489508067027c1bc887d019201744a68015129624cc2a5803312a1027e00a816505c50056083805310fa0b8c4a881db0e5a042c02e894d019201e41bb861f013e06140be87df00be04440878153109a24cc4658a390946005426d80f3145a251419d84830286306c2e8857519d2253a0a1c37711d22ba40cf8c011676089416440f3888e198404288e90952129c35684a0813f14b404f837901e5042e171810b00ba050c0c4818507d6187c4a8829d033e0b3a0c4c05305c601740a1807902fa0444087818912a203242b4861f030a1e4411583eb12c207ea0c4c4590a5607c20a1c2e3028605962b3895082870b8c083810b88b22542083c2b712a103ce49a893302ca232a02ec0c900f2014c171861f01e6125c2af8503021e063c4a881a912860694053805d06120ada02ec1a90abe140c270836500ba087c0838b7f0a9212bc0c440a78abe125c1a4898c80bb042c38f805d0286081c425405d86ca074c02e800f014d01763d4855f038e00442c1805d0da626320e9c7a9001a010c01f81c303a62fba0d2c61f0abe125c28184e106ca0b7c223845904be0504190867e820f17ac2f7820b0b6e0482079c21b0c3d032630f805300f20b5c0cd8497013e043c07989350c3e01040d281270246250c064838280f3187c037819b0c3e01bc1bc81a3129a24cc497807910fa18dc1bc8106814f029c03f438d87da0fe4188438b86320a140ae833117c50e261cd880a870b0adc4b54383840e1c7a1c0c0030a590dfe184846286fb1b0c02a42d785ae06121bcc13500a5042e0858371819e1c7a18dc32906350dbe09b80dd06d302ec0f7433387221cb208cc33302310d9e27a81c086c7169c13b84d7024615f40c3435d8c8607aa1adc2d306210d66168837286af2ebc00882d517e5047e243811e83b307642c081c480eb0cb403a431b85a20dba0a4c423029102be223831a808b02bc02241f583ea08f216fc2df07650afe16f82be858b0b7c162435585be135218cc3190e450c46188872286270c4c39142b985721c8a1a5c3a50e450c06180872285630ac439142b5856a1c8a181c3030e450bee17d872285ef0bdc39142f585ea1c8a1a0c4cd0e450ce62638722866f130c39142fd85fa1c8a183c3070e450c36186872286170c2c3914305860a1c8a198c40d0e450b5616a872285a70b4c39141d78b46075a193c16901b50c962a582b6862b0ebc391408587521c8a041c08510ee020c43d4085810a021c46042e99242242404088ba85cb153c4f741e9884604da0e9c1d31a31052e0f481a681eb052c07a42e390fa251c04388ca84e70c5439182e505c609cc44d42e385c60ba444c42e5862a0b94391427d8e8609f2172ca13113a0b945064047808e04620c1c18314290aa6544872283cb05b403741bf8b46009c00781bf03fe0792126c23f18ce1b6412242218f2e0452084c29f044101ae03581090902) (ReplayFast.packedGroup 6 0x6cc05380d7005a0afc09c8391095223a2016c0a701ae00ec02081b3035a05ac0818141001607ac0f28143005a07a41e88137085a052c54d807f00620db4254847900062e520a5c3bb007e19fc6328b3f118a16aa016c3bb014e00b436f80cd058600fc02180c3015a0e441fe81771795050e0da8037002905061f4830302720f2408a80dc82730afc1628ba3000a01fa08ac40b03dd040e01d8041036605d409c40638b02040a020c03b014e002c0f2806303ee010408a80ff0776035c0148891058606dc19882f70a1a15c4149831d0d5904561dd80bb001607dc22680a7046e01bc09b80ef01e207ac00b86df07920d1c01e80ec80c700ec03180418016079407f80a701ae00a44c182c5058e06dc0f3830505ee0e44020844708c205dc0a483fd0c5604da020c1b70052035c0208177053a052422585ed15a5018e07f8029001607dc05380d703ca01bc0228169033e004438f811511220b0c03180af04a1045600581eb014e035c1c88115179604960bb8298822b002c0f58391014e045208dc0af0025045639682b1073207bc1c240ff801601bc053819f002d00ee00580a7010600ec05ac19900dd020e014806f0336005a01dc0b5014e002c037819b0106069c01d80168107002c037819b03d6029c06b81f701fe049c09286df00222a6c03382c5087201b40468347010602b417b8305023e0ff207fc00b00de066c0538ca5010503ee1568040816b08fc05a80bb00ca04da05ac0fb025a049c3d58241016a1c7a07dc23f014e035c00581e501c203ec0918c6701fb05a403740fb847e091454f82a481c32cfc07040d7892a123c0db40b58a6a02d2040c9111112020446f40c9817604f40048136818707bc09e40b581f60baa057c22d0555029e005821103d6125404fc003061d01de03281ee80db027c06e4049801607aa020c33f04d100be1c983888017010400580390aee00bc24e8be30586190c0a08003008a01240368077009e06d2036cbf703dd01264c68b95035e06c409281231536071408d8aca80830104005849d00722f8c0a080030091018e16a804f024a0e2a024c447172a2b2c0668964808300e45f1849d005e0b0c223800b0aee0cc43218141036a057c232804f0ace029c30f80410cfe06b42f8829e808b003404c81a68017018c01c8be3093a00bc16183310c860614057800b001a0b54064872d016a030c30f801700da117c0fe819d008a0122061c4470e5a00e45f1849d005e0b0c19881410cfe05b40bb81dd018502d6005800d016903261a08319062a02d61b7801503de00241ab40af830a00e45f1802f0295018e01c8be3093a00bc1618643009e0b9a01cc643005e127403180af01ba04dc05d80b5009e00f401c81ef058a2aa441e8d16816b02d40648349002d03260578137017603740f780b501ba04dc216834f018b117c1e240b5815e04dc05d81e901ba000c031849d005e05040f781890cfe02d4162883d07a102d604282a917fe0e5c0bb40af8006018c24e802f0c862e3c1e583c9056202bc0628349027a01c400a813503fe00dc0a48185016a032418f8464819308dc16f82b31372068418f824d1411031603180af171e0ac4001872d0732251a057c0cd00c62e3c15883c90006002c24e802f028202b406480ff175e035c07880af06860b7c21882d9056603f41fe40af80061cb40318b8f05620e641e4849d028202bc194832b068e05f4062872d063a2cfc5338aa311d2088c53440af802e1b0c057811e8193000c0318b8f015a03341e4849d028207bc08a84610192050c0b2811f02ad05960018063093a0504195817702af19fc00b414388c20a6408f832b02ed047e1a78157086104560f780ad019a018c5c783c900061cb424e864302820d241a1845f086204540aa829903fa03f62bf80fc822b061427783c50cfe15fc59f81690d6d03b61fe8431042e17d40484063805e12740d38063058a1b7c12f81150d022af40c781bd072e00240f7844701d603244ea80cf819e1c7a004c0ed00110456017849d034e018c16286df06920a1a03cc27b0539018e12f802f034e0ac4315811f00c6021418081ef056e00241e2406384be02b401781a704be0ac43158a9b023e04541cb814305f2018c0a0807915a5055e2bf84ea80f300bc24e825f00f2005a004c0f1001101e6158859302ae062407f82a900f201fc14f82f5137226720abc2b702f101e6396807906322d14168829f03d9050e3968643093a05040aa830505ee02b456983fd0afe03f459f8108815b11340564115805e12740d382b1023e1cb404e80630c860454326815702aa05340df814282af1cb40d48957030a005c14781a303c2059208fc2b105f212743218001072205641a081850ae606dc08a864d09da0c745778584822b05f41a7832b08f103f627484ad08f103de17683d505e1030e0d181fc815b111c0f740918afe1ada03ec0250291019606180650e3e024400483fb07f20fcc1f6807d02e61ab203ec175004a0f12032c06500fa002405680fd04062cdc07b40fd80ca00241fc83f30156024414983fb07da11340f5802b0d5a326c1488aaf0ac203f2055c065001202ac1fc807d022a047c1e2855d0ace0dca08fc0250d020d2c64d411580120194048807d052614b43a7829d04260f140b58025175d03de081823c80cb0194048c0910012)))) (q (q (ReplayFast.packedGroup 6 0x117c22c822f04ae09241b5839702ee17a2007c00f0036018c07e401b801e000c0008293073e021403181eb00de0f141b5805f033e066c03f8c1d19c2003401f83610e2a23a2007c0030002021403180a70036117c22d800f016e028c0a2836b003a043c0d38447008623a41e284a70cfd010e06780e6803b018c00780a30e3e000c04282db040202a444a804d015d003e01580030036116c0428001088e018c053800f06a2109400e849111d231945748b3b0c55007600781850036000c22f80010e5a077c0fe400f80060a4c1cf801d001a003c03f8003018a006a00ec003088e006c0668063027e1b4c1b5802b014e02746038cac8037000c0008063014e04f411780dd01ca02f454d836b072e187c01f804312a62e3c0bb8aa88007000c00d8053009e005200dc36f003a000c0ac81ef015a0194077801b00d20c2c17d807110d6018c001815900ae00741b781ef015a033403280ef003601a418582fb00e209ec1fe818506d61b4c0ff857f13e605fc13581e080e30a742f8813f07f901a61e2815900f1007602b807106de000c0ca806903de019400d801d00f6020200ec15900c6029c19a830d056e269c46f89871356016c23e801c80d3000c0ac8071056e24c202bc0710006056403180a7016608bc06c836b00a6013c30f893100ae0ab2027c04f00d102ce1b7800302b207bc05680cd00ca03bc00d827b034202fc14e83c5061a0c5a038c07103de02ca038c10506de000c06180710329030e11b836f00ca006c07780bb089a000c06180bf868a02fc03dc27b00f5030e08281ea817f0f1418582fb10d603b2059c06300060564053833500a604d433782b712cd01c60318071066a113405d806504f602cc24485de816701ec38f8063014e21cc0b089e10da608240bf8583146501c60388410811712440f5400380c6029c00182df06520d441b58377011602fc0f780bb026e0194012823f01e21a0416c80b300f6030c38f823d045a040411a84370451030e03180a700060b7c194835106d602fc0f780bb026e0194078808b004a1a0416c80b300f6112413580c300de07fc069c1e113e5030e435821681670ca42fb80b3077a096a05fc08b00c6029c00182df06520d4406e80250d020b6401b837512a2151c03d408b802a018c053800305be0ca41a881ef017604dc03280f1017e01ec2f685f3011502fe0f780bb026e019407883c480c7000c031407183de09bc032406381a6018c05f8071041a0a7416f874f0185034e0388159050502fe03181eb017e0612038c06303d6061403880bf885a02fc060863907c501c6031813d08be0832031c00300c6034c22f819300e2046405f824f00d206e4287886681a7000c14140638426125c03140b580060a7a050c3910091027e23381c30509025e0c088f6811b04cc29680f4811310941a6404980920d4a041c0df144101b6145835280d7080c3d8829480c703a40444055805204941624045872e062a020c6c30d0100ee050871e800b029c0058005006200ec0148083111500ee0188005026a002c0f2803b008204b4022809700d501160058005006200ec0f28041025a018c0978135008a01541824063826a025c42e4045814e00c406b8005007611d400581e500820114258812f09660ff403783db011a069a022c00b077e0f6c0374041826a029c06b800b10ae222c318879103ce010425a837d05a501062d48096807700c40028135001600ec3188097001600c4002803b1116029c06b81e508f20ef40378041036600dc0eb4041801600c400286311116215c05381b701ae09dc07d82c705860cc417b81d48077002c053803100061cb406b81e5016a03840844031800a04d405380d7042a00ec05380d7008a0b0c4488031000a04d40058040808b001409a800b008a099c1aa40458016001409a80a701ae011413384d0808b0c1c0058031000a04d405380d7008312ac19b82e101fe08e201dc031000a04d405380d7001600a404181eb01fe0b842b182388063002c0028135006200ec000835505520ab40f5403b8016001401d8891095604d416d820102c500ee0028135014e035c10a4031800a04d405380d7001607940188041007612ac23c84d10c0608ca020c35500020b0a01dc0a701ae001409a8031060e0bd407f80a701ae062400581e5167e06b40d981cf04da05ac215803f175e0db403f40318016079459f802903d603fc19e8c7b06aa0ad2016c57104d1001601d8041035a029c002800b03ca035c0b5802d00622cfc07081cf02261b7c113402d8082029c00280d7001607940168227039e00c604f80a701f606da016c03b008206b40538005036e035c0d9816b001607940f3802d080a1c7c21c839102361cb2016c0a70016056c0ae8029006e034c54d81a7008a023c03683610872061c05683470b52047a002c103007601040d6816b080a06cc05380d7001607940a0802d05ea00141dd814305620ae4022801102e200fc06a803107ea129c462814b154203341e84031807e0eec554867f0846030a002c0a7060e03ac17a80d70282002c0f5871f000a10e41c88ba300fe00fc01884510c02002c0f58439014e0ab40bc4031967e231420a817700c5001605380eb01ae050400581eb03d2051402c836d00fe001433f82c7167e231420a82ad00c500b600581eb020600ec02081ad02d6) (ReplayFast.packedGroup 6 0xfc000803900160994015835306d60224022800c8007004c007803f000200e4005826500560d4c1b588e301120bbc12d8bb9008e011422381c100120aa4184828501ae000c00e801703fe1b7c0a6801105f206ac06780d28027000401c803f008a111c0e080270026001401482f300920dac0c4846101ae052409b801b05ee00d40188067019500d6009801b056200e401f802700520004024836b031201140e0846101ae05245c78136803700fc0008013004e00a401c804906d606242308045038201543404013804e00e4000803f008a0d4c044826506d60094009800d8d02003400d840b0139006e01f84470382000400184608027004c000803f004e0994012803900de0d4c1b5808911c605ac022844703820024154830906b6000c00b84eb0dbe0a340c64013807e00040138265004a00e41a9836b0112238c02284470382002400982a906120d6c06b800309d600c404783230b09004e0048001038200e40378013021608b40008039004e01bc0b5834d065200dc085800f0382006c14a80730079009e01c8009000200d40028272802f009c0008039007e011422381c10112005c1324027807e009c0e0403f801e06ec0f78950801f00e400780050016010411b8293007e021419980f2801f010401c800106a60ccc149800f04f602ac13240418072010400580430002002404140438002002401c8041005a002c1a9836b0b86028408380d908ea00e402080470002002c47180bf04ca09740fa404180720324149807501760dbc1e280250082078c0374041801200040164011814a004201fc07706dd00f60048001073212ec4914037806e01fc05d8681004a04da01cc1c10012000401e808d007201bc13180b70aa2025c0094039800200e401ec00100d900e60468399070e02a400480bd09ce125404f807d177209941c680250652094c0268039001a00f404880db03dd00e600480010022023c02e80ad0086004a01ac001034a01ba019ca2b047a1744513403183ee004200bc02500060142004c1c1002e0024013c00103b60aa2004c027002e07040008a1b073204a4183895104ca00240f74027802e000414488fa802f009c0e080350916005c02f8081015e000403781af029e304a013c1c1006200d400b805f0276009a018c4470896003a013c0350382122c00b80c7015e009c0008079048e02ec018827f07320232018c07f006e00ca00bc03509160704000804501ae00c4037803905de2ee404488e3069a099409e825b083e015c020801700121282018c04b000200fc1a681a50061012e000803f069a0a9c01a84f3038212dc0258307073203dc33886bb0aaa1464002403f838200d42458001008a035c212841f065a0ca41298059007e010402bc45d0649010601280d70082000c17e86df131500fe000801700120c9422e84a0806b0004024802700020614026834e804f070401a84a5007e01a422483290a82009c095805680d300fc0348035017212940008045008500d6034803f000200141a9803500dd01a601f810a808f0004005818f06a500fe01f806900be0e6400083530562260c0008047002e021c0d188f50a9e23da034c1850916028c054813b04c2031201fc001007e2194431806902f6060c24880a301520312034c03f0002024c02fc48b017900fe06f80e1006b01a402f80270002063c01c802b069a02244718bb9083e00fc01a801f011e005c00881d9001219fc08a82f881c3042c03740df80020d4c005810b0329036e18483108007152c001401d8a96007206cc54b052d0286050872c813f152c04f408d8a96023202ac54b00a9035e2a5817681ab152c1da40d3864e1c7a068c54b022d033e101827c818f152c0e640c583a21c7a061c54b04e903062a58270817f031c38f40bd8a9603a205cc0d10e3d02de2a5850e8167096438f40b18a961e5a057c54b0a0502b612a871e8153152c23940a38a9613ea048c9bb0e3d02162a582cc8103152c233407d8a960d7a03dc54b159501e62a5844280e3152c3f6406988221c7a031c54b0a39017e051871e80af1f8438f40538a9632ba027c6890e3d013610183b88087152c2a4403f82421c7a01ac0db0e3d009e060871e8033152c14f400f8a960a72003c26f0e3d000e0bb86c28003000c007800100c6029c125800708be116409e822f01ba0dac0bb807c800f018c0018085001e2554125839f0002111c435895108b6001c0c2806f06d6009c0aa81510d02010407c8b3f095a0a5a003c003010a003c4aa8063073e254422d886b04960004223800703d602e40aa811100820c5c0d084ad12dd001e03181690006003c4a8845b10d6092c1a2836b000e00fc2178190800f018c0538003001e02144aa824b073e0a4c003886b02d20d44095803f08ca033405e818f06ee010c02681270032330c0b4871f026a25fc51586db0592090c50481a1006901360018085073e0a4c007800712aa018c43584470d86029c00c824b026a00041bb854905ba0ff40588123006b246c508899703f200d4514404392aa010c2d1836101a5010e27584a70b520d8462d403f810a111c09e81370da6116c0128041167e0242003c0370d02001c03f400f800600fc0078001010a018c0538355050100fe001845f001e014a00ec1770941006e11682ba801f000c149839f0002111c03180a7001e)) (q (ReplayFast.packedGroup 4 0x7fc26c802d10da106411e8a2b11f621ac4e98a1100b6000400a8027125a150c01082a30cce08b404a4025803613cc0194001967632b40008330803f006c019802509ce00dc00f4027819a009a01bc15300dd006e00d848d15d208540a98038803700fc2238201003602d401c849b0262301c2c98ae706c200dc2058aaf16aa0d8a00dc0390992006c5738037078a068c18b403f807e0374113805903d2164c1b488dc807f06ec2c9809901360d844a8816703dd00f62c682ae8003000406a81c08073070400080d0806f000406181c0806b070400080c08063142c0e0402f80020472015c1f3038100a607181c0804f0704000807a804b000403881c0803f07040008062803b13e40e0401b83820004029401986f6070200bc1c100022762009cbbb0381004660a81c0801f0004392400d871e0702002c005001a00040e083930581003600081c101620872002c1c10002003c0068005057a1d3c0f7400583820004007839906ee0c2400982d10a8e001413c835901b60c4c197807101162cfc008819f003e0652008c0110c01004e0e08001070e0e4c3ae4011885609e2007c1c1000200bc0e0839906ee0c2400c8460801b0704000837707360e641c9837f101500260128b8f0d01000e0328226800300e400480010026002c13980030026) (q (ReplayFast.packedGroup 3 0x2c4c34b8b27080e00040dd80070012002c0088d010009002e203800d037600041b38031096e07bc4554009887a33c414d802900561952003c367005e007434985ad1491000e0598007000500163c5804f0ef5000600081bb000202d41b08669089e08640074001800200bc1064001801607ac005801b003e009400a80171422265c086863b0cda265c11e8a11000a286c00080210012150c01d822d05450086011823d1456173c510847b00420f1c1574017803e0054005801b144228ac50888a10832265c23d8023028e267c31d866d0079005624a80a7002e00b2005c01f1442006c00f800b0066125c1c08035002e) (ReplayFast.packedGroup 2 0x3c000844f00c21bc41498001801e1cac00081bb0fde2542000c005001210f400684550d3a1af434c80010376001c0014009887a003422a8699162600641504005887a003422a8699162600140358012800b10f400684550d3a1af434d86a50d32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19495 : (runProg 6 (evenMask 217) (s19495,get4 s19495 0) p19495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h26 h62 h64 h70 h76 h78 h87 h88 h90 h110 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4069 u12 12) u26 26) u76 76) u90 90)
  have u81 := (R (R (R (R Z4070 u12 12) u26 26) u76 76) u90 90)
  have u33 := (R (R (R (R Z4071 u12 12) u26 26) u76 76) u90 90)
  have u97 := (R (R (R (R Z4072 u12 12) u26 26) u76 76) u90 90)
  have u60 := (R (R (R (R (R Z4988 u12 12) u26 26) u76 76) u90 90) u124 124)
  have good : Claims4 f s19495 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5616 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R Z7658 u24 24) u88 88),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,(R u43 Z2243 43),Z3263⟩,⟨⟨(R u8 Z354 8),(R (R Z6781 u24 24) u88 88),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1626,(R u49 Z2527 49),Z3684⟩,⟨⟨(R u78 Z819 78),(R Z7001 u70 70),(R u78 Z819 78),(R u78 Z819 78)⟩,Z1876,Z2764,(R (R Z4932 u12 12) u76 76)⟩,⟨⟨Z1103,Z7414,Z1103,Z1103⟩,Z2055,(R u113 Z2934 113),(R (R Z5239 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5658,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1514,(R (R (R Z7681 u24 24) u64 64) u88 88),Z1514,Z1514⟩,(R u109 Z2320 109),Z3392⟩,⟨⟨(R u43 Z525 43),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u43 Z525 43),(R u43 Z525 43)⟩,(R Z1673 u88 88),(R u49 Z2579 49),Z3763⟩,⟨⟨(R (R Z962 u17 17) u23 23),Z7146,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,(R u45 Z1898 45),Z2793,(R (R (R (R Z4981 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u87 Z1189 87),Z7457,(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2078,(R u107 Z3037 107),Z5273⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5819,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1573,(R Z7753 u64 64),Z1573,Z1573⟩,(R u45 (R u43 Z2393 43) 45),Z3500⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z6893 u70 70),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R Z1779 u97 97),Z2651,Z3831⟩,⟨⟨Z999,(R (R (R Z7334 u16 16) u24 24) u88 88),Z999,Z999⟩,Z1969,(R u87 Z2829 87),(R (R Z5003 u12 12) u76 76)⟩,⟨⟨Z1299,(R Z7556 u64 64),Z1299,Z1299⟩,Z2155,(R u109 Z3143 109),Z5372⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6460 u24 24) u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1605,(R Z7793 u64 64),Z1605,Z1605⟩,(R Z2482 u110 110),Z3618⟩,⟨⟨Z736,(R (R (R Z6947 u24 24) u70 70) u88 88),Z736,Z736⟩,Z1840,(R u113 Z2708 113),Z3881⟩,⟨⟨(R Z1041 u88 88),(R Z7362 u16 16),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2022,Z2874,(R (R Z5032 u12 12) u76 76)⟩,⟨⟨Z1408,(R Z7617 u64 64),Z1408,Z1408⟩,(R u43 Z2223 43),(R Z3234 u64 64),(R (R Z5592 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5626 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1471,(R (R (R Z7666 u24 24) u64 64) u88 88),Z1471,Z1471⟩,(R u60 (R u43 Z2250 43) 60),Z3310⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z6792 u64 64),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),(R u49 Z2532 49),Z3713⟩,⟨⟨(R Z906 u17 17),(R Z7010 u70 70),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1880,Z2776,(R (R Z4941 u12 12) u76 76)⟩,⟨⟨Z1113,(R (R Z7424 u24 24) u88 88),Z1113,Z1113⟩,Z2060,(R u62 (R u60 Z2947 60) 62),(R (R Z5243 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5709,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1518,(R (R (R Z7686 u24 24) u64 64) u88 88),Z1518,Z1518⟩,(R u109 Z2324 109),Z3418⟩,⟨⟨(R u107 Z554 107),Z6842,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1742,(R u113 Z2604 113),Z3773⟩,⟨⟨Z971,(R (R Z7229 u24 24) u88 88),Z971,Z971⟩,(R u109 Z1918 109),(R Z2810 u23 23),(R (R (R (R Z4985 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u87 Z1194 87),(R Z7478 u64 64),(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2086,(R u107 Z3045 107),(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R (R (R Z6056 u24 24) u70 70) u88 88),Z139,Z139⟩,⟨Z1579,(R Z7765 u64 64),Z1579,Z1579⟩,(R u109 (R u107 Z2419 107) 109),Z3519⟩,⟨⟨(R u109 Z663 109),(R (R Z6919 u16 16) u70 70),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1784,Z2666,Z3859⟩,⟨⟨Z1009,(R (R (R Z7338 u16 16) u24 24) u88 88),Z1009,Z1009⟩,Z1981,Z2834,(R (R Z5007 u12 12) u76 76)⟩,⟨⟨(R Z1306 u81 81),(R (R Z7572 u24 24) u88 88),(R Z1306 u81 81),(R Z1306 u81 81)⟩,Z2196,(R u109 Z3151 109),Z5389⟩⟩,⟨⟨⟨(R u8 Z260 8),(R (R Z6478 u24 24) u88 88),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u87 Z1609 87),(R Z7841 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2491 49),Z3633⟩,⟨⟨(R Z749 u16 16),(R Z6967 u70 70),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1856,(R u113 Z2718 113),Z3885⟩,⟨⟨(R u87 Z1070 87),(R Z7386 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2038,Z2883,(R (R Z5042 u12 12) u76 76)⟩,⟨⟨Z1412,(R (R Z7646 u24 24) u88 88),Z1412,Z1412⟩,(R u107 Z2228 107),Z3238,(R (R Z5598 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5632 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1491,(R (R (R Z7672 u24 24) u64 64) u88 88),Z1491,Z1491⟩,(R u45 Z2300 45),(R Z3315 u124 124)⟩,⟨⟨(R u65 Z446 65),Z6801,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1657,(R u113 Z2552 113),Z3733⟩,⟨⟨Z922,(R Z7081 u64 64),Z922,Z922⟩,Z1884,Z2783,(R (R Z4951 u12 12) u76 76)⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R Z7429 u24 24) u88 88),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,(R u8 Z2064 8),(R (R (R Z2994 u90 90) u124 124) u126 126),Z5253⟩⟩,⟨⟨⟨(R Z87 u70 70),Z5728,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u62 Z1534 62),(R Z7711 u64 64),(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R (R u109 Z2328 109) u110 110),Z3464⟩,⟨⟨(R Z559 u76 76),(R Z6847 u64 64),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1768,(R u113 Z2616 113),Z3810⟩,⟨⟨Z982,(R (R Z7306 u16 16) u64 64),Z982,Z982⟩,(R u109 Z1931 109),Z2818,(R (R Z4991 u12 12) u76 76)⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R (R Z7503 u24 24) u88 88),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R Z2099 u72 72),(R (R u60 Z3074 60) u64 64),(R (R Z5343 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z6285 u16 16),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1588,Z7776,Z1588,Z1588⟩,(R Z2457 u16 16),Z3581⟩,⟨⟨(R u78 Z703 78),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u78 Z703 78),(R u78 Z703 78)⟩,(R u107 Z1815 107),(R Z2676 u124 124),Z3866⟩,⟨⟨Z1029,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88),Z1029,Z1029⟩,(R (R Z1994 u70 70) u110 110),Z2846,(R (R Z5014 u12 12) u76 76)⟩,⟨⟨Z1389,(R (R Z7576 u24 24) u88 88),Z1389,Z1389⟩,(R Z2204 u110 110),(R u62 Z3176 62),(R (R Z5434 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z305 8),(R Z6626 u64 64),(R u8 Z305 8),(R u8 Z305 8)⟩,(R u87 Z1613 87),(R u113 Z2508 113),Z3654⟩,⟨⟨Z758,(R (R (R Z6976 u24 24) u70 70) u88 88),Z758,Z758⟩,Z1863,(R u113 Z2726 113),(R (R (R (R Z4924 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z1077,(R Z7393 u16 16),Z1077,Z1077⟩,Z2046,(R Z2891 u88 88),(R (R Z5053 u12 12) u76 76)⟩,⟨⟨(R u60 Z1431 60),(R (R Z7650 u24 24) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u107 Z2233 107),Z3244,(R (R Z5602 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5639 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1507,(R (R Z7676 u24 24) u88 88),Z1507,Z1507⟩,(R u45 Z2310 45),Z3325⟩,⟨⟨(R u78 Z492 78),(R (R Z6822 u24 24) u88 88),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1664,(R u113 Z2556 113),Z3759⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z7113 u24 24) u88 88),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,Z1888,Z2787,(R (R Z4962 u12 12) u76 76)⟩,⟨⟨(R u87 Z1185 87),Z7444,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u8 Z2068 8),Z2999,Z5263⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5755,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u78 Z1553 78),(R Z7740 u64 64),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u45 Z2334 45),Z3489⟩,⟨⟨(R u45 Z634 45),(R Z6855 u64 64),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1772,(R u60 Z2636 60),Z3827⟩,⟨⟨Z992,(R Z7323 u16 16),Z992,Z992⟩,Z1955,(R u87 Z2822 87),(R (R Z4996 u12 12) u76 76)⟩,⟨⟨(R (R Z1278 u17 17) u26 26),Z7522,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,(R u45 (R u43 Z2114 43) 45),Z3105,(R (R Z5351 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z6402 u24 24) u88 88),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u87 Z1600 87),Z7782,(R u87 Z1600 87),(R u87 Z1600 87)⟩,Z2478,Z3613⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),(R Z6939 u70 70),(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,(R u107 Z1828 107),Z2681,Z3875⟩,⟨⟨(R Z1036 u88 88),(R Z7354 u16 16),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2017,(R (R Z2865 u24 24) u64 64),(R (R Z5025 u12 12) u76 76)⟩,⟨⟨Z1399,Z7599,Z1399,Z1399⟩,(R u43 Z2214 43),(R (R u62 Z3182 62) u64 64),(R (R Z5442 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R (R Z6736 u24 24) u88 88),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1617,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3677⟩,⟨⟨Z775,(R (R (R Z6980 u24 24) u70 70) u88 88),Z775,Z775⟩,Z1869,Z2750,(R (R Z4928 u12 12) u76 76)⟩,⟨⟨Z1095,Z7401,Z1095,Z1095⟩,Z2050,(R u113 Z2921 113),Z5207⟩,⟨⟨(R (R Z1461 u90 90) u124 124),(R (R Z7654 u24 24) u88 88),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u107 Z2239 107),Z3258,(R (R Z5609 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5618 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1466,(R (R (R Z7659 u24 24) u64 64) u88 88),Z1466,Z1466⟩,(R u60 (R u43 Z2245 43) 60),Z3298⟩,⟨⟨(R u8 Z357 8),Z6783,(R u8 Z357 8),(R u8 Z357 8)⟩,(R (R Z1646 u16 16) u24 24),(R u49 Z2528 49),Z3686⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z7003 u70 70),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,Z1877,Z2770,(R (R Z4933 u12 12) u76 76)⟩,⟨⟨Z1104,Z7417,Z1104,Z1104⟩,(R u8 Z2056 8),(R u113 Z2937 113),(R (R Z5240 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5662,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1515,(R (R Z7682 u24 24) u88 88),Z1515,Z1515⟩,(R u109 Z2321 109),Z3399⟩,⟨⟨(R u43 Z530 43),Z6839,(R u43 Z530 43),(R u43 Z530 43)⟩,(R Z1675 u88 88),(R u49 Z2588 49),Z3764⟩,⟨⟨(R u87 Z967 87),Z7158,(R u87 Z967 87),(R u87 Z967 87)⟩,(R u45 Z1899 45),Z2795,(R (R (R (R Z4982 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u87 Z1190 87),Z7459,(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2080,(R u107 Z3041 107),Z5276⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1575,Z7754,Z1575,Z1575⟩,(R u45 (R u43 Z2394 43) 45),Z3501⟩,⟨⟨(R u109 Z657 109),(R Z6902 u70 70),(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1780 u97 97),Z2660,Z3840⟩,⟨⟨Z1003,(R (R (R Z7335 u16 16) u24 24) u88 88),Z1003,Z1003⟩,Z1970,Z2830,(R (R Z5004 u12 12) u76 76)⟩,⟨⟨(R (R Z1301 u81 81) u90 90),(R (R Z7569 u24 24) u88 88),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,Z2175,(R u109 Z3145 109),Z5373⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6470 u24 24) u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1606 87),(R Z7836 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R Z2483 u110 110),Z3619⟩,⟨⟨(R Z746 u16 16),(R (R (R Z6959 u24 24) u70 70) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1849,(R u113 Z2712 113),Z3882⟩,⟨⟨Z1042,(R Z7366 u16 16),Z1042,Z1042⟩,Z2025,Z2877,(R (R Z5035 u12 12) u76 76)⟩,⟨⟨Z1409,(R (R (R Z7642 u24 24) u64 64) u88 88),Z1409,Z1409⟩,(R u43 Z2224 43),(R Z3235 u64 64),(R (R Z5593 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5627 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1477,(R (R Z7667 u24 24) u88 88),Z1477,Z1477⟩,(R u107 Z2269 107),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u1 Z414 1),(R (R Z6794 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),(R u113 Z2549 113),Z3716⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z7033 u64 64) u70 70),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,Z1881,Z2779,(R (R Z4942 u12 12) u76 76)⟩,⟨⟨Z1114,(R (R Z7425 u24 24) u88 88),Z1114,Z1114⟩,Z2061,(R u62 (R u60 Z2957 60) 62),(R (R Z5246 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5711,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1519,(R (R (R Z7687 u24 24) u64 64) u88 88),Z1519,Z1519⟩,(R u109 Z2325 109),Z3460⟩,⟨⟨(R u107 Z556 107),Z6843,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1749,(R u113 Z2605 113),Z3793⟩,⟨⟨(R u87 Z979 87),(R (R Z7234 u24 24) u88 88),(R u87 Z979 87),(R u87 Z979 87)⟩,(R u109 Z1924 109),Z2815,(R (R (R (R Z4986 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R Z7482 u64 64),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,Z2087,(R Z3047 u124 124),(R (R Z5340 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z6244 u16 16),Z141,Z141⟩,⟨Z1582,(R Z7768 u64 64),Z1582,Z1582⟩,(R u109 (R u107 Z2420 107) 109),Z3521⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z6920 u16 16) u24 24) u70 70) u88 88),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u43 Z1789 43),Z2667,Z3860⟩,⟨⟨Z1017,(R (R (R Z7339 u16 16) u24 24) u88 88),Z1017,Z1017⟩,(R Z1990 u110 110),Z2840,(R (R Z5008 u12 12) u76 76)⟩,⟨⟨Z1360,(R (R Z7573 u24 24) u88 88),Z1360,Z1360⟩,Z2201,(R Z3153 u126 126),Z5392⟩⟩,⟨⟨⟨(R u8 Z263 8),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1610,(R Z7842 u64 64),Z1610,Z1610⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3635⟩,⟨⟨Z750,(R (R (R Z6973 u24 24) u70 70) u88 88),Z750,Z750⟩,Z1858,(R u113 Z2719 113),Z3886⟩,⟨⟨(R u87 Z1071 87),(R (R Z7387 u16 16) u64 64),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2041,(R Z2888 u88 88),(R (R Z5043 u12 12) u76 76)⟩,⟨⟨Z1413,(R (R Z7647 u24 24) u88 88),Z1413,Z1413⟩,(R u107 Z2229 107),Z3239,(R (R Z5599 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5633 u26 26) u90 90),Z35,Z35⟩,⟨Z1500,(R (R Z7673 u24 24) u88 88),Z1500,Z1500⟩,(R u45 Z2301 45),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z459,Z6802,Z459,Z459⟩,Z1658,(R u113 Z2553 113),Z3735⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z7108 u24 24) u88 88),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,Z1885,(R Z2784 u126 126),(R (R (R (R Z4953 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R (R Z7430 u24 24) u88 88),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,(R u8 Z2065 8),(R (R (R Z2995 u90 90) u124 124) u126 126),Z5257⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5731,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z7717 u64 64),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u45 Z2330 45),Z3465⟩,⟨⟨Z618,Z6849,Z618,Z618⟩,Z1769,(R u113 Z2617 113),Z3821⟩,⟨⟨(R Z986 u81 81),(R (R (R Z7308 u16 16) u24 24) u88 88),(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1939 u97 97),Z2819,(R (R Z4993 u12 12) u76 76)⟩,⟨⟨(R (R u87 Z1199 87) u88 88),(R (R Z7506 u24 24) u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R Z2100 u72 72),(R (R u60 Z3075 60) u64 64),(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z6302 u24 24) u88 88),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1591,Z7777,Z1591,Z1591⟩,(R (R Z2458 u16 16) u64 64),Z3589⟩,⟨⟨(R u78 Z709 78),(R Z6933 u70 70),(R u78 Z709 78),(R u78 Z709 78)⟩,(R u107 Z1818 107),(R Z2678 u124 124),Z3868⟩,⟨⟨Z1030,(R Z7344 u16 16),Z1030,Z1030⟩,(R (R Z1995 u70 70) u110 110),Z2852,(R (R Z5020 u12 12) u76 76)⟩,⟨⟨Z1390,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1390,Z1390⟩,(R Z2206 u110 110),(R (R u62 Z3179 62) u64 64),(R (R Z5435 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z6650 u64 64),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1614,(R u113 Z2511 113),Z3656⟩,⟨⟨Z772,(R (R (R Z6977 u24 24) u70 70) u88 88),Z772,Z772⟩,Z1864,Z2734,(R (R Z4925 u12 12) u76 76)⟩,⟨⟨(R u87 Z1082 87),(R (R Z7394 u16 16) u64 64),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2047,(R Z2892 u88 88),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R (R Z1434 u12 12) u26 26),(R (R (R Z7651 u24 24) u64 64) u88 88),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,(R u107 Z2234 107),Z3246,(R (R Z5603 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5642 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1509,(R (R (R Z7677 u24 24) u64 64) u88 88),Z1509,Z1509⟩,(R u45 Z2311 45),Z3326⟩,⟨⟨(R u78 Z503 78),(R (R Z6823 u24 24) u88 88),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1667,(R u113 Z2557 113),Z3760⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,Z1889,Z2789,(R (R Z4965 u12 12) u76 76)⟩,⟨⟨(R u87 Z1186 87),Z7445,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u8 Z2069 8),(R u60 (R u43 Z3005 43) 60),Z5264⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u78 Z1559 78),Z7742,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u62 (R u45 Z2335 45) 62),Z3495⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6857,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1774,(R u60 Z2645 60),Z3828⟩,⟨⟨Z993,(R Z7324 u16 16),Z993,Z993⟩,Z1962,(R u87 Z2823 87),(R (R Z4997 u12 12) u76 76)⟩,⟨⟨Z1292,Z7526,Z1292,Z1292⟩,(R u109 (R u107 Z2129 107) 109),(R u62 (R u45 Z3108 45) 62),Z5353⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6404 u24 24) u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1602,Z7785,Z1602,Z1602⟩,Z2479,Z3614⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R Z6940 u70 70),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,(R u107 Z1830 107),(R u49 Z2682 49),Z3877⟩,⟨⟨(R Z1037 u88 88),(R Z7358 u16 16),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2018,(R (R Z2866 u24 24) u64 64),(R (R Z5028 u12 12) u76 76)⟩,⟨⟨Z1403,Z7601,Z1403,Z1403⟩,(R u43 Z2216 43),(R (R u62 Z3184 62) u64 64),(R (R Z5587 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z345 87),Z6740,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u87 Z1618 87),(R u49 Z2524 49),Z3679⟩,⟨⟨Z776,(R (R (R (R Z6981 u24 24) u64 64) u70 70) u88 88),Z776,Z776⟩,Z1870,(R u62 Z2754 62),(R (R Z4929 u12 12) u76 76)⟩,⟨⟨Z1100,Z7402,Z1100,Z1100⟩,Z2051,(R u113 Z2924 113),(R (R Z5235 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R Z7655 u24 24) u88 88),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,(R u107 Z2240 107),Z3260,(R (R Z5610 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5621 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1467,(R (R Z7663 u24 24) u88 88),Z1467,Z1467⟩,(R u43 Z2247 43),Z3299⟩,⟨⟨(R u8 Z360 8),Z6784,(R u8 Z360 8),(R u8 Z360 8)⟩,(R (R Z1647 u24 24) u64 64),(R u49 Z2530 49),Z3708⟩,⟨⟨Z883,(R Z7005 u70 70),Z883,Z883⟩,Z1878,Z2772,(R (R Z4936 u12 12) u76 76)⟩,⟨⟨Z1105,Z7419,Z1105,Z1105⟩,(R u8 Z2058 8),Z2942,(R (R Z5241 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1516,(R (R Z7683 u24 24) u88 88),Z1516,Z1516⟩,(R u109 Z2322 109),Z3412⟩,⟨⟨(R u43 Z531 43),Z6840,(R u43 Z531 43),(R u43 Z531 43)⟩,(R Z1677 u88 88),(R u113 Z2602 113),Z3765⟩,⟨⟨(R u87 Z968 87),Z7195,(R u87 Z968 87),(R u87 Z968 87)⟩,(R u45 Z1904 45),Z2804,(R (R (R (R Z4983 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u87 Z1191 87),(R Z7460 u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2081,(R u107 Z3042 107),Z5306⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5843,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1576,Z7755,Z1576,Z1576⟩,(R u45 (R u43 Z2395 43) 45),Z3506⟩,⟨⟨(R u109 Z659 109),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,(R Z1781 u97 97),Z2661,Z3854⟩,⟨⟨Z1004,(R (R (R Z7336 u16 16) u24 24) u88 88),Z1004,Z1004⟩,Z1972,(R u87 Z2831 87),(R (R Z5005 u12 12) u76 76)⟩,⟨⟨(R (R Z1304 u81 81) u90 90),(R (R Z7570 u24 24) u88 88),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,Z2176,(R u109 Z3147 109),Z5374⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6472 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1607 87),Z7838,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R Z2484 u110 110),Z3620⟩,⟨⟨(R Z747 u16 16),(R Z6962 u70 70),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1850,(R u113 Z2713 113),Z3883⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R Z7375 u16 16),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,Z2032,Z2878,(R (R Z5036 u12 12) u76 76)⟩,⟨⟨Z1410,(R (R Z7643 u24 24) u88 88),Z1410,Z1410⟩,(R u43 Z2225 43),(R Z3236 u64 64),(R (R Z5594 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5628 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1489,(R (R Z7668 u24 24) u88 88),Z1489,Z1489⟩,(R u107 Z2270 107),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u65 Z434 65),Z6796,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1651 u16 16) u24 24) u64 64),(R u113 Z2550 113),Z3719⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R (R Z7056 u16 16) u24 24) u88 88),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,Z1882,(R Z2781 u126 126),(R (R Z4943 u12 12) u76 76)⟩,⟨⟨Z1115,(R (R Z7426 u24 24) u88 88),Z1115,Z1115⟩,(R u8 Z2062 8),(R u62 (R u60 Z2958 60) 62),Z5247⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 Z1523 62),Z7701,(R u62 Z1523 62),(R u62 Z1523 62)⟩,(R u109 Z2326 109),Z3462⟩,⟨⟨(R u107 Z557 107),Z6844,(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1754 u33 33),(R u113 Z2612 113),Z3794⟩,⟨⟨(R u87 Z980 87),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u87 Z980 87),(R u87 Z980 87)⟩,(R u109 Z1925 109),Z2816,(R (R (R (R Z4987 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R Z7485 u64 64),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,Z2089,(R u60 Z3067 60),(R (R Z5341 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1584,Z7770,Z1584,Z1584⟩,(R u109 (R u107 Z2421 107) 109),Z3557⟩,⟨⟨(R u78 Z698 78),(R (R Z6923 u16 16) u70 70),(R u78 Z698 78),(R u78 Z698 78)⟩,(R u43 Z1801 43),Z2673,Z3861⟩,⟨⟨Z1018,(R (R (R Z7340 u16 16) u24 24) u88 88),Z1018,Z1018⟩,(R (R Z1991 u70 70) u110 110),Z2841,(R (R Z5011 u12 12) u76 76)⟩,⟨⟨Z1387,(R (R Z7574 u24 24) u88 88),Z1387,Z1387⟩,(R Z2202 u110 110),(R u62 Z3163 62),(R (R Z5431 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R (R Z6492 u24 24) u64 64) u88 88),(R Z272 u14 14),(R Z272 u14 14)⟩,Z1611,(R u113 Z2506 113),Z3639⟩,⟨⟨Z755,(R (R (R Z6974 u24 24) u70 70) u88 88),Z755,Z755⟩,Z1860,(R u113 Z2720 113),(R (R Z4921 u12 12) u76 76)⟩,⟨⟨(R u87 Z1072 87),(R Z7388 u16 16),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2043,(R Z2889 u88 88),(R (R Z5046 u12 12) u76 76)⟩,⟨⟨(R u60 Z1420 60),(R (R Z7648 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u107 Z2230 107),Z3241,(R (R Z5600 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5634 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1501,(R (R Z7674 u24 24) u88 88),Z1501,Z1501⟩,(R u45 Z2306 45),Z3317⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R (R Z6819 u24 24) u88 88),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,Z1661,(R u113 Z2554 113),Z3756⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z7109 u24 24) u88 88),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,Z1886,(R Z2785 u126 126),(R (R Z4958 u12 12) u76 76)⟩,⟨⟨(R Z1146 u70 70),(R (R Z7431 u24 24) u88 88),(R Z1146 u70 70),(R Z1146 u70 70)⟩,Z2066,(R (R Z2996 u90 90) u124 124),Z5258⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5746,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1547,(R Z7732 u64 64),Z1547,Z1547⟩,(R u45 Z2331 45),Z3467⟩,⟨⟨(R u45 Z631 45),Z6850,(R u45 Z631 45),(R u45 Z631 45)⟩,Z1770,Z2626,Z3825⟩,⟨⟨Z989,(R (R (R Z7320 u16 16) u24 24) u88 88),Z989,Z989⟩,Z1943,(R u87 Z2820 87),(R (R Z4994 u12 12) u76 76)⟩,⟨⟨Z1254,(R (R Z7507 u24 24) u88 88),Z1254,Z1254⟩,(R Z2101 u72 72),(R (R u60 Z3077 60) u64 64),(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z6304 u24 24) u88 88),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1594 u23 23),Z7780,(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R (R Z2459 u16 16) u64 64),Z3601⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R (R Z6934 u24 24) u70 70) u88 88),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,(R u107 Z1819 107),(R Z2679 u124 124),Z3873⟩,⟨⟨Z1031,(R Z7345 u16 16),Z1031,Z1031⟩,Z1996,(R Z2861 u64 64),(R (R Z5022 u12 12) u76 76)⟩,⟨⟨Z1392,Z7584,Z1392,Z1392⟩,(R u43 Z2212 43),(R (R u62 Z3180 62) u64 64),(R (R Z5437 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z340 87),(R (R (R Z6719 u24 24) u70 70) u88 88),(R u87 Z340 87),(R u87 Z340 87)⟩,(R u87 Z1615 87),(R u113 Z2512 113),Z3658⟩,⟨⟨Z773,(R (R (R Z6978 u24 24) u70 70) u88 88),Z773,Z773⟩,Z1866,(R u62 Z2748 62),(R (R Z4926 u12 12) u76 76)⟩,⟨⟨(R u87 Z1083 87),(R (R Z7397 u16 16) u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2048,Z2893,Z5198⟩,⟨⟨Z1444,(R (R Z7652 u24 24) u88 88),Z1444,Z1444⟩,(R u107 Z2236 107),Z3250,(R (R Z5604 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5646 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1510,(R (R Z7678 u24 24) u88 88),Z1510,Z1510⟩,(R u45 Z2312 45),Z3337⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z6824 u24 24) u88 88),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1670,(R u113 Z2558 113),Z3761⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z7128,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z1890,Z2790,(R (R (R (R Z4979 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u87 Z1187 87),Z7448,(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2076,(R u60 (R u43 Z3009 43) 60),Z5267⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5785,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1567 u90 90) u126 126),Z7743,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u62 (R u45 Z2337 45) 62),Z3496⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z6873 u64 64),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1775,(R u60 Z2646 60),Z3829⟩,⟨⟨Z997,(R Z7328 u16 16),Z997,Z997⟩,Z1964,Z2827,(R (R Z5001 u12 12) u76 76)⟩,⟨⟨Z1293,Z7527,Z1293,Z1293⟩,(R u109 (R u107 Z2140 107) 109),(R u62 (R u45 Z3115 45) 62),Z5363⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6456 u24 24) u88 88),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1603 87),Z7789,(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2480,Z3615⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),(R Z6942 u70 70),(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,(R Z1833 u97 97),(R u49 Z2693 49),Z3878⟩,⟨⟨(R Z1038 u88 88),(R Z7360 u16 16),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2020,Z2868,(R (R Z5029 u12 12) u76 76)⟩,⟨⟨Z1404,Z7608,Z1404,Z1404⟩,(R u43 Z2218 43),Z3211,(R (R Z5590 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R (R (R Z6767 u16 16) u24 24) u88 88),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1621,(R u49 Z2525 49),Z3680⟩,⟨⟨(R u78 Z806 78),(R Z6993 u70 70),(R u78 Z806 78),(R u78 Z806 78)⟩,Z1873,Z2757,(R (R Z4930 u12 12) u76 76)⟩,⟨⟨Z1101,Z7406,Z1101,Z1101⟩,(R u8 Z2053 8),(R u113 Z2928 113),(R (R Z5236 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R Z7656 u24 24) u88 88),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,(R u107 Z2241 107),Z3261,(R (R Z5611 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5625 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1468,(R (R Z7665 u24 24) u88 88),Z1468,Z1468⟩,(R u60 (R u43 Z2248 43) 60),Z3300⟩,⟨⟨(R u8 Z366 8),Z6788,(R u8 Z366 8),(R u8 Z366 8)⟩,(R (R Z1648 u16 16) u64 64),(R u49 Z2531 49),Z3712⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R Z7008 u64 64) u70 70),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,Z1879,Z2773,(R (R (R (R Z4939 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z1112,(R Z7422 u64 64),Z1112,Z1112⟩,(R u8 Z2059 8),Z2946,(R (R Z5242 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5701,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1517,(R (R (R Z7684 u24 24) u64 64) u88 88),Z1517,Z1517⟩,(R u109 Z2323 109),Z3415⟩,⟨⟨(R u107 Z551 107),Z6841,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1731,(R u113 Z2603 113),Z3769⟩,⟨⟨(R u87 Z969 87),(R (R Z7215 u24 24) u88 88),(R u87 Z969 87),(R u87 Z969 87)⟩,(R u45 Z1905 45),(R Z2809 u23 23),(R (R (R (R Z4984 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u87 Z1193 87),(R Z7473 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2083,(R u107 Z3044 107),Z5309⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z6054 u24 24) u70 70) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1578,(R Z7762 u64 64),Z1578,Z1578⟩,(R u109 (R u107 Z2409 107) 109),Z3517⟩,⟨⟨(R u109 Z660 109),(R Z6910 u70 70),(R u109 Z660 109),(R u109 Z660 109)⟩,(R Z1782 u97 97),Z2664,Z3858⟩,⟨⟨Z1005,(R (R (R Z7337 u16 16) u24 24) u88 88),Z1005,Z1005⟩,Z1975,(R u87 Z2833 87),(R (R Z5006 u12 12) u76 76)⟩,⟨⟨(R (R Z1305 u81 81) u90 90),(R (R Z7571 u24 24) u88 88),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,Z2178,(R u109 Z3150 109),Z5381⟩⟩,⟨⟨⟨(R Z244 u70 70),(R (R Z6476 u24 24) u88 88),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1608,(R Z7839 u64 64),Z1608,Z1608⟩,(R Z2485 u110 110),Z3632⟩,⟨⟨(R Z748 u16 16),(R Z6965 u70 70),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1853,(R u113 Z2714 113),Z3884⟩,⟨⟨(R Z1067 u17 17),(R (R Z7382 u16 16) u64 64),(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z2035,Z2880,(R (R Z5041 u12 12) u76 76)⟩,⟨⟨Z1411,(R (R Z7644 u24 24) u88 88),Z1411,Z1411⟩,(R u107 Z2227 107),Z3237,(R (R Z5597 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5631 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1490,(R (R Z7669 u24 24) u88 88),Z1490,Z1490⟩,(R u107 Z2273 107),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),Z6797,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1655,(R u113 Z2551 113),Z3722⟩,⟨⟨Z921,(R Z7064 u16 16),Z921,Z921⟩,Z1883,(R Z2782 u126 126),(R (R Z4944 u12 12) u76 76)⟩,⟨⟨Z1128,(R (R Z7428 u24 24) u88 88),Z1128,Z1128⟩,Z2063,(R (R Z2993 u124 124) u126 126),Z5248⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 Z1528 62),Z7708,(R u62 Z1528 62),(R u62 Z1528 62)⟩,(R u109 Z2327 109),Z3463⟩,⟨⟨(R u107 Z558 107),Z6846,(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z1755 u33 33),(R u113 Z2613 113),Z3800⟩,⟨⟨(R u87 Z981 87),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u87 Z981 87),(R u87 Z981 87)⟩,(R u109 Z1930 109),(R u87 Z2817 87),(R (R (R (R Z4990 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R u87 Z1197 87) u88 88),(R (R Z7502 u24 24) u88 88),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,Z2092,(R (R u60 Z3073 60) u64 64),(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨Z177,(R Z6260 u16 16),Z177,Z177⟩,⟨Z1585,Z7772,Z1585,Z1585⟩,Z2435,Z3560⟩,⟨⟨(R u78 Z700 78),(R (R Z6928 u16 16) u70 70),(R u78 Z700 78),(R u78 Z700 78)⟩,(R u43 Z1802 43),(R Z2675 u124 124),Z3863⟩,⟨⟨Z1019,(R (R (R Z7341 u16 16) u24 24) u88 88),Z1019,Z1019⟩,(R (R Z1993 u70 70) u110 110),Z2843,(R (R Z5012 u12 12) u76 76)⟩,⟨⟨Z1388,(R (R Z7575 u24 24) u88 88),Z1388,Z1388⟩,(R Z2203 u110 110),(R u62 Z3165 62),(R (R Z5432 u26 26) u90 90)⟩⟩,⟨⟨⟨Z300,(R Z6530 u64 64),Z300,Z300⟩,(R u87 Z1612 87),(R u113 Z2507 113),Z3641⟩,⟨⟨Z756,(R (R (R Z6975 u24 24) u70 70) u88 88),Z756,Z756⟩,Z1862,(R u113 Z2725 113),(R (R Z4922 u12 12) u76 76)⟩,⟨⟨Z1076,(R (R Z7391 u16 16) u64 64),Z1076,Z1076⟩,Z2044,(R Z2890 u88 88),(R (R Z5050 u12 12) u76 76)⟩,⟨⟨(R u60 Z1422 60),(R (R Z7649 u24 24) u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u107 Z2232 107),Z3242,(R (R Z5601 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5638 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1506,(R (R Z7675 u24 24) u88 88),Z1506,Z1506⟩,(R u45 Z2309 45),Z3322⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),(R (R Z6820 u24 24) u88 88),(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,Z1663,(R u113 Z2555 113),Z3758⟩,⟨⟨(R Z932 u81 81),(R (R Z7112 u24 24) u88 88),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1887,(R Z2786 u126 126),(R (R Z4960 u12 12) u76 76)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R (R (R Z7433 u24 24) u64 64) u88 88),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u8 Z2067 8),(R (R (R Z2998 u90 90) u124 124) u126 126),Z5259⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5749,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u78 Z1548 78),Z7735,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u62 (R u45 Z2332 45) 62),Z3488⟩,⟨⟨(R u45 Z633 45),Z6851,(R u45 Z633 45),(R u45 Z633 45)⟩,Z1771,Z2628,Z3826⟩,⟨⟨Z991,(R Z7321 u16 16),Z991,Z991⟩,Z1949,Z2821,(R (R Z4995 u12 12) u76 76)⟩,⟨⟨(R (R Z1275 u17 17) u26 26),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,(R u45 (R u43 Z2103 43) 45),(R (R u60 Z3078 60) u64 64),(R (R Z5348 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z6356 u24 24) u88 88),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1599,(R Z7781 u64 64),Z1599,Z1599⟩,(R (R Z2460 u16 16) u64 64),Z3609⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R Z6937 u70 70),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,(R u107 Z1827 107),(R Z2680 u124 124),Z3874⟩,⟨⟨Z1035,(R Z7353 u16 16),Z1035,Z1035⟩,Z2006,(R (R Z2864 u24 24) u64 64),(R (R Z5023 u12 12) u76 76)⟩,⟨⟨Z1393,(R Z7587 u64 64),Z1393,Z1393⟩,(R u43 Z2213 43),(R (R u62 Z3181 62) u64 64),(R (R Z5439 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u87 Z342 87),(R Z6723 u70 70),(R u87 Z342 87),(R u87 Z342 87)⟩,(R u87 Z1616 87),(R u113 Z2515 113),Z3672⟩,⟨⟨Z774,(R (R (R Z6979 u24 24) u70 70) u88 88),Z774,Z774⟩,Z1867,(R u62 Z2749 62),(R (R Z4927 u12 12) u76 76)⟩,⟨⟨(R Z1093 u81 81),(R (R Z7399 u24 24) u88 88),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2049,Z2916,Z5203⟩,⟨⟨(R (R Z1460 u76 76) u90 90),(R (R Z7653 u24 24) u88 88),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,(R u107 Z2238 107),Z3252,(R (R Z5607 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5653,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1513,(R (R Z7679 u24 24) u88 88),Z1513,Z1513⟩,(R u109 Z2319 109),Z3375⟩,⟨⟨Z512,(R (R Z6825 u24 24) u88 88),Z512,Z512⟩,(R Z1672 u88 88),(R u49 Z2576 49),Z3762⟩,⟨⟨(R Z960 u17 17),Z7131,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u45 Z1892 45),Z2792,(R (R (R (R Z4980 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u87 Z1188 87),Z7455,(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2077,(R u43 Z3018 43),Z5271⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1572,Z7745,Z1572,Z1572⟩,(R u45 (R u43 Z2383 43) 45),Z3498⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R Z1778 u97 97),(R u60 Z2648 60),Z3830⟩,⟨⟨Z998,(R (R (R Z7333 u16 16) u24 24) u88 88),Z998,Z998⟩,Z1967,(R u87 Z2828 87),(R (R Z5002 u12 12) u76 76)⟩,⟨⟨Z1296,Z7537,Z1296,Z1296⟩,(R u109 (R u107 Z2141 107) 109),(R u45 Z3121 45),Z5368⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6458 u24 24) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1604,(R Z7790 u64 64),Z1604,Z1604⟩,Z2481,Z3616⟩,⟨⟨Z724,(R (R Z6945 u64 64) u70 70),Z724,Z724⟩,Z1837,(R u49 Z2694 49),Z3880⟩,⟨⟨(R Z1040 u88 88),(R (R Z7361 u16 16) u64 64),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2021,Z2869,(R (R Z5031 u12 12) u76 76)⟩,⟨⟨Z1407,(R Z7611 u64 64),Z1407,Z1407⟩,(R u43 Z2222 43),(R Z3232 u64 64),(R (R Z5591 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z348 u72 72),Z6779,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1625,(R u49 Z2526 49),Z3682⟩,⟨⟨(R u78 Z807 78),(R Z6995 u70 70),(R u78 Z807 78),(R u78 Z807 78)⟩,Z1875,Z2763,(R (R Z4931 u12 12) u76 76)⟩,⟨⟨Z1102,(R (R Z7411 u24 24) u88 88),Z1102,Z1102⟩,Z2054,(R u113 Z2930 113),(R (R Z5237 u26 26) u90 90)⟩,⟨⟨(R (R Z1464 u76 76) u124 124),(R (R Z7657 u24 24) u88 88),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,Z2242,Z3262,(R (R Z5612 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19495 ok19495)

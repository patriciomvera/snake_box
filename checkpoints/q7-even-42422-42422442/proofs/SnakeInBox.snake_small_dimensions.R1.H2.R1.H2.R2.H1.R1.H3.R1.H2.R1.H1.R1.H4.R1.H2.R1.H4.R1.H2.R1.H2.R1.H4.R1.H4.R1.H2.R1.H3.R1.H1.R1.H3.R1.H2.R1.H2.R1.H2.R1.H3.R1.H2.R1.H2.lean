import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s31389 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 1351813) (lf 7527172385566955733016) (lf 1351813) (lf 1351813)) (node (lf 100344827939109294114897932) (lf 9002803818478277361676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315497005)) (node (node (lf 13490004101) (lf 107212987154460) (lf 13490004101) (lf 13490004101)) (node (lf 16040468623) (lf 9371720695450234617886) (lf 16040468623) (lf 16040468623)) (node (lf 941365585509941392) (lf 127555160834096) (lf 941365585509941392) (lf 941365585509941392)) (lf 1693418338057388088)) (node (node (lf 9346855575561) (lf 1144021520621748288) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124557991190806554) (lf 9371846811632964010042) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272265) (lf 103366038798374) (lf 15101272265) (lf 15101272265)) (lf 3375377)) (node (node (lf 10671546515) (lf 7600896307069098344464) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 140751447679056) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1044942878306795588) (lf 1876163) (lf 1876163)) (lf 3195205))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 10994520700901422022666) (lf 918821190502694940) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854107422429315212) (lf 9529917454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203773452495)) (node (node (lf 13624270987) (lf 123158389325852) (lf 13624270987) (lf 13624270987)) (node (lf 1450157) (lf 7822320294045380313118) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400632852) (lf 15570796648) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 208915397509228)) (node (node (lf 97316511015053) (lf 1008922875703066708) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564735) (lf 7600977398250670227520) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1062952877561839658) (lf 2056413) (lf 2056413)) (lf 3375389)) (node (node (lf 118757524684948) (lf 7822338300747308433424) (lf 118757524684948) (lf 118757524684948)) (node (lf 1630279) (lf 17180983304) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 8707800055974254477374) (lf 7852564549) (lf 7852564549)) (lf 3539277))) (node (node (node (lf 13221568645) (lf 918841536031588368) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 927843783054671900) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 104463537258516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1657385143260282928)) (node (node (lf 112711552835723) (lf 918841537910636588) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824083) (lf 9371783753541599313964) (lf 12550824083) (lf 12550824083)) (node (lf 778263) (lf 17181573200) (lf 778263) (lf 778263)) (lf 9445881521099733975230)) (node (node (lf 12013723795) (lf 7822104113566684741648) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 9371954905720602493000) (lf 1564859) (lf 1564859)) (node (lf 6241820701) (lf 8560145030894435418160) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 1279038238836817932) (lf 1008889885857382424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485861384) (lf 140750105935880) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040911047) (lf 3490135))) (node (node (node (lf 10134610055) (lf 864780748853870616) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 954875276826345500) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448785) (lf 107763145932836) (lf 5436448785) (lf 5436448785)) (lf 2023543)) (node (node (lf 87420906365067) (lf 1008908577555300387) (lf 87420906365067) (lf 87420906365067)) (node (lf 134153036398740) (lf 7822347323339725979692) (lf 134153036398740) (lf 134153036398740)) (node (lf 2023575) (lf 7010555471708161441828) (lf 2023575) (lf 2023575)) (lf 3293443)) (node (node (lf 10268876947) (lf 7379409277394614468624) (lf 10268876947) (lf 10268876947)) (node (lf 175926222979120) (lf 12751364158) (lf 175926222979120) (lf 175926222979120)) (node (lf 12986944728738600517712) (lf 107764756545592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309875)) (node (node (lf 303139) (lf 7822194189957278826520) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 130851279847436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726059) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 1324114368157466630) (lf 7600977376260437671960) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323589) (lf 936852085981970444) (lf 130306155323589) (lf 130306155323589)) (lf 130307833233580)) (node (node (lf 13490135177) (lf 107214866432028) (lf 13490135177) (lf 13490135177)) (node (lf 104465417191566) (lf 7600896314765679738910) (lf 104465417191566) (lf 104465417191566)) (node (lf 696403) (lf 11945836594) (lf 696403) (lf 696403)) (lf 1007723)) (node (node (lf 44531361898505) (lf 1008916280780783688) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816351084699) (lf 9371864826031473524794) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 114361826410534) (lf 1007709) (lf 1007709)) (lf 3490065)) (node (node (lf 1237127) (lf 7379562399781945344016) (lf 1237127) (lf 1237127)) (node (lf 97926681079912863791333380) (lf 5239505895649074839560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1062963873886077008) (lf 1892515) (lf 1892515)) (lf 3375433))) (node (node (node (lf 1409359877) (lf 734170311808974864) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 1144001175226662940) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 846766899428884494) (lf 61028197523471) (lf 61028197523471)) (lf 7449976937)) (node (node (lf 15944059559947) (lf 878307491057238046) (lf 15944059559947) (lf 15944059559947)) (node (lf 1450129) (lf 9371864810638310735902) (lf 1450129) (lf 1450129)) (node (lf 9003002018649834406084) (lf 2097340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089087)) (node (node (lf 114908697043081) (lf 1144030862041055299) (lf 114908697043081) (lf 114908697043081)) (node (lf 69823216705567) (lf 7822347334334842257472) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 855780690384846896) (lf 1728667) (lf 1728667)) (lf 3490077)) (node (node (lf 1269787) (lf 9371873810140984098832) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 846770197561163784) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1153049061109858372) (lf 15638241477) (lf 15638241477)) (lf 3457359))) (node (node (node (lf 11074183301) (lf 1008895936393117712) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 900825483422728220) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465229) (lf 846766899831537684) (lf 5436465229) (lf 5436465229)) (lf 16846332147)) (node (node (lf 112711552835717) (lf 1008913530458210348) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220147) (lf 7822284272944942678060) (lf 16443220147) (lf 16443220147)) (node (lf 103367511432038938879508502) (lf 17181769832) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304358772929)) (node (node (lf 15944596496403) (lf 774698303697944592) (lf 15944596496403) (lf 15944596496403)) (node (lf 17114325179) (lf 9371954907919625748556) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 8560226095687728234544) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 10478164980977407000588) (lf 7084261376612771282968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595131529) (lf 6493893502061884063756) (lf 128106595131529) (lf 128106595131529)) (lf 860261) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 900809545872900120) (lf 13745036271621) (lf 13745036271621)) (node (lf 130303739076749) (lf 1008919572671741980) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 2097190) (lf 6510223377) (lf 6510223377)) (lf 17114783987)) (node (node (lf 9731956871) (lf 1144021520219095098) (lf 9731956871) (lf 9731956871)) (node (lf 16510238870) (lf 9371900847131911159852) (lf 16510238870) (lf 16510238870)) (node (lf 5973385289) (lf 882808892064038948) (lf 5973385289) (lf 5973385289)) (lf 3514795)) (node (node (lf 117108257235077) (lf 9371657637358869921808) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115624304816) (lf 116011094540324) (lf 106115624304816) (lf 106115624304816)) (node (lf 1585320401457315920) (lf 130854501072952) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506491)) (node (node (lf 1351843) (lf 7379535382582227583000) (lf 1351843) (lf 1351843)) (node (lf 8634004080183119200394) (lf 846766899294666764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846250155) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 15637815433) (lf 9371873814539030609944) (lf 15637815433) (lf 15637815433)) (node (lf 130306155323533) (lf 140750105968652) (lf 130306155323533) (lf 130306155323533)) (lf 130307430383788)) (node (node (lf 5033271307) (lf 107215269134364) (lf 5033271307) (lf 5033271307)) (node (lf 130854635831438) (lf 7379562407478526738462) (lf 130854635831438) (lf 130854635831438)) (node (lf 1745107) (lf 13959299128) (lf 1745107) (lf 1745107)) (lf 17114816755)) (node (node (lf 44533509398541) (lf 954875282128011340) (lf 44533509398541) (lf 44533509398541)) (node (lf 9224227824150620029082) (lf 8265096210403906191418) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 679963) (lf 134153036005414) (lf 679963) (lf 679963)) (lf 3277077)) (node (node (lf 31337759285257) (lf 8265006115321614434320) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111478853765) (lf 6493893499862860808200) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 1062977068025610344) (lf 1990851) (lf 1990851)) (lf 3490121))) (node (node (node (lf 2483134469) (lf 107212047613968) (lf 2483134469) (lf 2483134469)) (node (lf 15772115115) (lf 918828887084204060) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 7674638246268285353998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7449944113)) (node (node (lf 42333143965709) (lf 954849988058832926) (lf 42333143965709) (lf 42333143965709)) (node (lf 106114751766673) (lf 9371900839435329765406) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 134153170223166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884494345342271550)) (node (node (lf 7674638247921714299016) (lf 684626310076760080) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106115691405471) (lf 9371900858127027437632) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 1098975073886732336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 2080595979) (lf 711652306021744664) (lf 2080595979) (lf 2080595979)) (node (lf 44535120437257) (lf 7674638242969750470664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8781713142954398154832) (lf 15906676901) (lf 15906676901)) (lf 3391829))) (node (node (node (lf 1105927) (lf 107212584484888) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 1008911876090232860) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523123217) (lf 1044938477575929876) (lf 44535523123217) (lf 44535523123217)) (lf 2007157)) (node (node (lf 918828891648401546) (lf 878307492936286266) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12684927125) (lf 7600959372857044434988) (lf 12684927125) (lf 12684927125)) (node (lf 1777815) (lf 17181818990) (lf 1777815) (lf 1777815)) (lf 141304291655872)) (node (node (lf 46731190542357) (lf 918813493921284112) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325151) (lf 1062926485121818636) (lf 17114325151) (lf 17114325151)) (node (lf 778319) (lf 8707908134668730171440) (lf 778319) (lf 778319)) (lf 3244331)) (node (node (lf 10551960982613777399830) (lf 7822131139562495524888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560226109437932765320) (lf 90169349013516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541542600) (lf 3473761))) (node (node (node (lf 9740205143286557491204) (lf 927848735823216664) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707655931444491223180) (lf 1144037459110920220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 127554758180906) (lf 123709085573321) (lf 123709085573321)) (lf 2023655)) (node (node (lf 13892722831) (lf 927847087293972544) (lf 13892722831) (lf 13892722831)) (node (lf 171528109367320) (lf 7600923351756606799930) (lf 171528109367320) (lf 171528109367320)) (node (lf 794713) (lf 1071960076413943844) (lf 794713) (lf 794713)) (lf 3227913)) (node (node (lf 1237015) (lf 7527046280379342618640) (lf 1237015) (lf 1237015)) (node (lf 140750441906352) (lf 116011631607876) (lf 140750441906352) (lf 140750441906352)) (node (lf 1013431976714764496) (lf 1098992666072973368) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375425)) (node (node (lf 1315075282931302404) (lf 8264979098121896673304) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 42336231399437) (lf 6494019602851450667020) (lf 42336231399437) (lf 42336231399437)) (lf 893035) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 15570600072) (lf 774706000279355420) (lf 15570600072) (lf 15570600072)) (node (lf 8707854109071898132676) (lf 1153051256375050252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449927759)) (node (node (lf 11476770955) (lf 113262784528412) (lf 11476770955) (lf 11476770955)) (node (lf 4362477613) (lf 8265006123018195828766) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 2097208) (lf 1744981) (lf 1744981)) (lf 16846250171)) (node (node (lf 10035389090457605750796) (lf 1144026468625399884) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106115557187757) (lf 7600959383852160712768) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608356753915930) (lf 8707655929791062081578) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424537)) (node (node (lf 10330573028832560988168) (lf 7822320286348798918672) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7822338331541218279556) (lf 12617580552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 1099008064067895404) (lf 7047258149) (lf 7047258149)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 837748700024881168) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1144008871808172060) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 1062952875682791438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7315529777)) (node (node (lf 80999653353768227677749252) (lf 864785697394393132) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1378164161560985618) (lf 7527109346167288709164) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 729111) (lf 17181474884) (lf 729111) (lf 729111)) (lf 141304358953199)) (node (node (lf 1543675923) (lf 7084234350616960499728) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 7822347338732888768584) (lf 17114341567) (lf 17114341567)) (node (lf 794717) (lf 1044938479454978096) (lf 794717) (lf 794717)) (lf 3178789)) (node (node (lf 12550660251) (lf 900803493189877784) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485877828) (lf 936852085713534984) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1153055660595642472) (lf 7449927719) (lf 7449927719)) (lf 3539285))) (node (node (node (lf 4764852231) (lf 774708756306296856) (lf 4764852231) (lf 4764852231)) (node (lf 103915460059277) (lf 954873077803057180) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 96768029491236) (lf 53331750395977) (lf 53331750395977)) (lf 958549)) (node (node (lf 43432789811215) (lf 954865381221548067) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366039732372) (lf 7600977387255553949740) (lf 103366039732372) (lf 103366039732372)) (node (lf 2023647) (lf 846770199440212004) (lf 2023647) (lf 2023647)) (lf 3195139)) (node (node (lf 10182981046451145187346) (lf 1143993478645252112) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1441187619047669808) (lf 679992) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 9003074054247129382960) (lf 1827023) (lf 1827023)) (lf 3211569)) (node (node (lf 999903581552459926) (lf 7084324427007554584600) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663051) (lf 12617613324) (lf 1663051) (lf 1663051)) (lf 7449960491) (lf 3162467))) (node (node (node (lf 9731907717) (lf 1144003925751349272) (lf 9731907717) (lf 9731907717)) (node (lf 12819243179) (lf 7527046288075924013086) (lf 12819243179) (lf 12819243179)) (node (lf 114912724066449) (lf 97868346441776) (lf 114912724066449) (lf 114912724066449)) (lf 7852466233)) (node (node (lf 113810124955783) (lf 954868679756505152) (lf 113810124955783) (lf 113810124955783)) (node (lf 11585104751532957909034) (lf 7527172404258653405242) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 729113) (lf 8707800041680603316260) (lf 729113) (lf 729113)) (lf 3244301)) (node (node (lf 2080563207) (lf 9371720687753653223440) (lf 2080563207) (lf 2080563207)) (node (lf 614467) (lf 127555966140499) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 882809993186279486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497)) (node (node (lf 10773348923200854310916) (lf 7600923333064909127704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551661581) (lf 792710503989641228) (lf 59928551661581) (lf 59928551661581)) (lf 893005) (lf 3408249))))) (node (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 161630826807302) (lf 7600959361861928157208) (lf 161630826807302) (lf 161630826807302)) (node (lf 130306155323595) (lf 103363488710668) (lf 130306155323595) (lf 130306155323595)) (lf 130307900154029)) (node (node (lf 10268844169) (lf 94568939094044) (lf 10268844169) (lf 10268844169)) (node (lf 12819193999) (lf 7084387480700872769566) (lf 12819193999) (lf 12819193999)) (node (lf 1008921229322190992) (lf 129754184122416) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1693417238545760312)) (node (node (lf 26939175854093) (lf 918844288233209928) (lf 26939175854093) (lf 26939175854093)) (node (lf 105016045559979) (lf 7600977394952135344186) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272217) (lf 12616925222) (lf 15101272217) (lf 15101272217)) (lf 3408145)) (node (node (lf 1237139) (lf 7822257235954015617040) (lf 1237139) (lf 1237139)) (node (lf 46734412161093) (lf 1062977069569114216) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1071964476071067716) (lf 1925351) (lf 1925351)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 927828389891653660) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898083468) (lf 12617629710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718439)) (node (node (lf 11476885643) (lf 139651063988252) (lf 11476885643) (lf 11476885643)) (node (lf 12953460909) (lf 8265042151815214858270) (lf 12953460909) (lf 12953460909)) (node (lf 134704738771141) (lf 15839232108) (lf 134704738771141) (lf 134704738771141)) (lf 208915397509212)) (node (node (lf 114908697059469) (lf 1008922877850550356) (lf 114908697059469) (lf 114908697059469)) (node (lf 35738356244511) (lf 7822338327135587500096) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 8560145027595900534826) (lf 1810587) (lf 1810587)) (lf 3391773)) (node (node (lf 972861642219094152) (lf 8265060158517142978576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5302198343) (lf 846766899026231304) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 8707908142365311565886) (lf 6778560549) (lf 6778560549)) (lf 3359055))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 954865381221548060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 114359142055956) (lf 1712209) (lf 1712209)) (lf 1657385142991847472)) (node (node (lf 95117487743109) (lf 927848737165393964) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308986035) (lf 7379562415175108132908) (lf 16308986035) (lf 16308986035)) (node (lf 974919) (lf 129757942218856) (lf 974919) (lf 974919)) (lf 9445881521099197104318)) (node (node (lf 12013756563) (lf 8264825971336519286800) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 7822347340931912024140) (lf 12819325087) (lf 12819325087)) (node (lf 761933) (lf 8707718983484380266544) (lf 761933) (lf 761933)) (lf 3326245)) (node (node (lf 10478164980977407000588) (lf 1143997876691763224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 114912455614661) (lf 1153035862943596552) (lf 114912455614661) (lf 114912455614661)) (lf 1108016365787996358) (lf 3359067))) (node (node (node (lf 13355835527) (lf 864774695835664408) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511117) (lf 1008918473160097820) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223433) (lf 129753378816036) (lf 6510223433) (lf 6510223433)) (lf 974963)) (node (node (lf 9731956875) (lf 1008908582051905594) (lf 9731956875) (lf 9731956875)) (node (lf 12752142486) (lf 8265069181109560524844) (lf 12752142486) (lf 12752142486)) (node (lf 9076798002143725928598) (lf 8707655926492527198244) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3318163)) (node (node (lf 117108257235091) (lf 7526983229984559317008) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691421873) (lf 13154017348) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517712) (lf 114361826410552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178809)) (node (node (lf 319523) (lf 8264916047727113371672) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 17181016076) (lf 13893214411) (lf 13893214411)) (lf 16846282987) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 7822338305145354944536) (lf 11879620745) (lf 11879620745)) (node (lf 114912724033677) (lf 1044938477039058956) (lf 114912724033677) (lf 114912724033677)) (lf 1067481769849749676)) (node (node (lf 7379382255801213173892) (lf 105557411520540) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130854635831466) (lf 7822257243650597011486) (lf 130854635831466) (lf 130854635831466)) (node (lf 680003) (lf 104465550524466) (lf 680003) (lf 680003)) (lf 1007675)) (node (node (lf 44533509398543) (lf 1144024269602144328) (lf 44533509398543) (lf 44533509398543)) (node (lf 138001260109995) (lf 7822347331036307374138) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 127555966140454) (lf 761883) (lf 761883)) (lf 3522833)) (node (node (lf 1253401) (lf 7527136352371890192400) (lf 1253401) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 6493884492663606050824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1071971073140834384) (lf 1990891) (lf 1990891)) (lf 3408201))) (node (node (node (lf 2483101701) (lf 684626312694005776) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 837764092583575580) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 103363622780942) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449976913)) (node (node (lf 24740152582155) (lf 927848736225869854) (lf 24740152582155) (lf 24740152582155)) (node (lf 12953460881) (lf 7822347315643144585246) (lf 12953460881) (lf 12953460881)) (node (lf 8117540287063797563540) (lf 114361960628286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 14093884496544902529118)) (node (node (lf 114910844559501) (lf 1144030866671910996) (lf 114910844559501) (lf 114910844559501)) (node (lf 1432213955031851066) (lf 8265069192104676802624) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 2056395) (lf 936845484885475376) (lf 2056395) (lf 2056395)) (lf 3522845)) (node (node (lf 2080612379) (lf 8265096187314162008080) (lf 2080612379) (lf 2080612379)) (node (lf 8486430125394151096454) (lf 792708304966385672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 8707908152260916215888) (lf 15638241445) (lf 15638241445)) (lf 3490127))) (node (node (node (lf 13221666949) (lf 1008913528579162128) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786292748) (lf 918839882200645660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523155985) (lf 103364025434132) (lf 44535523155985) (lf 44535523155985)) (lf 16443662515)) (node (node (lf 774698310208405636) (lf 1144008874291871788) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12013838485) (lf 8265006130714777223212) (lf 12013838485) (lf 12013838485)) (node (lf 1777875) (lf 134156257230956) (lf 1777875) (lf 1777875)) (lf 17249059040)) (node (node (lf 46730922074131) (lf 837748699420655632) (lf 46730922074131) (lf 46730922074131)) (node (lf 140200551866527) (lf 8265096221399022469198) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 8707800048277673082928) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 1279072873654419468) (lf 7379409281792660979736) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128107132035209) (lf 846754804666581004) (lf 128107132035209) (lf 128107132035209)) (lf 7047258185) (lf 3375457))) (node (node (node (lf 40133852274697) (lf 900803493190197272) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884109) (lf 1144027563506122780) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858317001) (lf 96768432144426) (lf 114912858317001) (lf 114912858317001)) (lf 2023667)) (node (node (lf 113809185431687) (lf 900825489529700416) (lf 113809185431687) (lf 113809185431687)) (node (lf 16510337174) (lf 9371954890327439704108) (lf 16510337174) (lf 16510337174)) (node (lf 729173) (lf 936852087592583204) (lf 729173) (lf 729173)) (lf 3547567)) (node (node (lf 14295441557) (lf 6862963493724590800912) (lf 14295441557) (lf 14295441557)) (node (lf 1153027620231151792) (lf 14161510438) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345474257) (lf 17181409336) (lf 141302345474257) (lf 141302345474257)) (lf 3244351)) (node (node (lf 1400995) (lf 7527109335172172431384) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 7231862344203410636812) (lf 1679437) (lf 1679437)) (lf 15772246187) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 11812503688) (lf 8265096191712208519192) (lf 11812503688) (lf 11812503688)) (node (lf 130306960629957) (lf 1153029266142167052) (lf 130306960629957) (lf 130306960629957)) (lf 1957999)) (node (node (lf 2885804043) (lf 109964249595932) (lf 2885804043) (lf 2885804043)) (node (lf 130854635782286) (lf 7527136360068471586846) (lf 130854635782286) (lf 130854635782286)) (node (lf 1728707) (lf 15570108472) (lf 1728707) (lf 1728707)) (lf 17114816747)) (node (node (lf 44533509398537) (lf 954875276826345539) (lf 44533509398537) (lf 44533509398537)) (node (lf 9224227824150619963546) (lf 9371900854828492554298) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007691) (lf 792726996664057898) (lf 1007691) (lf 1007691)) (lf 3293461)) (node (node (lf 10330428896601853558792) (lf 9371810759746200797200) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125908377247941) (lf 846754804398145544) (lf 125908377247941) (lf 125908377247941)) (node (lf 1597603) (lf 1071984267280367720) (lf 1597603) (lf 1597603)) (lf 3539273))) (node (node (node (lf 4630618117) (lf 774708755769425936) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 927836086473162780) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644899552838074382) (lf 882808890587643918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7449747505)) (node (node (lf 42334217707533) (lf 954870333990141982) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953460881) (lf 9371954882630858309662) (lf 12953460881) (lf 12953460881)) (node (lf 729171) (lf 17181425726) (lf 729171) (lf 729171)) (lf 115457101795695841518534718)) (node (node (lf 936845489248256140) (lf 5829855753602429288464) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 140200686117051) (lf 9371954901322555981888) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 140749299974192) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 3959676955) (lf 774702701744455704) (lf 3959676955) (lf 3959676955)) (node (lf 57730333745221) (lf 8560081958509419560968) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 1153051260938453072) (lf 16443547845) (lf 16443547845)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 734173610880778264) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577771) (lf 1144019866924613660) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223439) (lf 1153049057888632852) (lf 6510223439) (lf 6510223439)) (lf 958579)) (node (node (lf 918828891447050372) (lf 900827140340645946) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443220133) (lf 7822320301741961707564) (lf 16443220133) (lf 16443220133)) (node (lf 1728711) (lf 17181868148) (lf 1728711) (lf 1728711)) (lf 141304291655872)) (node (node (lf 46730922074117) (lf 927820693310242832) (lf 46730922074117) (lf 46730922074117)) (node (lf 17114325151) (lf 1062965519932293132) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 8781695110963702595632) (lf 1040479) (lf 1040479)) (lf 3260715)) (node (node (lf 10551960982613777399822) (lf 8264852997332330070040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262138234951729288) (lf 93467883945996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1925227) (lf 3490145))) (node (node (node (lf 9731907719) (lf 954870333587488792) (lf 9731907719) (lf 9731907719)) (node (lf 8707709976289488486540) (lf 6862963501421172195358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858284177) (lf 129753781469226) (lf 114912858284177) (lf 114912858284177)) (lf 7986913337)) (node (node (lf 10671480971) (lf 927848738507571264) (lf 10671480971) (lf 10671480971)) (node (lf 1531963) (lf 7822284280641524072506) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 140750106165284) (lf 6510288921) (lf 6510288921)) (lf 3293449)) (node (node (lf 2080579607) (lf 7600833256674315042832) (lf 2080579607) (lf 2080579607)) (node (lf 1597507) (lf 114361826435152) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942040) (lf 1062977062656868408) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408193)) (node (node (lf 1315106069726666786) (lf 9371783742546483036184) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 59928551710733) (lf 765688906225369100) (lf 59928551710733) (lf 59928551710733)) (lf 7315742797) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 15570698376) (lf 837756396002066460) (lf 15570698376) (lf 15570698376)) (node (lf 8117504253868195217548) (lf 1153055654421626892) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523735119)) (node (node (lf 13624254603) (lf 116559171977244) (lf 13624254603) (lf 13624254603)) (node (lf 3288702993) (lf 9371810767442782191646) (lf 3288702993) (lf 3288702993)) (node (lf 64327135043605) (lf 12752224318) (lf 64327135043605) (lf 64327135043605)) (lf 1144052310303654074)) (node (node (lf 10035389090457605750792) (lf 954876383787122766) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685107373) (lf 7822320312737077985344) (lf 12685107373) (lf 12685107373)) (node (lf 1827037) (lf 882808892466692138) (lf 1827037) (lf 1827037)) (lf 3473689)) (node (node (lf 10330573028832560971784) (lf 8265042144118633463824) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412634141899923931268) (lf 114358336749576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 140753327587436) (lf 7852630117) (lf 7852630117)) (lf 3440973))) (node (node (node (lf 9463472261) (lf 878304191582781456) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 864793387331960860) (lf 59926672416811) (lf 59926672416811)) (node (lf 8191291231262545068174) (lf 1071960074937548814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7047094321)) (node (node (lf 81000834017446539126980612) (lf 878307491996762156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1532083) (lf 7600896322462261133356) (lf 1532083) (lf 1532083)) (node (lf 680007) (lf 127557308317776) (lf 680007) (lf 680007)) (lf 141304358953151)) (node (node (lf 3422724115) (lf 7379382255796850196496) (lf 3422724115) (lf 3422724115)) (node (lf 12953575583) (lf 9371873840927309676616) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 1062952877964492848) (lf 6510321693) (lf 6510321693)) (lf 3195173)) (node (node (lf 12550627475) (lf 918817891967795224) (lf 12550627475) (lf 12550627475)) (node (lf 99135164195684672269221896) (lf 1044938476770623496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1153055660864077932) (lf 16040927463) (lf 16040927463)) (lf 3359063))) (node (node (node (lf 9597689991) (lf 878296495538143256) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884139) (lf 1008916274136809500) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436448841) (lf 11006312484) (lf 5436448841) (lf 5436448841)) (lf 16443662549)) (node (node (lf 43432789794827) (lf 954865386523361338) (lf 43432789794827) (lf 43432789794827)) (node (lf 134153036513444) (lf 7822338316140471222316) (lf 134153036513444) (lf 134153036513444)) (node (lf 1826967) (lf 7010528450110397169700) (lf 1826967) (lf 1826967)) (lf 3227907)) (node (node (lf 10182981044251920580612) (lf 6346391609265000529936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926223028280) (lf 1540179) (lf 175926223028280) (lf 175926223028280)) (node (lf 2089183) (lf 1153055656837546032) (lf 2089183) (lf 2089183)) (lf 3162419)) (node (node (lf 999903581552459918) (lf 7379472332187444281368) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302231115) (lf 107761535320076) (lf 5302231115) (lf 5302231115)) (lf 16040960235) (lf 3195235))) (node (node (node (lf 110510650499205) (lf 1144021517937393688) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879669903) (lf 7600833264370896437278) (lf 11879669903) (lf 11879669903)) (node (lf 123709085556881) (lf 11811618864) (lf 123709085556881) (lf 123709085556881)) (lf 1693418338862825560)) (node (node (lf 13892837519) (lf 954870336271843392) (lf 13892837519) (lf 13892837519)) (node (lf 11585104751532957909018) (lf 7600959380553625829434) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272277) (lf 1153035864822644772) (lf 15101272277) (lf 15101272277)) (lf 3293453)) (node (node (lf 10268893331) (lf 7084387473004291375120) (lf 10268893331) (lf 10268893331)) (node (lf 1614019) (lf 130856045215854) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1044939579771912254) (lf 1892581) (lf 1892581)) (lf 3522881)) (node (node (lf 1417381) (lf 7822284261949826400280) (lf 1417381) (lf 1417381)) (node (lf 100344827939109294114947140) (lf 846773496364531724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 892973) (lf 3424633))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 7822320290746845429784) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871749) (lf 1062926485121597452) (lf 130305886871749) (lf 130305886871749)) (lf 130307497500845)) (node (node (lf 110511187435657) (lf 107213926793244) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040583339) (lf 7379535385880762466334) (lf 16040583339) (lf 16040583339)) (node (lf 1008921229322158224) (lf 134152230699056) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2056315)) (node (node (lf 44531361898509) (lf 927851487487967304) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916399583387) (lf 7822338323837052616762) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564270233) (lf 104466221613094) (lf 14564270233) (lf 14564270233)) (lf 3440913)) (node (node (lf 10671546503) (lf 8264979093723850162192) (lf 10671546503) (lf 10671546503)) (node (lf 55530505183301) (lf 1071986467847127148) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 1098986073835339844) (lf 1990887) (lf 1990887)) (lf 3293509))) (node (node (node (lf 1089541) (lf 107212584542232) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 954849988058529820) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 61028331806735) (lf 114358739402766) (lf 61028331806735) (lf 61028331806735)) (lf 17114718415)) (node (node (lf 13624500363) (lf 878304192522305566) (lf 13624500363) (lf 13624500363)) (node (lf 11879686289) (lf 9371846796239801221150) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 15973449838) (lf 119311307415701) (lf 119311307415701)) (lf 208915397443676)) (node (node (lf 114908697059465) (lf 1144030862041055267) (lf 114908697059465) (lf 114908697059465)) (node (lf 69823350956091) (lf 8265060184905422045248) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 8707718980185845383210) (lf 2056415) (lf 2056415)) (lf 3440925)) (node (node (lf 118757524684936) (lf 9371864802941729341456) (lf 118757524684936) (lf 118757524684936)) (node (lf 6912811079) (lf 7231862342004387381256) (lf 6912811079) (lf 6912811079)) (node (lf 15906709733) (lf 8707800059272789360708) (lf 15906709733) (lf 15906709733)) (lf 3408207))) (node (node (node (lf 11074117765) (lf 954852740864573456) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 1008908577555300380) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 129752305074196) (lf 44535523156041) (lf 44535523156041)) (lf 1657384043480219696)) (node (node (lf 112709673787525) (lf 954870334929666092) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685041829) (lf 7527136367765052981292) (lf 12685041829) (lf 12685041829)) (node (lf 581655) (lf 130857453863016) (lf 581655) (lf 581655)) (lf 9445881518900173848766)) (node (node (lf 7748434236364146507923) (lf 9371630615761105649680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 8265096220299510841420) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 7674728336952530599984) (lf 6241755165) (lf 6241755165)) (lf 3162407)) (node (node (lf 1279072873654468628) (lf 6346391613663047041048) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 128107132035269) (lf 1153049057083326472) (lf 128107132035269) (lf 128107132035269)) (lf 1908841) (lf 3391835))) (node (node (node (lf 1122313) (lf 878307490654584856) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 1144026463994478620) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750363153) (lf 17181212708) (lf 53331750363153) (lf 53331750363153)) (lf 1040503)) (node (node (lf 113809185431691) (lf 1008913531397734458) (lf 113809185431691) (lf 113809185431691)) (node (lf 16510337202) (lf 9371873825534146887724) (lf 16510337202) (lf 16510337202)) (node (lf 1777753) (lf 103365099323428) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 14295408787) (lf 7822131135164449013776) (lf 14295408787) (lf 14295408787)) (node (lf 141300197744829) (lf 15838576723) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457348696) (lf 127555966140472) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359035)) (node (node (lf 352291) (lf 9371720692151699734552) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 6272631652368769122316) (lf 15772262603) (lf 15772262603)) (lf 16040943819) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 15637815461) (lf 9371864807339775852568) (lf 15637815461) (lf 15637815461)) (node (lf 130306960662733) (lf 1062952875548573708) (lf 130306960662733) (lf 130306960662733)) (lf 130307833036972)) (node (node (lf 1006739467) (lf 105564055535644) (lf 1006739467) (lf 1006739467)) (node (lf 130853696258190) (lf 8264979101420431556638) (lf 130853696258190) (lf 130853696258190)) (node (lf 942163) (lf 17181327410) (lf 942163) (lf 942163)) (lf 8523833403)) (node (node (lf 26939175837705) (lf 927853686511222860) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010609527555859234970) (lf 8265069188806141919290) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 680011) (lf 129754989428774) (lf 680011) (lf 680011)) (lf 3178773)) (node (node (lf 31337759301653) (lf 7600923328666862616592) (lf 31337759301653) (lf 31337759301653)) (node (lf 97926681115943859833552900) (lf 846753704886501384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1098992670905106512) (lf 1925315) (lf 1925315)) (lf 3424585))) (node (node (node (lf 4630585349) (lf 878285499884830736) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431499) (lf 864785690750451740) (lf 102815948431499) (lf 102815948431499)) (node (lf 100948774286038799349235726) (lf 846770197963816974) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7449976881)) (node (node (lf 24740957888523) (lf 954849988058570782) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953460909) (lf 8265069173412979130398) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406036) (lf 127556100358206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 14093884496544902398014)) (node (node (lf 792713258540826760) (lf 1144037461594194016) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953575611) (lf 9371873836529263165504) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 1044931877552980016) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 3959660571) (lf 9371900831738748370960) (lf 3959660571) (lf 3959660571)) (node (lf 1646665) (lf 846773496096096264) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8781695128555888640080) (lf 16443613413) (lf 16443613413)) (lf 3539279))) (node (node (node (lf 13221798021) (lf 1144021517400522768) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 927847081589604380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 882808890990297108) (lf 53331750412361) (lf 53331750412361)) (lf 16846315699)) (node (node (lf 918813498284261508) (lf 1144021519279570988) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443138213) (lf 9371810775139363586092) (lf 16443138213) (lf 16443138213)) (node (lf 1777863) (lf 17181802604) (lf 1777863) (lf 1777863)) (lf 17249059008)) (node (node (lf 46731190509587) (lf 864770297587531792) (lf 46731190509587) (lf 46731190509587)) (node (lf 1564831) (lf 9371900865823608832078) (lf 1564831) (lf 1564831)) (node (lf 14832804045) (lf 8781587024572645507120) (lf 14832804045) (lf 14832804045)) (lf 3162411)) (node (node (lf 1302559) (lf 7526983234382605828120) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769540) (lf 7674485122781442850828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 860233) (lf 3408225))) (node (node (node (lf 9739988966106397196292) (lf 900827138058944536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6936768500368374268044) (lf 1008922871206674460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 11408965674) (lf 123709085573325) (lf 123709085573325)) (lf 17114783975)) (node (node (lf 10671497359) (lf 900827140743299136) (lf 10671497359) (lf 10671497359)) (node (lf 135252682358934) (lf 7379562422871689527354) (lf 135252682358934) (lf 135252682358934)) (node (lf 5973385241) (lf 1044938478649671716) (lf 5973385241) (lf 5973385241)) (lf 3178761)) (node (node (lf 14295408773) (lf 7084324422609508073488) (lf 14295408773) (lf 14295408773)) (node (lf 140750441922748) (lf 792726998475997226) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345441489) (lf 140750239547448) (lf 141302345441489) (lf 141302345441489)) (lf 3309887)) (node (node (lf 1466531) (lf 7600896311467144855576) (lf 1466531) (lf 1466531)) (node (lf 59928820162635) (lf 8707601870102859120652) (lf 59928820162635) (lf 59928820162635)) (lf 9224444023324234301610) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 15570698404) (lf 9371900836136794882072) (lf 15570698404) (lf 15570698404)) (node (lf 130305886822541) (lf 8707800028486463782924) (lf 130305886822541) (lf 130305886822541)) (lf 7449960527)) (node (node (lf 9597722763) (lf 112163272884252) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 7600923336363444011038) (lf 1450033) (lf 1450033)) (node (lf 1990867) (lf 15838576696) (lf 1990867) (lf 1990867)) (lf 17114816699)) (node (node (lf 10035244958226898321416) (lf 954875284275494988) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 846773498377797674) (lf 614427) (lf 614427)) (lf 3375385)) (node (node (lf 10330573011789929414664) (lf 7527172381168909221904) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747289221) (lf 96766150443016) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1099005865044639848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363))) (node (node (node (lf 2483200005) (lf 878296495001272336) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 954857684640038940) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 936852086116188174) (lf 131405532717199) (lf 131405532717199)) (lf 7315726417)) (node (node (lf 42333143932933) (lf 1008913529518686238) (lf 42333143932933) (lf 42333143932933)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 114362363281476) (lf 729159) (lf 729159)) (lf 141304358985975)) (node (node (lf 936845489248256136) (lf 6346364587667236257808) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1581247) (lf 7600977402648716738632) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 882808892869345328) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 10671579283) (lf 837753097467166744) (lf 10671579283) (lf 10671579283)) (node (lf 57729259970569) (lf 1044909887320424456) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 8781713156148537688168) (lf 15369543845) (lf 15369543845)) (lf 3473749))) (node (node (node (lf 2617319431) (lf 878288798956634136) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 918844280247222300) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412305) (lf 11006165028) (lf 53331750412305) (lf 53331750412305)) (lf 7852679253)) (node (node (lf 918828891648401540) (lf 918841538850160698) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443220117) (lf 8265042159511796252716) (lf 16443220117) (lf 16443220117)) (node (lf 2023635) (lf 103365099175972) (lf 2023635) (lf 2023635)) (lf 17248813248)) (node (node (lf 46731190509573) (lf 954842291477118992) (lf 46731190509573) (lf 46731190509573)) (node (lf 1581121) (lf 1071933684510777356) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1153049059767681072) (lf 778271) (lf 778271)) (lf 3457325)) (node (node (lf 10551960982613777367054) (lf 9371657641756916432920) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769480) (lf 96766418878476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742795) (lf 3514795))) (node (node (node (lf 10268778631) (lf 1008895936929988632) (lf 10268778631) (lf 10268778631)) (node (lf 8707709974640019669132) (lf 7084324430306089467934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573265) (lf 134151828045866) (lf 123709085573265) (lf 123709085573265)) (lf 7986815033)) (node (node (lf 113810124955787) (lf 954868679756480547) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638576115755) (lf 8265006138411358617658) (lf 34638576115755) (lf 34638576115755)) (node (lf 729161) (lf 8707718976887310499876) (lf 729161) (lf 729161)) (lf 3178765)) (node (node (lf 1677910023) (lf 7822194185559232315408) (lf 1677910023) (lf 1677910023)) (node (lf 565315) (lf 116012436914256) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 140753058463800) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3440961)) (node (node (lf 10773348923200854310916) (lf 7379562404179991855128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162629) (lf 846770197829599244) (lf 59928820162629) (lf 59928820162629)) (lf 893029) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 127555161325704) (lf 864777994168942620) (lf 127555161325704) (lf 127555161325704)) (node (lf 8707800064226900869260) (lf 90169483231246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773485263)) (node (node (lf 10403045515) (lf 116561319460892) (lf 10403045515) (lf 10403045515)) (node (lf 4362477585) (lf 7527172388865490616350) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632900) (lf 13154877508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8255348845)) (node (node (lf 10035389090457605734408) (lf 1008919579315667022) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953559213) (lf 8265042170506912530496) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 936852087995236394) (lf 1810643) (lf 1810643)) (lf 3490073)) (node (node (lf 84122707067016) (lf 9371846788543219826704) (lf 84122707067016) (lf 84122707067016)) (node (lf 8412670170696942895236) (lf 129751499767816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 140753461805166) (lf 7315693637) (lf 7315693637)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 864780748316999696) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 900822184887795740) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 96766955749396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1657385143260479568)) (node (node (lf 95117487743115) (lf 900814494413422636) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466515) (lf 7822257251347178405932) (lf 1466515) (lf 1466515)) (node (lf 974931) (lf 129756331606096) (lf 974931) (lf 974931)) (lf 141304358887615)) (node (node (lf 10403094675) (lf 7526956208386795044880) (lf 10403094675) (lf 10403094675)) (node (lf 17114341567) (lf 8265096218100487585864) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 1071960077219250224) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 12550627467) (lf 927825091356753944) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527523827993837576) (lf 1062952875280138248) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577798375) (lf 3408215))) (node (node (node (lf 10134560903) (lf 878304192119652376) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 1144024264971190300) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223437) (lf 12617809956) (lf 6510223437) (lf 6510223437)) (lf 16443547861)) (node (node (lf 43432789794823) (lf 954865381221621818) (lf 43432789794823) (lf 43432789794823)) (node (lf 134153036513428) (lf 8265060173910305767468) (lf 134153036513428) (lf 134153036513428)) (node (lf 2023623) (lf 8707628904894762926116) (lf 2023623) (lf 2023623)) (lf 3252619)) (node (node (lf 10182981046450943836164) (lf 6862900443329807499280) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926223028272) (lf 1728700) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826975) (lf 882808893003563058) (lf 1826975) (lf 1826975)) (lf 3227955)) (node (node (lf 999903581552427150) (lf 7527046284777389129752) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5167996939) (lf 114358605185036) (lf 5167996939) (lf 5167996939)) (lf 16846266603) (lf 3228003))) (node (node (node (lf 10268778629) (lf 86863767650332) (lf 10268778629) (lf 10268778629)) (node (lf 16040468651) (lf 7822194193255813709854) (lf 16040468651) (lf 16040468651)) (node (lf 123709085524113) (lf 12617908272) (lf 123709085524113) (lf 123709085524113)) (lf 1693418338862825528)) (node (node (lf 7600770206283894702214) (lf 1008911880586788928) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11585104751532957843482) (lf 7822320309438543102010) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564368585) (lf 103365501861926) (lf 14564368585) (lf 14564368585)) (lf 3244303)) (node (node (lf 10671562903) (lf 7379535378184181071888) (lf 10671562903) (lf 10671562903)) (node (lf 1630403) (lf 17181597884) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 140750240579646) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 11611185285) (lf 8265006119719660945432) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114947084) (lf 7674638245168773726220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315497005) (lf 3449251))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 1324114368157466630) (lf 9371846792941266337816) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871693) (lf 882808890453426188) (lf 130305886871693) (lf 130305886871693)) (lf 130307833233612)) (node (node (lf 13490069641) (lf 102265520603164) (lf 13490069641) (lf 13490069641)) (node (lf 16040419471) (lf 7527109338470707314718) (lf 16040419471) (lf 16040419471)) (node (lf 1008921229187940496) (lf 17181311024) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1040507)) (node (node (lf 26939175854089) (lf 954873085252239432) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001528610987) (lf 8265060181606887161914) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 107764756545574) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 1302679) (lf 9371783738148436525072) (lf 1302679) (lf 1302679)) (node (lf 55531042054213) (lf 140753461166163) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892547) (lf 1044949475376562256) (lf 1892547) (lf 1892547)) (lf 3342661))) (node (node (node (lf 872488965) (lf 684626310546522128) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 1008893184392282140) (lf 12550774955) (lf 12550774955)) (node (lf 43435743043599) (lf 17181032462) (lf 43435743043599) (lf 43435743043599)) (lf 1144045712696983758)) (node (node (lf 1155085) (lf 864780749256523806) (lf 1155085) (lf 1155085)) (node (lf 1581233) (lf 7822338308443889827870) (lf 1581233) (lf 1581233)) (node (lf 134704470204565) (lf 16376103028) (lf 134704470204565) (lf 134704470204565)) (lf 208914994790492)) (node (node (lf 114910844559503) (lf 1144030864524427348) (lf 114910844559503) (lf 114910844559503)) (node (lf 69823350956063) (lf 9371864829330008408128) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 8707664940288851722288) (lf 2056403) (lf 2056403)) (lf 3473693)) (node (node (lf 118757524668552) (lf 7822347307946563190800) (lf 118757524668552) (lf 118757524668552)) (node (lf 13893181639) (lf 103363220127752) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 1153035866970128452) (lf 16443580645) (lf 16443580645)) (lf 3440975))) (node (node (node (lf 13221601413) (lf 954870333050617872) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 1144016568389681180) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 17181081620) (lf 53331750412365) (lf 53331750412365)) (lf 7852679219)) (node (node (lf 112711552868493) (lf 1008900885470511148) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685041813) (lf 7600923344060025405484) (lf 12685041813) (lf 12685041813)) (node (lf 974871) (lf 134155988795496) (lf 974871) (lf 974871)) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 711647907975233552) (lf 1220629) (lf 1220629)) (node (lf 12819325087) (lf 9371900864724097204300) (lf 12819325087) (lf 12819325087)) (node (lf 761885) (lf 8560172052492199690288) (lf 761885) (lf 761885)) (lf 3211559)) (node (node (lf 1279072873654468620) (lf 6862900447727854010392) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 114912455598217) (lf 78074720927756) (lf 114912455598217) (lf 114912455598217)) (lf 860263) (lf 3490139))) (node (node (node (lf 13745036271623) (lf 900803493189935128) (lf 13745036271623) (lf 13745036271623)) (node (lf 130304007577741) (lf 954876376337989660) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416017) (lf 1540134) (lf 5436416017) (lf 5436416017)) (lf 974951)) (node (node (lf 87420906365063) (lf 1144016570873266234) (lf 87420906365063) (lf 87420906365063)) (node (lf 135252682358934) (lf 8265096202707324796972) (lf 135252682358934) (lf 135252682358934)) (node (lf 6510288981) (lf 1062939679261130788) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 10268876933) (lf 8264852992934283558928) (lf 10268876933) (lf 10268876933)) (node (lf 141300197728433) (lf 2097235) (lf 141300197728433) (lf 141300197728433)) (node (lf 1585320401457348688) (lf 129754989428792) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391803)) (node (node (lf 417827) (lf 7084387477402337886232) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 6493992581253686394892) (lf 13893197963) (lf 13893197963)) (lf 16040943787) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 15637717129) (lf 7822347312344609701912) (lf 15637717129) (lf 15637717129)) (node (lf 121510062301325) (lf 1071960074803331084) (lf 121510062301325) (lf 121510062301325)) (lf 1067481769849749676)) (node (node (lf 2885787659) (lf 105557613084700) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176731369614) (lf 9371783745845017919518) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 679955) (lf 1540152) (lf 679955) (lf 679955)) (lf 8255332411)) (node (node (lf 44531361882121) (lf 954875276826345507) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150620029098) (lf 9371873833230728282170) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007699) (lf 130854501072934) (lf 1007699) (lf 1007699)) (lf 3227925)) (node (node (lf 31337759301641) (lf 7822284257551779889168) (lf 31337759301641) (lf 31337759301641)) (node (lf 117111747322053) (lf 7231754255613330292744) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 140751448539216) (lf 1925283) (lf 1925283)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 89619861569552) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 900814488306286620) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 846773496498749454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449944145)) (node (node (lf 24740957921293) (lf 954852741804097566) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 8265096195010743402526) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 129755123646526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884496544365527102)) (node (node (lf 936828446616682632) (lf 1144037463741677664) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953575611) (lf 8265096213702441074752) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 1062946276330897456) (lf 2056347) (lf 2056347)) (lf 3408159)) (node (node (lf 2080595987) (lf 9371954874934276915216) (lf 2080595987) (lf 2080595987)) (node (lf 57729796874309) (lf 7231916385199915925512) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1153049061915164752) (lf 15906676933) (lf 15906676933)) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 89620398440472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511147) (lf 954868679756480540) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465225) (lf 936852086518841364) (lf 5436465225) (lf 5436465225)) (lf 9224480056519836713138)) (node (node (lf 7527046280383705464964) (lf 864793393975787578) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443138197) (lf 7527172396562072010796) (lf 16443138197) (lf 16443138197)) (node (lf 2023641) (lf 134156391448686) (lf 2023641) (lf 2023641)) (lf 141304291655872)) (node (node (lf 15944596496389) (lf 900799095143366672) (lf 15944596496389) (lf 15944596496389)) (node (lf 2089151) (lf 9371954912317672259668) (lf 2089151) (lf 2089151)) (node (lf 794719) (lf 1153035865627951152) (lf 794719) (lf 794719)) (lf 3195179)) (node (node (lf 10551960965571011592206) (lf 7600770210677578252312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7969930299079227113608) (lf 6493920523659648335884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638241481) (lf 3440993))) (node (node (node (lf 9740205138888510980100) (lf 918841536568459288) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486564) (lf 1144030862041055260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858316945) (lf 12617859114) (lf 114912858316945) (lf 114912858316945)) (lf 2089207)) (node (node (lf 113810124972175) (lf 918841539252813888) (lf 113810124972175) (lf 113810124972175)) (node (lf 4362543129) (lf 7527136375461634375738) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 1062952877159186468) (lf 6510288969) (lf 6510288969)) (lf 3211529)) (node (node (lf 954846693886673028) (lf 7379472327789397770256) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140750441922736) (lf 1062965522348212272) (lf 140750441922736) (lf 140750441922736)) (node (lf 9445746397716005191888) (lf 1062963868517138488) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935)) (node (node (lf 1351717) (lf 7822257240352062128152) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 103363488563212) (lf 59928551710789) (lf 59928551710789)) (lf 1941613) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 127555161325704) (lf 9371954879332323426328) (lf 127555161325704) (lf 127555161325704)) (node (lf 130306960629901) (lf 1153035863212032012) (lf 130306960629901) (lf 130306960629901)) (lf 8523735143)) (node (node (lf 10403029131) (lf 113260637044764) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605713) (lf 7822284265248361283614) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 16375513144) (lf 1728659) (lf 1728659)) (lf 16846315707)) (node (node (lf 10035389073414974177288) (lf 1008918479804039244) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12953559227) (lf 7527172407557188288576) (lf 12953559227) (lf 12953559227)) (node (lf 1007643) (lf 7010555475006696325162) (lf 1007643) (lf 1007643)) (lf 3408153)) (node (node (lf 10330573028832560988180) (lf 7600959357463881646096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670172896167502018) (lf 9127264264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 140753059151976) (lf 7047258181) (lf 7047258181)) (lf 3375437))) (node (node (node (lf 4630683653) (lf 837748699420712976) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1008900880973791260) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532684431) (lf 1044938477173276686) (lf 131405532684431) (lf 131405532684431)) (lf 7315726385)) (node (node (lf 42334217805837) (lf 878304193461829676) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378133375235407890) (lf 7379535393577343860780) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 974937) (lf 129755526299716) (lf 974937) (lf 974937)) (lf 141304358985967)) (node (node (lf 936845489248239752) (lf 6862873421732043227152) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953575583) (lf 7822338331533634011208) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 936852088397889584) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 10671579275) (lf 864774695634042904) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874249) (lf 882808890184990728) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1153051262549065832) (lf 7047274535) (lf 7047274535)) (lf 3490133))) (node (node (node (lf 2617368583) (lf 774702701744513048) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125925) (lf 927851479636181020) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465169) (lf 93469494558756) (lf 5436465169) (lf 5436465169)) (lf 958565)) (node (node (lf 1171471) (lf 927848738104918074) (lf 1171471) (lf 1171471)) (node (lf 16443023509) (lf 9371846803936382615596) (lf 16443023509) (lf 16443023509)) (node (lf 1728663) (lf 6494019616045590200356) (lf 1728663) (lf 1728663)) (lf 3162371)) (node (node (lf 10182728842672787832836) (lf 1008885487810871312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738356228145) (lf 116011094360078) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 8781713125362212110384) (lf 1843423) (lf 1843423)) (lf 3506477)) (node (node (lf 86441664369572064459407374) (lf 6862963498122637312024) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443753096) (lf 9395699724) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742763) (lf 3539297))) (node (node (node (lf 84122371432581) (lf 1008913529116033048) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 7379472335485979164702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 17181261866) (lf 123709085556937) (lf 123709085556937)) (lf 7852597305)) (node (node (lf 10671480967) (lf 954868685058244672) (lf 10671480967) (lf 10671480967)) (node (lf 11584834533905444192282) (lf 9371810782835944980538) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 5973286937) (lf 7674728330355460833316) (lf 5973286937) (lf 5973286937)) (lf 3195149)) (node (node (lf 2080563219) (lf 8264916043329066860560) (lf 2080563219) (lf 2080563219)) (node (lf 581699) (lf 122609506680912) (lf 581699) (lf 581699)) (node (lf 1153045214564909264) (lf 1071986461069115448) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3473729)) (node (node (lf 1315106069256880132) (lf 7527136356769936703512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388872717) (lf 8707628891700623392780) (lf 44535388872717) (lf 44535388872717)) (lf 7315693645) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 900806791724777500) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 96766553096206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114718443)) (node (node (lf 11476787339) (lf 123156241842204) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474381414416) (lf 7600959365160463040542) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 102762089264516544363790356) (lf 13960183888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1711434936395595868)) (node (node (lf 79724190736521) (lf 1144027568137027662) (lf 79724190736521) (lf 79724190736521)) (node (lf 105565801365676) (lf 9371846814931498893376) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810635) (lf 1044938479052324906) (lf 1810635) (lf 1810635)) (lf 3522841)) (node (node (lf 972861642219094152) (lf 7600977371862391160848) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8412670172895966150788) (lf 134149546344456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 140753864458356) (lf 7315693605) (lf 7315693605)) (lf 3490125))) (node (node (node (lf 11074084997) (lf 878307490117713936) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 918836583665713180) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 12617678868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1657385143260479536)) (node (node (lf 112709673787531) (lf 900827139401121836) (lf 112709673787531) (lf 112709673787531)) (node (lf 1990835) (lf 8264979109117012951084) (lf 1990835) (lf 1990835)) (node (lf 679959) (lf 134154378182736) (lf 679959) (lf 679959)) (lf 9445881521099734106334)) (node (node (lf 12013707411) (lf 7600743184681767469072) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117023) (lf 9371900862525073948744) (lf 140200686117023) (lf 140200686117023)) (node (lf 761941) (lf 140750106263600) (lf 761941) (lf 761941)) (lf 3260709)) (node (node (lf 837756402512576650) (lf 954846689523630104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99135754527527676485877768) (lf 1071960074534895624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257863) (lf 3424599))) (node (node (node (lf 13355786375) (lf 864774695634100248) (lf 13355786375) (lf 13355786375)) (node (lf 103915728511141) (lf 927853678659469340) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395921) (lf 104464611000356) (lf 53331750395921) (lf 53331750395921)) (lf 134706416615636)) (node (node (lf 9961593089371192508422) (lf 954870335869190202) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134152365310100) (lf 9371864818334892130348) (lf 134152365310100) (lf 134152365310100)) (node (lf 1630359) (lf 846773497975144484) (lf 1630359) (lf 1630359)) (lf 3285391)) (node (node (lf 10182981046451145187332) (lf 7084261372214724771856) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1441187619047669808) (lf 1827004) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 1044938479589195826) (lf 1843297) (lf 1843297)) (lf 3277107)) (node (node (lf 8191210140077751713934) (lf 7600833261072361553944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7181295691) (lf 129751768203276) (lf 7181295691) (lf 7181295691)) (lf 15906726091) (lf 3260771))) (node (node (node (lf 110511187370117) (lf 89620801110044) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819243151) (lf 8264916051025648255006) (lf 12819243151) (lf 12819243151)) (node (lf 1008921229322191048) (lf 114361021104176) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1693418338862694456)) (node (node (lf 1187857) (lf 1008913531800387648) (lf 1187857) (lf 1187857)) (node (lf 11585104749883086422042) (lf 8265042167208377647162) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368537) (lf 103365904564262) (lf 14564368537) (lf 14564368537)) (lf 3293455)) (node (node (lf 1253527) (lf 7527109330774125920272) (lf 1253527) (lf 1253527)) (node (lf 1663171) (lf 1062963868517163088) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 936856487249707076) (lf 1990885) (lf 1990885)) (lf 3178821)) (node (node (lf 15369347237) (lf 9371810764144247308312) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939107644646129676) (lf 8707655913298387664908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315693613) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc42782c4891e0719642504f01868a388a77fc54709f219647484efd8cca0c94738435f83a238d41af4ea389f215040a88ea29df7154c33283250d1a0a743568ef99c660d7277bc10306b93a1e0a381c48a37148c28d8e869deb0d1473d4ef38daa32a2778c0851bcd1ec625087b10f6e20343ea87f91036204c33d86ab0c521a7a777cde30ff13bb63328e549c87153c27885391c853bae19e83688ecf20343b34ee98ff219fa30fc61f0cd13b9e73f87f68f7720643dd84c88cd319a433685948ef71df43bd4ee586a61b32771c81f0f531fbc3d44ee182a219647274edf8a2a071a76ec06b03313b6e14e83609db305440cb4ed781622f7a76ac4f10a761592769c6ad1d0215926e0c55d06963702256c16b09593b4627a85cd0d01158627784630ac13b3e0778dd69c93130c1df4e2b83561a1c19481c51c563922198c55d06613b362ae83371c4e016c0ee4e278aba0cdc7448e27036a008a198c3311b813a560788dd69ce714ec739472d8ee21de440c87d50e5a1f4c74a81d09c2712447094ecb9ce605cc3eb81d10e6f1df439b4ec98a9611ec2b84ec78f9e1c663fe87189d8b17e46dd4ec3901a202c3524e379c6e0742719ce33102d3b062ae8ebf868e38a275ec55b067e076429786c09d173a2c3964ebb8d261a442ca4eb98032034a75bc4910a9a12b275ac491095912a61c784a89d6714e42a787710f9620241ae85670c721a92758c5a50c113abe1ec84209d5b029c0e34eab814e04b2754c49109513a9e3ea87d29d4b06b40e24ea3832e3a860e28e9f9c761c5a74ec1ab02e638b40e84e9b82e639a274cc72d10323a5e3b8835c9d2b12e42b24e938c3e188c2ca4e9182a2391e2448e469d1f0aec1864e8d8d161a8a742c5531d093a2e40c87ca9c93154c7244e898aba0cdc743c18703b13a162b287cb1032392639688171c91392e2a38e4a9c9f13b42448e4e9d071f4c3ea87789ca339443d84e818f9639fe40c88169cfb179465b4e7b85760b9a73cc101038539de1a1855d030e3702725c3271c95399673287289ceb0cd41734e7389e61592738c6ad102e2064737c77106b539b61d383d49cd720344054e698aaa0c8c0d981d09ccf1edc732c7d510261a8a731c60d1cc302c472fc5f917bd39761e08e5b8f623966406878a9caf1eac6df47b38ffa1eca72ac5530d0e38bc3568e5390163946406881a9c9f12840cb8e4d8f62203438b4e4b8aa61a1c717880b101a1cbc40d8e4983a2131c3564e47894239163d987fd0e4a0712721c6a30aca1eae3d5880a9c8305fc0d04e3f81b2046a39ac7d50e6938f66ed81c49c7720343914e398fa61f544004e3786b638d63968e3390321dc2718c17f0cde0b9a717c6870d4538b60e2872d1c5720643904e2982fa37026fdc5571bf5389e0db81d883eb00e40fa4e258a9a0e3c255474585de13e40cc43e787ce374a376c06f0e8a20143764e238d2a388633786c09c3f200438ec7d50e39387635486cc9c37137c1e74e198e3e1ce212cc1eb013209641194e17846a1822373c5ad0c110a7e14f86e70e7503562d6860e81a3034400480d480c301842714e158126088a709c549095938463a687388f0b1f243c24e0f8dba1ce2706c5bd0b29382e04681030171382627e84e28bcb012c2f247518bb618220dec1bd0376008a37bc8070ded08163a885c104091b5e36b80048db31b6400247e38b6218221cfc37b082a0e7a2d0c3750b42126c1c6470f8e1e1fd437c441388261014298475b8e1a1c7e402875a8dd71bac38f47598eba1fd43a8474986f60e7a373c8070eb11b7640287448b831b743a444378af21b9c3f143ab86fa018c21b85c10755381e30385df8bba177c2984e0583120baa110c08f047208823a7c8070e9d1d7e09d82b68dbf1b7c3af4e038e9a1bd2700c37b009a16d41cd4dff86f601342da839c8e27056c371c6e30e251d36402874c9bfb1784305473d8a9a1062211c4d105d51076211851f08391bee3e486fa8413078c10445eb8fea1cf20fcc59f006a07e2052c5eb014a08ca3eec6dd0fba15e26fdc54909f615c2308c26b0c1b18342be8610840b079402b8204966b20643964995966a119c22d8994966b2cd44ca8449132d2cd623084571669267e22d85cd1b5526564cf844f1329081e02a82069bf3086c10985ab0ba137de32585a70cbd37d63ff878f8fde1e3a6f9c5570a0211f42b84df18b9a272a6f7c557092213ec2714ded8aae11b41f1843a84a3026412880ca9bd71a6434b85949b8b37140ef83d7836e008a103c5b7040d0f461eb84cd07a117961bd84a70b660e7a2f1c5e50bc614c26f4c5050345379e28281a49bcb1f346f1c80d0f6137860e18ddf8f661ff43924ddd8a76070c2b18ddb8e461eae40687cc8d6b156c27186b50a611ba637487aa9bb305ac0d144c1898e13043564dd78ab20e9c1f1846b087537561d3843e9ba70e9c2ab8471087537462ab84770a9615ba6e7c55b0cde1a5436382870625373639688190e29372e2aa81b30d1a074c6e4c6ad1b8f1cd43ea8820861f06b417d41a78bd614c20cec1a709a20672182c305014608ca186c30f0a5e0c326e2c181036a077a6e1c5a70ba137060dc81d89b7f153c27385350ac92fae2a7846909e615a204dc097013614c25d2c1e103e92e3e5d2803100562e3a5d2cbeb004e2e926dec0430199) (ReplayFast.packedGroup 6 0x3efe26183b89f7b17343414fbb8f9615a27dccec70f7e17341dc84c30d013ede27c85689f4b0f6c2154ec98a763b227afc2bb05c53ca67548eb502da0e6a76ac3fb0a261a92766c04b07351bbe37780ba9d5f03b478b441f8bde107a74ec32105c53a4620185309c57186c2154e278b520e5a377c6db0df11b66014814b00de1b643774e15807a01042554ddd8312017c2714dd9828e12ba6e5c5490add37160c1802290331e8c3cb480d8aa23aba403c5511f4920160c38e268ffb061c76647fb8a8e38aa3fac5551d391fbe2a08e908e5b153c39647e58aba37123f0c54f1bb91f7e0d98f288fb706cc7af47d98652372a0fac5a303e91f562a78ed48f93078c70a475f83ce1d7a110c1e5044107e60f081f88f8f13fc6ec41d38aaa074a101c1e3040515a62a785688573079c15c42b783ce0ada111c1e5044508960f2822487130dd41c4438b86ea0e2a1c6c375071907ce0f081f2885b154421644a18912128224ec4890939159e2a785668d5b154c35641d78aaa075a0e7c555039d07562aa81d48d5f154c35746ab8aa61aaa359c5530d6510ce2a8843288631544218442b8aa210aa217c551085d07de0f081f683e307840f845198faa14623cac7d50f291c263ea87088e531f5439447918faa1e4236dc7f50db51bc63fa86f08f83201c3e046d9900e1b623c0c8070f011cee403873a8f3b1fbc3ce47558fde1d52383c7ef0e0d13263fe84c88f7f1ff43fd47bd901a1ef23ccc80d0f311e1e40c87be8ecb20643b2476f8ede1e1a37fc7c90dfd1bce3e486f28e231f9438847c5900a1f1236bc8050dad15e63ef85788f8b1f642bc47c38fc215e23e0c7db0af114663e385188f7f1f0c28c47bd8f8a1462264c7bf09911e563e084c88dcb1ef426443e18f2a0f82002c6e500091b6e36d80049f6b199478ec68d03663c727d9c5b7041115862a7856083a315540e84ec989e6158e2a78562895313f42a684a88d63154c358464f8aae3b222d0c0370b410e5e1bd8396873b0dec1ce4497892a193a182c1eb0609051624b81448aeb155c2ba45738aae15ca2b8c5570ae115be2ab856e8963124425844ab892212aa257c491095d0fa61bf83e887330dec1cc4fb1812e36f21cdc37b073510ee2ac843a8aef155c2bb423383d608ca21ec559087910e62ac8438887f156421f44418ab21102363c55b0d8d1afe2ad86be8d87156c36141dd8aba07720ecc55d03b1076e2ae81da8d83156c36046c58ab61b127c8c5011f213c5e1a18f16814b07ac0524dd18a0237427d7c0f11bd93eb60c38fab869a077e2ae81de9f5318347d3c5f919293e960e7851508593e767d18ac707aa0f4c23c83811f3a2b127d1c3a708e60f527a6c4531e9a03c45634fa18c1a3e7e2fc8ccc9f3b17e41ed83fa9f370f8c20f4f9986a2146a7acc68d0d5a061c7ac4f978ab20e9c2714f958ece1cba7c9c06507020f3a7c8c5570a9611dc2b84f8f82fe37a27c6c5471f0d3d3e2a38ea48f1b3d3c3c64f8b90261e7e3ea879e9f131edc4094e599cb21e627c3c1ab038939ce34385470d45039e2a78e7281c3038407380229e0713e42a38f029f0b05f46e045658a9e15927c1c68b1c853ca60b98f289f03152c23684189c53155c7144f7f8cca1a1c2a38f7d89d6196433f87f91017203440586a29ef71fe433d4f7982d63c2a7bbc55502e607427bac54102a23a927b9c44d1ea13dc638c81989edf051c75a4f6d828e06821acce3306b13dae23784189d8f1ff43c6477d9d8e064a395c77d0e553da62a0815103263a7c7524f6785aa068277ec5530d1a3bf27b2c6810fee205e40c8553102e1ab23aec7f50eb93d8e29d868d035a0ca4742ce85097212dc6e44f618cde156c309834f0d8d3abe31e842b0bde3aba7afc4f10d1a0ca47424f5d8aba3d72710c55d06a238827aec35303b137562ae8dd49eb703140114dd581f6375224fc489093d3d662ae832101da07727abc54102a2393a1afc55506bd3d5671d87729ea715047934f5187460efa0e1c54503853d3e3fe87ea9c8f15047234f4d88ba118c2298ac51586375c56346e1800a1f243704f2f868a3cba7a5c34119653d2629d81ab1d9715547654f4785760d041714f4582e6065a7a1c665159a3c062ad8f008e471f344068723038d3d060bf8de69e7f198479ec17f09c51c0e71d87029e771e3c38d4f3981e2374a3dbc7d50f6d1c2e3be870a8f4720643d14f378b76189a0cdc03b0195064e0cd84b903253afe2ab8ebe9e6b39fc3f34f338a2e14240e244a9892212a2798c0b108960462712c4911c491fb63f787ec9e5f0aec7184f2d8eea0d8276cc4ed1db13cae30d86428fa71f4c3ea877906c13ca634586651e393c9e0a881c49c6f155471b44ad892212b2792ce2f1e4719fc172c2e510153c86191817306b638d47344f1f9cd61dca6e7c3450372373c78b4f1d865237262a98dc89e3713e42a3848902a219642508f199dde19fa738c5531ce13c0e24481511e0505960b6816500453c5e2ae81870372077a78ac06b1e2717341df41c38162070a711c55b1c453c461f185309c470d1436a8e229da7153c29c86871da51ec629f87b09e1f0cb42ab86c91c450b9640687f885c70b8c27082e49e1b1ca43ea88128f631a1c332848909d619643d84e499c9219ea6e4cdc903a13c2e0bf8f0989fe0682783c5210a46)) (q (ReplayFast.packedGroup 6 0x13a4221864f12da03640ce81a100ca05c47d18ffca0ff1e54400507d8992207279fcf3f039d3cc6798862d07f941ee04a80caa0f31a54363507780ca06927c7c17f03492b2e1d3843889af02247c743c387ce135c0b586d5159614e41f384d709fe13c42b287cf0f7e3b1c1e18ac308c6173483a8ac50c1a17e46d99063090d41d62a68eb7095619441c08fb8878728b4565853909e215943e68e6b0f320f9c36a84d709fe38940448ac50c1a11742fc8db30786194435344018a260ff21e1c3e709fe389456284af07020f1420083c3016225b2839c7bf1d8e3ee281ec5f9207a0fea838c8131d4e159a837c3db0f0d41b627081a0a0d70e8c7d24fdb9fb61282834c1df20cf03cc07b8022a0cb19dc64a506381060672830c5ef08413d0e032819c956b10c4083864289af2b2c26b8ac308c62b2427385350ac61f3c3df86d50b9a19647c1867b1e862ad27d1cec70f7e3e8a82fc5b50e91417630986c4a0b70b646fb82e0a0b31ea43e8505782fa069279fc4c50859135e56483e701121414565853509ce15943e687cf1bc61efc32c8fe909420e040a38de909ae136c26f8f3f07a6171433d50558c4a10e2809c61b086210bc2628f618a2a073a71ece7f0f462766343861b0d56130c21847898c261b1a1f3ce3d07ce25b43c4846708c22b0c7c88ac4900f0e043288ea88f1338f44ec83e712da415c2a58f91158601ac27b9013159237ec27d846d0ae62b1c1d186cd0b9a0efc3c48b350f46201c53a8351030e07640ee852f01ae3d84218501393b238f47c88ac309ee0f9c4b6806b145a3c0c2e68fbf0f6a1314809505389ba110271ec9d9145a0f9c4b68acb08d23b243e787191d8e1efc82a8ac909e6415c2a69059158601ac2e683bf0986414c71e505993b228b45658ec920aa2b2427e8e25028e38f282bc3e712da28b45628e6381a2398a82aca2d13b2054456584f307ce25b42348fcc9cbb0e0c29e8e5d093d414e33d814707754146332904f8c261aaa826c3291eed412e7c4869ea09310ac77186aaa08f1c647fe504589c20762821c1871ff541061d180d9207e3ff2726ce4d094140fe76383bea07b144c34f4ffb869a07621ddc4f70ca212c41c083c11ff60eea81dc52b084140e6020808aa06f029c21050358cde0d44363503387fa40c63ce8726a05f016c045502d8d0e40863329020900f05cc06c8806a0571a54360502981a202c460c50278f521cca812c6870d55408e263867ea043186c355501f8b8a0f4a80ec34d05c5173e2e78748a037010c0655019869a0baa24bc66b057e125a80bc5130d55405628b86aca0271e3c1df4dcb89f6372a808c81b1cd63f0a807c6870a8e19647338f02a01b1ea4217500b8d0e402633286aaa00f0c2c29850058372077a801c03d01153ebe6ee8faea0030b241714fff8076106a6e1c5a71b8616162c2865e9faf060c7eb4ffd8e621e9c4034ffb898a19dc0cc4f6f8d1a178e33286ac886b19447b743e98bc610d41f44ff9874e10ea7fbc3831fd13b4e3328ed29feb0e8c2164ff380820e627d7ce1501153e8e32c8f4d8b9a39226e2c3810939179604a80d287cf3d342f284431bf62b247d78ac513b2183422d84490bf22b0c5638501010e0e9c7d183cf0b9e28b43a48151009631120c4c1891b89039607283e69f5f3d342f2864f099a3e44561844f1f5e2b1a7f8cfe50f5d3fbe078843c9bc3151c0a88de11e053fb607881349fd705cc0d581ce9fd314d432c8dbf1bcb379424e4fe78a7615940d587cb1fcb2cd40e74f4d95963d342f24fdd9d0215927edcde30f9a15927e8c1db09c214bc3634f598706127c1fd879d0f692b363e685628bcb1794566847d1586173423a8ac7074611ec56283db0c1a17e466686cd1eb21a547e3cf611f6f10ac31e86e98dd21fc27acc31f194539661dc8e5907f52b364ec8acb09e63edc3e587cf0f4639fc38c8fd1159a06540328fc6959b05c426284c702e629d473b8ab51eb22b341a8866f03ba076406b80ef0a5e2b1c7ee86c69eb3153c7ac4fc79fa227645658fb70f9a38ec3e58b3509e628b429d8fdb1f8d38f63e68e3b1e9e2ad473b8e3d14e93f462f289d91fa201940438acb09e63edc3e78ec715863f9c7f28ac49fcf11bc5638fd987463c4a7e8c147145a27640a88ac9159617947db87cf09e63f442a6847915861b54386819117413f467ec89d903223f427f2c60d0daa3e7a7f1c6651fc31a1c3564fdb8356073c3f080d7014e3f6a7efc5f90c813f1e53a8e771f8d3f7630984309fb70aa40964fd9958a18342fc8b9c9fa33ea45624c43901e1a8a2f2cfd91bf62b247e88c4313b228b47ed854b158a19647818cbf0f720b5416785e50e5632d47a78383156a2b0c7838501068a1b342bb4fdb9fb215c42ba84cf09a23f646fd8ac91fa2310c4ec8a2d0cb23c0c65f87b9059e1cac1738f4f156a0d143664fd98daa33027ebc2bd02893f562d9839a9fa73bbc24e4ee987c610e2727c4ed0cb214fc2508e4f1bc6131c7744fd193b205445164fcf8a2a10b27e6c5350cb2158c6f284a09f9706040a24fc98642077a7cec6e10f850f0e27e84af07863e727e3cea515693f1633786c09f87151c7464fbf89f205447818e4d9c9a06527dec61305213ee67df867a9c7b06ac2a38e3c8e1b1efc7dc8fbd0702194425846d78dae1c327e0c5e70465) (ReplayFast.packedGroup 6 0x461e02b8fb2a30b13c42b451838e46159a8c0c03103e138467088222a2ff140c2b9517d80622e9287ec33b21f945ee281864ea2f30e8c226842ca2ef24544888022a2eb140c0d0517381f63c5a8b8c2ab06d106c601d811f03610f262ed8606873b0f242d480410739045e2258116813b04f404e8022a2df13bc2b4516d863642128b5c18721e145a627a85cd20e542c627784632161459e5fd8cdf049234ea8b2c0410b520f241cd51638b9a224a8b0c3ad0ba1006e006801b0195457e69f8cf3048630428aecced1816090c69c5147a2ba451c5fa823f17d1451e1209146a2bb3034677823d1a41456e004801902dd034e00e800f01a545662e68908a2af005400b8668a2ab0ab41b55153a2a6118c22e8902a2a72424227891c9af735ec17a8d1ea2a31c2c3eb514f816204728a6c46d0add452e2e68d96a29302dc057897ea28f092466c51458bce09628a1c09b20352b3671d8acca2830bd463b513f814a179c18285309c7338e4340513d854e0dba89dc09b07ae032a89cc545016e07220e5c54909f615ca0e0c1c10a16072a89bc4f10ac944d629b8562a2670cfc07051318a6e11742b1512f81a22f8a1bbc0470363025406641af81a23042024c049009a12aa0aec0291eee075428881ab036206bc02984c902ba0ddc36b512d86423d22895c7330f521cc42aa912a9e7713e42e6806b03323cec1e0512b81b20e8c264850d085944a627c8196a247150c891442b8a2610aa893c1dd0a5a137c22051258f7e3b42891c6870bf213ec2a48dfb08860f6c816881b0f3239ac1fd88070d3d2f6e1ed861b07fa2f6c3555121994218c46524ee78d0e19fc77386aaa23f12142418e2589fa389288ec3e703ed0f5e0218047095503a603980e9025903860c080e1030b06040ee81db030a0f5a88dc6690d89446607180e90045445e03c80730045445614d8c828c3f1b0430f86c2875313cc2b240eb875203ac21d5113810e0f3a66dc24519b544462cc8ba51c1e0822887c0d703b9443607d8a669f2b3e5417d4181836a06040ec4fdb8a6a3f6a885c3e707113f2e0da8fcaa21319fc17286a6a20f1f34073510580760332881c3db085d3b7e76f83fca203089c18650ff8a561b0a715c45b07b60e8c71550fd81da076a873c54b21cd43ee23a8574a1f313ac27a8a049d7b1b2475e50f7867643d607681dc9d7b43d42b984cf09a23af287ac5230a420cfc822833f0d8143ce2a98551135143c619d81dc9e33196478c50ef8a0211f42bb50ed8b9a3322875c1ab1eed43a63df8680a1cf11ec2ba50e58bf24382871c0b10a8a071a870c68b0d49437e2fc86a4a1bb03ec0ed4f199e32127286dc6c919a5436630990d7867a1b1286ac5191025399e29f86591cce1282869c233050e434634986c68bd717ac37c50cf8c021a92866c4d10ae5431e86390cf219a3452867c23704862fd2866c23d17f5431e66f90c719b1432e11b82451a41432611f8d3aa18f08e45f445bf89e216fa862ce810ac516fe27584f9142516f62df85bd09c542c68588562893f0e0c24f50c39f1238ba71cce390ac5430627c87bf0e321a042638196a17f0ab413b50bd8a0215ca85dc1ad0a8e071a85cc4690acd3e1e29d8f86a13f14ec84f87d4a137426c1e650b7835a071a609c383182542d634383291f86394c35650b393ae3c1e196831705763c1a750cea1032942c640b87caa15f196433f50ad8cb21a8a855ce6b0e5d42a6004808a9c9b05cc0d584ed02a2150472684a10f5e1ee459a872b1cf2073a7f8c1ad1dfd3efe0b981ab1bc23c0c7df81011fe1429e26e82ea8fbb0a9c10d443781f60a421f0c09f0045019e3ee83e0800b10dc0338004a14b0cdc7af50a386423d7a3f1c5e10fc542866ed80e6a13f1f3471d8f86a13b147c2b742c38586165284dc0410e9142661bf8530a12f01941e85095893a0e0420d50938fae1c2c08d5091867a18943624e7b89a2133c1968e7aa11f0ce4175508d854e0852845c32d1ebd42263128290a10f1f0c3c28388a10b0aec34a8310a1030ad417150778e3a0662826c6870cca1a7c33d86290d553d86204860c9eb3061c1754cb781b23d84217411781b2045a564c0d9039d2b1e19c8ebb0d811dbe735853f0d451d0e0d9904c8c4317e4518461d866a0daa1f3c76f0e850f0e310861d0b2903d60db80f51f5503ce1f380f302d60f0a562c5f915871834651496d8c361a1c73f8e3d0d5e035c19081dc8b9f06ac0e843c387860f9c1eac5031c8103ce56480f312da051c1e183e702ce3d6456383d515860e6456283830bf2183465b43d58a0611c404483a7079e173c1ea4f59958a0f6c83b84eb1eb141de2248ac49eb314f483b8ac30bf23d6283bc3e71e8302247a04eef90121a7a40cc81907f92f6e3cf882092db03cc4b64a75893a28b6777867a8dcb39ac372496d958a2b241f38a2d033a020c044807d12da0344561839901620e0c5ed48bb8d161e1a45ccec709920efc0b8907681e70f9c840908514ea05f407983e70786140c45c88bb02c2059c0118075034903ce1f3817d036e03cc7d55085a102051c564853f07863e4456183e70a06152c2b8846d158e0e8c27484430c9e25b406c86590b9a12846f187b30ff23ff4263867aa1032b241f383c30a06420453a908382fa0682840c3c31f222b0c1f385030a9615c42368ac70746))) (q (q (ReplayFast.packedGroup 6 0x2cd473f9214a5330aa414450e98c7a3edc3f584c321d14a5e1ed87a30f0e12ec7d25295a52a2bd41938b14a52b0c8c1948b32a52727f419189f0a5230bbc79052678af6499a947c5810b0e174282fc5bd0ba10136026905e8cfb0f6c33e881aa51b199434683291ec94a2e2fe8644a02b19fc3fb8b351cfe40547bb52899c0a022a180c4731fd907960f281e706014a1e0fd82e099cf339c1218c04a50b13ec7098fd523514a0e1e38e1507354a0614d80b317fd49fe0528530a4fb1784119527b83d207ac13652799cfe178a815c6c9066640ac2b952779e6a19128edd1db102149d61719273843e0ad417f50bf83f642fa1b8c37106d20ce4365527189d63c12937c2a706d149b631290789c9313d42e6845b1c9149ae2f08606a4d316942e892678b06181a932c2a32471498e26784d105cd4986324869aa4bf036421652538d0e494a92ec5cd13d13f1636483391f89496e5ce8c949aef09a4306457d8afa162c32f4b9d988a06445ce4d739a5e35cc3188d76a4b30a6c697524d808e1d22921d24d2485495e0b98ac8a4ab19bc3624eef8d1622ec7775253a3a23f8a928c2670c19493e2d685af096149362bf858b0c0d492e1518368a493118465e48bb8aaa22ea923c4eb09ea2cf2922c06502694826904867e845b08b418952438b5a197a8d2d1a50cf5033e13780cea4831eac746523f8d16433a91ec4cf084548ee1948f6ea4730cd41b4523783f608523eec0650fb948d630080b307f9425e1c085c5212d48ce0e780d7088140ae267902a87df39ac6f1854309d6196424e83ef0cf9379622c83831bca158a868c3c921a2181a918c6010d410fbe1f7869ea45f0a9c8444081810248b61008212a457133c26882f8a45338540cf42e585ca12da913c65924053c760b98f1ca44b150c87292239e3e0d72736c50108e239b2910c3db01b2073c813842c9cdf0c9c7379217966a39fc90b521f852e0d8290ec101039d0d7e0d9832306bd486e35284018a121002737c2ef1cdd48662fc86a0a42f0c9c90ac5e30a2e3dda1acc32506b246e26e6c32302e646746e68744a42713e41778680a42306cc907c32323bd483615081fb240e0f2c10a520b8cf64826172869e970b0f6c1d191f697070a840c4822905112dbe5b78b830c622e12903c1fb04253f4e1be849309c5300629b8560858313ac7e94145858205125e7cc0109362f3a0a2c17b028941b6267906c8cfb122429e87bc8bef226c44e80228af31b7c2bc438588b617dc1c283fa896f19f425b86829cbb116c2e68e5ca40b199430d86b11dc6440a901c53d09d617341c18fd39fa61a0a45dc1b3117548060bf80830349412e275904aa3ff0d3c8fec66f23f705fc17551f3864a47ca866c1db03ba148c8664e558cca0c9c72a51f981e211cc7fc51f78cca1a3430d9048a3df11241ed85f90b9a47ba8fac5f90b9a116c1ed83a31f6d47ce332853d0cb239528f8c50108e215c278cc54307063c628f7c4f50a8619641c190730f360fea8f6c1dd03b613442918570a3d7061c1a681dca3d3150c32c83831d1a3e2424e51e788ea10fc8f2c4cd0ae110fe0788625087d37d675a91a90ca20e043418df50771163e23a8571099a134421d852d1f55127e29e849e8b1316240f5858f0c4e0a2a074c2a901d13b9e3328ee6a3c7150c87250d3813e434a7fbc4ef1fed39762748e5c89b30cd426c516d863a45520f9c59903e543261a2916c9fd308dc86444e789ce3fa2842c3452109392e0d58e4aa29b152c8a650f982fa07627aec4f921f107d60c38f5c83c307840fa47b18aa61ec28f0c17d066146a627d91a8a3731a3419285e284e30ad417f821f04e60b141384ee18a8e3b82742c687064e3a123b4c2fb0ed21d9c39a881b2371477e74c81d2a3bb158423187d123b71fb43224e09892238221f4cb350aaa1a2c73481b3097e1e1a050c53101420fa277ac66f1de93c963328f248f8f05fc04487c6a3b30b8416c864b0cbd475e0dc8faaa3ab0f6c8bc511386f60df427e91129ccf139c73351d38bf217ec46051d19036473e735869e97b711245ed4f8186f60dfc7c051cd89f6152475451cb86fe0df423a91c981e210ea8e3c37b06fe152c23d8418a38b0dec1be850108fa444a8e1c6591b71470619e836ea35f11e48d751bf86f646f627f816b095546ee7c486a0a09719648254dad9b5635243168dac90db1734436461d854618728dcc1b3236f0ca435691b5898e07428d9c55b09260df479ec66f1e7946c68d8844708b224128d8c90d089a240a8d7c37b06fa021428283ce97e72fe4602823b17e546b648c890b070624aa894c2ef225146ae18d81fb05b51e362278f510f1a19122eec3c90c0e177435f504b8a7e412c2504fdf88c23f7a8d4c5490955469e05780b114f10be61a082ea85ef0be428b82f68fdf13b43f746a78536469a350c6a10a121a9a8d3c5fb0c813f362788fcca34b171410a4e8b8ace3a2c0e94ecb8a12145c765439f808e16bc1cf51a380e6084a103c1e3040d468670781f6a33f07ac119858d004546760d98f76a3371bcc3a051918bae088a26dcec71ea1136626c84db05d5386670c875ea303383c8c8429f853e46028ccc5390fb517ae2f580b8a32f01548c651958ab6155c369519381fe03328c8c0572319463e2ed8626a31b16e4104518b8c0616528c4c09501f9) (ReplayFast.packedGroup 6 0x6ac2aa847508fa07e4644834f05de37ec221854909f6326c5b08e1906363f943458cad14ea32c4404880f05aa1e1c25583db070245a45014cad8a9213ec32886771e5247342d48cac9fcb27a42fc85cd195e49a46564e198c1a17e46574c8983f20bbc6fd847d08860c8419183571ebe201a62dc31b0c19201e4f485f90b9a482496341f99bf611f4221869d06420c8c40384f9263619bc2a484fb028e12ac7008e130cba3f948688c8f17ae316c64a82c9016e07e470c8c88a6373d1474f8f8c8d3b151c0d585551c6e0d6c25f87710ee61dd471d8e6b24121efc0e390230d3a4c22403c1ab0a8e37ec221847508fa0c8c7d489ed100e27a27d4cc8f06363ea290bc4f1064e19940b992171d961f2c98d8dc8a66713c498c5331828e4cbe29f9270a58306ac0e381cf06c2029c960532d8d9a45fa72dc53f074613d40d081a5028e01949388e5b077d067e0a38065033d42563db83d921294ae62e692b8a65714fc7465329869e32ca911c68b24461a8a8f2c54b08da47947745327853a03648ef5325835607440e281711ed94c8e2368570a64311f46fd531f8a0615c298ec393239917b614e80d906c21dc43ba8b350f7e408c0e7423187ca08c42f6531b8a16159298cc5390ac94c5e3ba87bf096d1ba632186e9086117ce0b985f28dd7152c7c886eb1bf613ec221847b08da4c5c14e83610ee21dcc3ba8b350f4639ac3df92fb0d4212dc8118afb0c5232da98bc4fb126e25f44c084f91e8a17341d181471be9200e401845708ce280a401c93b089e24fa375c7170e321bac735877510061a841b08637096d408e25c9022a62b140c9004f2da5f60a747964e35853a03641b08e35039d4c4e31292bca62319bc83c530f9bf6110c49e8f9108da24ec403893ea61b28044038a08a61713fc90047598eb2088a984c5430f0e0fcc35253078c0202cc20092b6a4131e647358ed524121a827e3c3db074617347e34ed58a863b52982cf0d038d4c0e2fc84f50b9a4b0c35052ff8fda2042936d26d0901201e1d185cd09ea152427d880725fd4c061d584e2a5ff37d43928e86a5f3151497c52fd83960d5436652fb8b9a13d43df880709863b4297cc0b1038e4bde71d92f58ee63b6a979ce6b23c54bc61938f4aa5df116c9715033816240cc87152ed87020f42973c35525cd4bae32c86d519a54ba6191835aa5cf388c367526d8cde0d1493652e587064b7a971c53d070617347dc52e183f609da96fc4eb0a7a127296ec1fb04394b6e33792d9868a41e27dcc4f51f714b5e0bf81a2a583035c96052b78a86433a53ac5431d191be62758a748b83170437c4cb587d627a44f785cd08b632d23d0c46101661e8495b52d5869e0a42969c5fd17bd4b4628084710add3ee624e87b51bc61e3c3fc8fb89adf35bc86852cf86463a3478f835aa59b19bc93647c383660c8c7468809166a0fa41ec92a703a512f622485f907b6150c2aa81b30d163a3477788091026203c25984bb097a123424787a3252e1e7c3df867b085a186430a83fb07fa172406d80dd0f8600cc3705225864e3f8a8f7c323244947a64f791ef13d941ce2e685f90a8643948f492c3141d40f67ae8543128224ec1c186590b9a116c839903c996b0e0c65a52cb87463962964c80f0f7e202459a867b098e39a2963c7e90c894b1690483fea5870e8c1ed845b1012204c40887a30f3e1e443f6842d07fa3d4432280d7014e0194960c2950259426e27d8e12a12f14041d38471079d41fe73586a08f43046438587a09a57122427c8d2b0cfe0e8483f4fe589f60f5c9424f938c261c5278cc0b3183135c623883a70a02426c7364d6f8b5e16941e64d2b89f219fc3fc88011bc61c7424e8f930331201e3df8ec70d06201c1dc49959fca35bc78c8d2a8b97172c1778f210bf2265417783eb1ae23f9664a920d0c192656230844913011c6e17784f90f4a1e9c6f187bf0e32127434190970e89172e1778f2102e60fac2e589950e362bf457d86591fc94afe2388625159614ac95ec66f069e1b1a78cc2a10c191c6e03587450e361fb42fc829d0b9a19122f9c06b01b20e8c82387448b970bbc790854302e613e44c18839106e25f44c086591c9e0e0c2228f1907460f6c0a58153093a0b0433386630f6a1ecc2e5879d1ffa0fec06d80dd0be63e7208dc707023540561778f2102ba405432c88d8a02b0bbc27c8665064e40527f2c5f91fc94aee1778f21130e20dc0ae52b9874637d295bc4612469389e2fe83fc9ae335c49218d6e996b32d47138cbaa56b18941508290a5670a8491b52b18542481a957c2a10b8a48da81ec79b101e40f2910c55524414ab625d87bca55748dc8b29206a4430f6c06c844b2442073c25d87bd0e5d4aa61ed8eee81d711d407552a781ae374a952cf3b1c3e48261c091cf8ca247327f2c54302e613e406c91cf0986482433f85171fca1fda8e7c0d907b6150c910842d0a2e473c3d24e1f89f201ac2e681991c3e12da951c54322121a8425e880f0f7e1a0c95183db1dde173457652a38b9a2c62950c66f069e1b1294fc6cd03954a76343868b15ed4a6e2d285d0a34707ec15791a2a47f150c91f46ed840e01543765215857644028ecc2e10b5a476238ac4491f49065e36a86c082bb0bbc0b984f90aaa199419386870d5a485440e88210fee1c5439a867f0e8a065c32c815ca42b)) (q (ReplayFast.packedGroup 6 0x3d1c59b8f910dd23d7465582ef1e4205cc23d8f91197e14fc32c8d6f147932ae3748b371e8e193c26884cf08f63e444dc86eb137a113c6554d6f85de1734160868310021c743a283b1100d2cde3748f9103561fcc59b82ef1e423bfc57e8cbf1923260c23385f3192211b45854cbf9f222bf423d86eb1922113c5854b378fe61ba465a8f910a962cdc2b884d1197e34ae31291e4997f19bc4018caa966f3d742a381ab088611b462d8659166e24dc49d8fc30b9a4b2262dc9ef141e316c4a04cb58c9e32c626884cf14e932ae64f834f05ce32ac1648323197e19644f74cad815e071a403ccbf1b8632ea375c54b23cd1ba67c88dfb08f61ba41778f210dd61fcc0b982ef088628f4952894a8dd71ba41778f2109f213ec98d81471c2619443f986ea8dd337ec236847b08863e4440386e9191726f449889b51913036414e92108dd326f44dc893101b20e8c14e85cd0dd22ce630992da900f37ec236847b1f22201c3f98b3898b70a7406c920e9673151c0d58dfb088613ec59c8b370ca219e433b91cd1c260e040a38f8d0e4a38ec7638773053a0d7419189e913da0e8c1dc4b37853a2cdc1919222966f27a44f684f50b9a03641d18b370dd2131c30981cf257a1cbc342880a967313ec49b8323069e326c17182c9058e384a59bc67b0fee1fe43d18e6b085a144c35148078a8e06ac6fd847b09f60fac98787f3100e151c96786ea900f1944709814725ee3e320fcc35503f2201c50682ef02e61b340e58b471dc22992415c3410d39201e0fc83550d9a072c40382ef02e63c844ca8ee110562c4a4cac7c314dd20ae1aa88278d9a32a418d8fa0900f28543e1c5f90cb21c6e666924319a51c5619193288b970a641b044bd8bf61a820fcc4bd03f226ec1778f21147e0d1415d869d146217ec38a44bd897a07e43e182ef1e4217e40b985430aaa201c5218659244e28f438d92bf0b951c6e28082ef08fa37cc38d8d2b0a3e14842618f39257a3e4c520480789f205cc1778dfb0886201c4a5829d254a265451e48078886152427d847508fa290451e83db0746173497d90e90fd63ff4309864501ae0a5496a47c3897a0bbc2fc871585760d1434e860d19291a7618d910087230f5c066404f872238541eb8049009d12f62a181f90fe626d487288090cde2cd41a78e6902e20baa0fcc1ab03f212f434e82ef02e63c8477f8e37160a0c8434a866f0d8e184c3128b43104e148c38a8e3513411c560d58eff05de05cc71b83211e422c1440387151be61f0c59b48278d2a19bc36382bb21920c5456d860d04fa17ec62d47c38b9a113c1d1863d086217ec06b8adb044e4a6234ec4bd0d391b5e74c81d08bdb17ec64a44bd8dae0bbc0fc8547035617b443588271056250481e86591e8e24dc3e184bd127d21ae2fc8547016211840e388678e4e1cac3ce8815243517b636b82ef03f21fcc2f6847d1be6147c4338f3910d5219e2a381ab10cd21ae2fc89ef13da19642248cbd248632fa2f6c547035617b423a8cb510cf0c8c8f790e5052a20244098b350e52074c0e380d7014e04ca2f6cf5d0bda41cc43588671406281432c84bc8fe70d147af46d783f21b5c0d581731c6e0c8477f8f210fe64be47af89828fe706ac0b98e3706423bfc79084f90a8e201c2fc87150fe619bc59c850108fa37cc28f85211e724af4585861308923e9465e83a11add2ce633785f915fa116c2e68c910c7a11d43098b0b0d8e4b0c34286a48fe71fcc23e8df31672147c29184491e721a5415d90c9257a0c543068ae104fa316e14c8c828fe71a5498987f29673327c62d8cbc8fe71fcc22d844916711fce33790790c26190431e8295053217142e6923715a51c560b985470fce1fa43f887f3166a38ec38e8714888b1114835480782e6151c3d287a70f5a38ec38c87370e2b1dec3a2806525811b5e0fc85470356201c2fc92f90dae24dc4a0866f068a41e427586590c261a848848809098618943d18715127d2c0e18d9214900f07e42a385f91f521b5c4f78659240613ac350910913d220244098815098e2cd4394877b010e4b0236bd2e91e3e43922f6d1e913d107e60fc85ed05de1a7633781ab069e3d1c17582e313d605c415a83230d163e5473445ed83f2152427d8dfb03561a740b984f91e4238dc98d8321028e384c328865d0cb61b5c40391f1191225fc2f68b02991305cc0d590a31c6d2be674992bc900f152427d84ab0702110c936897f1e762be236bc54909f612ac1bd844308ea11f4942866f001a3a4c83c8af925722c0a34ecdfb0886152427d854703561a7449e829d06c21dcc3ba8e3b25f63e34500814723e2384c50486510bd91a76221847508fa4c320fccdfb088615240d581f90d3a0bbc36b91f1100e17e4904872f03a2317e0b88c418cde29d61a782ea900f110c2a3832106460d5c403893713da0f6c06c920d0f42275a403c5f924121fa4320861326211b5e34e81f91bf6110c240880719120d3c17784990a8e06ac64d8cad1fca29d4658868b10120b5416982c9166a1d941f48c4118be322c0e881e506f20f7409d803502b605e436b4c898692326c18d8e18900f0bbc190832306ae4b34403469d9bf6110c27d869d0642322427c931b028e384c32e866f21a23e9a794c2bb210a0c340f581bc991337ec221869d064607e40d58fa925f224da0fccdfb0a8e) (ReplayFast.packedGroup 6 0xc0c27282f3057629b4646853f0cb2055424e44e7828e4cbc5364303864e48944108ea72666055c7bc817f20da0ba415a868719520b246698659162208860d9876883cb14fc0aec6591d19055e91288211d4e4ccc0ab82bb191a079c0ae89c082af48944108ea72666055c94889c082af23840ae89f08007055c001814b06aa3de40bf81e50d9e2d3c275865919a629c40d58e471952051c164906d05d107968ff800282b304ec2f9415789e24c643eb877b0f9a38ec29c800302960d547bc817f03ca175479782bb0d9e32340ab81ab213e071c65481470ebe41b436f82e70ea60c84181835d044231da0abc4f126321f346f185390316055c9388a6e82af1d7c09d87610dc605640ab803709cd17560f2800302fe3de40a583550baa427c0a3906d23fe1b3c5898ca90cb2334c16482e88bab079400191ff148d0fa6232811c832f19bc1a781968783035c92241f18cba0e4c25841e589e24c643eb877b0f9a39ac3e58765166a14e40d985d482ab00dc3ad4091856a0b7a001c35502961b5437486bf06aa052c36a809106aa052c36a80030cb2334c27586bf0356391c0aa8ca9063e0b241698235191a31940f887390e3e1d7c1918f83140a32ca001c35502961b5437486bf06aa052c36a8003012326d438a89c280071afc2ee835502961b54654831f000627bc38a8a14800708d4654854703560fac3ac84f12632427c3e587cd0f9e1f5c0a38b350eca38ec763877b1c4a071c017800306461a2c0f283e91cd22c3c1bc809102ee05e43774003805e13c411a89e908c617340fd8c6503e21ce439f87410e3e1c4437d87850ebe056c646800302720b2405d81cf19a604042d083c08eb30d5450b929326511afe2ee835502961b5435f8c908e27051c86046bf9e0232a418d86e9142e279435f84f1263217ec32c907f0f991afe2a38a15142e27942789319213e0a642fd87cd0fae051c735877b1c4a1a841b08a070cee47722eec35502961b542ee84990cb2334c9218ccd0d7e1c4c2fc88388e2706ac3ac8eff19551afe1aa814b0daa1c4c65445dd9c321afc1aa814b0daa177441cc83905de3c8451f483993d61c5450645dd9c321afc2ee89bf2522290a2eec35502961b5435f85f9199a20e433785dd0cba169470fccd3199219dc64c4e198d7e0d540a586d5192135be1508c8699233c0441cc6e913851afe1aa814b0daa32a43ac86bf19821c4c64c82ef13e211744f5471386363c0438946bf82960d5436a87591952110c41c8c9905de27bc4f585f90d7e333427e926713d24a6c87647598a8e06ac5b3832325221d6465981c719220d3c5064c91a5221a2c0d5855513024ccc502c34f142d26063e587cd1cd64c2235fcca9140a26042908c9905de27c44f984f1263219bc35f87cd0fa2184c73587ed192232ae2fc89ea992318f433b86a0940b051c84f8c9905de27c24c0cc471d6a0b241698c8d18ca326409d875f006a0bbc2f948398daa388c18d87138c1a33342fc85fb15bd19e629f8c8b24e1052e33c86a90296140c1aa86cd039645fc299854b130248944108735103639ac71d8687064e4c9486f8a608cf319e4389814b1072196429f85031f1e05fc720814724e21ecc4078e8d140a28fc7c8854b22f628f42b8894b0b9a119c2368e5b1481281629f865924e21ecc4078e8d00ca39747a08a3c907319e40a58f7923fe29ba33cc7130cf11d6639588151c761dcc3908765166a151c0d585d586461a2c74683e91cd20bf40e9835d05f61a9432985d502ee024c15c823b0eb119e60d5814b0a0620e450285030a9615c4236844322f63e442a38f791f1e390403281471f1a1c8439287271c761cac59a8ec70e0e1dcc40a8c9106464ba47468e6906ba19e433b84c5053a0efc4cc4c9193062c2c14e8e3e907306ac0a58503107228162758659192120e60a585031ef239040a38f8d1c761cac3b9881503564c5441c8b0513420c8c4cac29d06b920e62a390e510d6260a389c14b06aa28143898cab09320d5441c8994997f147c79c475b82760adc3ad8156932b1b344ca8a6499571c4c32c84eb0296140c0d58c919c8e322e0a38e409913147c82a4c5b8bf6330a389c14b06aa1c4c502c54b22fe3cbc36648278f1e1c9a389c71306aa20e44138b4690733cbc0a547139ef2052a34ec3490d3917ce389876082970d540a586a9107217cc94f90148be720e40a59225103639ac2f9853f0cb2392c74689b48be7052c912881f0fda28140a59225103639ac34386a906aa1b340e585f2966f0a5c1ae4b0f8356151c0e38ef703a528161aa86a9253e3e44502854b0d9a439c2ba85cd1282110c236829d1e56283a53ac53f1303196472a4839829620de19386a906aa1b347a545f39416150c86f41f99bda28420a5c1f90a963e441aa814b0d9a439c2b98575088611b4915883705de3c8495d8b010be62c3a41bc945142232244f946e985de32620a5cf910dd23d7459b8f471956316c1778f211916152c337814b0ae2134453a414b85de393c0a581530cb214fc2448f2102e61554221846d1922173470f8fb90d0620dc41c8981070e1fe440087bf074639ac3ca8ffd0cce198c06e80db1f3a1a242f8869e99233e4451e4c8b85de3e446488afc98b73d1c65586e918b6196459b8f911372322c49885cd08da119c4034c5b93de06cc6958c5a9957)))) (q (q (q (ReplayFast.packedGroup 6 0xc4fb87c313f51b3e5798ff715d910fe02b86cf087d1b662d785ad1d511b3e36a8b6700063de44fb89fd0bf213c498c8ccd0f961e143068e7f13ce1d64581469f828e3e1a341c6cf193110fe02b80031ef226da14fc04302dd07461578087240d030e3d68737039d015e02b80c321ce32d436640e9a53616942c140c3853e06ac77f829f00ae05cc00180e903a22c8c47d85f9087e03cc8d181fb055e1a0c15d831b2356490c66682770d9a030c1a28f288d0723dc47d81ab02e61bdc579871723c507467a380571bf611d423e8443253e0a7c0d584f902e6000c3a086830bf207442e6869f11e623c4904872f0db11a7e2fc8dfb0886151c1ed83a325863edc72c861307024734328869f0d0a4af20e8c5f91bf611d423e84430a8e06ac2aa8aed16321a2c15783db23c64824404872f252e22ec0e781d10c262d945ad80d70642096c147468389f22c5c5778b210b9a0e8c3418fc310261ca43c88f4f03220efa3a0c0f3063e17ec56140e9853e015c0018f4701d110fe0d587e102b6110c224845b0e422ca458d8b35074e37cc0e7851f01ae10ea074c547035613e40b980e916462bcc2fc868b0d4a1b7c404881301e62cd4394871d039e42ec0cc80d7014e01943a040e989f237ec27d8549088611f423a80e9087e051c75a86511f86203c97d8b170bf24a8a074cdfb08ea11f4221854909f6151c0d584f902e62bbc46788d115da2bc42fc87e10b9a4bec1ed83a31ffa43a40798df50e621e6c06b8613055e07441fe8321014e03a4147822902c91c5e4048b350db3073c50281d08d0713ec32886771c2647340a383811e9e209c1dc443f9e9e3a7c7a243dd8bde17ec20e80c701e50b0634586590a7e1224160868307021fdc3fc88bb1cd60f6434f85ef08310a7e02b8003053e193c8738f9108f6133427d86cd07ba196452485cd100e113c21f8a4c87bb193c27d8a4e853f000c525800307ba293c32c8057053e28ec15d86d921de1b341a282e28db31b6422d8a4887bb000c02b829f147637ec94f844308fa11d434a8a4b0bf229247e38a4c853f000c02b829f088611f41ee8a4f0cb2292c36cd2e314910f7602b829f08ea11f40018a4b0d16000c02b84f90a8617e45248a4d0b9a4b0c867869f01e6194415792ab23990a7e00180571bf6293c14f8a4b0cb214fc244868b036605cc2aa85f907de412c777872f0ff21e2c0c883d907b6073c7248a4d01ae3fe4524429f8cb214fc244868b0366000c27c817301fe15547278a4b0bf2489c1f7888f11163bbc397871707ba073c0cc80530db1015e02b84f902e6000c2aa86d516ce2c3c5f9846f08f22cac58e83a3053e3c04599866520fa40b214fc0ff19520c7c11a80c703f60abc5f18c65053e321a5f9cf47161e015c101854703561b54001817315ea1a2c654831f018e0abc6608133190e035c31c81cf21561a92587c05704061b540018b250bf233343068b0f17e6388c5994bf3835605cc34386651b920c845814b0f8bf233345b38547035605cc57a87df23c632a4599880904ca096c59a88bb039e07441ed80d706422cac312828e8fc302dc30084018dbe056c81884008ea707ec113831b04dd1b7e2a386de8def2bcc3ef8b308dbf18040ad84279e1a1a92101c00314a1015e7a3855f084e1b7c36a81ab0a76039c3e68e3b1d5a0fac0b987cb166a073c3e7871909f22f8c04680d701fe0aa4634812d00ae019410181950e8e053c37b8ca9017608d418f46df8abe062c36f44278abe13e40c5800326322c3c3e584270daa2d9c3a98f0114a51d4e73f84f902e615548168665149a1eec23783e307424722213c4f926321f3473587cb166a1f3c001855f0a7205cc2aa8a3b233a06cc3ed868b0642073c529866f0daa1b145b38c990c4a22ec5268427099219cc3514741855e04b236fcf4709e22c3c98c87cd1bc63c0c71d80030e822bbc5918f4f028e1b7c26887528e831d0458781ab09e24c643e58b3502e6073c06b86d51932021c2fc845d174233340c8860d0fc20abc755474180061b543a08b838bf21734666926919912c3e0018a4b161e3d1c51d4b0f8a72000c4db83a90f9a39ac3e58b3502e6224444681b31f6a48fc8ce81cf14a603cc502c32101ae26061528c41240e01e45c146df8dbe2bbc7c186511d6a238629081969073194425747858f9a38ec0d585550d16260485d475f949e3fdc524475b81ae04ca3a0c555149227d458b8aed0e8206ac073868b16ce26023acc321068a3d247f189fe8ea727dc62086de8e8329244fa8aed214242ea2c1c5830c111cfe231845315f51c7e40e87158f7e19ea387cfe31ca24cba377c8131d4e4cca371c5ef17e609041238d128dc30e5420d40638cb23e0a030c06300c1196e4098ea70ac1125e32d84968dbf05cc5778fb5164d1afe27590ae8d1f196497745f38b9a26e22bcc579057117761ae8f55038d175619384e79df246e20a2c1bb028907ce0f98e0f1f650c0e23d8dfa82b715140ad41778a3e374a0adc0b7038d055637082fd05ee1d8434782b8829714bc0cb400386aa052c00186a90d9e2d9c0aa922510461dec4108735103639ac71d8687064e15540d58e4b0a8e071c7c68b0f03a23ddc0e987bd06ba1964352802f011a091c0bb83f302af056c38780ba82ab48944108ea72666206c6f1815703163de42738e41188e) (ReplayFast.packedGroup 6 0x409e0be90f0a02f13fc0b49228a02b3b8c2184ff9818a04da566c54301622b3485d4ff78b2e081c1c4c3890f021d1a7f2c45523093d960b2909a9d5b3d947564fd5897213141df418f89ee13140c783be895b13fc256404f89fa013a7e7d1851d0246e27e3c7cb0eca0bec15a82e6902f1a1c19381ab0dae0d742638816885f1e8c73f842e9f770c9c34386af1b8e3dda33fc4f905de19fa1c3c5471c7639ac7a783871d193ee639088091e9e3f0c1c3c147070d3ece36481ca9ecb3d948b3824318193d96124824517f53ab66778ead22cd3cc6151831906d13bde29b845f0acd396e2a8853720dd379e1aa80568d6719bc363442f886210bc26190168b1f03bc2c7851f0a4610ec26f8faa886711547b287cb1cb63bda0eac1d503a6131426385150a2e10cc77186b28e0f0f6c22580d90a8a02c40d581cf01861cbc39987990e0e3cc26e6c17d03b932661da838898f7326463d8367191d0d7e19181b309e237347bb835f166a044c7dd407f82fe379c03f87fc9f5314ec2b24fa78d920db27d1c14703220eea7cbd0491f2b143445c4f9381a23b5a3fac1510fe93aee0b884df24652be675d8af89f1b186c57b4f658f462cd45814ef78ace15a42838ef69eab0c9c741c455096b3a0c3e584b49e9b14e46894f4b89e2491a24fc4e9093d22e627a88b89e8b13d483a4ab588ae2ad27a1c49122753cfe2748fa29d0b14e47424f3b88a244aa563c66f158d3cae82986c49e5314e492093189e230e84261904f08813c1629c87829de33854944450b836639fc59a868d236d12d606c84551de215a42858507096a074c813925e9def12e40614e5b8a16159a061c0d9018610ba6dfc5671b7e396a778c4550ace3a0c3e5480b90161dca40bc8170ee11ac659a8e7f0d5e1ac428b91b49dc3184c6f44ead848e2fa2755c65109793a661bf837b084130c634386a4979b2f340868c309d0f18946f44e838f462cd406c81d503a613147e74e5d88d23a0c2b44e5b88a6269a728c49321310d7e0b982ef06bd392e3378eb70726134428e8eba9c9311a42b44e3f88c611a44c44e358b9a18f270cc421083a0f8c2424e1382fe0ba2707c07525ad37d629c8e2e9bd303c4237843d87c610f26f2c68b0a724c643c1c7ab0d491c4638887829a271a2c65bc5fb0d4932ae0448de897e72fcc17145598ab23c42648c45501b21e8c59a85170a263cfa634c39509552fce32882cd23491c3627885cd0eb2118c3e787130e19101e208840708712c0e06c8b0297070a6c9454b5b867248ba587c06b1e992c0e65b84c50861107e053841e958717ec516c29b0c89281632c867a91ef0f8c2358aca911f434c145488b8cde435a431c3db10bf036479f40e58a7603942b1482b8b9a47723d6c7ad1035209e51684a083af371c0eb480d8c362932176c34105d9201e0a884a08fc33ad425884fd1c011f0e1ca84b08f5b1d9c17e4785847e31ba3b7c02b0b3e07da3b1c29906b91d7e1248c828eb3118c2b4471b828e3a9238bc4ab1faa3ad237bc14720d91bae3328f648d9f3a1c75a451d83da0bb21efc28125790f7615d882a870f194484d430d86ae31f2101c62514cd04be0f681eb061901ee152920680af01ec02b917b00060f7c097865904063d0458e85cd09d614fc1c387f90cf619945998f2f15ea3f0c40987b707b90f7e02b812f09d614fc6df87cd1bc60f7678283c3828e418a1c3d17b0cb214fc73582c115ea3cbc7178b32840701ec02b917b025e13ac29f800304063d0452484630ac23f343e781471e863e8a160c68b0edd015e02b800300f60f0c7c889f521ce1b3432784d108f6152c42f8863025e1bac4fc82c11dea279a160c5cd0a7e19642278fb907020f741c384eb09121a2c1608eef24160f7c33386630f8a0bc63b182f08787000c02b812f09d619644fe86d526323e0c3e689e71cd632a4350831b0bf603ca097c07b00060f0c8bd930b165e293c278853903564c643e587cd166a39fc71d8ead0daa04bc58d8463198211bc594902d16623c048318af3087f051c7a7412f88f2021409780d7039e05c477843c380f6015c00189fb0606015c00183c313ea13d403d854d13fa26dc29c81ab26321f2c3e687cf0fa22cd43d18e7f1c763b1c3f68ead0daa17342318cc9198211bc4fc83a3205a3d441dc89ff00ca0e044068613055204b464380d70c5a074c6668321253619b436243c380f6153402b80031c4a37cc0a389fd213e26da072c7cd1c763e1a03dc057000610fc03d931513ed01ee21f9315087e1b3c001805713f6196497789f521de1b342fc848910c221942a1807b13f20f6c77787f313cd01ee3378df30a3e147423e850121de0e9c0728f970872062435e807b1cda0f3c2d483c3057e0b8a367c43f00ae000c36786f713ed1b3e0018057087e1b3c37bc4fb24011b3e6fd844308fa11d4367854313ea4c0c4fc46cf89f6194470991cd070205ac2a189f513f217e427a85cd07b64b2a21fc003087e1b3c5928b2f0cb21b542fc871a8d9f10fc02b800309e214e437b86cf1646196498c8f830f961f343e78aef1cfe39ac3df904d1e5e2c9a367c057087e1bdc36a84f10006155438b81ab26322d9c3c286cf0e83141490046cf89e24c643e685390d9e3c043a086591bca0fbc3438b1e8e832e0c58d4717949e1d7c042845d1f9a051c0ce46f78daa)) (q (ReplayFast.packedGroup 6 0x90c11c8c56a26b2f6411c8c6e98e319dc638417982f244ae11a860c8e2308d4068415f8e22057a880c3ad011505e611a8c6b01a205e2635d101048e0904635510198e608e4641417997aa2f7c11d8bd282ab02b40d583231cd20d740bc823902a93f567ea8edc8fcb419c3f2468394ca0d548808a0d05de44a45a392fd0d0544a60a88e4ea203000c5549101169239dc7bc8b0900c62d1a880c0031552140c73b8f791c822c245a3814713591bee37d80ba85f305fc17c50ff8ef63b6a84ec2a104d927661c387728d630c9c35847378a7606b405791828e671cdc41187330f5203644ec4fc78a0211c484e8aca8983206c397868d098239a21f3c1ad1f8d01a61f381e0800b01a4002503583ea14bc81a50f181da47aa708c3271c2110c61d18451086143a61ed9234834b14ec0578297034943961938f48a1bf05cc0d583271b910d2e07680e107ae385409640a19b820d2c34a84e10142076a7c5cf8b0d494376393872b0f3a205435286a10a264b12803c15b0a2e4ada184c309200d201e2a08806a1af0bbc811912898871ecc28b8c429e57189487f8f2a822f02c44318701022d013e0b6804e87770c7492541938776051c0c981950cee063a742c1ab1d093f867868e728b9f06ac19381c70e422cd473f85cf098e3f82869c50302d642640ce50cf8642432e155836ea19301f40d141a5834a159a28cc68b0912196428c88132655107e0e3841f0d4940f64318720a02b18943614fe98106068a1f4c06b07d13f7e0598bde86ef102c1bb4fa582fa373279ec1ed05c532662cb8c98844716e42ec8222971f00b45c74ef98b4a181a1c7c54d071e106276fc53f0cb23bb2708c6871df2178a3bec77d0ac9120e24184a90909369604b80cc9343175c4d0808f1c21367e2ad8f3c9adb35b462c4cd78482335a2c1c57b0b0535b6635823d17a933e62be86e699ef10443084cef863e31f265bccb721963fa468a4cb799be33bc11d8cd881df03bc8b549ad8cb23f0c4d5cf89265d1c7e332871f2475269e6cf86771b2d08b601181bd045926862cf824922f916764d08cf90b3a33da4d0c5a30b3e36924ccc17d23ad19d627a84511d8e1c647a886751db9263e30d90152059260e2a380b11862204c394879f1dbd25d630d84570d0e3f7c3f389658f4639fc7d284c30d5525562a5932291ef151c65b484591ee263c845884511ee263c4a0c2ad063a48e221bc437135623dc4c786c9108a211e18e833d22a921164ba884712ca25044d08955135a43244224955886e26ac7c8899911ee263c2e685fb0a96260c36485750ae6110c23684cf134e0e8c19e86c50c2638d47db87e90a0e39ac6894941930606cc4ba868b0dbe2552423c97513061a2c21b89ab11ee263c75e89ad12aa06b42a388450dbe2682422c66513061a2c21b89ab1a26202473f86ab205a184c8f289a6886f21144b28437135a211c6df48459ada25044c181b3086e26b447b898f108e13c429c868b108a25526b6c98311ee263c29c855f07521f347358f4d12ea0c74694c2a306e1211e21b89ad11ee0cf44c748458aca1f2c3e68e310eca38ec73590bb1a261a944ba82a30bde029c4c182b504e2433c17f445989de116491f87ab8f5644d221bc8f7131e260c3468847108a0cd4694832912ca25547ac894101ce1f2c73f8d6d2012184c30d8437134d35b647b82a7131d34a64c1868d0cca178c4108d6d128234a447b898f108e211403f8955207a26626b6cea71ad93d660bf8ed3866a027687c81dd013a133c17547698d1a06cc19487689a5334a44b24d6d81ce2552699cfc50a4245fa31fc2950c7d34a67b18954861f1a2c18743639a5235b41b18d329adb35b4694c36506ce34a2759c4f11da523de47b89ad1c663aca47bce33135614e486989830d1619bc1a788f71eb242bc4b24f598f962cd40d983231cd205c47e34dbf8cde3d6247bc5670ac236fc22e89990c4a23dc4d050d38d2a38cc1aa8196a19f09044ba50b19f86051c15a865105bd38ce719800312c910f6236843c814302843634e339c66061c4238845069a373628190b11b9938ce4a082ef1c66260c77e90af135938ce4a08e33135a3bd60c38ef49c670bbc8b983dd134e25d48168e330b9543262a38954a16302740ec50af830e3102759c9ab0a723acc7ee89829d6726ac29c90af1d662552857c32712ca3c5c8b980d7134e36fc30d8453085e1f2a759c6871d662cd473f86af0982186c2e789a722e625927eec4f11fba46e2738c66505de39c2850c2ef1df93a5e19386b11d2d427e15d83148e2f385438b50998a9238549425087818203240114c9b888e44d472d87ca8f930dd4843430d99360c346474205840a1f22842c5030aed182e11a860aa0ff16a4926507da30207da323c10517a900d6323803500723132323cc49006e33a215cc64705714156016905500dd088e1048001044541e6280856e9dbb13dc76e507586764372839c14707a941ae07d91ea9c5717e42a386871c563b0c3d248638f462cd40d588628b1f11d42c74cb3833a4a0c6fd4c8d9966450464650638892481209ec13d037d3cc61978f308a6f14d429b853b14c141568cd81e09c7313c471c40e589e20392745c1ab1d15414e042819c834b454408c41a19bb63d3a04ec1a50342016c01e809ca09f418c041904d85a2084a81ec53b2161) (ReplayFast.packedGroup 6 0x3f026edc2ab03d603b419d828892cb186c4b24dd58d1a39c2375c5cd0dd5373630980d7087920063ff835888570e8c227861b085640223ffc06b0b9a119c76887ff10021e3c38e8fd499df207c8044cc589ea3f62622c5cd19892f6e364913c82970d440c3814b03b12c0e2f79036862b0c5477b4ad181623bdc6ed81c0959f05ac257433386663d7a1f7c565097239a20eac45703a9045e225811686b30fbc7a0835883ab0c9c0ea4ac59dbe21124c1c4490bf21a1c618861b12ca20221fbc6870cca11241ed902d0c360fdc82447978f2e0ff245ec61b117a402245fd0d523c522f68fb83f7a55a206a1f7c3f715ae0fbc07983591e8e2adc358829d262a25ba358c32509cd0fde1f780f3145e22f445f8359000629dc7c28ab707ee20543bd86b1159e45ec4b7829d06ba0c847d246b186b20fbc079800314ee3e1418f83eb15890fbe1ac8a2f117a22fc1f78a771d7a05f48f08ad7156e0fdc4048e7f1fc60c846e643f79f86478c3288659159e2b4c2a584ac87df28bc1ac854707de2b5c3648fb3210a45fc569854b09121964567860d0bf20fdc23a8ad11e1e0f6c7778ab687df0d6428186b115a20fbc22184490ae2152c56746b1945e0d64358896f07aa051c3d88ad31bf611b46228ace8d630d64343917b08ea2b3c6fd85f915a641cc82543ef8d0e28bc0d5855506b240b430d881b103e20843d48735160625bc8bd8acf07de448c56941d58c361ccc06c81d487ef2b3c517902912dd0f7e2fc846113050d66358835914ee0fdc00180f286b31ac41fb8bdb01e625bc14e83591cee07d48f5852f07be33ba1acc3f701e61ac45ed896f13b62b5c14e82ef06b243f25edc6b107ee03cc5ed8acf06062b4c4ed8c15145d2f6e3588dd514ee43c45ed4dd597b60fdc02b4bdb8d6217e41f5860d12de49242408ccd0d620fdc07980030d9a29dc4b6c62520691ac61fb80f317b63e444ee89b30a8a18342fc8dd508fa37844f28c3110121ac44e2858f030e277c224896c8d63205c3588633197937864ba8f991be537564d989dd01a23b5c49a4bdb9f220fdc5ed8df31c6603cc30680d11bc237544b84de18c1a03cc73082ef0006305476d877314f22b6c1c38de09c6718340798a311bab17e41778c9497b70fdc5ed404380863ae40b74bdb81e62f6c7c8860d0a92375466685f91cbd37565ed80f31f2218342a48dd501a2398c2fc8ed7182a38ca731c0f30a92397a6eacbdb01e615247c88dd51cbf305456d4dd58ad62f6c0798f910c1a152428f85f9197a112479c8ae1182b0bbc8944bdb9f22183428f8a310bf233342b59249129232f42248f39146525d600189c487ef398c4ba8dd50a8a3e4430683f71d7a17e472f89e50d0e199473e80d1126a02c42308bdb182a11c44ef4e7d8bf211f42c789df089232f272fcf910c1a3af472f85f91f22034476b8979201e21142a4912323e225ca72fd03d1be537564ba83f71f22277475e8f9115be397c816900b15b2184c2388dd49cbf3e4440d8e7f1bc63c0c56d8fb91bc339dc55c49759f2228c41fb8ebd147225d4665c5231d1125d633285f90d0e150c28091f10ae237cc519844312921c1e81683db0c362f6c4ba881f020640321fbc3f714323e4451885430e0e25248778df326421b2451a8a390cb217e492983291e0e28aa383cf910e0e1b243068a3908c217e465e8471146603648168733103e1ea480947079f223e821fbcf9107ee27744e28707126a31163068f928e0f43bc6f993210d9227844f286590cca42d485943f79f221c1c1fb8a811cbe1b248b543f79f2206ac7df916b0d92183456f85f912f211f49908cbd15d205446f08659188a0fdc73e8cca9f7f3e447df86c90c1a2b7c7c9c5f91f253efe7c880ff01a2072c5f180b11f7e2b6a383c7072056459a8b5cf9121de18347cf8970a05705cc8158fb5211625aa815d321035605cc7da8eff2055459e4ad9321201e29f2383cf910e0e397e07f80d1234e29e43068e5e8e0f1f7c0b987071f7e40ae8458abc8e0f3e442a491f121162aec3838ab89cc7276c517902b12de398c53b81731f7e2b4c7d98ad71f6a422c55b4e63945e3af456b8e63201e2b4a731cebd15ae28bc815896f1bf6459c8168ad108da398c5675167945e39fc7dc90fd9cee2ada815ca2f205629dc75e858f15ae2b44816881b1bc63c0c569912306062b3a81ec52321f940ae51781ab2056152477f8ad2a05728bc81e8ad720563ecc55b8ff115a540f60b98fb5156e0aac197831706d13cee0b987068a2339fc38044c99e7613242888ac8838740f40e1504781b211441d18173208e3b721ccc3991fe606728aac4512081450627b806b20813e4e07f8f92a27706ac3f743159bb6438a0d3c1a706293a7e19a836e832b3a7c0ca4c99805a3262728c43f1d690e66025839898eb007401081bf1ca11fd62a087f48bfb19dc640406d80da119c0384029832200a403845a18256102c068415f876a00b42fe8ff6806f168401b849b02bd31c66388bd898af126c65c47858f0a328a0bcc23502f2315c120823d0c1a318a62bc179046a315c124860d18e531be637823d18b931b663680b3016e24c2636c93d015e26ea0bcc17922560b4c638417982f208d4306820d20ca09046368c74a0cb332c8328cc298e3328c1208c6e98db31c46364bd3a2762f4c11b8bd0a277))) (q (q (ReplayFast.packedGroup 6 0x444c23c891707b6151428c8e9f10ee4a4420e88b48a33240422c85510b1a161c313892f0da61a348dc861b10362e1c3de43cd914206b42a884890a820f34497868d2372428440d88770f7a46bc1ed8916879b228465883cd236621da1e6c37b06fa24120aec447120211641bd837d02ba238428c81ad079a212c280867d236620b4482c2ef1eea05447b487252182019480f467d8aa2213455a868d237219f442043cd8a320f3414e89050d6221dc732892e883b19bc7af43cd8a02146414e8457079a241414e86b1001e163400e8581121610748d9886e920b0bbc97b8f748a3322844188457053a15441e6889507b614f47e08519114606a40fa890491c30574223890108b2238444e88a110620a7422b83cd112a0fac1bd91cd235216342c088c30c0e17e442882d505de359a470c15d088e240422c800f0b1a00742c088e1108a248c14e8457079a242c48a43cd8a020dec007837f06fa00742a5847708360f341e78419019608441358d369217151c0d683eb016217e445f80cd0c0e2d42470c15d088e1164007801d11c2212c36a8457121619442548483122e03340588c16921706b47e1886d1026051c3948e2521c6245a470c37b0e6f46a48e68535828e1944436441d925e2ad4341415d888e11640ae8535035a14ec3ea87cd1c76071c0538ea5028e39ac1bd800f0042007400b88e1108a115439b90e30d161a9446291770bde483420e48e186f613f425786511f8514d6278889d106239243e68e6b23c614e47468651095222520aec4590a6a114c2b387cd1cd60572436c5471e9e1cac40a8e8c8e3744c482c8444888f16442c0886d12021b54223865f251e1c6c8ac91c312451c6e22c890110da1b5422384531e964a3c1bd837f0d1614e42b187cb0f9a39fc73591b923c63a343528d130cb217bc4628907125624542e68daf090a031c4708420888f4a3c1bd890b088e153479c871b22b221dc1778d748e37151c3ea8f830f9a194471d871b0961111e0d6928f08b211fc8a98b811b5e45642e689030d16111a485d28f121615344509163236211fc6d7490b921646fc428490ba51e0bbc22c88a11126458c2268daf0e1a153423f486da51e240422c837b12163e1464984992352473416b82d510da458c42882ef1ac921b643682ef191d21b60d6837b10da33b46c08b790a8e00e42d188bf223a0e32649d28f0b22160432f8cd1192621b44398659198d324e64985cd182a241a649c2ef192533468b18851113a0bbc32c82e52655314e1bd886d10e636e4629849b1b5122fe345855107b622fa485c9010b1a161c313928f05e611641bd86cd19a2242c22785cd1b5e36a46cb831f201a2134240829d0a96355413282631d31403687381cb2359334630d8cd0978b022c0358bc49f8346e440d8e6b06f6003c010801d002e47cc2a18e2f239e17da7dfc3251dbd3dee11c8be28e7b151c345837b06fe3f0c35286590bde1cf44914f398a9a46fa74fc49306fa13fc6cf4e6589260df472dc5051b3d2d5632c88fa9203240441f90f116a9380e8d482d723992d5602b88a8920324045aa8f8510ca2244345837b035a151c77f88fb235247340a386511cca3d3a63ac6a31cd63dea5aac90116aa47fc4324b5591fe13c422c8457112214ec2b187cb166a240448e90af1151240622c845712021a3430d900910423a9c5aa918511fd2d5622c89010c361a34804881d1d8e207c3d487ed140a23b440d858d0b0e189c07f8551001e007444881ad156a23bc06683db016215145aa87bc956b1b346e84a0588ae13d42e683a315691c8e0d6853b1d9202bc391491f828e1944502491d8366495a48dc2ab1d3d246615591c0920b06cc0d688808967114c48c868b114606b472d91e309661eaa479c33b21f1235e0b9922081771a2c2a390bb1e9e1a94017808f0176380c8c848ab8a9231d244cc54b084121c61928842888f111c72d87cb2309210e346861b0d5d116644c884310e222ac79c845911e6241446b82ef06f63d3c894872512361efc38c91cd0ca2435a482c905108621c427c845911e60bbc45588991e724c6a486c6650d7d22ae486891f108621c422c88f3123a226407390e50f9622ac73f8fbf1cee235a7dfc459237223ca486c4590296116447980031155210e7df891f08b223cc48688ab064e015c421829d09ce3d1c46b490d9132243448e85031ef2246c7df891f08b223cc73b88d72372206c71d85410e3639027dfc90d123a3e1628191b285831afc32c82c10ff1243622c88f311321f543e58e7f1e8e235c8dc91ff123d241673b88aa88b3422c22c48c38a9246fa22ccf85123a226429d88d706f61a2c9998f8300c61f34328891b1c7639ac7a790bb0d4a051c05385ef095e12c427e854d120a243422c88c3063a42fa7c9c651159f13fc5674f8591ae3e141ea88991ef2051c4d6891a9f0b21c446b88991f0a246c79c89ac9f0b155c1bd858d0b2215248d491cd059e072c364869b18ea3dce19b82e28f0b1e1462e4f5f8aba061c7e94f3986f6051c0a891a912353c262778f729e0f0f5c83d456f8a9615ba77bc17322813ae618c860c9d0302dc05789a49cfb19bc3694e698bbe3ac2502c31d05b90e96234873680cf0e8c1d2806689d313a42e68a04956b2ad47a84e639fc619648084e5f82d63c22719c68d0bc63a0489b4de1836e) (ReplayFast.packedGroup 6 0x23943d388e91112217427c837b239a1944259837b029a0f4c3be88e523524734167844710ba124c1778f7311a11e9e75e88d111122174177837b2252237c8d491cd05aa323a3bece7709251c4e32c8ee6888f124c760849302fa0f4c2ae814d11ca140c7e9866f029a23a422c84470a9610dc46a444788b20534474861b0b1a161c31385030e26111c720471382fa3fea223c44711a64a3c622444d8f4e207421544479be63e4441d8fb1088e2f8220ec1470f610f4e24983d3029a10748f0844d11a61414744852302fa11648df88df08a63db47e6444d883a4784278814d08b2409c19d80d721f2222429181a90a7615943e587cd0f4647548bc88d50a2622d220ec459083a053473b885d11a611344448ec90f9e3b1c007801721e20a9c41d808b043619fe03585c51e1119f675482d70955107685284f1029a217433e867f083a237a33fc4fd1112039c3e68e6b1ebe19bc6fa88e8883b10747ed467d8cfa053432c88de8cfb19441bd84fd19963aa21e9c49309e2053422c837b06fa39dc468867d10ba0bbc412877d00ca20e42b287cf0cfe194443788df09fa0f4c25785c50e2521be73b814d11a2217427882ef107215943e787190f9a38ec4448ed902e2222442e834d03b206a41e6467f89e2053417788390aca1f3c3df855d06fa19fc8118661030e382446f8f57111120e629d88888efb222417784f106f614ec3ea877d0f9e051c0a887bf0e32237c3a284fd1072408a412c8d110ba234c2e682ef089a45bc3e787bf09e21a0433290af11d119f633e84928fbb05f487a467d9cee053433e91ff11d119f644487d50f9a39ac3ee867d11bd1f761bd8f931ce519f632c8e728a3347fc36544b38cca3c8c7394493829a3d1c4524485a5fe30c21b9d1c7117a0dca223c8890162235221bc543130510760a8888886e70dec1bf847b0a96106a0a6c14d08b210dc1b9845309e214e42b187cd1cd6344c442831d0abe34a21e6c53b1e4d0dce21b853b08b2053427884530ac61f347358e3b06e61a2c6898fc30cb21a9446285ef063a42ec05390be86e7116421b814d06e614ec27884530ac61f3473583cd1a26478c460886f054614621e6c4530a9a14ec27885630f9a39ac0d6868b1a2619f420e86a510b620b42f780c71d310dce22c84370a7613c422985630f9639fc39e87cd1cd60f342598fc31e720dca1e6c49306fa396c22c814d086e114c1e684470fba3ce42af928f090a361c2e68063120d1f761598eea888f11642238436879b10dc22c814d079a111e74f853b09e2114c2b187cd06f6111c3ee43cd9e7214ec27884530ac61f347358d13063a0f323eec06312291cf63469020867f0cfc6df467d81ce22d43e644378e7a053422c800f0042007400b87dd10e6209427c84370bee3ecc1bd91cd0ca2152427d88a30cca40b440e87bf0ae2448c33d889508ee458a21bc459029a1f74439882506f60dfc2a388e10e6e10dc3978e3b1cd619f485d91e30bde029c44c8914886f053475e88b30d920bcc22c891d0672432c21b48e18d1606b41bd87370a8e1544495902d07ee206c48a854b116921ce2a888c3113a06b42a388731256186c81683f7103a207c48a8ec70f521fb48bd8f91108a281448348738d9245fc2a58b67117e2452412c37b10e61cdc42847dd829a116400785910042160424484990fba05bc29f868b0cb2197c4128851035a3f0c45f880910de39fc810887b0d9237449478c52904b12642c885810cbe19643ee814d08b216342c38ff111c21b2441248e18b1a160447088950c0e3b12470c851001e005c6e8928f1126458c2278daf08f62f1441847dd893216442c0814d0cbe19643ee90db0cb211642c68587104b189c451861b199d1f7683989ac8e7b116445081ad0e7a1a2c2a387dd23fe24ba3eec551205a0fdc40d89171cd63ce4351865912451cf622c814d104a21dc450837b06fe1a2c7f889230a9a1f7439e88130e5242ec7a780a7028e447c20d473d9142151c34586a30e7a194424147dd86f60dfc2c685810fba106420d88bd818e18223eec547088611e4947915912121f74063841118b623223eec4f906f60dfc21085ef0d4a204c3c887dd1ea122d62a3837b06fe38ec73581c716061a92412c8a1035a16342c089170a8a181c2fc8b65117d1b8e2a8868d117919f673590e08a3314ec3e68e3b1cd61f2c27882f30aa20dec2c6801d0d163e0c03190bb1e9e19443528915014e051c25785ef09fa240c1d185190466230412386e304822db4339818d0f75146618e92e0888f39ac71d853b035a1a2c85d8c9b0d4a0fe45b1441d8a7613c42b187cd1cd638ec1bd837f0d162b3485d886f0d4a029c2a69060879b018c46243738cb224aa0aec53f09d61a2c0aac65918e90536223890108b2124c1be815d079a0534229815510a214146cf8fcf1145055622c8901088e05741e6814d08a613c42b48fcf0f96228c59a8e9b215e22020a6c1ad0faa14ec3e68e3b038a10747ba814d0a7606b43ea87cd1c7607140e3802f028e1f5c3bd87cb0eca2cd47ee837320a621ec41280870552481c620885b030e055442a441d8a763f74249837d083a146472d892a8a3314ec7ee841d125621cc94890af1165107629d81ad0faa1f3471d81c5028e0dec27e84af0ca23e0a1e6c901088e05748e28459114206b41e6892309fa)) (q (ReplayFast.packedGroup 6 0x34968788aa68fb3282c2608d54844308845a344c1922224545a8413b861e3f0c7a7813b217508861aa87d9160a0c9411084c1108a015c55347d98fb2349450547d98fb22d1475f8d5580062a9a3ecc7d9154e3a1453047d9869a061c2608b051d5e45cc80288451686035c22a8fe51c7a1f2a260c34d064a37541108a0b0fba2112110c2211d662d12110cdd514161a3448a891116a22a9c2ea84c1044238ec15a8e130cc21f6408190bb14c1350687888449a4b3d1c8508b04883f152c2368571099a37b47c88b3f07c6173469d858f1562015c20f8e7b1625107e0d6868b0a8e34945a38f910a960f8c2368b3f0ae217342668ded01ae34ec2c78ab11fd61cbc71d8e6b083d34ee0c5884500d6119c5cd8cbb205e0e747ff4d259a522ba48f18bfb1a463492694c1ad0d161b7a692c8450b1e2ac2691c547035620244098b350e520714871884500ae051c1ea8a1521d60c841dd48199b5e49a46d940c580ca01ac42282b3026e04d405380d7018a2d1c2fc854307b620647fa40c59256249c062884314de3fac5584c1784ee09b436c926a941315246fd830309f64c841598a091a46349460b8b8104293496504865d2506084a691c2b32352473416a92389413380433e4a018a1a4122421c33b01c11c563328a09140213d42e6871508991ff670a87fc8ab30ca4421438d8a961562034c0690719348609a803b0265345e29b856499eb08e468f4ce1876a009a21cc37d06fe10e40a64cdb80722fd62d1907c940b28145fa8cdb0472303266dcd2117eb091c11d8bf499af0a6c63d4c83a0ce0612639cf3d01de05340704c599a4635025f8ccdb19c1260e9318eb6846f17ec3af823719051d7e2fd8c72846f08dc63142438ebe2264631824317bd1d7e62c875f17a908f64c1823c8863186c2184be7957a0ca453e4143828606fa11ec23d17ce092466b4be797ce08fc5f84ce199c2350c11f8d1699b7336c67a82371a49336e11d8cda9a47368c11d8d228b0b0a540898107179915ee2bd85848cdb33341b38c828c47188c33692d89a3311b42ba4ce388d2424c5f54cdd8a964c7a668c16b0339333e19c8fa6998f204c39481c080ef01dc0ce4081854e0202661c6cd0ae9326e29c91e308ba41c2649c2b3209d324623085f90a29323e1f18f6a834b14ec6568b37034a06a406b8fc898d3409479a863c847b260c6718d19047a2ffa62dc53f0d0e0bbc3328f7c98a71734233864282df05bc16d4c45a24231f2182c30524fd309e0c3834d20d1305e8e68ecd21351bb66ef849e804f009c37645158a2a145c7c583fc97f706b44354bf78cba3ad25f6c4751fdd1a4e34886931d26446a5f2c4631f461c325f0c1ad0a8e4c147e14bd3855a234a5e2c2e51f8510d623484348f5711743d591e2886b151c2b384350f99189e7a68626971f10d48834b878db2181a5c2c7830ac51086063842097071b248bf4b818b52169c7544b7985560a420acc66f212104ee09d802f02b20ae25b6cd7b1abd202e4058eda886b151c34285211c7639ac0e284350d452d8e29781f496a30d347d24b0f8bf2476c8f14b0395c2186c5744acd892a124432f4ac9878e3fca2e0c5c1230d23861da88e0956b00f40b74a059a762fec1208d149307260c1218247047233724c1c98317da08dc5fb4983847609145f2490b8d062c9a483c66b1c1905be09f816e8ad33c142b4490597a635b2481c53909e2431480549018cb24b9208cc29b02310e2e1da838a91c300b47fb445f88be2b323d3c5430f4d23562a38c308fc713ec84c438d8b460e3212bc2570fc5234e2ed8eb086ef01945c7412382460dda403c4ed100d23468e5814c918b3e040a648c186f6392a45ec4f5161d209e27588268f430a6c3d048b588922e12455c5431c4d1d662308b828d5713bc3ac42ed8ce20bb21c6c039071910c63558ee30861109e2a288ab0a2a144c21390e29157151405883fd20661e7428b88110d491b5e0d58cac89730a7436b835d09723972452c03b20f52266122824717a122262a68c6881ef07ac0c0886f233e005c07b818490e7178406a486f83d6002400e809f030920e67468a46904b071c0578ada8f4f112c874477d8efa18b43188cc28efb320c3148c808ea7196454b47338a763a2a36dc2a10ea5189e8f180ba898b11ec8f644b5867247f21b6c6cb06d912ce0fd905a88b3052436d444781b2263c39984c515910dce2c6858106e50f4e1bd86510cb22b3c44e414d9e8e05320e1c2971c2104660578118829b1644223858d0d36053447481c307a6073422c85870d96189c30d8557115616442c088df0cbe19646674447829a11641e981c3088e1b2444488e508a613c429c85630f9a38ec0d584b310760cf4155858d003a16041dd88b70466182463581c68967114c27885390ac61f3473587cb096a324419088f7077622da249c66521bd111e0a688d100060f4a0e1c14d092605344448447028e0f4c0a68459035612cc6e891c511aa20ec22581c289670f4c2238147029a1164472845301c9111e0a6844711ca11642298cc10966124c23c858d0b0223543038f9e89670f4c0e6814d08b2007400b80fd10760364613449391a64a3c8764447829a0dec8d488df0b22160432f865919a50f4e3be814d0926111c1e988e50f4e23a4444885d0966403c46f44b3829a1df4249844707a6) (q (ReplayFast.packedGroup 6 0x2442072cea70c4502ee2af80e50176052c05d808101ca053c1a780e70fae1dec3e58b35035a05d42608e9b115e22cc17785cb1db629f44228c41256226040c180e3222d130654b8057108a247459483e30c4a3aec6204271854209c21f3c27105bd02ee0a780e70fae1dec3e58e7f010203940ba84c10aca0d340c3869d07ce0b8c17785cb01762ba234ecb310d1a40848358b288acb2ac454b868d064a21c435789951556184c6f4884487cf1f2c73f868d064a1ab433083e68983039c3e58b351ec63a6c598414f81ca02040d6855f104a052c4fd89d10646379c25c884481cb020429d81750d3a039407387cb0f9a2cd471d814f108a243c8578845067a24441dd891d1fd62b8415cc0d716b5053e07387cd1cd614ec689853b01ce1f2c59a87650f9a38ec73580ff21e206b43458f4f21761a8c31386ab029e052417f8feb0572023437d876081cb1a7419e855f0b7e039442283a507762782072c68b035a14ec87882ab1d0e274450785651c86114c3e587cd0ca215a407287651c7617bc2fd81472176278405384c08d3b0a9c19a855f0d39080618e820092271a347b190092042184c6f48aaa92230eec53e46ab81ce1f347358e3b0f961d940d6853b1a26189c7a786a314fa1aac17f490f835a32b2479c0ed1a4102ee34580e70f9a39ac29d86a50bde344c71d81ad038e029c75287d70ef61f2c3b282b504e20bfc14a80bb06c206448878ce291bb1f2c3e687651c762366735813a904b14ec4fd8fdd1429130618e84c08d570ad448f40818abe05d404088251486236452784f10d56211472487cb1cfe388c5379225205a28948b98a668d57157c5278ec1144a1aac3e58e7f1c46489453746aba30a1aac2298a591d2a299a46cc8252116290a412c0811e8e209446c8af302fe237c46d853b11ba211423490b90f9a1f5c71d877b11e62a2c1a681a5157a01d617192b1057a01f403a87e491e72bcc0d583270971237674290f11515209641288d9a3fe2c4a412c8df11b614ec405884508d2159c3e587a31cfe2094545902700fe03ec57e842b1615209629d880b108a11a42b387cd1c761aa419a855f0d961b5c8b68abc90171aa419a855f05561a76365836e8c4715842b38aa108a63a5455543338bde1b6a161c4410299080e31186db0d3a181430182c281030204521908b1cee26fc5278a25242e015c537884525b6184c21982028103157c29d833301023d1c57982ef0faa1f2c3e687d71cfe39ac3bd867f06c2052c5898c310c5a402a33fcaf308b3000c54540818666422c22c818701020acc589408181ce1f3471d8337030e14ec2af86a921e2211404081df035232b455e831d05460806365836a810343c442280e70f9e3b1c19b88df11b603ec58582e3057a419c040820115fa19fc8464459a1160d5419984f30a7605d4545817301ce3d247f387cd064238ec4128b1306561dac40588dd11b205d474384591615209607387cd1c762a2c7a483210f9614ec391880b908a1b5c3ecc3bb15791c8e73f900b0c2637a48168b0a8d3f180c115827288b3037406d8f87029e11622e4c0fb16150cce4f783331cee27ec2e3c00313a10cce4f78e7713a20aec1998317142a1a1c2af85bf1f52390c3e686511c761a7c16e40bf817e3d6a29bccad0a2e23da110c40b04ed05d611085c7154e05d4505817d122a244476941758b8e2a9c29b8b0502ea2d145308187066e077487880fb077621145a18adb08aa1c8a2e3c175168a171c5a38537160a3d8c53045378a6e209459145378fb205d45a284f114c2202c4228d170f9a38ec29b81ab0b91202e405908b164520966b687d8901735b47578aa68fb339dc55345c99e622092110cb230442171e8578aa71aaa2c8c2e383331609171e3458175168a14e48578aa70366355459193330f961f343b28e3b1cd6344c56d831d054629840e281c71f061a940a380a70ca217bc260c27105b90ace337908e82eb0acc55381750982282a0bac7d911e61b245918a6105662a9c487891318e221140028e77160900161778edb0eea1c643df87731cd638ec2a3868b1016194c75290bb0d4a053c0a480a90be205d432b9213098e199c002874482eb17242e38f9d000a05d43a24c718fb21b246928b2291e7088459182b3154e061c19b81dd14c21f641598aa701da0eec4228adb0c1a03446bd827b06ce31c23ecc7d9141623cc3748b2291e70acc55388f3199615d2479c2b3154e0cec86680ed01f6120428d90bc8fb30acc553917f0a4623cc1598aa722fe148c0be8fab01da2c8c1598aa722fe148c0be81d91f56211414e827f190d18762fd8ccc85671f6459182b3063a1f649328b2285671f6459182b3108a2b6c30685fb053619b4651432d9f2e1132159c2b3262a282a159c61d108a1f6459182b31abe0dbc3ec8b2302e60ce41968b471f6a2c126afc1730fb22c8c3648b471f6a357a30eca6102e61f6459182a71af618743648b471f6a0f745824d7b81fe2b6c30680d10bf619d614d80af17fd187618e861c899303640b9855509ee01ac22883a31ffa19d42644a018a1e28026bad125089934966928d6d94c21f645a28d55168e3d8c6af4d559aaa47fc50547d98fb2282c6aacd5514c11f663ec91ff168d1f6673787d886bf0d541af8d6780ae21126aacd550646357e7a38b049aab06ac0b982ef1c6d) (ReplayFast.packedGroup 6 0x422c15643bb9cd638ec803436ba5320b8c9588229057a445a196c1ad02b50ab6156836b14850ab61b580c502ea0eec2df832d055a1b2c19c80c502ea27bc07387cd1c76056c231436b877603140ba85bf0f550ab61dd85bf055a290c06287ab02e90ab61dd85bf018a05d4156832d8a2e11742fc8568855b1eac4f780e70f9a38ec0ad8abd063a0ab4196836b225a2a2a1ddcb11077629b40d680c502ea1b2c8f188130e52438c4228447018a05d45098a6d035a478c409872921c621144048b350d16248c4908feb21d61b7c06b832113022b9a1ddca6d018a06b40ba91e31012204c39490e3108a0eec223d0f1155d0eee73f868b035a48ec5a786df108e2b9a062d08b01890d8e22b8446818b03141b18a4309662a2c74481a9077512ce0d583bb9f222bf42e6833507762af42fd84b316261a1c35588f7108a1c8c40444b38cde1b24362836f19922f4c6664463957a0c74211d2b105c64acc55a84b287830f7457343718c5e34e21b1c3eb010203148458b1085fb02bc5f1423b8cca151c34681ad065248ec85a881b0ece39ac18e82fd0d4a2b9c10f85ef04762fc41b182d10cee06741078c5886d348ec285881b0e4220243b3813a86bf0cdc1b4432d866e0daa062c423018a0dc42a5859b06be140c2b8868b088611b418e832c86bf166c06284c506e2118c2cd836706ca03142118f911eba0c747c8854b15a62ba42e687df14fa061c74481dd0a5a0f0442284671a7611b41af43c19f222b4c23d858f15c2173422683a3089e3b1c4c783c11ea1118e1b8859b018a108c7c8854b0ae615d487384e5088611b44228463098b0c744f04463863a0d7e5698ae115d2173403584db089903161b8854b018a45ec2818b83108a15c47c8844308da1cb423140c586e2108c0628a6f1f22296437d835e818b0dc42cd84230a220d94062441f81da1312062c68b035a23dc4048813166a1d9473f87290f22031420f87611089107e3279263056a0bec194900b0e7a184c8f290f1155503162a38f91142a2cfc20f8b4d121e3d742e6844f108a3d4423d80c48a23439c422829b054e321a211c3710d92152c3378339084615ca1b8c3eb0102166c1b8831d15cd0dc61b8817f07d602045368511169e1a3419a8779103639ac47b4779a4761cf45578b4b01f60772288d1ff06e30fac040859b063a2b9c5368779169e0dc40c3833703ba035c87b80fb108a2d2c22b873d0a2204623bcc5bf07d602042cd831d15ce284c536866f0d1623dc4048813166a1ca43c88779155e061c84747798a8e243c4228feb2176035c05382ab1d0e04b40998b4b00ca110c23c8fd916791a762278e348b37250434e854b0b3645ec2818b83108a15c43458f91088611b4231872d06591cce40887ed15851cb614d80af0a060f547c7814700ca1c0e0e0870302390cb6281835915d22c0c57085cd0cca154c1d1832c8b371cb44a0869d0e663e442cd86af108a11ec87386c9142a2cfc20f8b4d089e327a2cdc72d12821a74399859b0d1a1d860d686aa8e670d644f085cd0e66333c57447338e661f7c53e473386b20cdc1b48d4100d632841088b988d5f06b4357472d8d3a3e4452c86fb19520d7c3648a6e8df73af40c3833714de0774346866501ae43c407d88450862299a158c2b114dd1a764a083eb01021a72357c68b0d57151c47b8f0d19591a765368ae70d16151c47b88130e52243c2cd45cb81ae0b8c93992988b37053c422446394de296453385530cca173422683a31f2a47da1d4d1ff169d075e4df8a2504e205cc0d981d686e3284c3ef8aae86bf26fc158c7df144909c691d8a6e81cb14e43458b84810305d404080bb01ca47fc13840e58562293c4df80e50562166c13842b18abe14e42e5884506be1d0452c846322de1f347358d13146a0ac418e837086bf172c422835f144a06cc13885390672226c44e89bf02e60ea43e587cd166a39ac0e78d1301ae260451a45cb84e20ce42e591fd137d172e1af8a2504e214e423485670f962cd40d98173123a073c15c8a6686bf061c159827184e20d7c4df85cb14de293c1a687dd108a188e2348fce8b9709c41af89bf074b0cdc0be889d113602721afc27114de13cc1af884508d22fac3e587cf1cfe3b1c346873d14ce0f8c07d8dd71e223c5452c435fa1e209c653791991449053e19a917081cb0d7c51240bb810202ec0a780e504e20bc6337835102fa0baa138c2f1035a14ec34590f1108a0d347ee8469217213c43e587cd0ad21d9471d85ef05c642ec05383a504e22ba2178c2f10b37157c0a542f18d1623e447a818b0a762cc4878884508d212e43e68e6b1c5e1a942cd85f10cca240c32986170c521f141788e388acb060483381dc89831af465244b98a7642e21f7c0af052e1772072c175010202ec0a791ff01c90f0e290852b08350a8e0d6853b06461cb41ae82a3038e0444081873285471c8471d8b350f9a0fba072c53b07860a8c25a8ab114fa0a6419283a506ba21140728778896b0c8c0d6853b1ec61cb43b18ae8878706b429d82a3078621147ee8ab1064612e21e1c08325610a8e54b8f631661053e05d84b5010202ec0a7820182fa0cdc0ee8f3d01f605347ac414f8abe05d40a783c3108a0e9457482a3066a08021e1c7d50f9a38ec29d81ad078607120a7c53b1ec638cc3ea83210f9639fc4898845074a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcbc002808106660d1c42283851e8e151405887d50f9a38ec85b829d08c21f5c385914f00ca1dec0bf8a8b034a0d8a1c2c545155e0e1458891731e2e2d2c06b83db0f420f021c2c29d0d620ea21a3c5451e8e43c455791ff15163f745584333800a0204199884501620cbc14e80b507d647fc3698c8717c603441318ca8866702d4002832f01023d1c8ff833303561f543e68e3b02b6020c1a38363a5622af21a3d2b109690cce5888b4f252a1ac414a808306c502061978005016a02041c28845053a47fc5a786d30d622c441d28aaf02fa06e41a381df01ae03ec5a5861b08ae10bc38087e7023219041998ae6874b1ac49788b10870b47fc2238b4f01060aa41c2436386c6139a1c2c81706c70a649038ae6865f001405a832f06c62a5c0be83a516621b348bf85230a9643e47d581750642035c83180fb16510d8e002832f0a0602d40d58057108a0e9459886cd06c62ca48a68384874b47fc002438590d605d2197c0b5165e02d404084f122621f3473591e315e60eec1ee80f28633171496e43019db61ffc0358775098e3dc2158cdc109a2193a138c449220507462a38536800b001405a855f0daa02042af85bf07d6345c3e683bb1cd6326c22e85f911aa15a434281d11e020f7457441d1816a2c4c710867e800b02d400281d10d521b347a3827113de0c948dc881b1c761d9c46c42718d0e199485082ef1622124c54590f1108a0f7c3ff81751ba22bf20e8c6a90d9a27ec59781d11e8e2bca0e8c687035a1f7c54b90f1108a1aac5fd80f302ea374458d806b0b9a119c0fd8159165211b45e18daf19f60e740348da682b3119c2268ec7018900167a380b5000a056457985f903a2109c42241d1a1e211620acc0050a2202d4002815921e2171c2fc868b035a0fac94882ef0dbe29f495981d124d232520acc1ad23c6204c39490e3108a05648788a9682b306b48718d66800b001458990af016a19fa062c4f900d63f62002c175016a031459886cd142a2d3c4928929000a439c42240c5818a05641388845215e274445688b100090a3e1a881870cde156c23b81f5206a0774294852f075638842b684e284e302d48578a9682b305d465a80b502962aba062c0b5018a2cc49488a14818b02d40ba80c5000627ec597817309f23e4458d806b0b9a119c8208d2b165103164228057016b02d40ac80c5074a28920ebc4c3207d0316138828f1e6202d40eb8845018a05d42fc8a350c1a03440598c0c83af211405a80c502ea17e418c8eb9146a075c06880b305360ab61b38bfe851f09c41478c9302b109c605a8a43018a05d434580b50bf2150c0ac86a5101239fc8ff8270851f0cbc8b840b5a11602d203bc16700ed08ee278845e816b02d4100815881b7219c0e440b5818a05d405a8845084621aa05ac0db016a03140ba85f902b2202c58885030e822bf422d8e2b161611d42b8851f0cca17345f6861318d1036e0ac80c502ea151406d874115420ab498a8aae81b702d40ac931501b506be729923a81b73d8c155814f066a08ea05ac159035e108c0628175016a2a2c58985f917061b2419e8521210a1b0c06d84430c262c2c2e491f5108a1d0457e40dd8a42036a05ac0b5018a14440ba40db867a405205ac159018a1d0415580b508ea020c7f640b582ea478c409879f10121e8c2fc854509662ac44928929169a2cfc1ed88bf089211147fa83fd070a123424786150c32036c06e80b51f3906be06281af108a05d42118bfb062a2c420d7c159055603140d782b101e2108c0ba828f16222c4c57e833d18021f341dd87d8851f151414742b1810a0c02147c68b05620cf4312828f043e478c404876505fe0ad471842b1969e2cfc156c65b23c506be0ba81af1696326c58541af8e8205d422482ab084611fc0d78b1115fa13bc2fc871b18fe32f49348631197506be0ba84490a8a0f6c2fc91e3117e202425d8b7316fe1e8c308875b085905660ac8e77035e290c15681591d7a29bc0628175056221141fb859b14ce41d429191f08b37199423085f90d0e150c38343f7835e0ab40ac8ebd14de03140ba8a59116a44348f542b1a1e205660d781591e8e290a0ebc84502ea28d4059859a82b3075c155815883af075c0acc84502b206bc4df82ad0d920ac20acc1af144a06bc0d9868b018a05d42a189bf11ae299c3ef815914dd075e15681af144a06cc06281750a86155436290ef1be61b2428f8a6f06520fdc0eb92a714cd1b160628175035e296422d85f9055a1b14533847501e204cc2e688190d9229bc194814f066a18446d046c5835e0ab40628175066a0dbc36488b514dd1726058854507b6218c3cb44db88e215da0d7d08b035d13161ed86e2835f0ab40d78e8903520cdc0c381dd018a05d42a284db0aa613141fb85c8898b031426281748a232fec42244db9d7a2c4c262cbfb1a81108e0d581ad151506be0628175035e1a1c26d8845098a2fec54581ab0d560cd42118abc89b706bc0a784c5818a05d418e860d0bf213141b28ccc898b05d430685450d0e17e43528caf10262f9c39486df065a06ac54541af855a03140ba84c50d92136c42280b10a2206ba2cdc1750c1a03442fc8c18835f211c0d74511818a0c7489744db818a05d426284b386720aac25944c596261a2c55881ad0dbe478c6918ae889671b241b744638bf2109e2308426855b) (ReplayFast.packedGroup 6 0x19440b6854d0f850f7e1ef8f011cee27521efc02f25cd0e1e2a0854502e90d6e22783578b9a0e1a144d2790ee1060e0a8844481c737c4664408181124ac2017c0e3005e0a2498a82890a06038c34385470cca0f7c0bf843d1e8e020427586591dbe0ccc7398c75064a0d5c0a388130b8a25740d184d70e121edc9598065150a12740c18a728103151c1ad88451516108c8dc832507de206c0408a7c887b0d6c7bf800487bf038c3548355069a146c996433389d6196421e428981c60d6c0028c151dbe0c9419990f105110cce7a389c68513038c1ad80050cb2199434384eb0a8e31d476f8325182a1aa41aa86cd051237447a3893707be27aa144cf4724b9060e05783af0239038e00180e282bb1efc27440e3866647fc19984e7182a05741a7849f21e221544298f47138e06b434581e510121d9462082a903060b8c15a82ff043e0a240719119222e48b224fd0af12650cce273815d0a3a0ccc98a849e8a3b139c60a815d128a43c428e449f8a06261c1a1cc8b13590cce0ae83330a063afc90089688667139c73b851c8623119c79f419f8bf60ccc367415d800605720b4d31706c10576273815d23fe305432c90af1e8e271c0f28be1101e02bc05889c5139a3e444e58467033e3cfa0aec16909ce15041aa86590d9a0c4414e85510d06374455285cd1e8e2a3c911815d064219848fd43118a0605f46698f67195105a627383550a3a1b342a08659182a0a742a886831ba2281c2e6818702d227cc911815d064219841754169830e305432c8541068606e415d81690ff2127c27441699c7639ac35185170d0a32b40b483108a3b30544ea436386c645fa273c35b000910ae80b85d4870f186c32187e70f4639fc21543858b9a2a921adcf7906b60bbc0018547039637ec2218f470cfe13ec2a483550d9a42bc4e38933035a11d46f9864f139e37c44e688bf161e0d5c1a78b6086b73d1c33f84fb0a920d6c1c2920100061b0c4ae8bc50b9a3d044b0438586b615240bf90171186072c1aa86cd06a219bc28e838486b7000c2a38dfb088613ec2a485cf06b611d46f9864f09ce06b41c387f90c322a7454f8b59117d18662e692fb096e1c943288e5089cf37ec1ad84fb0c9e15246f984750b9e000c2a384431e8e2a245438a850c32139a1adc5cf000637ec7a3867f09f61524362895d21420e1c4b487730cde0d841ad83210532256c958920d1de1173e0c381cb06aa310436642318d3208c21c5c23f1341096e2cb838a83a7047c45241c58b4e2b320abc25b10e504e605a8a4e805f1a1c2a383271fc6206c73586a50b9e15540d586651b9212fc3de83f3102e208439a81d3020638ec0e2802f048e023486f81391dbe055a0c9c4f50325019e1bc80668dc7150c86e46e188ce22f22e7c5470b9d1b5e2288ef68d9f151c36b404f809e1202362c00312651b0e32884ac89cf1c943cd880f09cd1a5e2a484fb04ee09bc04c83908cff0d540e586cd23fe3d1c00186c30cfe1a5c17785470aa23b6c4ec8a868cff0d540e58f470d861b340018dfb08863e4436282ef0cfd1b1607f84fb138e37c44e581ad0d160e1c35587f90f1627147a2866f069e4ac470290028d8703fc0e58dfb0a920d5436686c306a625b4240804f1e7a0f02361c4fb068d1a5e2a38551139912a671282d50951069e0dc85490aae124415d818706863cf40d38697092d1a4e2a38e2f1f862a3a33fcedb0cfe1dcc1c38a848cff152427d8f2c8cb72e0482f4641869e0b8a30fc6d921a118662a484fb089e4bea30ac3530b8d184616382c92135177e32e931c8ab3194429a40a1837202821c6c16d111106ee6e3855881d72cd47dc40bf88f6152424883e3071a03ac0dd80bf0dc206f22eac17f069a15922e4c29d0ba90b0e1be837f0585171e349861e8b7f0a046a7434b899e138429a81d885db03b41a982a903b6148c1a541a785da37ac0d38594862b211418a80ba8ad318f47db87e90a263b0a0b4c31b13c9058e0b1816920cd15460588c9110d514d629181a90d9d144624886d91c0d139e90c86510bf2139c35244ef88760532273ced51e660e046ec44e39c4a14d425444b583d60a22259c5df0c1111162a08444833f01949584115833e045224fc66105cd126e2a8906e877b02c41de442fa1e226ba1dec6ed0381046622b81190c3610bc38043a187420ef20bbc17725a1124e2368ee8891f0c6c0fd82272139117e2a0845e891b02bc66388f688bf1fbc621880688b303ec4cc44478352410a222ce45093d10f686184a08237046c3bb442d8c0a462a213c4cf09c23fa21fec1672191074671d8e6b03a10fde2368f9a87830d4c4b68181029a320a1d4c4cf09a20ea21d5cc3f193a126c65343a98d8214bc0ec43a58c4a0534749438586a61592040ce3b0ece39ac04043638a463eaa199cf0d0d410cbe5b18e20861f1cfc57f873f089e2c320eac8bf140502060fd808081f345fc29190f881eb03d407c802281030c3c8588f4e800b3d1c040832f000a4c54422829d03aa0cca1a3c54b051e15c2199c3330d62236c46f8b5115150cce8ff8ab1124e24ac5a841d5a3fe06ac422829d03aa05d42a280b106662c4c19385dc866706ac19185dc83ab06ac14e833316260c9c0ea8b0b1d2e37348ef433383560a7419186b123be0d749938b4d01ae1ddc21e8dd70fda184c6298b3e8103)) (q (ReplayFast.packedGroup 6 0x17a651d85e9136d18662e68a1e8bd31f7c52945dd94ca0e0c52e45d58cb204e22e7ca250d1e287a172c65905c9162e8f190ab1d3516262a18c308aff17e4549449f87b6127a2b5c90b0ad62a1c1928a928ad70c9c1948aee860b17ec31042338bf617e456e409f8afa49841198557060a027c2b581328ab302bc05b914912c614261948e6281ef0b4c16887e0809f14242f380f70276013a2aac5030aaa25540a6451d8a3a47322aac5031f4a25542c4453ba35214762048dfa8a3715fc2c586088a2f17a434d41558cca1a1c0aa450990de08ca12cc2d30afa08dc12c824286af0a6c1ab41c98a824cbc3dc87b30e56203c0e48517215914164d68ac089ff051c4f28ac102d626b400240db8a8e17e405880da89cf19644fd44e3805e2fec54944c58a06420a258c65915e5127e2aa87bd0e5e1e9442f4459a35213ec2a48cb2888f17ec65144458db212ca211c23508450ff60a383fc87330e6460942ad815e0a6c156443d9f122402218c6870cca196427585cd18e910ae7f086ce884f00bc05780b71315108e75690c70db237f21fec51522710ab61568c0c87ef38b47f543f38a820cca1f1c9ad16021a3c58443df8aa22bba1dfc1cb00090ef62858fb884e3186c138438f8a96099413183f686d71124262434b87c60e3a17ccf8d15e10bde0a883bc8547173427a84670cca10c422683a306ae3b1c08383be852f199430d82970746280214bc6650aa6173422683a3117106961a6817d0a3610aa0b1c9ab0d2505860a290ac81b7118464880da828b202473f902c82770cec83a80fb224d038e2a38eec80fb17e44fb40758ce20baa017c02f06aa1b54374813b0006038c7a3807d0faa1f5c3bd853b00ea00bc1aa814502c23f74539816301060aa410986d30ec60a641908d3f02cf0b14171416381c605fc7a3807d0faa1f5c3bd87cd1c7601d44ae8b37015e0c840e086f705d505860a28f4700fa1f543eb877b0f9a38ec3e587650a7601d40718a8f150242dc752890f02fe051c4b4842705d6384c19082b506ba08e417b41459e8e01f43ea87cf0f7e14ec278807501c605143328fdd2566171433d8f790cb22a2a0a2cf4700fa1f543e68e3b0a7601d40718a8f035a3a94958814701063c2c18a848900ea3d1c03e87d50f9a39ac71d87cb0a76153c0718a8f035a42dc752868b1f06018c0a386a50f0e194455883f309fe3adc55441158ca21964256800480fb000c01780751e8e2a3403e83252372206c3b38e6b1c76045209dd1ff01c504560f2813a80fb000c017807501c647fc559407581c601f408a80751d8214ec7ee90f11076027203acec10a763f7404e8075054622da08ac07d01c600bc87881451e8e0274425816111c902760be834d05d6133c1fe8f3d013a04520b0c2970d6105161a6817d005e027479e82eb00ea133c46483fd022b05140b14075869a3cf49598081251e01d204ec161057a3f2a03ec0e300fa059c8ff811502fa0d348788f3d109a027208ac7d50fae1c2c3bd87cd1c7614ec0be81a5052e32b459b845508ca06a419081df01ae03ec08a850516750bc632c8be082cf038c8ff802f125e24b40be834d0139058e70787e4828b059c2ea407d81c60d2c178834d00fa1f543e68e3b02fa0bac33881450b02233495980810ba105160be834d05d6133c1fe82e3057a3cf429d80751582018c7c18c270ab22ba203ed1ff21e201f41ee897880fb266422c814d069a1f543e68e3b1e7a01f40a3816315a23ccc73380ba80fb0d3479e82f9099e11640a681b902fa05140d1807d184d0d2e07191ff01c600bc575892d125e01d61a6817d00e90a8e3ea87d70ef61f3471d817d08d2069208ac0af022a07020dbc0d10a9a3d0a0dac54d0959038e1aa81b7036a038c151853b0faa1f3402b8e6b138a3d1c68989c6854700bc1aa81b7036a015c4e941b7836a038c07681b70552410c1a692991bc20a42144c68711ed06de75781b5851206d40db87d50fae1dec1518763064e074449942a3851206dc017853b1fba0d5435486d3036a038c4e292f113ad0a2614482a30faa1f5c3bd834b0ec60744499894506461fcc49b41d18faa07443e6434b8512038c4ba42a3851200bc00189d285130a2429d87d50f9a1f5c71d877b05461d8c190818703b206a46568c4112890a8e07190af13c90a2601783550296285a0dbc1b5005e038c4f1894313a602bc14b81ab064e177459b8509051106d607181b50a761f547ee87cd1c7639dc4eb8937088e32b20dac02f01c6278c4a182970545038e071834b0a763f740da81b71bce0f744e341b7805e0d541a580e30a763f7435486d307ba0daa0dac0e3069614ec7ee83df20860d3475782a501da06dc0da84b510ba445c95843df81c60d2c29d8fdd005e1aa41aa86d31cee0dae49b829d1add0d2e017834b06d6379c4e9436b869600bc43b8875069a03b41b5434b805e038c35483550da6250c14e86b113e20d2c97889d2869700bc0718943053a0a8e3588e7713e1038e15183df005e0d5400186d50696274c4e387d519363e0c03187cd139a194400288dd1c76153427183210cde3d3c07192550d82051c2dd88c109610d2e017835502960a8e1ef802f054627544f98a170faa0d3429d87cd1c7639ac0c38e8d03ca1944002834b20310f7e00183de854700bc1aa89f3142e0a8c02b894487df) (ReplayFast.packedGroup 6 0x17b618e8317016a1b240838f9110ba14ee7ae86590a0a17ec35088130f6e4cbc0a3853b0322496c67c8b9e8a7719642fd86a1101239fc29d89b1138648ec4da453b8cb217ec35088130e5214fc29d85cd02aa275436789448a7724ec503842b1395141629f83590b9a05544f2845f1471121629f87a505ca204c2e287b71b8a0f42222c91d2156344a172c2e50f490ef634687ac871f17ec29f848515850c66248844482c746ec781410782c6041c36687f300f50b5687889c884cb2bbc3478aec83930a6c6424163820e1b3442a8163129a21744db81c905aa0ef41328c950bf2292c7c8838f06322924526904714390b5642e89b7129a1f0c2ea853f0fca0c6c1328a3b1d1a204c40787910f6e1efc99786e1028e292492d8f910bf2292a0e4c85d136e253416a81c8863313ec446850483931f0c2ea853f03920c6c51d8e8d101e1efc18c84b6839303cc2fd829b1a5e33e4698416390aa041c0b181c908be001495883bc8a0b0e341e041c98392001415083bd81e614742f641c9877a1f9418d81c913cd0ef617982a1063d03ae4af80eb2339058e42a81070d9a058c22f800505ab4ac427d855701e60c7c28e85fb0d2a496c69781b705a2339a0b1c8552562058a0e4c659033a0b5464b416381e6058c0028dfb19a222bc49c416381e617ec2a384eb0cb21a84409880f0f6e1efc997849d096e051c1c085c50b9a067449c89f5115e0f42083c365062e0c741b386c9020e282405a853f0cb21e2c0b18a39148e17ec3458d132096203c0a387bf10ba12dc4e185cd24b61e5c7c8860c82c7282405a878b0cb2234442e83bd02a221c47f881630392141447380e1016e21bc58443bd8cb214fc27589f313ca344c5e288130b8a17343db8a07093a11f497641078d920d9c18e8317077a062c083853b12b228e42fd829b1a5e2eac3068f910d8514ee18e878b016a147429d89490bf6413492d453b863a1e2c05a851d062e1de42fd92588a3b183429d82d50a391de62a484fb092213e42ab8a2b06b20eb42e6806b251a2ed450c8b81030e417a083c77908be02d427d85491bf6041c221898712f21a2c2fd88f7101e4bec4ce8f911d0218340688c048ef3199478d8779016920060c08c82820f31ec5cb810d020e2f5c7838c208ef337ec332854709f21de440085fb05124424404880f0ca239fc3df91cd20161a0430985c51ec235ca400cdfb0886152427d835912d64bec3ef881d089a256c80588a512e51de64578800877b0c741de885d136624c42fd829b1a5e18342c18f91253617cc69643bd863a0ef442e89e519ae25121dec31d062e21cc1de88890a8e1de405a84fb0a9237ec22188ad126a0a24404880f1cfe4bec816893b23e224fa456cdfb115a22be2fd829b015e34bc5fc84110c1922b66fd84430a9213ec343835925f60a8c40e89df20162296309813a9113151c49989c50bf60a6c05787791a5e2fe405a8cf71bf50ef62a38779016a06ac34383bd126e1aac4eb4873833a051c0b587b1016921c60b981ab1d4521be23d8ff88e87061c03a8df8837706ec3a140db828e036a433c9f70aa224e2431c5fb0559138e54184e312bd01ee03d831e90ab3d1c42a47e9805e000c3e28947053a00bc177800306c23e443ba8a1f1d8e1c643f4485fa15e1b3242ec5031f1d1e667358799005e1184983883b146921561aa87c890a728848f18a1a909b00bc14c829d1291211e30680d11fbd20ee2fc9208904b27a434789ee9033173422d8b0e902f0b1c17146a78c36115c35345898bf21622406ca47147a29043328d74901700bc1aa890b1dfa28fa3fcc02f138626e44de829906b51fbe52e8efd14791fa617785cd00d6119c7ea47c9a5620c7a2f4c7b102a228747a385e8887b10f471746bf805e26fc7df89b48d1300bc4d88c5b1449199e4f98a0713ca2854331c43d247d17fe2a181748387070c51a415385de487c3ba87190f7e1dcc7358de309f2196429f8e4f0d7e1e9481186a1246212740a986670cc61a2476e85ff0f911f967a3831e8fc3042c0888b88821f043c5e447dd815e05440e447d98a06415a3e2c02f000626c23e1c00502711e9629f90ac8f4700bc4ac893118b6211222fc65908bd1e86017879b800628623cbca59121a29723c5c53f0ef319642758f248eef05cc2798fe684cf1044133472d8e5a1dda12dc02d04b51c06312814d03d61c023bbcd8717720ed46bf477197de302c5c688e1180d13be1be837f09dd1d8600890a88df731bc5ec424984923042324c6490df62eb23a0c7411731001e003801101951d6e0358b988df71bec69b474197b20404611473f846a032a39acb9917b2043c64f472f8a4240ea396c72d1b020edc5db472d875e0ec45dd47238e46364211fcba3177a08fc5d4470b8e163622383c7071a191c8e676823f1a3d1c86614823f18591c6e674823f1a351c2e68e823f19d51c1e66a823f19f91c0614285c68df7042461746c3938601ac52e46498d862ee40858b92860f1924183851685d3062417446f7892613348a646ed8cb202d2111c74d04451ba61228d908d8b0eb4240439b875a0e6a361c113020e30d21c4c5a3007201541d8838923191a6e029810901bd1a664d38d6a8d2708d4469467f875a4a6a133c12b04ce0342321c80d14a51886291852106a6411436044db8a02136a1b1c17d06c5))) (q (q (ReplayFast.packedGroup 6 0x17ec35088130f6e021478189f3141a14ec0d688bf1be632fc5084085810a41cc1f1413b8c9e3e44266841f22f611ec2a584eb00ca196409d85fb0d42204c40787b71e0627cc50389d51e7e0874227811f03f104ee4f28ff11581027e0278a09016a1b2418b831d027613ac1b380430d0e14fc32c81550f4a17142e6880906b239fc2fd900b2042184c318862f04b218345b78d591a960b4c094809f047909667c8850482770c741b2804f09ca183450480b50a820d9c34384eb02aa1e942e288091cfe1df480540db8a7e1792027c6c906ce010c032831d009e036c51c89590bf604ec30680d12502299209dc29b0bf63e4452e84f50b9a119c561878d0fd629ac79f895509f602d206dc04f063a0c5c36480db0c1a034409d85fb1d022f7a09dcac112f22fec56f40db809e0c7418b86c906ce0d9402180651f22036c28480b5027617ec22f8659128a281c35084671e7e203a09dc35907e6279206dcf910a96140c2aa89550ae2110c06d85fb022a1a8440988110e521e443f6813b135233144ce417189ea3c4a09dc6cf070a2b0a06dc18b06b225e427f8a8115ca13d42e6917502e24552027c0db063a0c5c364836706ca010c09d85590c1a034418284590a2a17cc12c804e8be724c494089ba8a2b0c7418280d1062e145412c80b50a9203dc121425989f2126429f81550b8a096483244599456220c44289b308b21f7c05a8a1909f615243fe455986ca0d9c3648317063a036c09d868700863e4428480b50a7e11642fd86a51012203c73f87bf0cca402c81084e90c2614168f28a5688b30d644d983f389ee141209dc13b07af116405a90730f6104ee281854b1f2215544aa8571088604ec2fd83f312a6290452b8a23053648ec2e692768277140c2a58571088625541eb40db8bfa0c742f980d10c1a0c5c1b383650d0e199c2fd8289055a202473f80db20164084309813b201e013e05a85491bf603dc027413b827624fa06dc667063a17cc068860d062e0d9c1b2855901b5199e2a386870bfa17cc18e86c906ce010c1ac866509ea17342828c75016a19442a480f7239a459410a45fd863a17cc18b836708b202d4068860d0a8e17f41ac87b10ab2051c26244598a0615240b58bf708b1156614488091cfe402c2fd854709d605542ac863117fd17f61d684f50b9a434c0aa80b48be70c741b380431f2217cc3b08509033602d42a08f910d921a1c80786651eba19643d887a50a0a31d40a388130bf617343db893b093a0a6c05782ad19f22f3a2f9c54b0a0615c4221895506ce1b241b285551f220c7418b86870a8e04542f28e73016a2024407816b0a3a39fc8d490210702102c8b4835910c6265a2f2c68709d61e940aa88090b9a39fc8108a9f24762bea284c557092213ec2ef838d0116017482f821505a60b4484d44df86b21a3c56f43f3852e40b44a7881f0fda1a9a1ebc50306b20a5c519438f9ef202d21abca910d1e2a5a10ec68b091214fc32c87a51dde425440941d988c2119c58b41d5927227fc4fa89f910060d5a083c5fd190901ee34382a2809317341c7404380861fcc024404380861f22024c6cd0087010c024810706ca1b2450480b510ba01ec18b831d09ca0c143068b9d028e0c143d8904b0d16291a03dc9c30d0e0872021cf47008601ec0244135889e0e8c59c856881c3151c00284e709124b7c1f888ba80870384364831d062e012450480b506ce0d9408384e50c1a054402183f307c5010e0c583ad08fa0d6409b85fb00862e72070c0490d920d9c1b284df0fb2163c50480b50a82122418e831701c213ac32c81350a763a240aa8715035217340ea8824826b140423e8df3026e04d429185e503b2011c70d40e18fb22344327886f1f22038443c83d710d1137e364831d00920d941b3831709ca282405a885d0a12140423e8137026a179402383cf09be429a284c53b0be6272c28489e88be71504218453b8cce2832272d23d0c9d0f5e272836b8b9a0552125cff1000901260248f470f910726345846709ea17340d58547000a139c8568be118ea202440784c7166a487479f404986ce1b241b5804906ca041c3ec83d7063a0c5c29d85fb039217b41258959148e1a2c82580b50a3a44520e4c29b105e20c40e4424b863a17b43d8824a8bdb06445ca453b86b20eb43a143d7863a0c5c49889b5138626cc2fd829b0d1a0874125c0b50a3a19b210ec53f215a13ac0aa88090b8a17cc73f8e6d205a26f20e4d22d10010126024836508be036e2f680b480930c7418b836b0fb21b241b38365009227944a2887b13e621e42fd829b015e151c34586a510221d54125880101b613ec2a4851d07ae0ab206dc29b0bf60c7405a865903920b2467c8d2705ea350a024c31d062e0dac3ec86c906ce0d9410e84fb0a9237ec28e80db126a20b44148801071a0f5c024804f809e08f206dc53b09f61a1c2a3866506b2173427a82a318ea277c32889552136036c4ee421d8d0e151c18e80b5215a13ac32c88090a0a055473f85c50b9a40b410e893b1cda24fa10ec1c905a608722f6c61105c50dae1b5861106ca0b8a29dc5fb2229145649889b1136a270c4d983290bf60a6c6a1436b816a1b241b38107062e0c742f6885d09d6183429f853b0cb214142fd91150d42204c3db932f093a051c1c0925b212e24f46368945126e24fc1b584490a29) (ReplayFast.packedGroup 6 0x26e2062c15d0026069c0c780c512a617341d1844f03aa004c29f888b0c2615a418e85fb129103160098dd100d6031444b84670b9a222c7e28691063a28cc56187eb074a3cfc0e4c5df0169031675e8451099218640628ec70fd62b0c18e8a18831f05740d384f90a9607244a990f312b217341d1844f0cca186c2268687205a41243df8ec710421434768818f0f29072600981c903ae288c53587df062e29020ebc5cd02b21b5c51441c989f215d40e58573088602d4268853f066207241b58a6a8393196429f806b1e7e05644078838834f004c6e8894f14ae069c52e8ebd143e07240eac1cb0169072629f8317063a28f42228a2e834f40b440f87ed0d4e0c745174185805e1fba0aec01302ba07540d380131ba206140eb81cb0f8608c4125893913ea279c0e489c88497117c118ca49136e253452684c91439075e857815c834f057400981a703ab189437b41a7830a0534017815d0026374400181a7043a24c4417894b02761734177868b05ca21142ef8614834f004c0d390af0f89069e3f482ef09f20c040d341bf88ce3b6c3ff85cd03ae1dd20d3c2ef005e374451e8edb0d161dcc73587a514b20a3c6e5418582ba004c780415d8a96004c68c8185002637440ae8a53132627fc58f8b2d08be17343e186d70c22407454d415d834e061494e80131ba219940ea82310a8e42b422f880f02ba27d20d3c14d030a004c6e881bf14a6264c4ff8b1f165a117c2e687c30dae177c0d38a9a837f06140098dd1037e08c60e587c283ab29244db894d02b229320dfc6870f6214fc85688091cfe402c321815106360754079404f809e26da0c2c54b0026346401780131ba206fc2218231030a092c17789b51df624c2125c02f1dfa2032118c02f14ba270c4ac8a6b018a0bbc87f8792830b06140e1c013039506160098dd10cca0c6c01787a3030a1fe44d94185805e06120dfc0130a9615d20c6c687005e1afc7388c5b064a290a0c2cc5b05de1ffc52c4153964e3dbc57741358a7e17fa08ec3a3031a1b9208dc8130e12047202fc29d02360d7202ec05d00be37ba075c02f03860e1205fc4f905de07941608813098e41da050d291148d013e27c8a53027214fc95781548087140c20c87a4802713943f9804f21e2139400980a1009e00bc075804300ca32d442988130e3a317c3a2404f8026028417784e5005e03ac27f804f017e0c6c77a8a1910fa08743f4921f02a628843cc8772817f139400980a101d613fc02790af05de00bc10e8edb0fd20fca050c01309fe00bc07589b1215e1392009c04f002603ac42f8a1c8027013c36680eb0aae004c05f8185026a0c6c07985fb02c600142488549014217ec0278043152602dc371854909f6151c9908dfb0e2e110c1fe4135809e004c02180eb017e0614878857f15062a4c0b191e3000a204c39483e51e9d02fe0098547009e1b340758373030a06fc18d8695056203cc45385fb02c6001425480bf03f22a542e68134837f004c8788013009e06140758a831fe20c0c00241858026013c07584ff05a9004e02786cd01d613fc2ab8013063603cc2fd81bf0c1a109c0688b53030a058c00285490142257c76b8a92837f013c009831b01e617ec36684ff008608c40b180050a3a06fa0b1c65902c508c602780130d9a03ac27f8ef5139107de88581f68027013c36680eb002642bc27141858a8e219a009c04f0d9a03ac27f80430a9608c4009845f000a13ec70a84a9205e022c00a801700ba017c6f786bb0309004e3668a830026092a118c04f0d9a42bc4e440eb8006013c02b804f01d6139427f894d04620c6c07985fb0aaa25344db8f911492173436b8a4d05760d149318954846313fc075804f129a13944db8173063e28ec34581b30462292c2a191e311ae20245268b351eee073c19080d7256908c602780eb1476139418f81cd09fe010c009826481d73d1c07541bf8a9213ec70a8f910bbe022c02e805f1bde1ae4118915681d706fc07543e5828e021c3f141bf809e015a075c4e50356013c0e684ff0086019428a8173032a0014308801300ca07340d58173032a00140df897b1d3a03aa0dfc065035605cc0ca800507be3ee459a8e9d21d5004e2a484fb1c2a12447c885df0ec2022c009805d00be06fc35a8def07ca455a28ac5571272279c23189f70a963e4433789f50a2a07222aac847149506562768f5302a2065228ac49109f63eba284c5cd14a91416221829689ff47fc272c04f0d99137e0fc83850d1e28821abc357152511660178175108a296414e88188833204c3db867884cb152c345804f008601942ea8139091213ac29f87a51012204c40788bb0f6e0f6424e838104d6110c23b8f3f1491076603280890cb213ac244854704ca3f0c5f088091026203c45d87b7093a0fc44c58b1703b23cfa1f9cf1f10a50f7e017854707bd09ae20c826b08350f8e0178894870b2a5c0178a2484b300bc50d423d92f600bc4a5421d92be00bc4a341f9952200bc50f413b931200bc4a7409f9c2a1244045821500ba196a027c04f141202d4364836500860c5c18e809f0276291c51c853f0cb213ac68985fb1026203c3db849d03f2021c2ee41f989d601942a5847b0c9e3e4420f84cd14ba28a479f821d089e047c6f68a6a8277027c18e8317009e282405a86c906ca010c09d80858a821224504865909be)) (q (ReplayFast.packedGroup 6 0x1e9c906835882ab292426d8a4c82a732e41fc8ccc826b0d4c31083a90ae50476857804281ef01240098043065e28840018a4b063a0212075c0b7038240c445540d58356060a05fc1ab07ed028634580a0816317ec60c40a1835a1e1a04fc47d2109021630683051999013e0d380f2808702840248013009e010c04f8317063a3e8450480b521de2c247f889ad0a76051c042819c813f010c02780a1005e0124009890b03862cc4877868f163d010e02780a10026010c50480b50cb2433c0714043809e028402480130086004c1df40438d0e151c3d890ad02a2204c3db8043005e27dc48090ef13e9013e050804f0092027c18b831d0162261c4bc8d29134902c60278013017e02840098049009e027c18b80b10a8a0c7434387b1215a051c0a888130e520f5449b832d126902c605880bf83962112058c97f07ae3fc449e409f814200bc02780490026155c2a389931316199405888451b9613ec2a480f70886448c2c485f9131a203c40884710f7e1fb409d84f50b9a19ec3228115052a027c10940b1805e1a1c41f883d091212643d890ad0cb22b140a8880910260c8449c8e7f0f6e3e9480592e5043a184c4c481ab1f8e126c4c640a1809e012400980b101420c5c18e80bf21de28241aa813901aa29945238a390cc6297206ac3550272196409a86871c5e202473f90cf0bc502fe4a8894712b225244a581af247d028600981cb0162013c0248013014202fc842805708fa137a05fc94712b2253453a8844814302c40ae80bf1e8e063405089c2817f26dc52985e9027102c600981cb009e0124009813501620d5418b831d027202fc84283630fb2131409281470666256205fc04f0092004c05f90ef0b1e196406a80eb148e29747468f8925c903ae32c8e2f1012204c73f87b7120228f439e8a5681ab1964275848914ca26ec52a8a5f0aa61994199878b023a38ba05fc4eb0092004c4a8895901a225240aa86010b8a387c5f18ccd02ae05e2058c04f002602c484280f906c61f641908125158a2562058c04f21e21e8c4a6404f8026072c027405f988e315c669404f809203fc009805f009e0c7406880d5016a196407580b1017e0d641d6839881d703fc06883d705fa2b7a06ac049009e017c009917f0a6602d406a80ff063a034432c80bf01d610f41ac40d594ca41cc199405f81aa017c058804901fe013c18e80d100262f8a06ac04f016a035402f80eb809e03fc024831d01a228e432c80be81ab013c05a805f009e14f407f8049063a034434386590d46204c3db890106b202fe0248013016602fa02fc05f009205d406a845f14190356024805f070e05d4027804901fe0c7406880130cb20ccc07181510642277463690011835017e0248a650092004c02f866502ea13ac34381350cb231d426d850880bf01240ba8a5f0d0e04d40b0404f80be013c529804908c62c9a027c04f002603546e585490a0601240b591a917ee4a0c28192d681ab0124027805f1e8e03ac06a83870aa1035657780d502e903ae51d813901ab1a3402140bf8c02306c60c857d01a9017e00981cb00be02fc0248683005e29743478a6e817f017c017804f01fe012405f80eb02a605dc22c8a4282a7004c027802f01f20c8476f889b113a2d42075c049009e004c05f8ebf01d60c6c0ca405f805e013c02f8a6f0cb20124341921910261edc99884d680bf00bc0278049017e054c02f8a43237206fe979881a80bf013c02f81778a7a00bc32c91f31caa286a02fc013210a03e41b187d908860c8406b806500bd054e02781531d7e03ae18d80ea82a701240278013017e0a742308ebf02a605dc23885bf1f8d054e21b8152832b00bc07f80d1037e0c140ca41bf805e29d450c4153805e29d451140bf805e140c0ba81350cb20ccc72a814721062882027c0bf009e26dc024846313ed013e05f8153037e19940a98f47063e02fc024801303aa4a740278dcb0a92110c0e481d700d6150c27c85cd23c631d4409871d0f22064a0ebc5430aa229220eac1c9009e372c2388bfb0b3629320e4c3df1475054e7a380bf0092292c577845f0f863ee43088e7f1d3a054a05fcf47017e00bc4e189b52372206c73580490b1226ea05fc0491e8e0bbc4058013063e02fc6e5844310764bd205fc02f09f20bbc0c68a6f148e196405f868b00ca1b0c9068484837f118c52941a78c0206563068f188093152c009917f0026439c024415d943a1a24514404f8f86117c0274119869e171a06dc06b09ee0bbc0df40c5830e4062024c0490a96004c68c40498026072c024819502ba0c5c49b868b063a24d4062854701b624fc0098dd112760e8c27a80b50cb2200c2e685fb18ea15a433090d881b7004c0ea8541128a004c6e88431127501260e1815d00923af406280b5032a004c6e88317063a196466980db1b8643b44ed40db815e2f840cf89c6809303140ae80b5032a004c18b831d0092196406d89cf142210ac4ef40db8026374432c811901b6275208cc0d90231012605a854b1ba215cc40184d10676069c5018a110092277a0d3c0b50cb2077406b8119823217346648dc319a50466503811906b1065600981cb02ba031422f80b4831f06ac0b98194818b004c6e880c51372057449889bd031e270c2e68451109e053419e85c70392196429f8317063a26d44d987331d19063e0098dd100f6) (q (ReplayFast.packedGroup 6 0x2d202cc05900360c5c06a836701ba037c278854701c243c44e340e19e9a1eac4098ea70ac6110c22980e11bb623cc1e040e1939a3a1c4e740df802643c44e940dd81aa016400d80dd26661f343e88e3b1cd60eec3f68f87028e0d9418b85fb1e9a23dc35089eb0d0a194432c8e87016a27b42548eb713d2133c3c4869c81bb035402c831703560d9c1b2831d0a8e004c4f88d1310261ca440487650d1621d443b90bb24ea029c63589050b06146c2d88af881ab246400d40bf8bf602b63c19332810b0b4c16882c51305019e19e831d062e010c17180a9057e0e9202cc01b00b2019a021c65d0a9a010c1c982c724c63aa202cc08508be02d418b83550d520aac02c90f1017d016699987d10fda1f3c38c87cd1cd638ec3e584f30a9e151c07f81ab1e9205cc7f38f87038e035c0a480a7015a04cc096844300ca0664195876b0eda1d7437f82b701aa1a94350850f0cee19cc3dd805901be10a431e40d5814e17bc1238243058a31e205fd3330f9e1c6476387cd077639ac71d8a870bf623dc254854d0d423ccc5f28a84810b4ccc3e68e6b1c761f2c3b28547035a3e0c34590bb1e9e19443528241028e091c17f82b505be0aac63d85ed041e041a033c31d00ce0fac05b86010c1a0c7418b866d052a0cf45ef80a905c64514162823680cf151c00d83170026019c58385fb02c602d4009831709522bfc2e685fb063a02141b283671d0e0c3c58683a30ad2184c054c66f111e0a42042c013062e12a457f85cd0bf60c5c00984a915fe15344718e87067a02a41878b0d072619741d18ea90ad2133c82e40678036151c0338085014e42ec39588151a2502c62ed86b2810b24641b2836701621a2c47b88090eca0d940d680d5010902c6345854721762f5439588150d4a059c44c40a99d0e05342e340678d1606b418e80130c1a08cc47b866d1012204c3b2872921760cf406a401b863a0c5c009801b00ce027c4f189d7047624d204fc013013e039c3e68e6b08c6478c4b5409f92ee2fec55f4067863a006c1f5860d016e034496940438a9a07c200dc0430036151c18e83170026027c4f189d7126a215c2a784690faa13c40d6868b00c63e0c07287cb0f9a1f3c05a86570ca617bc2f88e3b1d8e12a42a690bb13b6029c05485cd1c320e041dc84bb00ce1e1a04fc31d062e004c04f897712d61f547c180630f9a1f3c05a8e3b1d8e1c64254854d1e9e2f944b7409f863a027c5f587cf0f9a38ec18b845f016a12a42a6807d156e3e0c7a78651028e32c475b409f863a0c5c0098abf08be02d4254854d15aa01f4392880f1e9e3f0c0a386511d6e1344159407d88ce01ac3df8ec70e3201f2024c06b19922e84108836e8037010c18b8013003601242a3809f09721f3471d8e6b0a6d027e00983170d5e27c200dc3170036151c2fd80b10036004c04f836706ca17ec18e8317130a058c05a84a90026151c689899b0b9a204c39488090eca1a2c0d685fb217602fc06ac23921020bfa05fc66d01d2320204fc3170a8e17ec04f80b181ce1f343e78e3b1cd63b1c38c8d1311ee1a847998659016a12a42a68be512f9027e2fd8547062e004c4c281631a2602d440884a90fda266c2e6888b0672184c31f836e80370a6c00d808586ca0d9c40b8c4105c630f426882c902a23adc05a401b815e17ec00d8469199a2f8c2088cc0803717ec057831d0026117c6668be3016a160c00d84110952330494d84671c3e242432e8ac680fb064c37040499286013c49b4043863a0c5c00980d10c1a010c05a804906ce01f456e8ab926661f2c59a90af035a277453c80dd05723faa03ec5fb0cea25fc4d1804f8dde3d32024c0130c1a18744b88add15724ccc2348f830f9a33043288e3b090e3d3c27e8147095e0f1470f4043863a18340688317008617ec30e82ad02c624f2021c9dd1fe22ae2009c07d0092004c48c80428093010c03e80131a66004c0e5807d016a0c5c18e808500260124027804300fa3af4068860d01aa02dc058408580fa0c7418b804f016a01241c380431d7a004c04280e10fea054405f832101ae3cac04f40e193d6277463682f0813f01f40218fc50a42012400990bd090215d2042c45f139901f6009804f077e027c02b807d0cb213ac0278541013e17e423186a11012204c39487b7093a150424481ab005e056c0e380f307e20c6c45d823c80fb01f428184eb009e027c0d5802f0092196402b898b033e391c07981470636076496b407d809e150424c809f035600bc02480850cb244ec03e86a11012204c39487b702b6071c07980e10636279a04fc04f00260efc027802f0092004c24c80f7023a04e404f835682730124027802f023a2724017857f02c503de0278049023a08740178a930a82154206eca7915b225c492b89dc81ab19641ac89010f66203c7e18a7301aa275a042c1ab005e3bfc4fb404f8026013c87781cb02ae03dc0218049010a0c5c18e80b5060a04e406e90fa827314f424486590d1e28f49548a56810b013c02b8156809f0124027831d00260212027c04f0026055c07b8161147606cc0e581390a7a122434788bf02a9013e07b804900260c5c18d80d1009e0586001815682bb1894950404f809e25320abc013039603dc021815721de04d42e741578026072c07b811d144a251c32c85f90d1e1a8450f88130a02136c3cf85771446) (ReplayFast.packedGroup 6 0x1f3c38c8ec71e521f6c18e8067143203840bb40678a7213cc98c87cd1cd630c42f885f51e9a1f2c73f87cf0f7e38ec794831d0d0e0cdc33286532012185c31686290d02021403390f1129102162798f290ca214e40bb80a10322338c06b8084823b039c08e89b709e21eac4fb8f631392061c79481770ca2139c09cc1471d6e133c80c411d85e60c7c009801b0d96039c29c84f326321f347358c310f9639fc34390090c5a321c127826304be31dc5f1838b18c902863b284f30a72153c05081ad02ee189c17f814903ce15e2073c01b01ce00bc08e8a47063628e42fd8299005e14e44158a5d005e04b44e184f126321f3473586a10cb21f1c537412d89e20bbc0c6411d8d1600bc1aa84f10f56242c08e89c31c86194432c81b514dd04761aa802f09e21eac48582f305de3ca432c8a6f09521534386818481cf006c08e819501ce04b418b88e711d2291c56081d1130e01dc7bc884316262a3c32c81ab02a904b6073818b032a294c0b380f309e22a6c2fd81ab1f5204e43e68b271cd61a8432c812c81cf065429c8193062e291c4f98ac101ce17ec3e687cf08be02b471d8e6b07763b1c38c80b51e661a8458484a90a9a2f9458041938a72294c4ff80f301ce17ec3e687cf08be02b471d8e6b07763b1c38c8b311e661a840c98b26832b0c7418d8af6823b1a2c1798539003604740ca831f09e21eac05f8adf00863e0a0cac11d063a294c27887ab164e3e0c031812d822a1534598411d8d1614e4096831d023a02fc4f2411d89e61eac79493190f9a1f3c71d8e6b1d8e1c647a68a3915be05dc08e84a90a9a2f9456b412d94a627fc278812d01ce3e0c3d581770f9e2c9c7638719032712a42a68be5163d06363e99318830714e47ee4179863628ea0bbc1a12631059e4ff8ec115ed05860be8e5e82b7153408a41578026291418d8a3682ab17ec09c86a11cae02ea09cc5fb016e1174200412d89e6039c3e68e3b0f56047605d81ad079904664d9831b136903de0fd82af07cd02861bc848b0141006e857801a810b076c0ee84d10a69006e8ff801b01ee021408e80030a7200bc50c89b106364ccc1778a1b0f9a1f5c3458e6b0ef602b40f285ef070a3b6c10e8013032e14ac290887f11021b5408c88530726108208ec02f0006041e0098a2681ef47fc0838085003603cc00980f700ae0c6c5418a1d1f061d4c0d689c9032e32c45c7410781ee006c0098057153103de042801b01e6004c07b93330f9a39ac29c831b032e1a140568e430f4a19443e1811d150628ec0d58106823b006c00980f726661f3473581970d0a1e943e18e430ca214e4056811d143a06b4083411d80364ccc3e68e6b0026065c34287a50f86390c3288539015a06cc083c01b0026065c34285390a9e1b545b3815d0f7a120c6608e3f07da12a427e8a4b086a262a07bc01300362a6407b801b00260d3c7bc8e31165e0b2497540f78036004c4fe801b00260214079831b15ea29447f88b2f0356006c00981970a5614844c8808501e6294447f88fd0daa057408c886b0cba2c94241839304d503a62ea81b5149503965288003144d037e32881b50ea503762a3802f002602dc300815b0dbe1c9c39585130f3a20541ff86a10702194432c8acf165d02a6009802f153217ec4c880af08c6067c6668be3164a105c08a4085803608d418f80131c45010e32886590085013e0a3816b135a02d2021c1b50169006e8ff831d0036013c4d98013063a28dc279831714561eac0218a3080cf0c740098a37062e28ac27987ab14621a2c5f58e430f9e196405a84a90a9a01f45174043863a0c5c515868b002628dc44288831c86196419c80b50086171c1b38066809f013c00d8085002627044d88317136a024627885391e9a1eac40989bb1d4e158c2b0846908a626e44988ecf13790216027801b062e021419f8a1a810b1a2c027801b010a004c513801300b243c44ab40598bf60c7414d866d0c1a024405a8cf900b219641b38cd28123004c254854d14b61734233807d0fd62b0a02cc0b519f21964642404f80360c5c00980591382013c4da40598036016418b8013148a4ccc3e68e6b0a7217ec05686a10d0a3b2c32c8321016a19bc3608367062e221c033405980b2006c34580850026227c19e82ab012229b4033c33d05c6310440b806705920b142688213042a459425740918d1606cc0b9853f215a202459a87650b96073a02cc01300360c5c02c8a4512964ccc3e887ed0f9a39ac2fd829b08d21a84516867718f5016600d868b00b2021629c80be80b30c7418b801312ae17ec14d866d067a0b8c15382c50152234c10a401b8036016406e831d0026278c278885b10b20c5c4eb80ff0f56277404289c52266018c7c183ef0169021618e801313c613c418b89d70f56277434581ad1f52018c7c187cb0f9a02d432887651c7639ac19c80851f0e189c0a3809105fd037600d805901ba0c7400980df063a0c5c07290f114e5039618e845f016a039c3e787191d8e1f3471d85470d163e0c7a780ad21e203862fc8a79095215345f28a7681bf43c453f40dd80b2006c0b981ab0a8e0aac06e84f301ce3f9c3e680d71c760f340e380b5014e04cc0968087067a12d40098b5b00ce11fa06ec1ab0a8e117c05a831d00260c5c55f88c70556019c009860d04662b745b288bf15c603c45ad40d580c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c0bb8c16832702a409f80a0815b02b47e1418d993e18ec650418589d61c4a0c1c4090441059e27684a08023007400880090032059a0bcc391182d05de6d2851082cf04bc116415782ce0ce40ab41678abe017e00d805e82b70c840abc01b24dd055600d833524dd052600d814e8273006c779412da02e0f0208ec33b100104663148d4c820f41b41754067a15e157c03386d301ef006c65440efa2a20fa2056c651056a02b2033d0af00cd03a60a380a880cf157c03340e788922592070c0131945037e00d928681bb006c1af40d5816a0e1205fc01b1d1d02b600d82dc8153006c17040a180360b6a04fc01b05b1024600d8b5e810b006c8ec407f8036416a03bc01318f9019e19d801b06d9017e3658ca880b3145c298404f914200bc47f4049945200bc54d4043805e291a00dc05f0036004c0218049162a0c5c02c40498036004c02f804300b20124345801b0026017c021831d15d629c436588f7009e204c407872900ce1b3c48d89ae80cf24b44978ab300fe01dc0b0819d168226bc5a780650621012600d801300be010c0248059966600bc53840498086004c00d805f142e1a2c179831d15d629c42fd81ad00922acc47b86df0d56058c4048b49135e02d459a82ab092215348ce8feb0642035c26c82e325320a4415f8517227d0126021801b0026017c5388547063a2bac689801b0026017c538831d15d6204c394890f085d010e009801b00861b44024805f00b2024404280670142027c14c8e1081430244009802f03560a244048665015239fc81280dd205a184c5928de91655021602f8049008601640488013031602141948edf1ef229b2042c329005e021424c8368813f004c52840598026010c024868700be0164033809101ca00bc0d586ab00ae2642048c013153200bc513405980be01240218059012206cc00989c114a206ec2e4858b1f7629a44ab8ee114c502460838059802600bc54c87df13f9010e18e831700921a1c02f801b00261b2c0488043148a2afc54682891012204c73f87290bc61b3c19090cb1309010e18e801300b2289c51b85fb2476206c73585890d42010c5314059863a004c04f8a7f065248ec071881b008639ac02c409f835a1a1c14488090eca39fc04f83290d5a0bec33082b502fe39d204fc289101e1efc027817f071e199400984e919562a8a048c31d062e0124343805f002602445228abf151a0a240d586df0d56202458389851cfe402c81686131bd22c32048c013063a012402f809f012227043ef8a26813f278c3ef8a7e81230a24404850b066a0a244098729101239fc2a3900b205a243c3098aad12ce03c45bc40598b122b72024c04900be01640488067046a3b0418f409180b2012402f817d0026024401783251dbe397c5364091802623fc04e408594a2398c59740678026055c01780f306362bd202cc2010093017c0098059009239dc52240498092004c02f805914a22704343832509f23b7c17791b90dd629b440d8a5b1cd612a42c48a6280b3004c02f8049005e016473b8af480b3004c02f8049005e27f447f88fd0a8e0bcc18f900f165e061c1a6904300b2148c296899120d615442b28b2502da0e5488f826a80b306b42a3868700b2206c71d87671cd63d3c85d8fc31862051c05386510bde03da02cc34d054a03b47de900a80930c7418b855d0d0e017c009804913e2291455f85470bf601644c2829b091a1544355866d028e054458381a9016a1534248924f096501660098317063a2afc14488091cfe03bc8168b0c80930c7418b805f0036004c365805913c628dc80780b521e225dc04f8add09522b542e6833700910166009805f21e2019c4e0805912ad019e34380130512151c0d68813101e1aac39487bf128621244258f530cca13e405a82a7030e0cdc17582e3102e2fcc26782bd058a14d425782130082309a02fc0e70036017c0338085005e1a1c7598e43064e0f4c7a3809d1435021600d80e700be019c3438539010a0c5c18e80ad1c8617ec2fc80431571021600d80e700be019c07386870a7202b472185fb0bf203cc18d81790962056c577406780ce00bc34385390cca02b489b85fb0f9e04643df812d0c6e484a033c6870a72019c0428317063a02b489b8e430bf617e43e687cf0cb228ac4eb8a73157238ec7638719016a3e1c254854d17ca2ada042c6870a7202b489b8e430bf617e43e687cf0cb203cc71d8ec70e321f0c18d817913ce2a0c5778f87095215345f28aec80cf1a1c29c8067062e0c7405691371c8617ec2fc87cb0f9e19644eb8ab91cfe02d4254854d205a2adc55d807d01de25aa033c6870a7202b489b85fb0f9603cc73f831b201241ac17c405f81ce060c009801b0d96039c033805f010901de19b807718e5017e18e86870a721f6c02f84f1015a390c02187ab0bf629e202fc17f066e3cf41b781dd1ef209ec05a8c8d058e0b240ce805f00b60dec0208804810b019c17980e70d0e14e400d87db010a13c47598e430f56037c2b540858d0e14e42788eb3226e390c3d583210f96194473f902d01d219640bf8115000a148c2a681df01f62c82033c0e7023a0c7403386870a721f6c04280bf13890216048808501a9024604889b2810b061c343853909e202b472187ab02ee17ec328813913b9019e07384f31e521bb429c84f326321f347358c311e9a) (ReplayFast.packedGroup 6 0x53e0048f64829b00240c44135801206f208ec00902c903ce004866881df00242ca40238012008a069cced0dd234e2067c227009502ee549802f144102de0d08c86811700bc443404f8542012a010c1eb03d249ec863804a803b09bc65b804a802f00240f583e08013005c05b814d0b1a161c2c08607001200842e8801d11da23bc22d85cd0bf236ac0278db6803b00bc2c08587001200842e880170b1a181c05b814d112a17e4449801d133e013e23a86d4804300840cb814c803b161c2c085d122c636da007c3dd009500262c080170b1a181c010837b003a003c00991a9239a36f416b80cf029e0022007c581002e163430380b70daa013c017801706f6003c00e80cd112a054c5f1404f816e1b542c080170b1a181c7cf88ee802f00840a6801709f6255200bc0211e7202dc0ae854d029a0dec007837f0b0e005c02780bb01de106c237846b0daa056c94d808b17c633245d0810101a6458a077c0bb016e013c0108f3902ba13e40a6837d0822101c277861301ae034c98c87cb1cfe402c31288a281a700bc0338777115102ee05b80210a9a3ce40a6837b0b0e16040bc8c8f1d321b542e880a7199203cc8b18295005e03ba05bc0bb02ae2504025858d0b02183c06980cf1142245c30080b700363032067c02106f6004c701811c81772504010814d06f6003c2c6801d0b02153405d80cb0c12323a05dc0210b1a16042a681348043008405d85810b1a181c0c081b4804302ec4628021019e4a3a010c19f017623140178581029a35c444980bb118a06bc0cf802f001e008400e801703764bbc2fb41af87c6067e0cf86ed16aa067e0cf80bb0b22160432f858d035e23440da88ef0c0e21044a0804b0536474c1538d58836b02ec0a6858d0b02152c462846d0c12250466141af817606040cf80bb0b22160432f858d11de181c4a086c923a636ea0cfc3eb0176004c2c885810cbe163430380cf033e25048e98d98819f16042c686070176004c0a6837b001e0dfc00e91c5212e11c46e98d7108720a0414380f5041e033a0cfc8fb0d1e23b205dc155033e23ec32c80bb11de16442c0865f0b1a181c36a8ec4833f055436a85810176163430385910cbe05341bf819f035e356c6dd829d0c6e17e46dc884123f24a3a0d7c02f0375067e15081550daa160405d858d0c0e474c0cf40bb87d606d40dd81af0cb202ea0ddc00f0042007400b86590bed06d60aa86d50b22160432f8cd2835f0554027419f8036366a0c0c14d0b22164c1be8581074a124a0b0c2a500950576432802f10a1056e418802f107d03be41f886511fe23b40778bea829f067c06841358c123a6208ec04b01a2067c75640f5940a09cc02540f3918a05346438ccd01e600bc41f88ff08d218dc6608cc908d64a3a079c891053a20c206ec4110add034613a9147009502fe1a080be80f71304654404b80f6012a05ac329077a3dba03dc02f0369012e025807b0096055c51b8013029d01ee03d90f1143101ee02b804b809628e405a815d00f5012e0258a371292034450c815701e6485c4d98f41145e11947e78f47145503460258a371292055c73b80f30c4628aa05ac0b500960d5436a40b58096034451b404b80f602d451c8687009619941ac868f09d228c43fb91e51cfe414205ac07b016a03cc364804b06b21a3c518854b1a3102d603d8003143202d44b68a38816b03745158325016903760018a1922e601ea05acedf009501ee03d80f30f3601ec07980b512922214441835901ba1b341a980db1f4a26ca06ec0b5026a28e405a868706b228cc151894880f702d4519894900f60cf45ed407b86b201ec51c40b5946e02d4068c15701e502d64a48a37146611548c287cb1cfe034451c80b5237228aa05aca33129228dc05a8e77143103465198949146e02d450c90350036061c1a9884d03ba0a0463e40b588663d54741861314720c8c96d8a2a809702d408e84fb0396012c2c78a09029a03cc366802f11060bb2025c0d1009603cc01789488097034475e89790cca1a1c1ac85cd106a20cc27a89490a8e31d43288337030e03748e6909b0302077414a804b01ea0d6c4b9411d816a03442a483590f4213d40798a091f66256c4a489790b9a04747a3896a823b1f7c38f8115126903460dd811d1432047406881bb09f6152401780f317062a041ac8687075a0a8c0d78a7a823b0584068c3590376034408e8ebd02b63c3c539415b8376034408e8ebd138a2864364806b075a03fc0098737178240e4337805c823b03cc01789b301b603ca068c1bb01a2271483581c081a304740e586cd02b603fc068860d1472398456f415b838620740ad8fe28387152403e411d83961b340dd84fb12aa047453d82a701b9047627d8955029a072c36681bb02b2232c540838d023907064f2807b13bd06ee00181b582aa03ca0d7c95521a502d605a80f3005e28d20d4cb25005e298a0d3c02f14bd04660d381191a9235443158d528233046431a862f1aad046608c8d4a834f069c6d686330c7236d20d3c6370c6218ec6d841a19ef631da058c55b06321b6429780b10c1104fe09f82e2833f09f413d82c2833b366c1248cf281cf1124073861b0fce18f2005c00b004204fc17441998d22125a0cbc4732225065615e82e282f311ac1a541778c6a34e2004c54909f6004c0bb800902f105de2a480130aae)) (q (ReplayFast.packedGroup 6 0x34fa15ec01b1b0d0ae600d8c9e84c7006c070826311c21c6a15bc01b036a104400e42b380361bea158c01b1b390abe00d8b5c855b18d407042ab800a1504413426380361c1a11dc01b17de090467e41b7832201b68cb874b0de60154036418d884a1a6a097c5a703d9038600d8ca28137006c017809a81ab006c0c640a584c615c2003d1ff003604e401780070a96026e052871117b1001e06a8139005e1a542ad8007099613ec3e1801b0356038405786cf17b21cac111809b0e7e20540238eab0755038677f8018800f04e4065801b01aa04e434a8349025e001a065c01b0ae200642fd80e108be44ac0cd8409108a2f648e6867d03fe31ba003c0af000e17ec388912b17bd001e00d80af039a00bc4aa8f9117b2001c06591890076308c5cc80d90475035600d8139005e1a542ad8dcf043a272405787dd01aa2f6427d81b6837f0d54001814b043904ee01789591d7e08f409d91b9005e254475f81bf047904ee01789590a06152c4aa8f91263e254c282813a854f006c8af42a580361cb2150c01b16d22dc45ab8b7b19b62daa144c01b16e909de00d8d8e84eb006c65042738036111a0cfc01b033d09be00d8784804700ec04a802284a700c4129426d9a6e0dc469e426b803600ac61a907d1a1109a62f08e1682ef09a431c817684d3361c31b8d3684cb302c67a8d3884bb44d463e424b994631f41238bd8809b01347c88dfe83ff17840ff42398d724c020f5c083220907a607986c681cf1a1c2fc80e68347000482a419d83d207ac00e419b882244aa0c0c4e1099e066c11681a2822b292c2248a4c81c7038c7a3806281c70064033895f1326199478e819c80cf019c071883d02b9038e08a897b0302038c0334115929a019c08a88450302264c12e801902a2428c38741819dea25ec08a8845129a018c7f88018822b04540c08992822b04540cecf4712f504563548067022a3de400c418180ce13ec0c383471b82262c11c897a822b062c071c6cd0032006c4a68b7d0aae264c07187df1fe21a644af8845030e13ec6e591cd0b7a0f142e885491701038e00d894d132619447e18813101e1edc3df8807108a372c27c866501c619ec5f0886d06421714053814705c607c48d482cd033a1024052406392f625340d681151322018c7bc8314822b25ec125818112be08e44c585490922140c4a6854702d646f408a92d71c4a02b41c08e8d00ca26244c988130b9a13d46cf87910741060641e8180849725344bd88450cb213ac24485030d16151c11c89ad0f4a262c0a388091026203c2a592d70e521edc032849d098a0e044af90bb1176029c1ec841b088611dc79f8988847317e42a1894d23c6204c4078ea70e521e7c132823900323fc44228dfb087e092a132c94d0faa264211cd1e3101e204c3cf85430bf21a2c2818239108a37ec0b5824b8886426c8d48651070245a41fd813b07b611c44c642398bf2322c82540a5884e02920abcc3907ea30ca052c94d0166292a02cc0a500b105260958710828b34d45d68d3911c233fa02dc5e70bb60072009c02f06aa004c00c9291043a42bc4ac83250d9a35f200cc05b028a25140ab89430d92004c11c81490bf637446cd893b0032452a0a2c24b127208e42fd8265028a24fc4048e7f2016184c377824b1272250c11c801b23ca05220a2c14504cb30c42a3893080b7092c49c402380b6008a131c417225509863908c38829344ac3888c6d0bf6303200cc2372535002e00c800a80af052402b410b8c9a042a0dad0c7036907b60f6864b01dd097e225849e83833ab40e0425d8a0605f47148321021d08ee58c806b13f1044e58c802f14ad04460028a4282170c2c28b401780b6005a081c10302162f1c0888c1e8217042c323410f9eda1c3a082c10f1736041411d8b90821f044c087425597c633341238c86847716143f0416984761a8431a863902d108ee40788150f7e1dec25b863b06c1019e0338990820b042c0828b8a8227042411d410f979a044c08742538bd62e92127c40d1d21040e63f8bdd020630920d3c45d08a6069c22e84531641092e0178930849300bc4e1424581ae013c8444243809e0a4211dc585179a04045fe423595ea00bc52240cb846a032a058c2350ea1012e11a80b08013002402541838306012a008c011009508e64a0804a846f08d42c1419b846a066a119c2350631001e11a8006846308d428d422d846a406a0dbc235036d0206040804a81bf037c025422b891e012a0b2c165009508a611a84b2844f1a7c025415b82b6012a111c2352285074e11a81d2844308d47584211846a49f2101c2351cd1080611a85a083ff08d437341fd8db6012a0fdd2b1009507c6959804a83cf08d483d40a5846a02920f2c6030095077e134804a83b707f402541d984aa012a0ebc2610095075612e804a8193032402541d184a6012a0e4c22b0095071e114804a8183030402541c383f6012a0e0c277009506f6302804a837707fc02541b584da012a05ec0bd009502b63fd850b0ed2051c40480ac835f108c60b804a818f031c02540cb800e032c09a80990625034e069841122b906962fd8c6283431b7411140b5836602d20cfcca318ba091463e4197829a0baa004c009210d062600482e8830300240d2409d801202720bcc0090c290596004842c82bb00245a8415b8012080a0a9c009120d) (ReplayFast.packedGroup 6 0x2cd47f580d7069e13ec2a480cb0332106c32e83a50485018e00980e31e5e018a009cf47047a04b410e801325220062009cf47047a00bc0098959064a04b410e81b30d1a46e440d876705f60ad4411877b016a087c70986710d621d8c14a81c3010207c494d801c825b04e40968845002604ec00c802f18b62562009c1391e8e08f48ff80192522004c10e412d805e20bc2a481b9047a06fc00c817d025a04ea0dcc1b90aba003c27d8549046609ca0dfc2ef085a06fc21682f303163c8410e823d00270d44009442d805e3bf44ac442b8a02015a214d07900ad0fce143828103690e0e4dd802f07cd0556535802f07e5054632c86650df2209c1c183e702a20aea09dc155027504560aa811480c70554031406782aa019a071c15501c508d60aa82348177055405d41a782aa069a0d4c155035101260aa804881cb0554072442782aa190a11ec155047908760aa821c884b0554258442382aa39f2210c1552329107e0aa88f08837055441e441982aa229a203c15510c110060aa8b2687ff055459043fd82aa2a4a1fdc15512f50fe60aa895e87ef055452643f582aa2ca21f9c15516590fc60aa89f887df055454a43ed82aa2caa1f3c15513ed0f960aa89fe8683055451d432f82aa2bba193c15513cd0c860aa88ce85cf055452842bb82aa292a153c15512990a960aa89b685270554529426d82aa1b4a12ac155143908e60aa8a96845f055454141f982aa27220d6c15515ed061633286590a7e1a1c8e890248303067420a802082ff0a940b1c3d100ad02de0aa86d5016e095412b82a682bb0554520802f15e10226044805682973e4402b4113a15e03e2087c44f057103ee565805681f305542a58cc2817f17341f240ad81ea06d42d88606813717e4070405782aa026c02b802f14ba02b40018056815b07e44b6814a8137055402b809b1cee20dc0fc409b80ae00bc51e832502aa015c01786a90d9a043c76f81cb14b1015e04d815500ae0c8204dc155013609b40aa80ad1312015c5488139149206b41a680f913ea3bfc5fd8b1b162e03ec6e5828f163d026e0aa8057152204e404d85fb01c244ac8738ee5083d026e0aa8a49131202bc04d8155149217ec0708139017e27d41938163058a2c6c27d80dc817f055402b8a91027223ac0ae40ad82aa015c8788a9080af06148ff8155030a05fc5248b1f00ae26240568aed0682003c05f82bb047202bc11782e703020b1207dc1550d1a061454882930e7a4024089861301f63eb4296844109ba0312149c155027229244fa8185152243c44c48e7f05263ee458d429382aa0a4a193c155030a0c8654890af07d10a4e7f887dd04db003c576418582aa06147a38aec8473055470e418582aa27d452487df163e04e44758ff11636152427d8fb9166a3fac337834f0332035c0c285df074a0a44149804f04da09ca0c2c155162e17e430f80e0821f055401781850a723acc7ee8327147a07e48b9810e830b05540c28b1c83eb070c0e6c04f038106160178a5a82970734087413982aa04e2087c155021e07e40aa802f030a052c52e4185805e296c29c8fdd1cee28f2087c155005e044c2ab83e703f229640c289b90a0605f4087832f23d607d481a85290471043e0be8503005e29741f4810f064203e20c2c02f14b20bbc8578a5d0c3606121f3c15507ce07e21f4c1550d990f9e0aa885f0395044e0aa8112800f0554003800e87cb113c15e43e3807600fc0e0406d80da0da21f0c1550da909b636c82688037006c1364177803605da12ec01b04b9092e00d824a82af006c0ab43df80363112132c01b04c9067600d819c828b006c0a243dd80362db202dc01b00b50f5e00d8770847f006c11f43d5803619221e9c01b0e450f3600d870a81a7006c069407b803601ea1dfc01b0eb5008600d80208307006c0c14011803600421dec01b0e690eee00d8740844f006c11341af803606ba0b7c01b02dd03d600d80f48773006c6374035803600d20e0c01b03810c3600d830c84c3006c13041b5803606d21d5c01b17dd0ea600d8cd48743006c5b543998036302a1cac01b1a150e4e00d8cec8723006c688438f803636321c5c01b1a090e1e00d8d84870b006c603437f803630ca1bec01b1ac10dee00d8d7886f3006c5db43738036346a1b8c01b1a690dbe00d8d5c86db006c64e436b803636021b4c01b1a0d0d9e00d8d7e86cb006c61a43638036360a1b0c01b1b150d7e00d8d3c86bb006c5df43598036364a1abc01b181d0d5600d8c3a8697006c6b44347803632921a2c01b1a1d0cfe00d8c48867b006c678433b8036336219cc01b17d10cde00d8ce881a3006c068433580363172199c01b17450cc600d8ce4803b006c00e432d80363132195c01b16ed0ca600d8c4e8647006c5dd431f803634e218ec01b1b290c6e00d8d648633006c67f43178036337a18ac01b1a6d0c4e00d8d088623006c604430f80362f62185c01b19d50c1600d8c508607006c61543018036340217fc01b18cd0bf600d8d0285f3006c5d342f1803631f2176c01b18950bae00d8b9885d3006c6b142e580362eb2170c01b186d0b7e00d8c2885bb006c5e542db8036347216cc01b19f90b5e00d8d1e85ab006c68a42d380362e4a168c01b18450b2600d8c02858f006c61742c580363042161c01b1b2d091e12380e08583006c6b542bf8036))) (q (q (ReplayFast.packedGroup 6 0x3460688006810f021c00340c7818e001a094c47b000d049e2378006824b11d40034121824a001a08fc129000d01e603c800681e303c400340ed81da001a086c161000d01ce0398006817b047c003401f817a001a005c01f001504261d6839680af0f3c02b4107878a015a082c3c700ad040623c805681a311cc02b4087810e015a059c3cb00ad00a601481f881570cbc0178a3e814b0c9c01789b481330964117409787e200bc4de409384920f92021c0430359022e04583208107113c14b408180ae11f400340719e5e0cba037c083000d018e031800480db11dc02b406b82ee0382033c10500b704c4003402787a2015c02d8067004e2ec2033c3af076e2eba02dc3d100ae35245d983b11a8d00b622b8461005a00bc1ff4055863e091c1cc4053841e0092026c20b0049011614082f0807311c402b4037839200aa011c04f033a0f8c092820f079640bc0e0801d00460a0c09f817b020d00d62118196805b118422b8a5e8057016c0da801d04260a340d881d303c900a601789b0804f35141da8d48804b02940128027009a0834022817e804b00a4012869304e50096013804d004900a6013804d004a00a402680a500560de4199835d05f200e42d1827b20fa0b4a015c0a502fa00a4013804d068e0cd413d802b04ce038417f91970e8e1cec3b7402b800e0264116802d01c217842d2860b07d600d408482df00560d5201ac03506ce0c2c189836117ea0d92016c5ef005a0c2c2ce826b06c100b608482df06aa055c015c37f07120c0a014c34705d600b4013804d006e014c0be802b0e220fac01483670626168c02a4029805600a40c8806d0056168c1d881f680a709cc026803702fe1694016802706da05f402980670e220fac20b838901ee10841d082ed021a088a033c365065202541164053800e04241958289065208b43888097082e080a01bc273004e099c052402d867a069402683370666009c052802d04ce0c2a016c02d06760ec401b82df02420254198822d033500de02980930212063437e86f100dd00a6174837d06960e2417e4027805200dc2f080270442086201bc037004e0ee202ad1a1232d00de175802706720eac02a803705ba01341c285a306ee0fcc1ab85b92342082201bc03701fe035c0cc403782fa001a014c0a50552009c0b980d0804f029414a81ef02be17bc013824d0eae1edc17583ab00aa078c0268385005a0dd42d8820d07320b241eb8207076a16dc2cb83eb0e8e1d2c30587810de6174c12d807100521f0429e865502cd009e05282eb004e083402680a502fe04040338037024e04ca01bc04d014a001c03580ab015e02cc0df836b03b20b8416b828104fe02042ec91970e8e1d3c11283dd05960b341828037063906fe0268007014a02ac1da820703be0dfc1be874706e60a0413f874f01020dec2ec822505ea0dbc1668677070d04060808007016602ac0df836906060e5417e828104f609fc64c834505b20e2c3bf85d90e9a089417a867706020b341c841bf800e02ac02a81bf03b20b8418d82d7050209fc1ac85d9232e1d1c3a5874f0de6089401483dd05960c120dfc055000e02cc055820711c21d1c3a581df06fe0df43a786f306e60a0413f802906c60dec19685d90596089417a836e820303fc093837f05c23384181402785d6075c0df82ff0202009c13a41bf809a04ea0afc2eb009a075c05280e1037e04ec0af838506d20dac0ef80ff004d057e0f380ff02be09d467082fe82bf0e640af83aa83cf09f40f383570c520e620f3c27b000e0764080815f0605077e003810104f60dfa0ecc007020209ec17041d7841a02920dfc0a5041a013407081d704760bac0af81be83af0e141208372837f0b5c120839882e706fc052404d809a0c3c0b9804d014a05f40dfc00704f60eea0b9c17301c209043af404d809a02940be81bf0816011c0b98251000e08fc1e6810903ce0982026c139037e102c02641bf82fa1c420dcc467036f0fa413b41a78552001a0cdc33f036e0ea20b9c173081244aa0b9c17302fa0ef400341998776001a0bec2a90149043629385250a5e08a2052c10d04e602940b9c41522550096012817e8293069c0d48449028b0fb40178a68814b04e4139810d033609cc11b817f04e60294280929a814b04340528272821b092c12e8257021a085a095c2770c660ac2086c5e104410336086830e804b085c095814907d6099c0708201028a09f41288025019a0c8c1ca83590726465c2cf91a0828b0f4c131823e808b01140eb819b04e5048e35b826c819b18a41ae834502be0d8a022c17d0332085c02281d903be03840b9831f06320b542db85d7040a0b1c04a8123028a03320b9c17d0332085c0ef817301c10666003829b033105161f5814483331c441f5840b028905f6095821a82e718dc13a413b85d609d41da836c81970b94065831e82670b841da837e820704cc0818006825b16dc88840e3825a18e4071412d862a18b41b040e38c560d7a065c3b506e102d618a831f075e0dc2040c35d06c60ed41ac406785f20da41da8394809b37ec026406387d2072a00cc1c124d606d2009c3a700ad001e00980e3054e001c09c801300c6006427c806707f205cc153854703560fec7f888450a9213ec06580812136051c750806503f5020600982a700ce0fe403180190272038c7f888451f72) (ReplayFast.packedGroup 6 0x3040714047836a0a340238095232603c46fd80e68183075414180668013004c02881c3001200640e18009036a033c0e380210382004c0288037003610142a680410922002c060813d01ba054c0c4810b012214c206ec4910ab603cc6ee811c8183002c2a680410922030475a40c5828216f40f640c1869e054c0c48307028602442094009802601440e18037018a02cc20a80cf02320024005c4a3094a02a2004c0c10302010424881530312050c005800901223772005c00b1fad0316020801300a20e6c0d88087018a0a32028c5af0b520462017ce770085004e0098105020e070c0278216803b00741cf81b4802704e40e18013025200bc1cd8109008e152427d810d035d00be0e185af0b5204340e0811f042d004e0e1802f002645940208ac9073615242d984ad01fe014419a827503e60bfa009c02f077e004c07085f910ba0e0a009c1c30b5e0e6c0238012805f070c0278182803700bc00d863b0c660d6205cc3d5018d02be23382b8814f03cc1f44005800a094a052c0050229022e00285d4811300140724085800a109a041c0051c1501fe00280b880fb00141fb4077800a270203ac00505cd01a600282ba80cb00141524063800a0a4a024c00504a900be00d82bd0c620d82011c00505260a8c1fb4013809e0062002c13900c60014057802500ca004c14d846701be01dc3818651041603a2009c00501de003e0a58138800b003c09c80050295003e002804f0386003c0448212801f013c002800f00c601d409c802f03f20f9c00983f1022e070c0328212800b013c0e18139000a152427d800f00c600bc011816b02da101c2b980370092473432e83e9042603cc02e80fe809304e40028063004637ec0b681c303060372011c005027246a41c0909b0ca2018c23391690045001603a802f000a013c0e182390d1e0ff4024814700d1012603a802f08321ec44d6804902b6010a034c07f0429008e4078fc3014900160318069028e00140e18085004501a600286590b9a119c2a381ab265e0aac3d787b50f72131c2618b350f1e1cac0e78e7902e1008e32c81f5014e2f8407e400f801e018c5fd80a4802700e423082b8801f04e4017800f0856052c01183ff0072004c2b88c8902c5008e031800f08ae022c15c400f80c6062c23382b9001e132409c802f004601f423680828047013c0e18037027201a4236862502e607c41a78ef900460a42034c04f0386018c0178131083e0adc1a78c41038e48f40a6838d0235003e0318075027200bc1fe800f0a96010c088804f03863fc403440e381c60382041c0830801043e1a4804281071f7c052407d80ea00bc1f7815500e31f7c07c4063827201f409480ef024a0204017810f07fe0434031807102ea13ec2a481c3035e047c0fd4071805e01d41fe865900e244ec1c140718272140c017834300e1018e2a38139005e100403185cd02a2140c041410f827201f4040810f0d1e0012087c13900fa04a4077810d0272152427d80ef038600dc5c3809a80fb05cc03e807500de04e46fd8065021e00143478086823700bc09783f4821f00bc1fe8383031e05d203ec1390a9615c4266811b1bf6001403e8157021e04be32c8075005e0fbc89d83f0823703c46f640ef8bf603aa06ec13909f615241cd804f01b9037e01280af053612f4032811a81bb1b642da819f003a0704062c1c723250276067804280eb061c06e807518820fa203ac34d0272058404e8187018a01d4171866b1e7a065415f829b038607c401b80ef025e16a42d280df239a0a7c0e040dd8272058406290af009e133c1f485fb015e03ac07080dd058904462b882b908ce10aa07ec1fd008503e67a3804281cf052415c4069866a060c034836c80c3018407e40cd85e203341754007810e001a059c01d082a06d2055d2db00850296007804280af004c0688056813301b4214407d885601b42b840438272026403e842b02c601f404c8043010201b401c80ab0b360572045c1f1016607ea03ec07d011602ac22d80a48117022c04c80f8814b01f40458099036d022e2e68099008604a409280ab01ce057203ec5cd0132010c332813f011602940c5815908ce1ffc0ae82ef0682059c23680ab05ee04442a484fb00fa1c143f5914f0eb20a540e181fb03e200dc70a8b8101fe054c02e4167813206e20b1c3e90aed04de2158136827f01940b94113810237ea076c08702c503ae89580e08133044c27d854902ce029427c8dfb0886020409481250b9a02ac0ae85430bf20f6c8fa83a31cb2184c1c091a9028e03b404c8003068203ac086867d035e047c10940ed81da04fc1a98fd0822704440bb8169022602ac347842b1f3215c20b4c0a50222026432c817b06820bbc0be817702d20e3a0bec167069e069c17182cd1bee08520bdd13b014905de0b3808102521a3c0554167a15e059c04c8177005e029408884251c9905de1a780a50132059c2a48dfb088605dc03e84c90b9a1cc43f5815d158609147f54177814a00e4036815d1e7602aa0b3c341215e000c04c40a5814a059c8ff804282cf02940b382350a063de4720841d0221059e052855f02cd05ce01281fa82cf146407b416181da47aa0afd1ff07d1055e0948cdc827f0d4c07681dc826f02042b84133802610ea07fc0ff220104c607f86c481fb03fc07e4007826e001a080c101000d)) (q (ReplayFast.packedGroup 6 0x3c0868001009a00ec00f804b008d0056011801c8017008400a80090046002c086830d069e0fa407b40158012005409c4021801204e40278080802b013c092401386c20b6c1b383110626023c01981a10dea01fa008c09b0005003e0278008801b034402b80bd02650026001800f0006009403180090c26009c312807d07b647d42a1800d0d1642bc02480290226000c1ed81b304be12fc061400d80060024309802500c6189403e91f508560d3c337855b004200540248023002200342918529026e036403082d08013000c0128063206a02ac024801300fa0f6c00480298006150c2fc87c3011612247774009800617e402880088027000c01280630bf201440048003004a018c2a185f9206a012405587c3011612243478eef07b2004a004c54909f6002432084ab059e4732006c015013a043c0064025804a00a428180030bf21aa40b183e903961f0c347818500720212014c6a900bd00960128064804f000c230845b008a10ac0788026804b00940388048804b41ac0124027807215c428f8132804b00bc34686a9010a01f400191eb01ae09c43d48cee800700a4011804f021a000c014834d0619000e01480030049003e00783e10581003e0158023004e0bbc0188077021a01bc0074031809e00ae03a80278a8611742b387cd1cd6478c07c401d8b5e00b40044017806e0102009c03901f50016027810c8003010c00b8599000201540ea801d0622004c1c281e10e721b748c383aa800300ac0138121002e166402181d505ba00c40028001025a0c0a015c01d0571005e00e82b90bc200ac12b8c61002e010c0ea825700b231540298bd080b3095c01381211839009e2e2802680a700cc2e08082804f010c12b81d1042d005e021825703a20c5c02181d1002e07545ea4017808607442e2805300b2009c00b800880b3014c2cc804303a2171400982e501960dc40d1800480a71664021805300ab023400240538086074400e82c702420c5200ec63b003a0ab402181d10bc200ac1b840178086074400b401d803a0ebc22185c5070203b2015c5af0055013e011804f053a0bc2005c00b0261014600580ea8033002c00c404d801602b2025c00b03d5011600580a48087002c895404180163be201fc00b24cd00f60058d76806b002c928402d80160f22015c00b0c0d00a60058068804b002c05d4023801603ba00ec00b08c2110c2348467005a01a40d4829d0222147c07d80450265005e0ea801c801f070c109400b8016005c057800e803b0a1c033400b8016104400e80c9002e04e4236806d004a008c032807d02b21324031828f0091008e027819d053a036c0118003078200a2012c00b0272103c0af917e8047024c1ad809680433bd402140118022010a00ac6950085003684f80428017007400581bd039a002c00e81ba801704e4005801d002e013c066400b80160074236806d0a96005c027802122fe08ac021868b001a0a7415f400d80ca01f401184c902f20122005c01502be00740f2806d002e003405380250016134c24a81650b860e941f4400b80da005c2b6801d03ca00340538557001600fc0278215004b00740368017009e00342b6854b0aae083c15b81c7007a07148b0800b1c2a15ea00ac01d03e9003600a800d01fd0076012802b041e09cc2f7801d0082012c01a402b84e60074020802b01a6012e2e6806d016d0106026804b08220104159404b84de010613980f707d203dc2108409081a010402181ff080609f496c84d506120282020c1ff046209e413e827b05e6084405180a9054201648ff923d0096456a01ac017053601042088d50803b10441394017834e00d41ef81a7003a0084028855b006a005c09481010c260abc13a80f705e201ec091863701c21024127813b06da01cc03c83b3026a010c6f2830d00e9007600b801d018d014600b812900bd0106132825700a900d602080c7021a005c08080530b7600d433f81c0806b014c3098041021a031c2e280170252049c0808443006a03d42f7863d0fe23a9c8b78145074601447db40358082005c02985ab03b6049c063810d044e3cdc0108129038e1c04142803480a701040638017002604a4029872f257a017a029c0170252017c02080c7021a008400b810102524b6c2d285ef08860f840bc808900861a2c782916e80a3141c2b4401d823e009200bc01d018e069c00b801b00a2016c0e183f280a3005c0d380870b9a035418f401d834e005c012806b003602c42d780870b9a014400e862507d1014605a80bf053201f200ec2c3002f04e402081c3008204340638021003a07942d281b5038e005c02880a702ae00f46fd857b22c2021a01ec0a9007a011c02e814e80a3055c2a58dcb0132458403c857b008f05bc05440178082031c08681b5003a00840f285a500b603041f98009078607a400b4041834e0074029802b8b4a385c134802a803b00740d3819f00a60076063810d03860702005cddd01fd0026027801300a2070c01b800905160a4400e800b02e5005e1f4812b057d002e020839d002e002c0c98491094e0244062809e80130d34004401d8026006a004c01300a2070c004801d0506011c020839d0e92046420a8102808f070c00e82830026085c02380b920fd011e00981c3038203040da40098026070c004804701660a0c05c8066808f070c0048013008e) (q (ReplayFast.packedGroup 2 0xe7c00c400580060004230845b0886001c004800302720004230845b061a17e4070803f026e147c21584430aee003400786bd231d0006008800b000200240078015004600140048023062a006c14e80410bc2004a007c023007a00d400b801a8003002c00a8139004600b42ed85b10b5a16948e682bd02fe) (ReplayFast.packedGroup 0 0xc011800108c2043400181390002110c6fd80230bf2038400281c30b5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31389 : (runProg 6 (evenMask 217) (s31389,get4 s31389 0) p31389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h62 h64 h78 h80 h84 h87 h90 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31389 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 (R u84 Z923 84) 90),Z5021,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1969,Z6980,Z1969,Z1969⟩,(R u62 Z2754 62)⟩,⟨⟨(R u84 Z183 84),(R Z4124 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1184 87),Z5221,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2098 u120 120),(R (R Z7338 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z354,Z4588,Z354,Z354⟩,⟨Z1492,Z5724,Z1492,Z1492⟩,⟨(R u107 Z2273 107),(R (R Z7513 u30 30) u83 83),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3392⟩,⟨⟨(R u107 Z551 107),Z4852,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1731,(R Z6669 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z7777 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1063 u23 23),(R Z5065 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1994,(R (R (R Z7058 u16 16) u80 80) u92 92),Z1994,Z1994⟩,Z2830⟩,⟨⟨(R u65 Z233 65),(R Z4172 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5279,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2178,(R (R (R Z7365 u16 16) u30 30) u80 80),Z2178,Z2178⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨Z382,Z4674,Z382,Z382⟩,⟨Z1572,Z5761,Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z7601 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3451⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4877,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1784,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z7804,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5141 u78 78),Z1105,Z1105⟩,⟨Z2048,(R (R Z7180 u16 16) u80 80),Z2048,Z2048⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z283,Z4340,Z283,Z283⟩,⟨(R u90 Z1286 90),Z5463,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2221 43),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3260⟩,⟨⟨(R u65 Z446 65),Z4745,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5810,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2336 45),Z7662,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3495⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4916 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1863,(R (R Z6855 u30 30) u64 64),Z1863,Z1863⟩,(R u113 Z2613 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,(R Z5166 u78 78),Z1133,Z1133⟩,⟨(R u56 Z2065 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,Z2999⟩,⟨⟨Z328,Z4533,Z328,Z328⟩,⟨(R (R u90 Z1359 90) u92 92),Z5488,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u107 Z2240 107),Z7426,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3325⟩,⟨⟨(R u90 Z488 90),Z4775,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6261 u16 16) u80 80),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z7734 u30 30) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4960,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1913,(R (R Z6929 u16 16) u80 80),Z1913,Z1913⟩,(R u113 Z2714 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z5029,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1981,(R Z7003 u30 30),Z1981,Z1981⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u84 Z187 84),(R Z4148 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 (R Z1195 u83 83) 87),Z5261,(R u87 (R Z1195 u83 83) 87),(R u87 (R Z1195 u83 83) 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7343 u16 16) u80 80) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z360,Z4604,Z360,Z360⟩,⟨Z1509,Z5731,Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R (R Z7533 u30 30) u83 83),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3397⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4859,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1754,Z6713,Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z7783 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3974,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1071 87),(R Z5072 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2015,(R Z7073 u30 30),Z2015,Z2015⟩,(R u56 Z2841 56)⟩,⟨⟨Z249,Z4216,Z249,Z249⟩,⟨(R u87 (R u84 Z1233 84) 87),Z5291,(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2202,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z2202,Z2202⟩,Z3211⟩,⟨⟨Z392,Z4691,Z392,Z392⟩,⟨Z1588,Z5768,Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z7644 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3456⟩,⟨⟨Z618,Z4888,Z618,Z618⟩,⟨(R u107 Z1828 107),(R Z6809 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z7826 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R Z5148 u78 78),Z1114,Z1114⟩,⟨(R u56 Z2052 56),(R Z7193 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u113 Z2924 113)⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨(R u90 Z1340 90),Z5467,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2225 43),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3300⟩,⟨⟨Z460,(R Z4753 u78 78),Z460,Z460⟩,⟨(R u87 Z1613 87),Z5831,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),Z7673,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3501⟩,⟨⟨(R Z696 u30 30),Z4927,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1879,Z6889,Z1879,Z1879⟩,(R u60 (R u56 Z2639 56) 60),Z3756⟩⟩,⟨⟨⟨Z152,Z4086,Z152,Z152⟩,⟨Z1140,(R Z5173 u78 78),Z1140,Z1140⟩,⟨(R u56 Z2069 56),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u83 83),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u87 Z332 87),Z4552,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u91 (R Z1410 u83 83) 91) u92 92),Z5498,(R (R u91 (R Z1410 u83 83) 91) u92 92),(R (R u91 (R Z1410 u83 83) 91) u92 92)⟩,⟨(R u43 Z2244 43),(R Z7454 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3337⟩,⟨⟨Z500,Z4783,Z500,Z500⟩,⟨(R (R Z1672 u80 80) u92 92),(R Z6314 u30 30),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7738 u30 30) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5003,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1939,(R Z6937 u30 30),Z1939,Z1939⟩,(R u113 Z2725 113),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1034 84),Z5041,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1985,(R (R Z7008 u30 30) u64 64),Z1985,Z1985⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u1 Z201 1),(R Z4152 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 (R Z1199 u83 83) 87),Z5268,(R u87 (R Z1199 u83 83) 87),(R u87 (R Z1199 u83 83) 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7356 u16 16) u80 80) u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z369,Z4626,Z369,Z369⟩,⟨Z1515,Z5738,Z1515,Z1515⟩,⟨(R u45 Z2308 45),(R (R Z7537 u30 30) u83 83),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3417⟩,⟨⟨Z579,Z4863,Z579,Z579⟩,⟨Z1772,Z6736,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R Z7787 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3980 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1083 87),(R Z5094 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2021,Z7112,Z2021,Z2021⟩,(R u56 Z2847 56)⟩,⟨⟨Z262,Z4231,Z262,Z262⟩,⟨Z1241,Z5302,Z1241,Z1241⟩,⟨Z2206,(R (R Z7375 u16 16) u80 80),Z2206,Z2206⟩,(R Z3236 u64 64)⟩,⟨⟨Z402,(R Z4733 u78 78),Z402,Z402⟩,⟨Z1601,Z5778,Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R Z7650 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨(R u45 Z633 45),(R Z4904 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1850,Z6823,Z1850,Z1850⟩,⟨(R u113 Z2555 113),Z7837,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4052 u78 78),Z88,Z88⟩,⟨Z1124,(R Z5152 u78 78),Z1124,Z1124⟩,⟨Z2056,(R Z7260 u30 30),Z2056,Z2056⟩,Z2946⟩,⟨⟨(R Z297 u78 78),Z4516,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1350 90),Z5474,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2230 107),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z472,(R Z4760 u78 78),Z472,Z472⟩,⟨(R u91 Z1617 91),Z6085,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7678,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3521⟩,⟨⟨(R Z747 u16 16),Z4931,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1886,(R (R Z6917 u16 16) u80 80),Z1886,Z1886⟩,(R (R Z2675 u120 120) u124 124),Z3761⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4096,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1144,(R Z5186 u78 78),Z1144,Z1144⟩,⟨Z2080,(R (R Z7327 u16 16) u80 80),Z2080,Z2080⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u87 Z336 87),Z4562,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),Z5710,(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7458 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3353⟩,⟨⟨Z512,Z4805,Z512,Z512⟩,⟨(R (R Z1677 u80 80) u92 92),(R Z6574 u30 30),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R Z2483 u80 80),(R Z7757 u92 92),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3614⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z5007,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1950,Z6959,Z1950,Z1950⟩,(R u62 (R u56 Z2736 56) 62),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1039 u83 83) 84) u92 92),(R Z5058 u78 78),(R (R u84 (R Z1039 u83 83) 84) u92 92),(R (R u84 (R Z1039 u83 83) 84) u92 92)⟩,⟨Z1990,(R Z7033 u64 64),Z1990,Z1990⟩,(R u56 Z2793 56)⟩,⟨⟨(R u65 Z226 65),(R Z4164 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 Z1216 56),Z5272,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2155,(R (R (R (R Z7361 u16 16) u64 64) u80 80) u92 92),Z2155,Z2155⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z377 u16 16),Z4648,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1547,Z5754,Z1547,Z1547⟩,⟨(R u45 Z2312 45),Z7574,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3434⟩,⟨⟨(R Z590 u16 16),Z4870,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1779,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R Z7792 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,(R Z5101 u78 78),Z1098,Z1098⟩,⟨Z2043,(R Z7141 u30 30),Z2043,Z2043⟩,(R u56 Z2856 56)⟩,⟨⟨Z268,Z4330,Z268,Z268⟩,⟨(R (R Z1278 u26 26) u27 27),Z5456,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u43 Z2214 43),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3242⟩,⟨⟨(R u1 Z408 1),Z4741,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u91 Z1605 91),Z5796,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7655 u30 30),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3488⟩,⟨⟨(R u109 Z660 109),(R Z4912 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1858,(R Z6850 u30 30),Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R Z7848 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1129,(R Z5159 u78 78),Z1129,Z1129⟩,⟨Z2060,(R (R Z7295 u16 16) u80 80),Z2060,Z2060⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z309,Z4529,Z309,Z309⟩,⟨(R (R u90 Z1354 90) u92 92),Z5481,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2236 107),(R Z7414 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3319⟩,⟨⟨(R Z482 u26 26),(R Z4767 u78 78),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z6253 u16 16) u80 80) u92 92),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7683,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3546⟩,⟨⟨(R Z773 u80 80),Z4956,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1890,(R (R (R Z6923 u16 16) u30 30) u80 80),Z1890,Z1890⟩,(R u49 Z2694 49),Z3765⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4118,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1176 87),Z5214,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2088,(R (R Z7332 u16 16) u80 80),Z2088,Z2088⟩,(R u60 Z3068 60)⟩,⟨⟨Z344,Z4567,Z344,Z344⟩,⟨(R Z1488 u30 30),Z5717,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7475,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3375⟩,⟨⟨(R u43 Z530 43),Z4812,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6581 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7769 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩,⟨⟨(R Z908 u26 26),Z5014,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1962,(R Z6972 u92 92),Z1962,Z1962⟩,(R u62 (R u56 Z2748 56) 62),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z5022,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1972,(R (R Z6992 u30 30) u92 92),Z1972,Z1972⟩,Z2770⟩,⟨⟨(R u84 Z184 84),(R Z4130 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u87 Z1188 87),Z5258,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2099 u120 120),(R (R Z7339 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z356,Z4592,Z356,Z356⟩,⟨Z1494,Z5725,Z1494,Z1494⟩,⟨(R u107 Z2275 107),(R (R (R Z7522 u30 30) u83 83) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3393⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4853,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1742,Z6674,Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z7779 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),(R Z5066 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1995,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1995,Z1995⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z237 65),(R Z4188 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1229 87),Z5280,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2195,(R (R (R Z7366 u16 16) u30 30) u80 80),Z2195,Z2195⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨Z383,Z4676,Z383,Z383⟩,⟨Z1575,Z5762,Z1575,Z1575⟩,⟨(R u109 Z2317 109),Z7607,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩,⟨⟨(R Z615 u92 92),Z4878,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u43 Z1789 43),(R Z6784 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z7808,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4024,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R Z5142 u78 78),Z1107,Z1107⟩,⟨Z2049,(R (R Z7182 u16 16) u80 80),Z2049,Z2049⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨Z285,Z4344,Z285,Z285⟩,⟨(R u90 Z1287 90),Z5464,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2222 43),(R (R Z7388 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3261⟩,⟨⟨(R u65 Z449 65),Z4746,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1610 91),Z5817,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7663,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3496⟩,⟨⟨(R Z693 u16 16),(R Z4920 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1864,(R Z6873 u64 64),Z1864,Z1864⟩,(R Z2626 u83 83),Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1135,(R Z5167 u78 78),Z1135,Z1135⟩,⟨(R u56 Z2066 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u87 Z329 87),Z4534,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u91 (R Z1407 u83 83) 91) u92 92),Z5489,(R (R u91 (R Z1407 u83 83) 91) u92 92),(R (R u91 (R Z1407 u83 83) 91) u92 92)⟩,⟨(R u107 Z2241 107),Z7430,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3326⟩,⟨⟨Z489,Z4776,Z489,Z489⟩,⟨Z1653,(R (R Z6265 u16 16) u80 80),Z1653,Z1653⟩,⟨(R Z2457 u16 16),(R (R Z7735 u30 30) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3581⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4961,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2718 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1027 84),Z5030,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1982,(R Z7004 u30 30),Z1982,Z1982⟩,(R Z2783 u120 120)⟩,⟨⟨Z189,(R Z4149 u78 78),Z189,Z189⟩,⟨(R u87 (R Z1196 u83 83) 87),Z5262,(R u87 (R Z1196 u83 83) 87),(R u87 (R Z1196 u83 83) 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7345 u16 16) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z363,Z4620,Z363,Z363⟩,⟨Z1510,Z5732,Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R (R Z7534 u30 30) u83 83),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3399⟩,⟨⟨Z565,Z4860,Z565,Z565⟩,⟨Z1755,Z6719,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z7784 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3975,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1072 87),(R Z5091 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2017,(R (R Z7086 u30 30) u83 83),Z2017,Z2017⟩,(R u56 Z2843 56)⟩,⟨⟨Z250,Z4228,Z250,Z250⟩,⟨(R u87 Z1235 87),Z5292,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2203,(R (R Z7371 u16 16) u80 80),Z2203,Z2203⟩,(R Z3232 u64 64)⟩,⟨⟨Z395,Z4692,Z395,Z395⟩,⟨(R (R Z1594 u23 23) u27 27),Z5769,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),(R Z7646 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3458⟩,⟨⟨(R u45 Z622 45),Z4889,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1833,(R Z6819 u92 92),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z7833,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1119 u30 30),(R Z5149 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2053,(R (R Z7206 u30 30) u83 83),Z2053,Z2053⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z294 u78 78),Z4366,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1341 90),Z5468,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2226 107),(R (R Z7393 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z463,(R Z4757 u78 78),Z463,Z463⟩,⟨Z1614,Z5838,Z1614,Z1614⟩,⟨(R u109 Z2357 109),Z7674,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4928,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1882,(R Z6892 u30 30),Z1882,Z1882⟩,(R u60 Z2642 60),Z3758⟩⟩,⟨⟨⟨Z159,Z4087,Z159,Z159⟩,⟨Z1141,(R Z5177 u78 78),Z1141,Z1141⟩,⟨Z2076,(R (R Z7320 u16 16) u80 80),Z2076,Z2076⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z333,Z4554,Z333,Z333⟩,⟨(R (R u91 (R Z1411 u83 83) 91) u92 92),Z5502,(R (R u91 (R Z1411 u83 83) 91) u92 92),(R (R u91 (R Z1411 u83 83) 91) u92 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7455 u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3339⟩,⟨⟨(R u90 Z501 90),Z4802,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1673 u92 92),(R (R Z6366 u30 30) u83 83),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨Z2475,(R (R (R Z7740 u30 30) u64 64) u92 92),Z2475,Z2475⟩,Z3609⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5004,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z6939,Z1943,Z1943⟩,(R u113 Z2726 113),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 (R Z1036 u83 83) 84) u92 92),Z5042,(R (R u84 (R Z1036 u83 83) 84) u92 92),(R (R u84 (R Z1036 u83 83) 84) u92 92)⟩,⟨Z1986,(R Z7021 u64 64),Z1986,Z1986⟩,Z2787⟩,⟨⟨(R u1 Z206 1),(R Z4156 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 (R Z1200 u83 83) 87),Z5269,(R u87 (R Z1200 u83 83) 87),(R u87 (R Z1200 u83 83) 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7357 u16 16) u80 80) u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z372,Z4627,Z372,Z372⟩,⟨Z1516,Z5742,Z1516,Z1516⟩,⟨(R u45 Z2309 45),(R Z7568 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3418⟩,⟨⟨(R Z586 u16 16),Z4867,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1774,(R Z6739 u30 30),Z1774,Z1774⟩,⟨(R u113 Z2520 113),(R Z7788 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3990,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R Z5095 u78 78),Z1093,Z1093⟩,⟨Z2022,(R Z7138 u30 30),Z2022,Z2022⟩,(R u56 Z2850 56)⟩,⟨⟨Z263,Z4232,Z263,Z263⟩,⟨(R u84 Z1244 84),Z5306,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u43 Z2210 43),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3237⟩,⟨⟨(R Z403 u80 80),Z4734,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1602,Z5782,Z1602,Z1602⟩,⟨Z2329,(R (R Z7651 u64 64) u92 92),Z2329,Z2329⟩,Z3464⟩,⟨⟨(R u45 Z634 45),(R Z4906 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1851,Z6824,Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R Z7839 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4054,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1125,(R Z5156 u78 78),Z1125,Z1125⟩,⟨(R u56 Z2057 56),(R Z7286 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R Z298 u78 78),Z4520,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1351 90),Z5475,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2232 107),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z474,(R Z4761 u78 78),Z474,Z474⟩,⟨(R u87 Z1618 87),Z6086,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7679,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3522⟩,⟨⟨(R Z748 u16 16),Z4932,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1887,(R (R Z6919 u16 16) u80 80),Z1887,Z1887⟩,Z2681,Z3762⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4100,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1145,Z5211,Z1145,Z1145⟩,⟨Z2082,(R (R Z7328 u16 16) u80 80),Z2082,Z2082⟩,(R u60 Z3056 60)⟩,⟨⟨(R u87 Z340 87),Z4564,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1466,Z5711,Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R (R Z7460 u30 30) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3357⟩,⟨⟨(R u43 Z519 43),Z4806,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1678,(R Z6577 u30 30),Z1678,Z1678⟩,⟨(R Z2484 u80 80),(R Z7759 u92 92),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3615⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z5011,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1953,(R Z6961 u92 92),Z1953,Z1953⟩,(R u62 Z2742 62),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u92 92),(R Z5062 u78 78),(R (R u84 (R Z1040 u83 83) 84) u92 92),(R (R u84 (R Z1040 u83 83) 84) u92 92)⟩,⟨Z1991,(R Z7036 u64 64),Z1991,Z1991⟩,(R u56 Z2795 56)⟩,⟨⟨(R u65 Z227 65),(R Z4166 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1217 56),Z5276,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2175,(R (R (R Z7362 u16 16) u30 30) u80 80),Z2175,Z2175⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z378 u16 16),Z4652,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1550 90),Z5755,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u109 Z2313 109),(R Z7598 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3436⟩,⟨⟨(R Z591 u16 16),Z4871,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1780,(R (R Z6773 u16 16) u80 80),Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R (R Z7793 u30 30) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1099,(R Z5138 u78 78),Z1099,Z1099⟩,⟨Z2044,(R Z7142 u30 30),Z2044,Z2044⟩,(R u56 Z2859 56)⟩,⟨⟨Z270,Z4332,Z270,Z270⟩,⟨(R u91 (R u90 Z1281 90) 91),Z5457,(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨(R u43 Z2216 43),(R (R Z7383 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3244⟩,⟨⟨(R u1 Z414 1),Z4742,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1606 87),Z5801,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2333 45),(R Z7656 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3489⟩,⟨⟨(R u109 Z663 109),(R Z4913 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1859,(R Z6851 u30 30),Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z7851 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R Z5160 u78 78),Z1130,Z1130⟩,⟨(R u56 Z2061 56),(R (R (R Z7297 u16 16) u80 80) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u90 Z2982 90)⟩,⟨⟨Z315,Z4530,Z315,Z315⟩,⟨(R (R u90 Z1355 90) u92 92),Z5482,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2237 107),Z7415,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3321⟩,⟨⟨(R Z483 u26 26),Z4769,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z6257 u16 16) u30 30) u80 80),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7687 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3553⟩,⟨⟨(R Z774 u80 80),Z4957,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u45 Z1892 45),(R (R Z6925 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2708 113),Z3767⟩⟩,⟨⟨⟨Z180,Z4120,Z180,Z180⟩,⟨(R u87 Z1177 87),Z5215,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2090,(R (R (R Z7333 u16 16) u80 80) u92 92),Z2090,Z2090⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u87 Z346 87),Z4568,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1489 u30 30),Z5718,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2269 107),(R Z7478 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3378⟩,⟨⟨(R u107 Z542 107),Z4849,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6590 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7771 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z5015,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1964,(R Z6973 u30 30),Z1964,Z1964⟩,(R u62 (R u56 Z2749 56) 62),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z5023,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1975,(R Z6997 u92 92),Z1975,Z1975⟩,Z2779⟩,⟨⟨Z185,(R Z4132 u78 78),Z185,Z185⟩,⟨(R u87 Z1189 87),Z5259,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2100 u120 120),(R (R Z7341 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3105⟩,⟨⟨Z357,Z4596,Z357,Z357⟩,⟨Z1500,Z5726,Z1500,Z1500⟩,⟨(R u107 Z2277 107),(R (R Z7531 u30 30) u83 83),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3394⟩,⟨⟨(R u107 Z556 107),Z4854,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1743,Z6690,Z1743,Z1743⟩,⟨(R u113 Z2512 113),(R Z7780 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z3898,Z35,Z35⟩,⟨(R Z1068 u23 23),(R Z5067 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2006,(R (R Z7062 u16 16) u80 80),Z2006,Z2006⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z239 65),Z4212,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1230 87),Z5284,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2196,(R (R (R Z7367 u16 16) u30 30) u80 80),Z2196,Z2196⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z386,Z4689,Z386,Z386⟩,⟨Z1576,Z5763,Z1576,Z1576⟩,⟨(R u109 Z2320 109),Z7608,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3454⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4882,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u43 Z1792 43),Z6786,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2549 113),Z7819,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5143 u78 78),Z1108,Z1108⟩,⟨Z2050,(R (R Z7184 u16 16) u80 80),Z2050,Z2050⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z286,Z4348,Z286,Z286⟩,⟨(R u90 Z1338 90),Z5465,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2223 43),(R (R Z7389 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3262⟩,⟨⟨Z455,Z4750,Z455,Z455⟩,⟨(R u91 Z1611 91),Z5823,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2338 45),Z7667,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3498⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4922,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1875,(R Z6877 u64 64),Z1875,Z1875⟩,Z2628,Z3735⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,⟨Z1136,(R Z5171 u78 78),Z1136,Z1136⟩,⟨Z2067,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2067,Z2067⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z330,Z4536,Z330,Z330⟩,⟨(R (R u91 (R Z1408 u83 83) 91) u92 92),Z5493,(R (R u91 (R Z1408 u83 83) 91) u92 92),(R (R u91 (R Z1408 u83 83) 91) u92 92)⟩,⟨Z2242,(R (R Z7444 u30 30) u92 92),Z2242,Z2242⟩,Z3327⟩,⟨⟨(R u90 Z495 90),Z4778,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1655,(R (R Z6277 u16 16) u80 80),Z1655,Z1655⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7736 u30 30) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4965,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),Z6933,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2719 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1028 84),Z5035,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1983,(R Z7005 u30 30),Z1983,Z1983⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u1 Z195 1),(R Z4150 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 (R Z1197 u83 83) 87),Z5263,(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z365,Z4624,Z365,Z365⟩,⟨Z1513,Z5733,Z1513,Z1513⟩,⟨(R u45 Z2306 45),(R (R Z7535 u30 30) u83 83),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3412⟩,⟨⟨Z568,Z4861,Z568,Z568⟩,⟨Z1756,(R Z6722 u30 30),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z7785 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3976,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z5092 u78 78),Z1076,Z1076⟩,⟨Z2018,(R Z7098 u30 30),Z2018,Z2018⟩,(R u56 Z2844 56)⟩,⟨⟨Z255,Z4229,Z255,Z255⟩,⟨(R u84 Z1238 84),Z5293,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2204,(R (R Z7372 u16 16) u80 80),Z2204,Z2204⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z400 u80 80),Z4706,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u91 Z1599 91),Z5773,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2326 109),(R Z7647 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨(R u45 Z628 45),Z4893,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1837,(R Z6820 u30 30),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z7834,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1121 u30 30),(R Z5150 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2054,(R Z7258 u30 30),Z2054,Z2054⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z295 u78 78),Z4368,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1342 90),Z5472,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2228 107),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z466,(R Z4758 u78 78),Z466,Z466⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5842,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2360 109),Z7675,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3517⟩,⟨⟨Z724,Z4929,Z724,Z724⟩,⟨Z1884,Z6895,Z1884,Z1884⟩,(R u60 (R u56 Z2645 56) 60),Z3759⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4088,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1142,(R Z5178 u78 78),Z1142,Z1142⟩,⟨Z2077,(R (R (R Z7322 u16 16) u80 80) u92 92),Z2077,Z2077⟩,(R u107 Z3042 107)⟩,⟨⟨(R u87 Z334 87),Z4556,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 (R Z1412 u83 83) 91),Z5708,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u43 Z2246 43),(R Z7456 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3351⟩,⟨⟨(R u90 Z505 90),Z4803,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1674 u80 80) u92 92),Z6401,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨Z2478,(R (R Z7747 u64 64) u92 92),Z2478,Z2478⟩,Z3611⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5005,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1946,Z6942,Z1946,Z1946⟩,Z2731,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 (R Z1037 u83 83) 84) u92 92),Z5046,(R (R u84 (R Z1037 u83 83) 84) u92 92),(R (R u84 (R Z1037 u83 83) 84) u92 92)⟩,⟨Z1988,Z7023,Z1988,Z1988⟩,(R u56 Z2790 56)⟩,⟨⟨(R u65 Z221 65),(R Z4160 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,Z5270,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7358 u16 16) u80 80) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z374 u16 16),Z4628,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1518,Z5746,Z1518,Z1518⟩,⟨(R u45 Z2310 45),(R Z7569 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3432⟩,⟨⟨(R Z587 u16 16),Z4868,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1775,(R (R Z6767 u16 16) u80 80),Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R Z7789 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R Z5096 u78 78),Z1095,Z1095⟩,⟨Z2038,(R Z7139 u30 30),Z2038,Z2038⟩,(R u56 Z2852 56)⟩,⟨⟨Z265,Z4236,Z265,Z265⟩,⟨Z1254,Z5454,Z1254,Z1254⟩,⟨(R u43 Z2212 43),(R (R Z7377 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3238⟩,⟨⟨(R Z404 u80 80),Z4736,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5789,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2330 45),(R Z7653 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨(R u109 Z657 109),(R Z4910 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1853,(R Z6843 u92 92),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7843,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R Z5157 u78 78),Z1127,Z1127⟩,⟨Z2058,(R (R (R Z7293 u16 16) u80 80) u83 83),Z2058,Z2058⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z299 u78 78),Z4524,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1352 90),Z5476,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2233 107),(R (R Z7402 u30 30) u83 83),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z477,(R Z4762 u78 78),Z477,Z477⟩,⟨Z1625,Z6089,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7681 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3531⟩,⟨⟨(R Z749 u16 16),Z4936,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1888,(R (R Z6920 u16 16) u80 80),Z1888,Z1888⟩,(R u49 Z2687 49),Z3763⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4102,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1146,Z5212,Z1146,Z1146⟩,⟨Z2084,(R (R Z7330 u16 16) u80 80),Z2084,Z2084⟩,(R u60 Z3061 60)⟩,⟨⟨Z341,Z4565,Z341,Z341⟩,⟨Z1477,Z5712,Z1477,Z1477⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7464,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3372⟩,⟨⟨(R u43 Z521 43),Z4807,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6578 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2485 u80 80),(R (R Z7762 u64 64) u92 92),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3616⟩,⟨⟨(R Z906 u20 20),Z5012,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1955,(R Z6962 u30 30),Z1955,Z1955⟩,(R u62 (R u56 Z2745 56) 62),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z5063 u78 78),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1992,(R (R Z7053 u16 16) u80 80),Z1992,Z1992⟩,Z2827⟩,⟨⟨(R u65 Z231 65),(R Z4168 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u56 Z1221 56),Z5277,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2176,(R (R (R Z7363 u16 16) u30 30) u80 80),Z2176,Z2176⟩,(R u62 Z3163 62)⟩,⟨⟨(R Z379 u16 16),Z4656,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1556 90),Z5756,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2314 109),(R Z7599 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3437⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4875,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1781,(R (R Z6775 u16 16) u80 80),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R (R Z7795 u30 30) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4010,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R Z5139 u78 78),Z1101,Z1101⟩,⟨Z2046,(R (R Z7176 u16 16) u80 80),Z2046,Z2046⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z276,Z4334,Z276,Z276⟩,⟨(R u91 (R u90 Z1283 90) 91),Z5458,(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨(R u43 Z2217 43),(R (R Z7384 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3246⟩,⟨⟨(R u65 Z437 65),Z4743,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1607 87),Z5802,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),(R Z7657 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3491⟩,⟨⟨(R u109 Z664 109),(R Z4914 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1861,(R Z6852 u30 30),Z1861,Z1861⟩,(R u113 Z2603 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R Z5164 u78 78),Z1131,Z1131⟩,⟨(R u56 Z2063 56),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u90 Z2992 90)⟩,⟨⟨Z318,Z4531,Z318,Z318⟩,⟨(R (R u90 Z1356 90) u92 92),Z5483,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2238 107),Z7419,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322⟩,⟨⟨(R Z484 u26 26),Z4773,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z6258 u16 16) u30 30) u80 80),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7698 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3557⟩,⟨⟨(R Z775 u80 80),Z4958,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u45 Z1899 45),(R (R Z6926 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2712 113),Z3769⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4121 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1178 87),Z5216,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2093,(R (R (R Z7334 u16 16) u30 30) u80 80),Z2093,Z2093⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z348,Z4570,Z348,Z348⟩,⟨(R Z1490 u30 30),Z5719,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2270 107),(R (R Z7492 u30 30) u83 83),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3385⟩,⟨⟨(R u107 Z545 107),Z4850,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6598 u30 30) u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7775 u30 30) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩,⟨⟨(R u84 Z921 84),Z5016,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1967,Z6976,Z1967,Z1967⟩,(R u56 Z2750 56),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z960 u20 20) u27 27),Z5028,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1979,(R Z7002 u30 30),Z1979,Z1979⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u84 Z186 84),(R Z4146 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u87 Z1190 87),Z5260,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2101 u120 120),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z359,Z4600,Z359,Z359⟩,⟨Z1507,Z5727,Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R (R Z7532 u30 30) u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4858,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1745,(R Z6705 u64 64),Z1745,Z1745⟩,⟨(R u113 Z2513 113),(R Z7782 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3973,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1070 87),(R Z5068 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2009,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2009,Z2009⟩,(R Z2834 u120 120)⟩,⟨⟨Z247,Z4214,Z247,Z247⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5286,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2201,(R (R (R Z7368 u16 16) u30 30) u80 80),Z2201,Z2201⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨Z389,Z4690,Z389,Z389⟩,⟨Z1582,Z5767,Z1582,Z1582⟩,⟨(R u109 Z2323 109),Z7639,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4883,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z6797 u30 30) u83 83),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),(R Z7822 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,(R Z5147 u78 78),Z1111,Z1111⟩,⟨Z2051,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2051,Z2051⟩,(R u49 Z2902 49)⟩,⟨⟨Z289,Z4350,Z289,Z289⟩,⟨(R u90 Z1339 90),Z5466,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2224 43),(R (R Z7390 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3263⟩,⟨⟨Z459,(R Z4751 u78 78),Z459,Z459⟩,⟨(R u87 Z1612 87),Z5827,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7668,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3500⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4926,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1876,(R (R Z6885 u16 16) u80 80),Z1876,Z1876⟩,(R u60 (R u56 Z2633 56) 60),Z3739⟩⟩,⟨⟨⟨Z146,Z4085,Z146,Z146⟩,⟨Z1137,(R Z5172 u78 78),Z1137,Z1137⟩,⟨(R u56 Z2068 56),(R (R (R (R Z7311 u16 16) u30 30) u80 80) u83 83),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z331,Z4550,Z331,Z331⟩,⟨(R (R u91 Z1409 91) u92 92),Z5494,(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R u43 Z2243 43),(R Z7449 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3328⟩,⟨⟨(R u90 Z499 90),Z4779,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1666,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1666,Z1666⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7737 u30 30) u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5002,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1931 109),Z6934,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2720 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1031 84),Z5036,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1984,(R Z7006 u30 30),Z1984,Z1984⟩,(R Z2785 u126 126)⟩,⟨⟨(R u1 Z200 1),(R Z4151 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1198 87),Z5267,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u45 Z3124 45)⟩,⟨⟨Z366,Z4625,Z366,Z366⟩,⟨Z1514,Z5737,Z1514,Z1514⟩,⟨(R u45 Z2307 45),(R (R Z7536 u30 30) u83 83),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3415⟩,⟨⟨Z573,Z4862,Z573,Z573⟩,⟨Z1768,Z6724,Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R (R Z7786 u30 30) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3978 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1082 87),(R Z5093 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2020,(R Z7109 u30 30),Z2020,Z2020⟩,(R u56 Z2846 56)⟩,⟨⟨Z261,Z4230,Z261,Z261⟩,⟨(R u84 Z1239 84),Z5298,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2205,(R (R Z7373 u16 16) u80 80),Z2205,Z2205⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z401 u80 80),Z4708,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u87 Z1600 87),Z5774,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2327 109),(R Z7648 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3462⟩,⟨⟨(R u45 Z631 45),Z4897,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1849,Z6822,Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z7836 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩⟩,⟨⟨⟨Z87,(R Z4050 u78 78),Z87,Z87⟩,⟨Z1123,(R Z5151 u78 78),Z1123,Z1123⟩,⟨(R u56 Z2055 56),(R Z7259 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2942⟩,⟨⟨Z296,Z4514,Z296,Z296⟩,⟨(R u90 Z1343 90),Z5473,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2229 107),(R (R Z7395 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z470,(R Z4759 u78 78),Z470,Z470⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5856,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7677 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3519⟩,⟨⟨(R Z746 u16 16),Z4930,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1885,Z6905,Z1885,Z1885⟩,(R u84 Z2670 84),Z3760⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4092,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1143,(R Z5182 u78 78),Z1143,Z1143⟩,⟨Z2079,(R (R (R Z7323 u16 16) u30 30) u80 80),Z2079,Z2079⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z335,Z4560,Z335,Z335⟩,⟨(R u60 Z1432 60),Z5709,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2247 43),(R Z7457 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3352⟩,⟨⟨(R Z507 u78 78),Z4804,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1676 u80 80) u92 92),Z6478,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨Z2482,(R Z7755 u92 92),Z2482,Z2482⟩,Z3613⟩,⟨⟨Z883,Z5006,Z883,Z883⟩,⟨Z1949,(R (R Z6950 u30 30) u83 83),Z1949,Z1949⟩,Z2734,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R Z1038 u83 83) 84),Z5050,(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨Z1989,(R Z7026 u64 64),Z1989,Z1989⟩,(R u56 Z2792 56)⟩,⟨⟨(R u65 Z225 65),(R Z4162 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1215,Z5271,Z1215,Z1215⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7360 u16 16) u80 80) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z375 u16 16),Z4632,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1546 90),Z5753,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2311 45),Z7570,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3433⟩,⟨⟨(R Z588 u16 16),Z4869,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1778,(R (R (R Z6769 u16 16) u80 80) u92 92),Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R (R Z7790 u30 30) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4005,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,(R Z5097 u78 78),Z1096,Z1096⟩,⟨Z2041,(R Z7140 u30 30),Z2041,Z2041⟩,(R u56 Z2853 56)⟩,⟨⟨Z267,Z4328,Z267,Z267⟩,⟨(R (R Z1275 u26 26) u27 27),Z5455,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u43 Z2213 43),(R (R Z7379 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3239⟩,⟨⟨(R Z405 u80 80),Z4740,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u91 Z1604 91),Z5790,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2331 45),(R Z7654 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩,⟨⟨(R u109 Z659 109),(R Z4911 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1856,(R Z6849 u30 30),Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R Z7845 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1128,(R Z5158 u78 78),Z1128,Z1128⟩,⟨(R u56 Z2059 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z300,Z4528,Z300,Z300⟩,⟨(R u90 Z1353 90),Z5480,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2234 107),Z7411,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3317⟩,⟨⟨(R Z480 u26 26),(R Z4763 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1630,(R Z6134 u30 30),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7682,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3533⟩,⟨⟨Z750,Z4955,Z750,Z750⟩,⟨Z1889,(R (R (R Z6922 u16 16) u80 80) u92 92),Z1889,Z1889⟩,(R u49 Z2688 49),Z3764⟩⟩,⟨⟨⟨Z178,Z4104,Z178,Z178⟩,⟨Z1147,Z5213,Z1147,Z1147⟩,⟨Z2086,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2086,Z2086⟩,(R u60 Z3067 60)⟩,⟨⟨(R u87 Z343 87),Z4566,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1487 u30 30),Z5716,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2251 43),Z7468,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3373⟩,⟨⟨(R u43 Z525 43),Z4808,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6580 u30 30),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2486 u80 80),(R Z7763 u92 92),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3617⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5013,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1956,Z6967,Z1956,Z1956⟩,(R u56 Z2746 56),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R Z5064 u78 78),Z1042,Z1042⟩,⟨Z1993,(R (R Z7056 u16 16) u80 80),Z1993,Z1993⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z232 65),(R Z4170 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1222 u20 20) u23 23),Z5278,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2177,(R (R (R Z7364 u16 16) u30 30) u80 80),Z2177,Z2177⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z380,Z4672,Z380,Z380⟩,⟨(R (R Z1569 u78 78) u126 126),Z5760,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u109 Z2315 109),(R Z7600 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3439⟩,⟨⟨(R Z613 u80 80),Z4876,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1782,(R (R Z6777 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R (R Z7796 u30 30) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R Z5140 u78 78),Z1102,Z1102⟩,⟨Z2047,(R (R (R Z7179 u16 16) u30 30) u80 80),Z2047,Z2047⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z277,Z4336,Z277,Z277⟩,⟨(R u91 (R u90 Z1284 90) 91),Z5459,(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u43 Z2218 43),(R (R Z7386 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3258⟩,⟨⟨(R u65 Z440 65),Z4744,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1608,Z5806,Z1608,Z1608⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7659 u30 30) u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3493⟩,⟨⟨(R Z665 u78 78),(R Z4915 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1862,(R Z6853 u30 30),Z1862,Z1862⟩,(R u113 Z2604 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1132,(R Z5165 u78 78),Z1132,Z1132⟩,⟨Z2064,(R (R Z7299 u16 16) u80 80),Z2064,Z2064⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z323 u23 23),Z4532,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5487,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2239 107),(R Z7425 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3324⟩,⟨⟨(R Z485 u26 26),Z4774,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z6260 u16 16) u30 30) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,(R Z7700 u30 30),Z2435,Z2435⟩,Z3559⟩,⟨⟨Z776,Z4959,Z776,Z776⟩,⟨(R u45 Z1904 45),(R (R Z6928 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2713 113),Z3771⟩⟩,⟨⟨⟨Z182,(R Z4122 u78 78),Z182,Z182⟩,⟨(R u87 Z1182 87),Z5217,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2096 u120 120),(R (R Z7337 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z353,Z4572,Z353,Z353⟩,⟨(R Z1491 u30 30),Z5720,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2272 107),(R (R Z7503 u30 30) u83 83),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3388⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4851,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6657,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7776 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩,⟨⟨(R u84 Z922 84),Z5020,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1968,Z6978,Z1968,Z1968⟩,(R u62 Z2752 62),Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31389 ok31389)

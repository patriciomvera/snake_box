import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s32918 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884109) (lf 8855446056262632734764) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 801728704534691860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135037413930598572)) (node (node (lf 13624254603) (lf 1008913528579162128) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 1004392886386851854) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827033) (lf 936849888300892216) (lf 1827033) (lf 1827033)) (lf 139104933028083)) (node (node (lf 10109185075051814354963) (lf 1135014321366990912) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 16980091053) (lf 1062965523690389572) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 103365502009386) (lf 16980386013) (lf 16980386013)) (lf 2056435)) (node (node (lf 1368227) (lf 139649520484396) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 6272631652368769122316) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 129756331606096) (lf 6912794663) (lf 6912794663)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (node (lf 12953428113) (lf 8855365002464456196160) (lf 12953428113) (lf 12953428113)) (node (lf 6510223377) (lf 9002839851673342902292) (lf 6510223377) (lf 6510223377)) (lf 132507192058063)) (node (node (lf 94567463469188) (lf 13087801408) (lf 94567463469188) (lf 94567463469188)) (node (lf 1515577) (lf 122606956314666) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 1044949473497514064) (lf 8120901717) (lf 8120901717)) (lf 9298276040563618382004)) (node (node (lf 954862087049461892) (lf 94567664025616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341855) (lf 720654014831771656) (lf 8523341855) (lf 8523341855)) (node (lf 123709890896033) (lf 7674692309255023198258) (lf 123709890896033) (lf 123709890896033)) (lf 1139548161054703804)) (node (node (lf 126455045701766) (lf 138551351017536) (lf 126455045701766) (lf 126455045701766)) (node (lf 110514274869385) (lf 8707691942095406694412) (lf 110514274869385) (lf 110514274869385)) (lf 13282196222757368004680) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579221) (lf 9298113889528636407886) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898670280) (lf 846766900637040676) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1657386792662171752)) (node (node (lf 7600770206283894702214) (lf 16107462768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819341491) (lf 14161313828) (lf 12819341491) (lf 12819341491)) (node (lf 1007709) (lf 6789203550022498926628) (lf 1007709) (lf 1007709)) (lf 17114783975)) (node (node (lf 1302683) (lf 9150395787665754980368) (lf 1302683) (lf 1302683)) (node (lf 106115691421857) (lf 7674611221371986198536) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990887) (lf 127555697705016) (lf 1990887) (lf 1990887)) (lf 9408965512754617893054)) (node (node (lf 10994736873683535806474) (lf 131955623329876) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 876619) (lf 114358605185036) (lf 876619) (lf 876619)) (lf 7315742763) (lf 3522881))) (node (node (node (lf 1140924423) (lf 3416479) (lf 1140924423) (lf 1140924423)) (node (lf 64325524299797) (lf 950350790235832332) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726248130400632852) (lf 828755800662409258) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9224480056519836713138)) (node (node (lf 9731956873) (lf 1080971123556745246) (lf 9731956873) (lf 9731956873)) (node (lf 1126003272882405530) (lf 950362887816708152) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1826971) (lf 8707908128071660404772) (lf 1826971) (lf 1826971)) (lf 1121531563521802424)) (node (node (lf 8191210140627843104910) (lf 113260301500446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6778593349) (lf 134149546344456) (lf 6778593349) (lf 6778593349)) (node (lf 7315693637) (lf 8781713131959281877052) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 12684992683) (lf 8855211861385427648542) (lf 12684992683) (lf 12684992683)) (node (lf 100949364644900102929465414) (lf 8781451897892126474254) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7584194661) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 7449436199) (lf 7822284277342989189172) (lf 7449436199) (lf 7449436199)) (node (lf 7583965263) (lf 1044923084413141012) (lf 7583965263) (lf 7583965263)) (lf 7584211051)) (node (node (lf 11476885643) (lf 13087522846) (lf 11476885643) (lf 11476885643)) (node (lf 134702322458773) (lf 1071979316391034894) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728711) (lf 12349341752) (lf 1728711) (lf 1728711)) (lf 139104664576181)) (node (node (lf 12013723795) (lf 1135017070347386952) (lf 12013723795) (lf 12013723795)) (node (lf 139100905971885) (lf 1099008065611399276) (lf 139100905971885) (lf 139100905971885)) (node (lf 778319) (lf 8560226092389193351210) (lf 778319) (lf 778319)) (lf 14020088513050675347548)) (node (node (lf 10773132750418740527108) (lf 116560312827956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 8560027917512914272268) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 130857453863016) (lf 16577847527) (lf 16577847527)) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 1974465) (lf 9298113881832055013440) (lf 1974465) (lf 1974465)) (node (lf 62127843385361) (lf 9002893894868871446548) (lf 62127843385361) (lf 62127843385361)) (lf 9372026984762366017742)) (node (node (lf 2080514063) (lf 13423370312) (lf 2080514063) (lf 2080514063)) (node (lf 532537) (lf 1310803) (lf 532537) (lf 532537)) (node (lf 794713) (lf 1062977066146562152) (lf 794713) (lf 794713)) (lf 2023543)) (node (node (lf 86871553228934) (lf 113259361976336) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114325151) (lf 747685508200841224) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764448) (lf 134152364916786) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139544861982818492)) (node (node (lf 1908903) (lf 123158724870216) (lf 1908903) (lf 1908903)) (node (lf 114912455598217) (lf 7674692288364302270476) (lf 114912455598217) (lf 114912455598217)) (lf 136904835915977) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3309941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325524299827) (lf 9298167936022699835476) (lf 64325524299827) (lf 64325524299827)) (node (lf 1080987069898621072) (lf 1098968479770247204) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132507192107241)) (node (node (lf 927828394254614662) (lf 16644333688) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12685041819) (lf 1062965521677123622) (lf 12685041819) (lf 12685041819)) (node (lf 1007699) (lf 7674674287159932289060) (lf 1007699) (lf 1007699)) (lf 66528306077753)) (node (node (lf 1288081172555055118) (lf 9298023783451228373008) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12953559225) (lf 8560136001704948105224) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 134152767569976) (lf 1925315) (lf 1925315)) (lf 3260675)) (node (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 7315480645) (lf 130851279847436) (lf 7315480645) (lf 7315480645)) (lf 16846266603) (lf 3260741))) (node (node (node (lf 13490004103) (lf 3383707) (lf 13490004103) (lf 13490004103)) (node (lf 101716973740181) (lf 1004407179904008204) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1044928582776586282) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415253)) (node (node (lf 14026940559) (lf 1080971124496269356) (lf 14026940559) (lf 14026940559)) (node (lf 68723839311925) (lf 14161477688) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056395) (lf 134151425392676) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 123708011454623) (lf 136350046027806) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571875973) (lf 738678309214519308) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 7674728344649111994430) (lf 15906709733) (lf 15906709733)) (lf 3490065)) (node (node (lf 95119232770189) (lf 8855301933377975222302) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 8781505941087655018510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389500973) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 4228177935) (lf 9150485879449511854132) (lf 4228177935) (lf 4228177935)) (node (lf 44535523123217) (lf 6789140490831622602772) (lf 44535523123217) (lf 44535523123217)) (lf 7584211023)) (node (node (lf 1140957195) (lf 13087637548) (lf 1140957195) (lf 1140957195)) (node (lf 9002857884217955877012) (lf 950357387842568212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023647) (lf 1062952876890751036) (lf 2023647) (lf 2023647)) (lf 136905641205973)) (node (node (lf 5704687637) (lf 1144030866671910996) (lf 5704687637) (lf 5704687637)) (node (lf 4362592287) (lf 15973736558) (lf 4362592287) (lf 4362592287)) (node (lf 1827023) (lf 8707908131370195288106) (lf 1827023) (lf 1827023)) (lf 114852565098911132447113276)) (node (node (lf 88255274414894044026257412) (lf 138550545711156) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 6789167508031340363788) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 134156391448686) (lf 15503777959) (lf 15503777959)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 9298276011418640646208) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 127553281785876) (lf 114912858284177) (lf 114912858284177)) (lf 1144046262788341966)) (node (node (lf 5301854223) (lf 14228414548) (lf 5301854223) (lf 5301854223)) (node (lf 66524816023605) (lf 950357388916310052) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272277) (lf 15973220462) (lf 15101272277) (lf 15101272277)) (lf 974963)) (node (node (lf 153937533927444) (lf 136349106503696) (lf 153937533927444) (lf 153937533927444)) (node (lf 1441187619047702584) (lf 846764700003172360) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 104465953177656) (lf 942183) (lf 942183)) (lf 14093884496544365527102)) (node (node (lf 12416491657) (lf 139651399532616) (lf 12416491657) (lf 12416491657)) (node (lf 8560262142083443769540) (lf 103363488743436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16712016101) (lf 3244349))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286629) (lf 950362884595482632) (lf 33538930286629) (lf 33538930286629)) (node (lf 1745107) (lf 828753601639153702) (lf 1745107) (lf 1745107)) (lf 16175194345)) (node (node (lf 44531361898505) (lf 16912769148) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819194011) (lf 1071979318270083114) (lf 12819194011) (lf 12819194011)) (node (lf 1007643) (lf 8560136017098110894116) (lf 1007643) (lf 1007643)) (lf 113643491687329514818043960)) (node (node (lf 88521357615247) (lf 8265069165716397735952) (lf 88521357615247) (lf 88521357615247)) (node (lf 869299194305118368) (lf 107761266884616) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1597603) (lf 107764756545596) (lf 1597603) (lf 1597603)) (lf 3350935)) (node (node (lf 33538124898317) (lf 136355548954736) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315431437) (lf 846764700405825550) (lf 7315431437) (lf 7315431437)) (lf 16040943819) (lf 3375433))) (node (node (node (lf 900799099506311300) (lf 3506559) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 99517816152213) (lf 1062965519932293132) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 828760198708920370) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867061)) (node (node (lf 14026940557) (lf 1135006073083625524) (lf 14026940557) (lf 14026940557)) (node (lf 11658900736126696718380) (lf 1071979319478042684) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1810525) (lf 8781496947082539794470) (lf 1810525) (lf 1810525)) (lf 8523833451)) (node (node (lf 123158188531870) (lf 105564659515436) (lf 123158188531870) (lf 123158188531870)) (node (lf 8412670170696942895236) (lf 828750301762093068) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 129755123646526) (lf 16443613413) (lf 16443613413)) (lf 3277077)) (node (node (lf 11611185293) (lf 9298086841542593069086) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967751) (lf 8707800029585975410702) (lf 131405666967751) (lf 131405666967751)) (lf 139104396091621) (lf 3375445)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 1360147564766511118) (lf 8265042170506912530496) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 6510223433) (lf 7674647256766074994708) (lf 6510223433) (lf 6510223433)) (lf 110621361578709332567834702)) (node (node (lf 774698310208405636) (lf 13087703092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396149973103820838) (lf 1098994317488193556) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 9076798002143725928598) (lf 12751994942) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664461493)) (node (node (lf 98966046916740) (lf 1144046259834699888) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823350956063) (lf 6936606350433440595976) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 130853293113386) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664527037)) (node (node (lf 8412526040113556504708) (lf 116561118134336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 8707628891700623392780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 66528037642341) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 1089970077883973778) (lf 8265096218100487585864) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132506252353737) (lf 747687708834709540) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946257)) (node (node (lf 113809185431687) (lf 15033720928) (lf 113809185431687) (lf 113809185431687)) (node (lf 136902151184565) (lf 1004417077119418404) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711950553) (lf 6936741473815424745508) (lf 16711950553) (lf 16711950553)) (lf 16712130803)) (node (node (lf 2080595987) (lf 8855148803294062952464) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 10738532360) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 8707800052675719594040) (lf 1990885) (lf 1990885)) (lf 1148555360443678942)) (node (node (lf 1908873) (lf 136353267253326) (lf 1908873) (lf 1908873)) (node (lf 8560262142083443769480) (lf 107761535320076) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16712016073) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 1004380791624548364) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1062940782262845478) (lf 1744981) (lf 1744981)) (lf 16175145169)) (node (node (lf 79724190736521) (lf 17047249022) (lf 79724190736521) (lf 79724190736521)) (node (lf 855787295240175770) (lf 950367285460631602) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056413) (lf 107763145932836) (lf 2056413) (lf 2056413)) (lf 136905641238713)) (node (node (lf 105014166282383) (lf 94568603549726) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 9003074032256896827400) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 114361826410556) (lf 7852597349) (lf 7852597349)) (lf 3227913)) (node (node (lf 59927477723173) (lf 139654620758136) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802479628) (lf 8707601871202370748430) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1941613) (lf 3539273))) (node (node (node (lf 2885804043) (lf 13087408144) (lf 2885804043) (lf 2885804043)) (node (lf 103916265447573) (lf 9395920908) (lf 103916265447573) (lf 103916265447573)) (node (lf 680007) (lf 1098976176351641650) (lf 680007) (lf 680007)) (lf 68727329169461)) (node (node (lf 14027071633) (lf 954870336271843392) (lf 14027071633) (lf 14027071633)) (node (lf 12953559213) (lf 12617244732) (lf 12953559213) (lf 12953559213)) (node (lf 761941) (lf 8707691958588081111082) (lf 761941) (lf 761941)) (lf 2072827)) (node (node (lf 319523) (lf 123156845821996) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 1044923083876270092) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 130855037943876) (lf 16443547813) (lf 16443547813)) (lf 3424537)) (node (node (lf 15906218125) (lf 9150512896649229615148) (lf 15906218125) (lf 15906218125)) (node (lf 8781650092566125297862) (lf 130851414065166) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1135039063399416036) (lf 3490133))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 9150666019036560490540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 828750302298963988) (lf 1712209) (lf 1712209)) (lf 1135039063399366828)) (node (node (lf 10403045515) (lf 1080971122617221136) (lf 10403045515) (lf 10403045515)) (node (lf 103915996881045) (lf 1004393985898496014) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777863) (lf 1044936279357980728) (lf 1777863) (lf 1777863)) (lf 136905641320661)) (node (node (lf 10134659219) (lf 1144021520621748288) (lf 10134659219) (lf 10134659219)) (node (lf 106115557138605) (lf 14161576004) (lf 106115557138605) (lf 106115557138605)) (node (lf 16980353237) (lf 104465013653546) (lf 16980353237) (lf 16980353237)) (lf 2056427)) (node (node (lf 1400995) (lf 105565196386356) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 6789140486433576091660) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 130855843250256) (lf 16040927463) (lf 16040927463)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 16174817453) (lf 9298086860234290741312) (lf 16174817453) (lf 16174817453)) (node (lf 7583965201) (lf 101165002326036) (lf 7583965201) (lf 7583965201)) (lf 140203907735759)) (node (node (lf 94567664820356) (lf 13422362659) (lf 94567664820356) (lf 94567664820356)) (node (lf 4362543157) (lf 122608298491966) (lf 4362543157) (lf 4362543157)) (node (lf 729173) (lf 1062963872007028816) (lf 729173) (lf 729173)) (lf 9150688575524852891828)) (node (node (lf 116560313360516) (lf 98965710602256) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953575583) (lf 7674485120582419595272) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 103366038880306) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054572732)) (node (node (lf 1368229) (lf 139650862661696) (lf 1368229) (lf 1368229)) (node (lf 114912455614601) (lf 9002839847275296391180) (lf 114912455614601) (lf 114912455614601)) (lf 13282196226605860044872) (lf 3162419))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864371) (lf 8855446074954330406990) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322158224) (lf 882795697656070180) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1657386792662171728)) (node (node (lf 927820697673220230) (lf 16107044931) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12819341483) (lf 14966620196) (lf 12819341483) (lf 12819341483)) (node (lf 761883) (lf 7674647265562168016932) (lf 761883) (lf 761883)) (lf 1144050661371822310)) (node (node (lf 1269907) (lf 7379562399781945344016) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 101164197019656) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 8781713129760258621496) (lf 1892547) (lf 1892547)) (lf 3162371)) (node (node (lf 11611234443) (lf 136353669906516) (lf 11611234443) (lf 11611234443)) (node (lf 15772278987) (lf 8707908114877520871436) (lf 15772278987) (lf 15772278987)) (lf 7449960491) (lf 3547567))) (node (node (node (lf 1140924421) (lf 3441021) (lf 1140924421) (lf 1140924421)) (node (lf 64324987297813) (lf 1004393985764278284) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 846770199171924010) (lf 134705007206597) (lf 134705007206597)) (lf 2007157)) (node (node (lf 114908697059465) (lf 1134996726899245086) (lf 114908697059465) (lf 114908697059465)) (node (lf 1126004372394033306) (lf 950367285863284792) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1728715) (lf 127554355527716) (lf 1728715) (lf 1728715)) (lf 9187586568371679461560)) (node (node (lf 8191210140077751713934) (lf 116558836432926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 720657313635139596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 129754989428796) (lf 7315693605) (lf 7315693605)) (lf 3375377)) (node (node (lf 11611234445) (lf 9150359766565317345310) (lf 11611234445) (lf 11611234445)) (node (lf 100948774286038799349235726) (lf 8781478919489890746382) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389533805) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 4228210703) (lf 8265006135112823734324) (lf 4228210703) (lf 4228210703)) (node (lf 5436465169) (lf 1062937482922655764) (lf 5436465169) (lf 5436465169)) (lf 69826572574823)) (node (node (lf 13624500363) (lf 11543085091) (lf 13624500363) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 14161133582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023635) (lf 882808891795603516) (lf 2023635) (lf 2023635)) (lf 139104933028069)) (node (node (lf 1220629) (lf 1144024269602144328) (lf 1220629) (lf 1220629)) (node (lf 1135012671898681516) (lf 15839420524) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1040479) (lf 8707800044979138199594) (lf 1040479) (lf 1040479)) (lf 14020088513050675347516)) (node (node (lf 10773348927599370608674) (lf 123157382692916) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 44535120453641) (lf 8707601870102859120652) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 134155988795496) (lf 16040911047) (lf 16040911047)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (node (lf 1974417) (lf 8855446067257749012544) (lf 1974417) (lf 1974417)) (node (lf 62128917192721) (lf 107762072190996) (lf 62128917192721) (lf 62128917192721)) (lf 1144046262788374758)) (node (node (lf 43432789811215) (lf 13825761358) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120705081) (lf 1728672) (lf 8120705081) (lf 8120705081)) (node (lf 8120901705) (lf 15570567272) (lf 8120901705) (lf 8120901705)) (lf 8523817079)) (node (node (lf 3825377289) (lf 116557896908816) (lf 3825377289) (lf 3825377289)) (node (lf 139650863194270) (lf 765699906710355976) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976714698912) (lf 103366441533496) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2089087)) (node (node (lf 1515685) (lf 131954818023496) (lf 1515685) (lf 1515685)) (node (lf 119310502109321) (lf 8560136003903971360780) (lf 119310502109321) (lf 119310502109321)) (lf 16712016103) (lf 3424567))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 29140480991253) (lf 9298239993616737894484) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 11007164452) (lf 696403) (lf 696403)) (lf 132507192107217)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (node (lf 12684976283) (lf 1071979318001647654) (lf 12684976283) (lf 12684976283)) (node (lf 679963) (lf 8707691955289546227748) (lf 679963) (lf 679963)) (lf 13872496543863466164312)) (node (node (lf 1288081174635470874) (lf 7600959357463881646096) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 106115557171361) (lf 103363220307976) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925283) (lf 104466221613116) (lf 1925283) (lf 1925283)) (lf 3285391)) (node (node (lf 33538124898341) (lf 136354475212896) (lf 33538124898341) (lf 33538124898341)) (node (lf 7315529797) (lf 134149814779916) (lf 7315529797) (lf 7315529797)) (lf 15906726091) (lf 3293509))) (node (node (node (lf 110510650499205) (lf 3408255) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025331) (lf 950367282910494732) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 1062942981286101034) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329415221)) (node (node (lf 9731940489) (lf 1135014320024813612) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311917) (lf 1004407183125233724) (lf 68723839311917) (lf 68723839311917)) (node (lf 1663131) (lf 93469628776486) (lf 1663131) (lf 1663131)) (lf 8523849851)) (node (node (lf 123708011454609) (lf 138549069316126) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276696404162) (lf 747685508469276684) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443580645) (lf 107764890763326) (lf 16443580645) (lf 16443580645)) (lf 3522833)) (node (node (lf 130303739125925) (lf 9298023791147809767454) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858300615) (lf 104463134605326) (lf 114912858300615) (lf 114912858300615)) (lf 110016824881924623630630956) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 7449600039) (lf 9371900851529957670964) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192783) (lf 7674584206371291693076) (lf 62128917192783) (lf 62128917192783)) (lf 8523735147)) (node (node (lf 3020038157) (lf 12080021539) (lf 3020038157) (lf 3020038157)) (node (lf 9002857885867424645268) (lf 950360686377500692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2023623) (lf 1098981673909780540) (lf 2023623) (lf 2023623)) (lf 136905641205941)) (node (node (lf 10182981059645083369476) (lf 1080987068958376032) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523358271) (lf 16376291444) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 127554758180906) (lf 2089183) (lf 2089183)) (lf 14020088509751603462204)) (node (node (lf 12148121765) (lf 139650057355316) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 6936741460621285212172) (lf 57729259970569) (lf 57729259970569)) (lf 9076870068535266164902) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 7717937171) (lf 8265069196502723313736) (lf 7717937171) (lf 7717937171)) (node (lf 132506252353743) (lf 129752305074196) (lf 132506252353743) (lf 132506252353743)) (lf 1144045712696983758)) (node (node (lf 87420906365067) (lf 14227767363) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639541) (lf 950362886474530852) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 16375873652) (lf 14564368585) (lf 14564368585)) (lf 8523800679)) (node (node (lf 1261056277933621256) (lf 138548129792016) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1441187619047702584) (lf 936836692550746120) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 8707746009480191049784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884494345342271550)) (node (node (lf 15637717129) (lf 116562057658446) (lf 15637717129) (lf 15637717129)) (node (lf 7969930299079227113608) (lf 104463000387596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136905372803273) (lf 3277117))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286613) (lf 1062965519663857672) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 846768000148668454) (lf 1728707) (lf 1728707)) (lf 16175194321)) (node (node (lf 44531361882121) (lf 16912449603) (lf 44531361882121) (lf 44531361882121)) (node (lf 16845889707) (lf 14161362986) (lf 16845889707) (lf 16845889707)) (node (lf 104576584825608356753915930) (lf 8707709969688055742500) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872496543862660726840)) (node (node (lf 105014166282395) (lf 8855364976076177129488) (lf 105014166282395) (lf 105014166282395)) (node (lf 565315) (lf 8707800026287440527368) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8560226102284798001212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795)) (node (node (lf 59927477723179) (lf 138554572243056) (lf 59927477723179) (lf 59927477723179)) (node (lf 12249124504285802479684) (lf 936836692953399310) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 16040943787) (lf 3408201))) (node (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 1071972719187050508) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 846774597218435122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528305913909)) (node (node (lf 10805715081) (lf 1135014320561684532) (lf 10805715081) (lf 10805715081)) (node (lf 1423205656265465908) (lf 1098994320172548156) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 6510321749) (lf 103365233573926) (lf 6510321749) (lf 6510321749)) (lf 17114833147)) (node (node (lf 1008911880453079184) (lf 109962706092076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026937276495052932) (lf 846764700271607820) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 8707800059272789360708) (lf 15906676933) (lf 15906676933)) (lf 3293461)) (node (node (lf 15906218149) (lf 9298113863140357341214) (lf 15906218149) (lf 15906218149)) (node (lf 131405666967695) (lf 8781587005880947834894) (lf 131405666967695) (lf 131405666967695)) (lf 132507057823917) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 1581229) (lf 8855337980866691924032) (lf 1581229) (lf 1581229)) (node (lf 7583965257) (lf 97866467393556) (lf 7583965257) (lf 7583965257)) (lf 140203907735787)) (node (node (lf 79174300680324) (lf 12885426211) (lf 79174300680324) (lf 79174300680324)) (node (lf 1396180759832100914) (lf 9932791828) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 1777753) (lf 936856485370658884) (lf 1777753) (lf 1777753)) (lf 139104664330421)) (node (node (lf 116558232961156) (lf 1135043458626453624) (lf 116558232961156) (lf 116558232961156)) (node (lf 516127) (lf 7231754255613330292744) (lf 516127) (lf 516127)) (node (lf 12986944728738600517712) (lf 134151828045866) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 139104664395965)) (node (node (lf 1368103) (lf 123158187999296) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 93467883945996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66528037642313) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 8855446071655795523656) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 765702107344224292) (lf 123709085524113) (lf 123709085524113)) (lf 62129856913489)) (node (node (lf 113810124972175) (lf 15033172035) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622837) (lf 1062965521542905892) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 7674611236765148987428) (lf 16711885001) (lf 16711885001)) (lf 17114800375)) (node (node (lf 2080595979) (lf 9297870661063897497616) (lf 2080595979) (lf 2080595979)) (node (lf 175926223011896) (lf 8707601867903835865096) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 8781587028970692018232) (lf 1876163) (lf 1876163)) (lf 1148555360443547838)) (node (node (lf 1044936279761125512) (lf 138552290541646) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8560262142083443753096) (lf 8560226075896518934540) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9150666052579048063176) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 950340894631034892) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1098969579281874982) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919587536)) (node (node (lf 88520417992845) (lf 810737553727979550) (lf 88520417992845) (lf 88520417992845)) (node (lf 1126004373065187498) (lf 1062965522482430002) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810587) (lf 8707800041680603316260) (lf 1810587) (lf 1810587)) (lf 136905641107641)) (node (node (lf 105014031999119) (lf 98966650126366) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 129751499767816) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 8707908141265799938108) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 59926403915789) (lf 139654889193596) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285802430476) (lf 90169483231246) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 68727060930667) (lf 3375437))) (node (node (node (lf 9597722763) (lf 810737552788455440) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 14161117196) (lf 134702859493557) (lf 134702859493557)) (node (lf 974919) (lf 11946688562) (lf 974919) (lf 974919)) (lf 112434676557187077582389300)) (node (node (lf 7674566190327676371080) (lf 1080971125838446656) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980123837) (lf 14966816828) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 101166478721066) (lf 8389369941) (lf 8389369941)) (lf 17114816755)) (node (node (lf 352291) (lf 131952938975276) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 1062937482385784844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 8707908152260916215888) (lf 15369543845) (lf 15369543845)) (lf 3473689)) (node (node (lf 103915460010125) (lf 9371873825534146887724) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 738678309751390228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298240007368016167084) (lf 3539285))))) (node (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 4228210727) (lf 9372026947921477763116) (lf 4228210727) (lf 4228210727)) (node (lf 5436465225) (lf 846764700808478740) (lf 5436465225) (lf 5436465225)) (lf 1957999)) (node (node (lf 11476787339) (lf 1135014318145765392) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460773) (lf 1004407180038225934) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023641) (lf 1062950677867495480) (lf 2023641) (lf 2023641)) (lf 136905641320629)) (node (node (lf 10403094675) (lf 927851487487967304) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472885) (lf 14161674320) (lf 139101174472885) (lf 139101174472885)) (node (lf 138553499295956) (lf 7674728333653995716650) (lf 138553499295956) (lf 138553499295956)) (lf 2072701)) (node (node (lf 1466531) (lf 109963242962996) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 6936714439023520940044) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 134154378182736) (lf 16577798375) (lf 16577798375)) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 16174653585) (lf 8265096213702441074752) (lf 16174653585) (lf 16174653585)) (node (lf 62128917192777) (lf 7674692292762348781588) (lf 62128917192777) (lf 62128917192777)) (lf 140203773485263)) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 466997) (lf 116012436684880) (lf 466997) (lf 466997)) (node (lf 6510288969) (lf 1071971071261786192) (lf 6510288969) (lf 6510288969)) (lf 9298262528114529304756)) (node (node (lf 10671546515) (lf 105562780467216) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 8707529810309797806088) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 9002947954557074407474) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548160517701820)) (node (node (lf 1515687) (lf 113263120072776) (lf 1515687) (lf 1515687)) (node (lf 119311039013061) (lf 101164465455116) (lf 119311039013061) (lf 119311039013061)) (lf 13282196226605860028488) (lf 3277107))) (node (node (node (lf 13221666949) (lf 3195253) (lf 13221666949) (lf 13221666949)) (node (lf 33538661834789) (lf 9298167932724164952142) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080978823360086160) (lf 936838893184614436) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1657386792662138960)) (node (node (lf 927828394321764490) (lf 16107724912) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819341467) (lf 950362886608748582) (lf 12819341467) (lf 12819341467)) (node (lf 778267) (lf 97867541135396) (lf 778267) (lf 778267)) (lf 2039929)) (node (node (lf 1269899) (lf 8265006115321614434320) (lf 1269899) (lf 1269899)) (node (lf 106115691389089) (lf 7231970428395444469768) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892515) (lf 129754720993336) (lf 1892515) (lf 1892515)) (lf 3195139)) (node (node (lf 15772000427) (lf 138552693194836) (lf 15772000427) (lf 15772000427)) (node (lf 13893197963) (lf 127552744914956) (lf 13893197963) (lf 13893197963)) (lf 109412288176133265261412394) (lf 3178821))) (node (node (node (lf 4899086345) (lf 3506557) (lf 4899086345) (lf 4899086345)) (node (lf 103916265447603) (lf 950357387305697292) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510330671253) (lf 882798996190953514) (lf 121510330671253) (lf 121510330671253)) (lf 68727597867123)) (node (node (lf 10805715087) (lf 1135014319085289502) (lf 10805715087) (lf 10805715087)) (node (lf 1548349) (lf 1062965522885083192) (lf 1548349) (lf 1548349)) (node (lf 2056403) (lf 129753378816036) (lf 2056403) (lf 2056403)) (lf 1121531562716496056)) (node (node (lf 106113677910161) (lf 123155906297886) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 6936642381429482881036) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 130854501072956) (lf 7852564517) (lf 7852564517)) (lf 3440913)) (node (node (lf 15906218155) (lf 9371720695450234617886) (lf 15906218155) (lf 15906218155)) (node (lf 100949364644900102929465358) (lf 8707709957593427836942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727060930605) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 7449600043) (lf 9150449850652492824628) (lf 7449600043) (lf 7449600043)) (node (lf 53331750412361) (lf 1098966279941685268) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574799)) (node (node (lf 7453250302387237781643) (lf 11544059948) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 950349691261059092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728663) (lf 936852087324147772) (lf 1728663) (lf 1728663)) (lf 139104933028053)) (node (node (lf 5704425491) (lf 1117009268907638868) (lf 5704425491) (lf 5704425491)) (node (lf 1564735) (lf 15839518828) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 8781587021274110623786) (lf 778271) (lf 778271)) (lf 14020088513050675216444)) (node (node (lf 10773348923200854310916) (lf 131953475846196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 90169349013516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 130857722298476) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 16174817425) (lf 9298167925027583557696) (lf 16174817425) (lf 16174817425)) (node (lf 123709085573321) (lf 9002947938064399990804) (lf 123709085573321) (lf 123709085573321)) (lf 1080995317913796814)) (node (node (lf 5301739535) (lf 13826023502) (lf 5301739535) (lf 5301739535)) (node (lf 991289) (lf 1310815) (lf 991289) (lf 991289)) (node (lf 729161) (lf 1099008062188847212) (lf 729161) (lf 729161)) (lf 991351)) (node (node (lf 153935386148872) (lf 123154966773776) (lf 153935386148872) (lf 153935386148872)) (node (lf 1581121) (lf 801728703729385480) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 7231979461982978293816) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14093884496544902529118)) (node (node (lf 1351817) (lf 136352864600136) (lf 1351817) (lf 1351817)) (node (lf 128106595131529) (lf 8707709956493916209164) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803301) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 9298240000213807661152) (lf 64324987412517) (lf 64324987412517)) (node (lf 942163) (lf 765703206855852070) (lf 942163) (lf 942163)) (lf 16175194349)) (node (node (lf 9346855575561) (lf 16644595832) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845873323) (lf 14161330214) (lf 16845873323) (lf 16845873323)) (node (lf 1007691) (lf 101166076067876) (lf 1007691) (lf 1007691)) (lf 13872496543863466164280)) (node (node (lf 1288081174635470862) (lf 8265042144118633463824) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953559201) (lf 7674701293364533772296) (lf 12953559201) (lf 12953559201)) (node (lf 1990851) (lf 7674728343549600366652) (lf 1990851) (lf 1990851)) (lf 3293443)) (node (node (lf 24741897609229) (lf 138553498501216) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436383245) (lf 738678309348737038) (lf 5436383245) (lf 5436383245)) (lf 15906726059) (lf 3342661))) (node (node (node (lf 13490004101) (lf 3441023) (lf 13490004101) (lf 13490004101)) (node (lf 103915996995749) (lf 950373879980359692) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117540287063797563540) (lf 1098971778305130538) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867109)) (node (node (lf 10805715085) (lf 954870335466537012) (lf 10805715085) (lf 10805715085)) (node (lf 68723570810925) (lf 950367286131720252) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056347) (lf 7674674288259443916838) (lf 2056347) (lf 2056347)) (lf 8389615723)) (node (node (lf 105563922088080) (lf 139648580960286) (lf 105563922088080) (lf 105563922088080)) (node (lf 954873085387358340) (lf 765699906978791436) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638241477) (lf 8781587032269226901566) (lf 15638241477) (lf 15638241477)) (lf 3358995)) (node (node (lf 130303739125901) (lf 8855337962174994251806) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967755) (lf 7674728318260832927758) (lf 131405666967755) (lf 131405666967755)) (lf 139104396091627) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 7449403407) (lf 9298276004821570879540) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412305) (lf 90169885884436) (lf 53331750412305) (lf 53331750412305)) (lf 8523735143)) (node (node (lf 9887652990688889487364) (lf 12080930868) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825623079) (lf 950362885400789012) (lf 3825623079) (lf 3825623079)) (node (lf 1630359) (lf 12617777212) (lf 1630359) (lf 1630359)) (lf 136905641074869)) (node (node (lf 117110136283283) (lf 1144037463741677664) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592287) (lf 16376389748) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 9003074050948594499626) (lf 1826975) (lf 1826975)) (lf 139105067180221)) (node (node (lf 12148056197) (lf 109964048269376) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 7674611223571009454092) (lf 57729796874249) (lf 57729796874249)) (lf 1908841) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 11289920812058490978322) (lf 8855365006862502707272) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085573265) (lf 130851816718356) (lf 123709085573265) (lf 123709085573265)) (lf 1974385)) (node (node (lf 113809185431691) (lf 14228676692) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120705081) (lf 1004407181514620964) (lf 8120705081) (lf 8120705081)) (node (lf 16711885013) (lf 91270471270436) (lf 16711885013) (lf 16711885013)) (lf 1040503)) (node (node (lf 153937533927432) (lf 139647641436176) (lf 153937533927432) (lf 153937533927432)) (node (lf 1441187619047702584) (lf 1044923083607834632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 107764488110136) (lf 1892581) (lf 1892581)) (lf 115457101795695841518534718)) (node (node (lf 1515657) (lf 123159127523406) (lf 1515657) (lf 1515657)) (node (lf 8560226109437932765320) (lf 7674728317161321299980) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16712081641) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 64325524332597) (lf 9127485448) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990867) (lf 936839992696242214) (lf 1990867) (lf 1990867)) (lf 16175177961)) (node (node (lf 1225023080250851340) (lf 16913031292) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12013887643) (lf 14966669354) (lf 12013887643) (lf 12013887643)) (node (lf 1810643) (lf 103365099356196) (lf 1810643) (lf 1810643)) (lf 13872496542763149099064)) (node (node (lf 88521357582479) (lf 9298086833846011674640) (lf 88521357582479) (lf 88521357582479)) (node (lf 581699) (lf 114358336749576) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 8707800054874742849596) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 59926403964941) (lf 139654083887216) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249052440094292082700) (lf 1071944681774759950) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 16846250155) (lf 3424585))) (node (node (node (lf 1006739467) (lf 10939924496) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 1071979316256817164) (lf 134702322573461) (lf 134702322573461)) (node (lf 729159) (lf 936846589766008882) (lf 729159) (lf 729159)) (lf 68727329300565)) (node (node (lf 114909770817673) (lf 1144013272338382900) (lf 114909770817673) (lf 114909770817673)) (node (lf 1423205656064065580) (lf 12617146428) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 794717) (lf 114360350015526) (lf 794717) (lf 794717)) (lf 16980599027)) (node (node (lf 123158188531856) (lf 113261241024556) (lf 123158188531856) (lf 123158188531856)) (node (lf 1630279) (lf 882793497290637324) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 114362363281476) (lf 15906676901) (lf 15906676901)) (lf 3375385)) (node (node (lf 12684992653) (lf 9297969755648862617644) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717199) (lf 114358739402766) (lf 131405532717199) (lf 131405532717199)) (lf 139104396091565) (lf 3424597)))) (node (node (node (node (lf 1597587) (lf 3260771) (lf 1597587) (lf 1597587)) (node (lf 1417361) (lf 9298059838636526469184) (lf 1417361) (lf 1417361)) (node (lf 5436416017) (lf 6936804515414115024916) (lf 5436416017) (lf 5436416017)) (lf 132507192090831)) (node (node (lf 774698310208405636) (lf 12886237248) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759429398566) (lf 14161182740) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 6510288981) (lf 1062957274937262148) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618513108)) (node (node (lf 116560313360530) (lf 1144052856904466556) (lf 116560313360530) (lf 116560313360530)) (node (lf 1040447) (lf 7674476113383164837896) (lf 1040447) (lf 1040447)) (node (lf 1585320401457348696) (lf 6936804531906789441586) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104127525053)) (node (node (lf 319495) (lf 131954281152576) (lf 319495) (lf 319495)) (node (lf 99135754527527676485861384) (lf 97865930522636) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 13282196226605860044900) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 33538930286643) (lf 9298167929425630068808) (lf 33538930286643) (lf 33538930286643)) (node (lf 132505178546321) (lf 801730904363253796) (lf 132505178546321) (lf 132505178546321)) (lf 62129722695761)) (node (node (lf 113810124955787) (lf 15033983072) (lf 113810124955787) (lf 113810124955787)) (node (lf 16711688377) (lf 1071972720797663268) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 8707628904894762926116) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 16712130791)) (node (node (lf 10671579283) (lf 9150359758868735950864) (lf 10671579283) (lf 10671579283)) (node (lf 106115691421881) (lf 90169080578056) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876131) (lf 9002947957855609290808) (lf 1876131) (lf 1876131)) (lf 1148555359906676926)) (node (node (lf 1400875) (lf 139651802185806) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8707800028486463782924) (lf 1663051) (lf 1663051)) (lf 1925227) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661720085) (lf 116009215295500) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 11141382182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852679219)) (node (node (lf 9731956877) (lf 900827138461597726) (lf 9731956877) (lf 9731956877)) (node (lf 1126004373065187482) (lf 14161428530) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1827019) (lf 8781587017975575740452) (lf 1827019) (lf 1827019)) (lf 1121531563521933528)) (node (node (lf 8191075032088930599054) (lf 105563719991326) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 9003083039456151584776) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 8781695117560772362300) (lf 7047258149) (lf 7047258149)) (lf 3195149)) (node (node (lf 59927477723149) (lf 7379472335485979164702) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 8781397854696597929998) (lf 1695823) (lf 1695823)) (lf 7584194667) (lf 3391821))) (node (node (node (lf 10403029131) (lf 878300893047848976) (lf 10403029131) (lf 10403029131)) (node (lf 101716973625493) (lf 14966423564) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315781190) (lf 846777895753318456) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 112434528969722038816768052)) (node (node (lf 1812111379) (lf 1116998268757737507) (lf 1812111379) (lf 1812111379)) (node (lf 12685058221) (lf 1071979319612260414) (lf 12685058221) (lf 12685058221)) (node (lf 1024093) (lf 7674692304856976687146) (lf 1024093) (lf 1024093)) (lf 17114816747)) (node (node (lf 417827) (lf 136350985551916) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 1098966279404814348) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 8781695128555888640080) (lf 7449944167) (lf 7449944167)) (lf 3490073)) (node (node (lf 130304812884133) (lf 8265096202707324796972) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 747685509006147604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1080994218402152620) (lf 3359063))))) (node (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 2886000655) (lf 9372062976718496792620) (lf 2886000655) (lf 2886000655)) (node (lf 6510223439) (lf 882793497827508244) (lf 6510223439) (lf 6510223439)) (lf 69826572574827)) (node (node (lf 13624270987) (lf 10940039198) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460757) (lf 1004417075643023374) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777815) (lf 1098979474886524984) (lf 1777815) (lf 1777815)) (lf 139104664576213)) (node (node (lf 12013707411) (lf 954873085252239432) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472877) (lf 15570985064) (lf 139101174472877) (lf 139101174472877)) (node (lf 794719) (lf 107763548586026) (lf 794719) (lf 794719)) (lf 68727329366077)) (node (node (lf 1351717) (lf 113261777895476) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7674584201973245181964) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 129757942218856) (lf 15638257863) (lf 15638257863)) (lf 3473695))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 1581201) (lf 9150539929242110165056) (lf 1581201) (lf 1581201)) (node (lf 53331750363153) (lf 103364025614356) (lf 53331750363153) (lf 53331750363153)) (lf 140203773452495)) (node (node (lf 17043571204103) (lf 13422362691) (lf 17043571204103) (lf 17043571204103)) (node (lf 8120639541) (lf 122609506451536) (lf 8120639541) (lf 8120639541)) (node (lf 8120967257) (lf 13959954512) (lf 8120967257) (lf 8120967257)) (lf 9298276040562678857908)) (node (node (lf 10671546503) (lf 109960827043856) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 738678308946083848) (lf 140200686117023) (lf 140200686117023)) (node (lf 8302034753247350751392) (lf 129754318340146) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9335178535360133824700)) (node (node (lf 1368201) (lf 116561655005256) (lf 1368201) (lf 1368201)) (node (lf 128107132035269) (lf 7231970430594467725324) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803303) (lf 3326259))) (node (node (node (lf 13221798021) (lf 3277173) (lf 13221798021) (lf 13221798021)) (node (lf 33538661834773) (lf 9372081009808703979598) (lf 33538661834773) (lf 33538661834773)) (node (lf 1080987069898670224) (lf 1062939682751217700) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1657386792527921232)) (node (node (lf 927828394321764486) (lf 16643981347) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685041835) (lf 1004407181648838694) (lf 12685041835) (lf 12685041835)) (node (lf 680011) (lf 6936804524210208047140) (lf 680011) (lf 680011)) (lf 66528440295481)) (node (node (lf 1302559) (lf 8855301925681393827856) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 7674692286165279014920) (lf 12953575585) (lf 12953575585)) (node (lf 1990891) (lf 130854232637496) (lf 1990891) (lf 1990891)) (lf 3227907)) (node (node (lf 1053936882281627786) (lf 139652204838996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1053955576127045770) (lf 129751768203276) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16040960235) (lf 3195205))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716973740197) (lf 950360685840629772) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206549) (lf 936842191719497770) (lf 134705007206549) (lf 134705007206549)) (lf 66528306159701)) (node (node (lf 114909770817679) (lf 1144021518340046878) (lf 114909770817679) (lf 114909770817679)) (node (lf 35738221977645) (lf 1098994319904112696) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728667) (lf 130852890460196) (lf 1728667) (lf 1728667)) (lf 1121530463204868280)) (node (node (lf 123705863954577) (lf 131951999451166) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111478853765) (lf 81373255860236) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 134153036005436) (lf 6778560549) (lf 6778560549)) (lf 3457297)) (node (node (lf 103915460059301) (lf 7822284265248361283614) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 103363622961166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7584194605) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 7449436175) (lf 9298023803242437673012) (lf 7449436175) (lf 7449436175)) (node (lf 62127843434569) (lf 10738630676) (lf 62127843434569) (lf 62127843434569)) (lf 8523751535)) (node (node (lf 1155085) (lf 11543273516) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759956) (lf 950350790772703252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827015) (lf 1044938478381236284) (lf 1827015) (lf 1827015)) (lf 139104933028021)) (node (node (lf 5704425477) (lf 1135023667417153620) (lf 5704425477) (lf 5704425477)) (node (lf 532543) (lf 15973638254) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 114360618450986) (lf 1843423) (lf 1843423)) (lf 14020088513050138345532)) (node (node (lf 10773348927598900822020) (lf 136351522422836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 91268860657676) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 134156257230956) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 131954281644176) (lf 9372026958916594040896) (lf 131954281644176) (lf 131954281644176)) (node (lf 132505178595529) (lf 9003056024455457079316) (lf 132505178595529) (lf 132505178595529)) (lf 1144046262788374734)) (node (node (lf 2080497671) (lf 14227767331) (lf 2080497671) (lf 2080497671)) (node (lf 4362543157) (lf 1826976) (lf 4362543157) (lf 4362543157)) (node (lf 991321) (lf 15839002732) (lf 991321) (lf 991321)) (lf 8523800691)) (node (node (lf 153937533632520) (lf 131951059927056) (lf 153937533632520) (lf 153937533632520)) (node (lf 35738356260921) (lf 828750301493657608) (lf 35738356260921) (lf 35738356260921)) (node (lf 843877) (lf 7674701319752812838968) (lf 843877) (lf 843877)) (lf 14093884496544902398014)) (node (node (lf 1908901) (lf 138551887888456) (lf 1908901) (lf 1908901)) (node (lf 128107132035209) (lf 9002857861673805905932) (lf 128107132035209) (lf 128107132035209)) (lf 136904835899593) (lf 3178813))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 639585919447449608) (lf 64324987412501) (lf 64324987412501)) (node (lf 679955) (lf 801732003874881574) (lf 679955) (lf 679955)) (lf 132507192074449)) (node (node (lf 44531361898509) (lf 16912449571) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819259563) (lf 1004407181917274154) (lf 12819259563) (lf 12819259563)) (node (lf 614427) (lf 7674692301558441803812) (lf 614427) (lf 614427)) (lf 13872496543863466033208)) (node (node (lf 10551960982613777399822) (lf 8855337954478412857360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526433) (lf 8707745983091911983112) (lf 12953526433) (lf 12953526433)) (node (lf 1990819) (lf 8560172059089269456956) (lf 1990819) (lf 1990819)) (lf 3318163)) (node (node (lf 59926403964965) (lf 139653010145376) (lf 59926403964965) (lf 59926403964965)) (node (lf 7315529741) (lf 747685508603494414) (lf 7315529741) (lf 7315529741)) (lf 16846282987) (lf 3293511))) (node (node (node (lf 13490069641) (lf 3473791) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460787) (lf 1004417075508805644) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002018649834406036) (lf 11409817642) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727597867093)) (node (node (lf 114909770817677) (lf 1116999922052169780) (lf 114909770817677) (lf 114909770817677)) (node (lf 1423172670715232300) (lf 1062965523153518652) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 9224371956932425629850) (lf 101166210285606) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523833459)) (node (node (lf 123156108132496) (lf 98967589650476) (lf 123156108132496) (lf 123156108132496)) (node (lf 1026930679425286276) (lf 801728703997820940) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 114361960628286) (lf 15638241445) (lf 15638241445)) (lf 3178773)) (node (node (lf 12684992677) (lf 9298059819944828796958) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300559) (lf 8560226076996030562318) (lf 114912858300559) (lf 114912858300559)) (lf 139104127639725) (lf 3539279)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 7449600015) (lf 7822320312737077985344) (lf 7449600015) (lf 7449600015)) (node (lf 62127843434513) (lf 6789203541226405904404) (lf 62127843434513) (lf 62127843434513)) (lf 8523735119)) (node (node (lf 95117487743109) (lf 12080144436) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228325415) (lf 1062965520469164052) (lf 4228325415) (lf 4228325415)) (node (lf 2023575) (lf 1071961175657136190) (lf 2023575) (lf 2023575)) (lf 139104664461525)) (node (node (lf 117110136283269) (lf 1135039060579942512) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523358271) (lf 720652915320127496) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 129753781469226) (lf 1843297) (lf 1843297)) (lf 139104664527069)) (node (node (lf 15369412773) (lf 113262583201856) (lf 15369412773) (lf 15369412773)) (node (lf 99135754527527676485877828) (lf 8560054939110678544396) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 66528037642343) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 16308936883) (lf 9298086864632337252424) (lf 16308936883) (lf 16308936883)) (node (lf 132505178595473) (lf 134150351650836) (lf 132505178595473) (lf 132505178595473)) (lf 62129856946281)) (node (node (lf 87420906365063) (lf 15033172003) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526453) (lf 950373881590972452) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 6789167521225479897124) (lf 15101272265) (lf 15101272265)) (lf 974951)) (node (node (lf 1269787) (lf 7379409277394614468624) (lf 1269787) (lf 1269787)) (node (lf 175926223028284) (lf 1062937482117349384) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 8560226100085774745656) (lf 1925349) (lf 1925349)) (lf 140204310388927)) (node (node (lf 1908921) (lf 131955220676686) (lf 1908921) (lf 1908921)) (node (lf 8560262138234951729288) (lf 8707745985290935238668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175145161) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 14161084424) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1044926383753330726) (lf 1728659) (lf 1728659)) (lf 16175177937)) (node (node (lf 1225023080250851336) (lf 17046986878) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16845791403) (lf 950362887414054962) (lf 16845791403) (lf 16845791403)) (node (lf 1810635) (lf 7674728330355460833316) (lf 1810635) (lf 1810635)) (lf 136905775554745)) (node (node (lf 105014166282391) (lf 8855446040869469945872) (lf 105014166282391) (lf 105014166282391)) (node (lf 1614019) (lf 8707908112678497615880) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 8781587031169715273788) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 33538124849165) (lf 138555109113976) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688330010636) (lf 10738581518) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 15772246187) (lf 3457353))) (node (node (node (lf 2885787659) (lf 9664225296) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447589) (lf 1098994316951322636) (lf 103916265447589) (lf 103916265447589)) (node (lf 974937) (lf 1044932980823097394) (lf 974937) (lf 974937)) (lf 68727329300533)) (node (node (lf 14026940553) (lf 900827140743299136) (lf 14026940553) (lf 14026940553)) (node (lf 12953559221) (lf 14161510460) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 129753513033766) (lf 8389402717) (lf 8389402717)) (lf 16980599019)) (node (node (lf 303139) (lf 116559775957036) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 936836692819181580) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 129755526299716) (lf 16443547845) (lf 16443547845)) (lf 3408153)) (node (node (lf 15906349229) (lf 8855364991469339918380) (lf 15906349229) (lf 15906349229)) (node (lf 131405532684431) (lf 129751902421006) (lf 131405532684431) (lf 131405532684431)) (lf 139104127590573) (lf 3473749)))) (node (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974445) (lf 7822347334334842257472) (lf 1974445) (lf 1974445)) (node (lf 7584096337) (lf 8560117993903508357140) (lf 7584096337) (lf 7584096337)) (lf 140203907735783)) (node (node (lf 94567664820362) (lf 12885450816) (lf 94567664820362) (lf 94567664820362)) (node (lf 1396180759832100902) (lf 14966489108) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 5973385289) (lf 13154648132) (lf 5973385289) (lf 5973385289)) (lf 9298276040563618513076)) (node (node (lf 954862087049461892) (lf 86871082516496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341855) (lf 76974940848136) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 101167015591986) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548161054703836)) (node (node (lf 843815) (lf 136352327729216) (lf 843815) (lf 843815)) (node (lf 114912455614661) (lf 7674674273965792755724) (lf 114912455614661) (lf 114912455614661)) (lf 13282160193960349040712) (lf 3359023))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 31339638579237) (lf 8265096221399022469198) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353681) (lf 828752502127525924) (lf 132506252353681) (lf 132506252353681)) (lf 13577312605488510992464)) (node (node (lf 711647915559436422) (lf 16107044899) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 136352328261812) (lf 1071979317867429924) (lf 136352328261812) (lf 136352328261812)) (node (lf 761931) (lf 93469494558756) (lf 761931) (lf 761931)) (lf 17114783987)) (node (node (lf 10671579275) (lf 9371720687753653223440) (lf 10671579275) (lf 10671579275)) (node (lf 12953575613) (lf 7231889363602151653384) (lf 12953575613) (lf 12953575613)) (node (lf 1925351) (lf 114361557975096) (lf 1925351) (lf 1925351)) (lf 1148553160883421374)) (node (node (lf 3020251147) (lf 123159530176596) (lf 3020251147) (lf 3020251147)) (node (lf 647243) (lf 8781587004781436207116) (lf 647243) (lf 647243)) (lf 7449976939) (lf 3506497))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 64325524299813) (lf 950349690724188172) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762089264516544363790356) (lf 801734202898137130) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662515)) (node (node (lf 88520417992841) (lf 954870333990141982) (lf 88520417992841) (lf 88520417992841)) (node (lf 1126004373065121946) (lf 14966734898) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2056415) (lf 114360215797796) (lf 2056415) (lf 2056415)) (lf 1121531563521933496)) (node (node (lf 8191210140627843104918) (lf 109961766567966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5704851525) (lf 130851011411976) (lf 5704851525) (lf 5704851525)) (node (lf 7852630117) (lf 127555966140476) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 11611234469) (lf 7600833264370896437278) (lf 11611234469) (lf 11611234469)) (node (lf 61028331806735) (lf 8707628892800135020558) (lf 61028331806735) (lf 61028331806735)) (lf 8389501035) (lf 3440973))) (node (node (node (lf 11476770955) (lf 900827137522073616) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025317) (lf 122606285078542) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777875) (lf 882806692772347960) (lf 1777875) (lf 1777875)) (lf 112434676543674628493180980)) (node (node (lf 3422724115) (lf 1116998268757762112) (lf 3422724115) (lf 3422724115)) (node (lf 16980091061) (lf 14966833214) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 8707709972986590625834) (lf 15101305045) (lf 15101305045)) (lf 2089211)) (node (node (lf 1351843) (lf 138550008840236) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 10738565132) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 127557308317776) (lf 7047274535) (lf 7047274535)) (lf 3522841)) (node (node (lf 130303739076749) (lf 8855392013067104190508) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 765699907515662356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135039063399415980) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p32918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa6a3d4c8690f5137c66f887a89dfb39cc42647fd90d21ff423e4efb8d7e1b042a94ef99cfa0ce277bc4d11cd13bd62878439096e14923e0c7c30f813bce43787eb907e1faa778c6631d553bbe379873a9ddb019409a4eeb8d36140c3914ee9861e0cd2773c5011d553b9618d814a9dc719c43674ee18e5e39d428e4edf887e14aa76ec231055a0a6a76dc5150652369a76cc4ab1daf166c3694e5f8a160c8472f4ed584b604ba28cc4a5084a1462769c35f07a53b4621b83fe9d9f11ec1cd4ecd8dd639a2755c2fb1d553afe28586b51d7d3b2e2438ec29d9317b437b871e9d8714547614ec7894a109c28d4ec58922125c761c3231b4d11be281846e9d073a0c3db4ec18c1e1912706c4511c191e2e3e1878a9d7f0c743974ebd89da1c8a75dc25f19893ae63c2829b0f57214c3d54eb782623ad64078eb390a61de2758c6bd0d72154a717ce2f02953abe430885f0e1d3ab62808eab8df21c8a754c47d0eea21a43fe47818f6e1efc43488150f02204c0a584c30a393a9e1898e611cdd38ae71588669d4b188c1fc4e858a260c9c0af84ed0e751bf674287808df71bf437d85529d47115437d86609cf7141c20c851a8ee711443b947898f1239ec19b4ea18a261bfc19487409d3f02ec1fd4e9d88a211ba74dc45108d53a6640a88129d2f171c32488309b6336c40984e95824e0e0424c4e938a021c8a71ec5ad1c793a4615483389d1f1434054814c9d1b165415086e49d171a1434985529d131aec28986810d161bcc39c8e878c36187c2a94e8590d2202a741c8690f02052a059c13f0166057273cc2af1cf1392e251844b1c953a066cf8e7f866a39f64098e7b902a1efa73cc44b0946044409887750eee21a443087810fe6052c26184609cdb13cc7364e77897616cc3724e4d9c9a1fca73ac80b1ce721a44334e718dd639be28586b506261cba736c1111ca539ae4058d9e9cd3142c35a831f0e5d399e190814a9ccb130c3864e638e5e398643388690f6e0cd272fc60f0e6139062878e409cbb0df41dc4e5b9b821c3272cc86110bd395e3fc881510ca1c3272ac7f30fa721843e947f590a61fd2729c44b093a11842d28d9e9ca3142c3758e270e5e393e42f8e4d90c221aa725c461026239263f988610eed391e3c0886910161472722c6ff0d76390e28983250e75390625c8e349c7f160c39c4dc19b82217a71ec6bb0a26169c2a986fd0c361ce271dc4510d22173c2a94e398d021a2c2a94e37902a1e2271ac5010a5138ce3678e319026205442a4e2f866a38b63c08e2b90d21eda714c5130d761cea713c6eb0e19180e28786029c4b1aec711c6951c4312d4370418d8066063270fc2b5095e04d22c8c07f1bc5163e2c8858f093138762e9862a9c3700f40504e1990aa1df640a877c9c2f01fc04c4e158aee11a435348318ad217f2100c2011061384e38c85710c01028e2b88722813f027c00280a29c23171c1014e0f817e015c24c4dd1890612146e842f18f260bc43d9c8350f65383627f846e9c1702140e34831807a0284418830a9c1301f40504e07800602fa3e5c8090f95381638c830a9c07041c01e81189c0315fc2d04dfb8c6e37ea6ffc381003d37f61a9845b06c5062e0bb856504be062a6fdc5bf0bd537e631a85f89bef12cc24c4dc3808a11a409046e7808a370a36fc6df090a1b9a6fac5c70bf537ce0a28143003d1d7642d875c9be321a442648498a8e18aa3a1c74300011d163a28000908f15d42fd48318e3a1c5403e482d908a216c41247a382fe010c14181988eff21643d14755826a1d3e3aa877e8cff19fc089874f10911d2e2f58533105a216440c47218e421364394437386ae0dca33ec65d0f921d2c42382ad0cf91d463a888308f3b1e74410c5330ea220826f7c5f91bdb17242e584ee9bd705fc2bc865f0332001c11c4de98cbe1a7a6f3c5cd038d1e963a587a49bcb0d5c023857b06dd0dc61ab80470af60dc23b9c4b508e11d3e3a787728f3321643cc476190121d82417c82f0f23212c3c84de38ba6071a301c4ff0962149a2ffc5ff0a6e180a6f0c7631bbf21a43c04ddd8ae61c7a063c47d0f0a214c3ff40c5818a0034063494b9296107420d840512a5252e6ee894f0812252a6eec423081628d2197cd59065e35ba6eccdd91b15376e20d859b1af537666c786371b21375e04584ee9bab0ce46e9c85110a61eea6e8c50f0a461ce427483f88ea721543a9877d02651f5e41f87d69b9f143c25b843b0a4d373628784b90a5136d62888db49b9701fc0f180989b93174c31645d58baa071a6e3c2e11b8b1c0c3808552877736b40b1813f003d0ed61dd84830769370e1ab84690aee0dca2e7c5d10b9e13ba2d2c80d0b4721843f9452f8b4a14bc2d14dc190c220321eac3bf07a936fe1e284009b7b06ac6214dbb83562da23f6c7530fd936e625b850f085a36cc26b85249b6f143c2168db586fa0ffa6d9c37d0a1e10b41fd46318dfe1cf2317c6310a7e18ba6d8c78110d21dd26d7c72f05b71e2440a887085b30b6c27682d89b5b049409e81629b5715ac2dd4da98bde17dc2a94da78282057a6d2c1110265368e25782ad0d9d3686188814a8c7318ec31c8d5a9b3f141c24e84f30a39367615482a51419366e27a8507084212a428c407d80fa02042774d998a9614dc02181989b2f041c11c4d9582ee06326c9c03d0135) (ReplayFast.packedGroup 6 0x213442787fd0b460e2422e45a589e619bc28d85a508c13f562398de505253f4e379873c8e9b1d344004fd18c1e1cca7e7c4b70a493f362b6836e9f9718dc1f04fc989663a727dccfb90d953f1e27f84b10a493f162f1863e9f870efc1f14fb1900e3ec47db835d0cc611ca7e0c7430edd3efe3378da29f7b011c2bd81989f7738c428f4fb988f60e5a7dbc59b0da93ed66ef8fb39016147a7d8cf69100e166c1cb847b0da53ebe257851e9f5b188c7d5c6f30e713dfe7bf87389f530efc1f04fa789261b8a7d2ce9b1d3a045c1b74fa3808a0dba7d0c60f063a1cca7cfce4908bd3e463fd874f025d3c3e7ce880f1d6604ba768c60d07c1397e3758e5e9d8f15b41b54ea5832e06541b94e9586ee02c44224e83804a043403387458e8a1d5a73cc37d0761216625a88589ca713fc2944e3b807637ee2b9836e9b4b00dc01d846c90d31a5474d48618c22190a42dc663021611c242cc4ff0a49214e20485e310a30f4c1f087e50fb5212e3418e3a908b14247c8446b88a211aa41fc4f71e1d1e062838780906b141c741467d848619f23a9c4ad0ea50eee28a83ba906713cc729482b8a1a39e2414c4a31b49207e2178ea4903b1444768481b8a0e3b1a0c6c5670319206628a8e94902b155c6fd451f8a0e147a11ac17d046907060bd81c086c70d4c1b1419182ee06421f1c50907c51186225846088bb112c22e472f8a161cba0a7c50d029d05262868148829b14340a647318a161cc2396c50b0e591cd6285873487d314241f443e78a120f9a1f0c50907c10f9628483e4831f05dc0c7418982ee06223a4c8150e911da640a87688e8f212c3a3475990961d623ffc85b0ffd1d1642d87449013216c42247c790b61f1a3c7c85b0f1d1f8641f87e08ecf20fc3b3476d90a61db2403c85310a11f3e43087ce8fbb21843ee45c590d21712269c86909a5040643481008f3f21a43cf47b58f6a20a23e6c7b50f990dee404837a8eb720243ad4771906a1dc2401c85910051d0e42c8742900b216441945c590561712299c81d0a65200e40c85329003207c29947ff903614ca269c80509a51f3e40384d288fb200423e476d8ffe11f23a4c80308f90dee3e7837a82031db408040018e9200023a3c7470001146628385189f3b12a428dc5070a353e6e135865f1f33042411c47338a161cca6d1c6ad1b4536862868da09e4f140c7934e3f8a2638fa7cbc16b1e0538d62898e349c17060c7054591830616426f5c2731bd517560c185d48c63144c3184dbf8a2236fa0ccc17f03310dae1ab836a8cc3115433041a183020682295c50f0a5514a628785288a4f143c29345258a1e1492239c45108e511b6228846c88e3114423843c786b60f1a1b6c35706d90dbe1ab836e87f714441fd452d8a1e14b20e3c183038d0ff628883fc87f314441fc43ff8a220ffa200c51108011d0628987408e73144c39c473d8a261cf211cc1850471365e0c28d9682bb14540ae4da78a2a369a0afc51502bd058628a81608e77144c39d473f8a261cfa7cac6f31c513a8e35f8ea29b5b14546d641638a2a058a7c9c41f0bc636027c8c149099e0f8a7c7c37d08620ee27c6c5ff1f17178c6574f898bc63e1e1df83d28eab12a46cf8755102d3e1625d8f838b661b727c0cefd0d9d3c9e22886971e4d38fe3608e3e9eff1a5c3438e868bdb17b477d47298be21a6439440b38a2a02ca7a3c35d07651f567a387d49efb21943f1c8150fc51fce3e188648fa71f4c3ee451d893e141c28e880d10c21fcc77f4f7b8dc21b943428e3c9ef339541cb4f778a0e1472409c5070a3a204c40a88551ee93c3e2538f0e9eeb1ab43674f738bc61c22787cf0f0e193dc618e8ee0829714340a54f6f9c560ce27b6c10b1d393dae37b86f50aa53da642987d49ec717c47b147798ef2214c3dd83349ecf0b943914f658a023b7a7b1c5ed0aa53d8618783389ebf140477a486790d2142c433872e9ebb143c71a4edf8a1e059c76f4e9f8a2a0df42188e9e9eb71ab43694f598fca1f4222fc44b08bd11ae23583650bf93d5e798833a9eab143c29485251ea710fc0b64f0b8a1a3c2a7a8c6051b693d3e2e38efa9e9b0ddc1cd4f4b8c8e3d264288f4790a620ea237c4b508dd3d1674b87209e7f3cfc36e4f438d761b827a0c35f072d391e2868e471b413cfe32482c10e411d3600088090e99378e0c18de29ccf14347334f3d8896042c2304ee58a1a3b92752c37d1d491fe63eb877a8f8720543fc476b8f861daa3b2ceb30ec91f9643487e49e771be417f868f0e453ce628586ab1e71379e0c18de69e73183c32287331e6f39cc41b4f358dba3a8c71e4f338f521eda798c1311e5f3acc3dd446f88a211ba796c8171e571f0419d483d907e20f2794c6bd0b4e1b72793c36508d511be346846e9e4b1ea44054f238f6e0ce2790c42f1b691e8641f87a09c5f14347174f1f8d561bac18b8e629e1f1b3c42fcf0f10bd3c7672c87b89b5f142c6d74f11895e3c4278dcf010d9d398e2858e629e33198c3914f178b360e6a78ac6870aa53c4e3678261026138ce2538d9f0ce638ca770c50709ee1bac7704f11826238643674f0f90c2213a767cecf0d9536be6d7814a9ddf144c7774f0d89b2136c16e4f0b82963c2671683389e0f0fcc0624f059c560cda781c50f1dbd3c062d1884e9ca31aac7284eff88960d7c22e4df19be2)) (q (ReplayFast.packedGroup 6 0x4be4bb89731b3e1094405880f21d23da47598065057a04bc80d810b12de0c1434786df052616540d9907916c116c62d886de8b4b16944bc4fb78cde409a767c0a901ad169605385a5097a121c24289fd12e225dc4bf89731b3e205c3b5880b084a43a4065816f1d9e26047b8c6b51ee13b3e03283270e7613b40b180a501ad3afe2ca86448b4b029c4fe897712fe25cc6cf8425101e201c75f866f0b4a3b3c0958fb69d7f25fc4bb89fd12e2439c4be8d9f101a168c838896f101639cc448888d12e243a4065816f21fe26043758ebea213125c0b150ff8d763d0c19386e50e761a4c2d586faa1d33914874506980ca41a287bc31b1d1d427e37d8738814f27f44b880a7090a44244bc90f7221a26044bb84f31eee202c7398ddf21fe3bdc84f8958a21b0c94777510b8bae022c0e3510992f2029c25d897712fe25f46cf880f100e3efa053c0a712f144066d19031109a1344880510782220a940988e4b0eea130c880cddf1ccd43ee3d687ab1c6e3a964368ef6814f25c40538ea521f627f44bb8d9f101643a4065816f213f10ac6cf8811107a203c403880d0b4613cc4c083230df2050417d82dd0462441c23091010222427c347896ea20f202c17d86b5102220f43d48663213e25f41569105863a0a6a881c03f033144066d1897ca13f1b7c84f8720a1ff25dc8748e6a9d4b43ec4fe89791d4a25dc2798d9f101a203c2d1880708c2368c088897d12de1a3c7a150fd8e4a15c47778f4f0e793a9628386631e8625dc4be844b1b3e19cc15686ad1016203c4b787550ffa201c759830500be0dd47ad81310b2a042c1db8ea5052543ee4fe90f712f143e62b886a2a1ef25dc15082b712de367c4078eb321eb044409850e99ce6377c8748ef7130143ce2e38552a1db38c46d140a792ee029c4bf50b98dfe0b72000c7dd1cb20002851ce731cbd3dce05590a307c9029e4bc897113fa42e46cf880d101e201c7df897d014e3dcc87650f18b721b92053c6630b721b7a000c5e30e261c2426884cd02920f641778075014e0002877c0ab02913dce3758e5909f63dca876c5b9216e2602875c31b1a6143a6490816512b127f625184a913f942e64bb90e712f2367c4078807056e42e4337867313e9439e4bb897f12f225f46cf82b9101a25bc2d190708f9b1f343cb50e58c4e18942a950e388ba3ff41ed50e189f20f547fe845c9e03117478086caa1bf1d2442a50dd9d9a1ad482f50db8a023cea86cc56b1b56150434f50d78aee0daa86ac78b10ad434e74c8f76a1a3201c36750cf89260ee2866c37d07f1432e1538f74a19313341ec50c7900e3da47dc50758bc641d41e950c59d323e722f6c5f10bd9134e1df84d2a18701041b650c186ee3ea27fcc4f3093a10641af8ff8a17f1b2464250bd815a0f8a85dc6f905fe1c9a85cc2a11ee942de35d86e49ef71aec7bd50b58dfa146a859c6f321631aec39c445f86be117a857c6b51fd542b62d885529d9f3da44038ece8d4f0ddc35350ab8af60dca854c6ad1c65429e3f58810a14b101c7d4509f8bb2427a851c4cf029142861be8446a13f1654323509d8ad2426e2e385fc9ca712c47295099896e10e4296509786ba198c74d509580ca4062849c5b50dbd424615986cea11f1fac4378732a11b3c6c230508b80820dba844c7f30e11421e28586b50e9221c4396508587c23bcc39650839d662112840c07b013941fe24b815ea0fb16d415d86dea0f70ddc055884507373da41cd4f9182223e448385079873a116c097507787b241d62668708a0e7198c22e507189f6044433c846080031ecc000506f8b7216c41b7506d8fb21d3c80c506b8df21c7a834c59b205d419e194905ca0cb01c4831c00f0231418634a82bb0dc1417e3b6886ca0bb1bfc39d505b8e761ce41868605029a0f9482cc7eb0f0d415e3759024a0ab044472550538df213ba828c7250e4613bc2b885cb0bf93cf63318f3ca09f1bac396504d8a021492825c03d01314126724812ca08f1f9473983e1208b1334396504389a21cba820c367076540fe6ef8e731def3bdc733503d856619cc0888f10a0770f0c30e83f8a07340546ba50378dd640d6355872c85af0b5c277503381520c840a682db0e5d40c67348efd1b4540be80c8e191eb540b600a81189cab395422e502b810a378a814c76d108b1e143f48844a04f406470c8da29e8f128c225850d0d5a368c426884f0ffa168c1ba8f4708b9409618f900f1cd1408e355872ea043185c3994f6d8cc63db21fac5cf07ea0f1a7adc2ad1eb5407e1be83faa03b3ca47b58722a0370a9409a5019855a04d280bc37707c51ffe2ce87ff1049405601d836c9d9f19bc2cd8ecea02701ec05050118e66403e438900d9c6e0532805c4b90a4940262418524a00f05040b150058e2a13ba801c06f097616e47c750019de60f827ffc35f08be0f4c7fec7e10fed3fee1f38ef30e613fe622f85a3101a146a7bcc4f906be3de422f4ff78c2218fe1f0863f1feb1fb442047d3872e1f4c1e94ff38952203c7598ff1855a04c278bc3771e2d3fbe092801e9fdb1aac7f5c6eb0e5d3fa60a0815c9fcf178c3214fe58952147a7f1c35f180d3e9e25d85b91f4e0eda7f0c5950dc53f7e2bb836e9fbb3c0422e46a78c220f9a350c6a70a721a827edc66f1fb313ec7254fd7897214b21c4c6ad0946112c33784fb1b46) (ReplayFast.packedGroup 6 0x204c35684af221a0a847338f13138e1be417d814105ba08c488287ad8f5a1ea474c884d1eee1b3c2788f189e27204c7778e67069e3b12733d10d0e9e204c45888b50d5a12bc15089630df20bec73389c721fa13c4789831b1a95399e18f90fb053608c416e81371cce36c43c2824f21a1204e3a784af221a0a844e2867109ee204a789cf77101e201c7598f128e9f0af43a789c2a27b1ad4770474fa21a0af43a7913c824b04f4092815ea27b13cc24e82a1227945be124829aa21b04cc15e910d139545961918160a2c31b3c42f8712a21b04cc8b289bea1f3167c033907f8eb6209a7ffc3f3088d3fbe2038fd9877e0f927e5c23905b93de62fa8724985304447ec4133869e04ca414c6f905b91fee30687328fa3050c11c47539dde1bcc35f872321f21c923a7c1111385049e0938fee82670adc15e91590ea60a844e1898f0266198c33c8ee713ad04ce4e1898f0222128c099893122d626b427c91310fe21fec3f2874f10523ffc3e88403087e10d47bc89d11f9626e23e8c52b0fa214043508c289fff45ac4d68377071641fc4dc41339386263c08884a31ffe26b403281330eee168c8984fff9386263c088917098530d7c1ca8c289da3106c1df83771da13f2e20d83bf1f963ffa83fc4350fa31f442955031886a14aa3e8c5010d4230b23a9c7d122de1d4c33186711dce271254dc6f322c11d4e8b786ad2062270415b82bd0fa212bc1508753153614a48968487134e166c368884d0f52455c7618963221a271c83f8cb2a21b22c445a90fca0ff27044d3859b0d5a0c7c14d82fb048e44346af4a9b8a02455a3a9c2b7057a4564818916f15361ab44e082a120fe14043a94a9b8a1614344e38e8512c51d4e257852b225a269c2cd86d1109a1d4c032892b086a26cc1bb8a9b0ff945c689684f11c9541fe3508c369d0b41fc2948485090e3a1286fd0df0da541fe26d84d9064e41fc617c3270e7530a66148ec7185d40c63e882bd056e45bc8b984d70a021a844e286712132269c8b8837506ee26cc2199031125610746c25171a132269c8b8892b087e14b42419031136610146c2503187f60fe405d862312c640c44e35171a132269c20e9171136610cc6c25171934e019420e83bf22e21fa485e5171895e45c28b9d099134e12bc2958f972266100c49589b300ca0ddc1df80ad07c61fa48b8ceb3203145be3e8916585424506339906d822245023e8c2b722ca112c250906d2132261427c835f0d5a1f4428089910cde11742d1884f1b451f4684c89850a563e5c89984031246261c032850906ee1ff43e88398a2d319bc78d506da2ca0af415b906d0d4245a28b6c43b00de12dc1dc516b896e10ec2965169932219bc659506da2ca128415b85010a5644b4201898d130a1ab42cd9169124601941af906d073945a6201844b086a261c1af850906ee0e5c8b3c7d708f9459615b8988a2c717d439051618e460cf47775095895e42528afc35f193d3c6e78d845ca1d30444874515d8a8e17f2871c4f906be438a8adcc05048a2fea8acc2b70239455e3508cb29caf395c2305155819210d405f51538f221d7a8a8c5e90e1d453e2db843d0769443688685bb229b1504351514b808645262bc8198a28f166c79c511ba23604c26d8cdb10295451637a8724a28713047bb4e758d6a1ccc73a851aa26313e42304ffd89f20f647fe8460a21b15ac8864ebba262450c75d8d22a28709241268cd4a26333a48988d668247048c28d41ff8aea07fc0cc514189f2392a89fceb71b3544f60988eb51eed1fce3f98e26a277217c7134f818dd63e0439751398d9e38c428d5137895e448a89ac2dd0baa0b62874c4fb21d143861af90e0a26710cc29541ed83da379a6d7c4c3098236ba898c2451a5144be0e28552a25b12dc294512b8726327a894c37d085e0ee2893c42b1f39449618887810669448e27b867121db43b47bb51219de20ec288fc6990e41447618d80a917d5048e433880a823b048c003811ca2373acc4078d9ea23319bc3675117897616cc1d850e98cf243a287ec6f305f60c9487e8eaaa22b39643865113810a007a888c2ad1279443e34786dea21b15a439048478b9a211a87fc6570a4943ce6ef90f6a0631bac81850e9854a392a873c4d70a490006000909192e208a44bd50798d1e0ae4849505182220a94098501180fe071a7edd03f10153d1e14d87a90ee93cee32a86de9de300ec1b94e8f86b613ba5b0c671212127f67188d9e9037173430045a586423a3a1a0c4f30a3504be31183f8814f377c405881a800325c4053816b124225dc25180010a0204bc4be834112e601942cd82ad0d5a40643be88551de21b421a0c12f12fa14040b4895902d6248428784b70a4a100c216897501560ab4356834113020c7c306901086830efc27c86350de6416c2458eab0cc6392c088896f060a414409b81490f0e1fac30883e4825f14040b489591122223425c812f130214042518f3b1d5625bc3319106825f1bcc35d8f950e720d141a08f430dca1c9434586810b0643ca000c971014e25dc0b4816b12fe13ec2518959111e222c4908971025e25f433782ad0d5a3edc6d18fdb207a017c0328063109a213c08689731bbe12dc7a38403000104be4bf8959124239144c086eb0d6a40ca053c97912e2169405389fd025e25dc4b9897d09e6166c7bb8e311eb5))) (q (q (ReplayFast.packedGroup 6 0x471a2c6c5110a26174c2c651db861a0b7a8ecc4f5077e146c23a83e28b4f1b9437085a71d150d0624e83408b1b163431951d78a22144c8eac6350c5d06260158188a3a7009c6ca51d18b9a0794705510d8afa15748868cc18056365260bc3a91bc930466088c1704ba3302608c247048a30428e7c6170e6147361bb840d07c5472e308841307c9472632f8238878300d406c83c0946b101c20c8a34a38f171c2fc51c5981e312c12b8c88a38712d4281868d1d354706310838307f1438e24f90e2a37f15a42b886dca31712948c551bd894a147a823c4a506ee103430b851f208e202a863c4ab0b36431a8ddd1b90e5a11dc23d851b07c3429c1f051b990de21c43f58e9907c211d428d51b78c1a3b4435a908e9cff39fc7bb43ad807615b41d6836ea36717342ba81eb0bf946a60f4803f014127f6462859b11511d4e17d91b323521d4c37987250a92006410d89fca36b19342fe51b3a36a46a43a991b3118946d6379864d0e7946ce8d487530a9214ec31a821b0bf946c641e8810a35f140c1b951ab8012005c05051a983060bec0c282d89e9f15cc2bb87209c0f381c04d4b938af209fc35147538436089c3a949fd838e456a3a9c9fd17260bec7a7915b0ea53d3e37982fb235127f65c986f31dde12146ee82fb0a6e125c8c68e0b05aa43f40b189fd0a0205bc1a84cff99fe32fc5cd81d71a0133fe66981d103962e32669cf4f19a932f665e8ccf039a2ea265ec1d103962e1a65cccfd172a075c65d4bad992a2e665bf81d718952e4e17d8eef0de61cf48d58efa970b2e645d68b93039e2e125d6c1d519712e665d68cd3039a33fa5c5cb8b03a2075c65e4b8b9732072c5c551ad83aa35528d5c5c70ba6456c39251a98d32456c39151a781ba03c41fd51a5800a005408d51a382a2020c05f51a18032002c050519b8ed6205a7a7cbb1039a340265cc1db19711d4e17d8eef090a1bcc39e8f950ea61c946ee8f4ea09701f48254ddd8a061a5c6ee8e9aa253093461b485b96fe1f2665781d518dd1dbe11f8c4a868b005409041798012002c77d4125894e3dda089c5030be21a5c38f40fd87ca12fc28d40638e7a1cfc36086fa80c316dc894405790b60d741ab834522fe1f2425481790266116415e82b70542089c4ad8895112e224c491898f233a1ab48cb89851016203440784b306ce1ea44038eb31dae368c7ad90190262136c27885030842018c03089910cca03f414e829f01fe0c34089812502c2057c3b780570e8601cc00f485ba2fe1f242548133057a0adc150919b131e46748cb8985101e12cc4038eb31b46216c098519f89ea107c28d4e7b89ea39ea2efc041078301ec04d4345857a0adc4c78345069645fc3e484a90266116415b82a10d5a466c8ce88971126465c4c2880b101a203c25987a9100e3acc76b8da3026204d427885031e1a1084331810b132208c42388665053a0d747ad80fd8fba141c2ac857f01fa0f042cf83d31046177c401519d8952109c032851f1d6a40628cdc2b7044e248a8ccc8270b3d465e254919589ea3dda8c9c043008e11b254dc5430a9218b2376c5370c5905e6099845922fe1f2428386ed094e1ab41508a9b09ee05e28c8c0b1029905e60bc8f7695370adc4c88a9b056e45fc3e486ed1326463e35684a7063e3f6e6d78fc19fb63dda0bcc80b101e377c3d48eb302f2460409a8fbb86363db6012814b029a132c09d8139009a1db408983551f812a6e376917f0f92129c0998a9b0f0a203c7bb84c31dc92a6e28182a1100e3b5c6d184850cc62a6a3a7c7250e9e1c8a76bc8071d663db20bec4a7084a3eec76b417982f205f414e49f58bc6179c4fa518d85b20b740a281c6898f131c1f0518b89ee146a376c2b70dd9462686a8da2a30f06140c182d8a30b1e1c3f587850a1a46128bfc34f22fd461605583770eda460e26383e2a30312bc098517f9ca604ca834c4af20d13db62578f6d1b4545f626683e09edb3db4098517b8ae21a7a8bcc4b109fe45c674d91711d3945de6d48724a2eb05040b751739d3a3a6c0839171808a04628adc4d909b60b7a8acc43d0b6e0ee277ec6eb0d9e3bf4396458f8b1e0682800c7db1eff1f947ec4ef7878a007a400c5cb078d1f2615b898a8ee300f4020846c8e6b185c1bb83bf20021cd23a7c6f30bda3dfa0ffc03f03fd04ce3a78133056e1dc44c547c580f6030a3b8c74f056e3bdc376c2bd131d03f601287dd09ee141c2f1841f07820f4c1b187c50f92200c3b886ed0226113c07e87ce8783131c1df83c10ffa2004028837aa29f13dc891c4a91eed3bde89182b71ded448e6cf880f100e3efc4fe874f056e2642721c6ff1c8544362cf91058f6a1e5a4fec74f02660adc4fe898aa1a30c8c0a082dca15305040b04f13890e12541db49fd8e9e0af415b898f056e27f477bc74f131127f63d686630e9e0adc78989fc81730e1405c83fa93fb264c15086ad1b3e202c6ef87a91ce63bdc4ad86f905f6050419182dd046227f414d4f1389e60c9444c88950de612a4777873d0c0a0bec39085d90bda263420f851b102220f432149fd863a264a3d6c9fd1b451d3e88687ad0e9e0a848544e678a8e1a8a409c06f229d1eb63a784af221a45641508813067a0d14356830d2246271437c87ad192a303c123829a987b30f48ad824b048e310261ecc0118e6097461e48138e9e) (ReplayFast.packedGroup 6 0x49de2bb927580820dca299d26d0a6549ce7f38feca4e307e42ff526f890213ba922c65f248949b629c85470bf146e61df84070c2e46e4399526b815a3f62934c381077101862598060a4cf101c28f52658aea0662931c2ad1e212f7e5ef86cea4c3102c82d4beb86362faa2c0c43707f914ce2b8869c846b0a6c14f82350b0214ca752c7851d49497e15686ad100e1eac6d1829b0cc608c4147525d8de61c928ccc6eb1fda17a47f3437b86f6466292dc3250c6149663508c20a4af0d744095255864a0d4268acd151a21494e05480d4a4a3356468781d31b01493e31186f30e7217b4392524d8bd2024c1ec50a1876e42841da524b890a4172924c37d0169491e1af8d74a48b15e434f524387fa10041be84489baf144c37f8dd705bd49062f4870aa2830acc8a04fd59d3a12cc7ea4e678a6e399a4a7c419129d11ae259846aa47f065c149523d907a1ef27eec66f1fb948ee17483351c5e1ee426892399cb20ba4338870ca46f0c5c7b78feca46b0ccc78e870aa46718449168ff50c8548c6355860f24030c5c900522f884618449168ff5151148b63088fd8a4573c7419b52298006001405f5227896e10b472e522581520c54784cf090299486e1df80ab029241641f14f4b9e961b4a799c3391e660a6a90ac6ab0632486c6ef8e732429488e18882b51baa368a910c319243f38bc2688e62a43b1ab415a884d109e21546ef87a91cb21df40a5829b0faa1344118810b0e12198c14850c98982432290dc2b50f6e0cd415a84af109a1dd436782610fa9219e355831906723c2c3db84d110cd486633892178bc61c2a90ac3192427408c908c4d10295483e2578be5856a1b4a5efc85f0e1128265ef86710cde28225efca0f0ce628a25eccbe517b2072c5ef4d1599f21b2468a520d86b2114c24c520b8bce190a904cd351a8a0f445d252078d563c6a72ac3b9076615b41b949518846107c20489508f4b22c445a801e8bc339541cb45338f4a14ca1b0c41b0bc20d841e946cd8d9a11dc36a52038d5647fe30691f78e6647be7798fd89fbb13e4250859b06be3f7436a48e391c6239400f4f1b895613e41af86731e35407e218901ea3d71afc11c463f8bc6166c20d83bf06ee18fa8f0c4fd06be45a28efc60d0812190a830c4350a4e120c24383fb09d6057222fc4f908bd3bf63558efc985319e46144f9189463e42813c4af204d40be257902e8da312bc3684abf8b9a2afa7d0c6b51f4128d620f8a349eb712bc7ad5019895e4062227c4b520c10406227810086f70d541bd51a9860a23ca8a5c07f23513d0e25c8f42a0e3128c838481f8a26207a0c6c17703192a0e2588a829d0b05a474242898512452a8edc50120153c9e2598f26a39b1be48c6c2ff1dd5445e306917d0e613bde1ff83fd070a3bda871c519084a37de408883d0c8d1bee36086bf0df63a1c39e43f588a237da043c4ef010e0fd2428c3bf10a1214e1df84fd10a51b4635682ad0da142b603280d6a1130efc8e64cbd86ae0d642598cbc91e71a3c39048eb91d223ac2f3891691db4224476866f11e542263398671121d395e33c8e5691d3178c2f488e89fcf21ac72c87089f6b12c427f8e9a96230d6c2a483590a8610d45884e7986ae0d6425b843b197b01bc1d94cb990f222d4454809321c52c4631583f8961b18ac2004aff8c22185c48c4afd997a32e20c3c187170a07645c54aeb85a213ba56ac6f90e492416203841912092b4621b8acf86b60d6409743098bea0c243904acb86ae0d6488b4ac7822222d255fc1e50bf92ad6485835f12211f5615a9180878b1f5432340b5816a0f141fd4aa3a38e17e42e48738954313ec84484609513108c7f34a85885e39e2541c4ff08d91c4e2d590ac8e171c2c26087129503143c28a816e94ff12a405584151f6a0532534c78b10e6408252cc78b10e61cc22c6c041042f15cc1b9418989c2137c0c491db042d0bc62888515000600140644217842e0bc48f083470a2214542c68a7e85e3144428a8a85018a03945514217842e062452c82f1041e2b3c55091e094b3085c0c491df23fd0bc65688af1040e072c56542178312480c8f78971042e2c441078ad4842f144428982290c5d062690191ef0476137c90391eb042e47442e691df231a071c11b800d003201fc52c8a81156a2bac5428afd14d2075c10a8ac7034214d411485fb03121c141784a7594ea075c55f4a81842e2bec903920b23de477c2e684df231a08dc0e3801914b201fc8fb8a7c94b306bc904421795f62c3452c8aff241647bc0ee81d9042d29668f585110a2a163611380c4842f085c5408a590346164454182131511085e10b8211159616442c64acb957e068c5654affa40e2bfa905d1ef0636144c28a831d13c948262e68183091e12440d185750b26154a903c5130a2a2abc1a3832a93e302a405689f0a40b06140c182e083db01fc0f65203865a47aa8f3c51523cd480619c8e2b0e651e063c08338a3ff2bec56a81d3161947f67968d9ea3f72b540e68a7ca3f3197411a51f783ae2b0a8fac1db161947ce29f85fc95430d1c55051f1846e19828f7c21b23d547b6065816ea3d72abc287851502e147a632e867aa2a7454c04a51e782e22aba823c6ab208d298e06580c48b1b163453151e58a22144c31751e38afa167a8f0c5130a2a0caa8efc5110a26193431751dd8c6a)) (q (ReplayFast.packedGroup 6 0xf408d4fb99f72014c4d04ff78fde1e2c0a44fbb8fca48b27dcc0531fee26643378fbb23c226748b58fb9083626527fbc0531f7647844ce8603080610ec21a8ff69f733ee44ca4ff78bc626547fb89969f7f12bc15686ad21bd3eee7dd8fbe998f124c24285b7198d47861568fbb1f7e10fc30184af00a642644cc92d713293efe029899a9f77014c4d082ad095e4c7c4078eb3100e202c6ef8053113614340988135226e3efc3568fba8d97201c36551439df6126272bc4fb1cad0e061c080c8a233128488c50758cde4c027a3c4fd20e92f7e25591e090ef27141af89ae8317450c81140538556062c96f823b0a1a0c5446988cf095e1ab49128f470262387c19c8f0b0f6e1eec265813b1bbe1ea43fe88071eda0a7c02992b71eb520866f080d68317062c5ef92df261608ec15a84af116e1ab41888f47244a04c470f892d10420bac112897890430ad471784c32569062e3628bdf031611643378cb30a6632bc2f192b083172f7c96f92b10bc632bc2ff82fd192a072427e82b5095e064c6258177062a1ab490e86cf1db2483c332866d03164b3c3e585970f2e327c2b985f90b7a087443b8820a5634c344e4522386221e027eec0c517ad06462b381909f1b0bf47c64bdf97be394c84c822b056a4894981892a97bf0ad425784fd1ca6488c2f18fdd0d5a4b3c495866f17be368a7eed2df1ca6488c8b585e3095e0ad427e831125623f7417e932903264872994c6ad25823b6433789a6a447270433792229fbb25dc7ee8972983b0d7c60e90c0a64f1dc404d4da187a64b0c384404986ce36943b8919300912f7e6d08bde8f131e240a553259ba2188c21984d709b20fe42498738a18310148605323894e4c7a990c43b0c054c7e27b8f7687c313341bb840d07c14c7627b9139894e44e298dc7bb100e1b3298cc6451fea0f9a98bc3151e154c4e7958856a5fb0fc424c50c98bd2024c8649150a5bf4c4c97e898b25be4c2e27e84a726154bf672992fc9fef0efc1bb859b1fed42260589088a62b13f438784cd07a54c4e96f9311862a48ee158923aa5bf264498884f5094e3ddc40587a9101e201c15884a70d5a4b7a988d2fd1ca6273236ac59b0956201c36a847b1db11fb63f687bea61f10244dd530d894e13d4985cf772613205c3e0930785564bea982c43f0a594c0e25092d7124d4c0620d8fb8a5fb4bf44c492fd2602271297ed2fd22822642980c6c50d4219c465952ff8bc6272297ec66f0d8a455a97dc31106714be62038fc2a5bf0c4414d92df25ef129c1559124a5bf09243674c1d983a4b7a97ac35f25bd3ee627c835f0b363ee2979c2e924314b7e25084f908b94b6e96f84ee9c2f02ac1df92da83d307a470b52f18ae60daa7dcc4ab1f714bbe3569160a5db0df42188e54a2a313f41759150a5d7198c6ea52e98d321a242a952e788663f1a780c4a11e014b9625b92e3885a149296dc14d20b24b6a970c2e524413ee622e87f70b461f5c4278fb89bab375436752df8dfe375c16f85d78bae0f1a6d0c4d1109a377c6d052dd86323fb2650c35f19411cfe302873ea5b7102c1f152d98b363d6a96bc6ad23c14b5629a862c9c1b12c470652d388f63ea2968c4b706fa10b41d952cf856a48926ffc3591bfd49061759240942719c450950778fba396483b52cd884648ca965c093178d34767b58d1ca5931aac9105121885a0df425b9121244d425e054876721591b564038f690daa425c1cb5043856a12bc3558319208548e691c884ea58f108c04985e707b14b163028db69943326c7638ca09ba3188c21991331ba2149223cc50d08f11f3e743873888f30efc055840b2436052423c87cf0f0502e621a80b8a5870d743318fb49c3312bc032859b026a38643664e578222395a960c6ad257f0aac36752bd8ad216ea95dc2ab1c5d3a0e7418f6ca573042c3ea52b7871a3a0a95ac2b5095e143419a8e2f0f6e1ee43dd84d11bbe39647b692b38cde1c32958c4fd05d617a4757c3351c5e1ee42688eaea55f0cac16f52ad86423fb27a3c3111e233acc3dd83389be30c4495583350d5a37c413082491e8e46026f8c6ad1b4637c4788523b89fa48ea909c6970bee1c9a75ccddf1ce6484a6d8cdb10296091c75c52ab8d5a12bc3db87bb0f52201c759829b1b46093c09852a9886236d2953c59b08361912916c409016248b268ec7250e461a1c6d44cc780de0ee260ec7eb0fed16063118580982330446638d1d04963072952c53b0a9a1a7a941c53525051b0e2a1854d0d864832509c66f14252c362a183590a920d6c586508d8942423203dc07b25414a8e0f285fe9be3091c6f852a180aa02fa56fcac3153e092c56f529f9ce61cca855c04721554a763258738a537019459c52999e9e0daa3b2c76501ad4a5e2b88abea0871b3c4268ddf1ce6410c0a5529580864992949c53d0a9617f2948c4b11c1a3f7c541528f875236941b7515d9ce63e821edc53922b90f5e1eb84bf07b54a362cd8d7e9fab1a6c7ea524b864a492c294528ba50a15cc27787030bf13f361d38fcca51315ec3d15287820e09a411c52858ae6172c2fc47cb8066159c1b187cb0f2a0634176818ea50714fc2fc52818e0e361a93fc38100d20eda93ec435078d49ee29b85470d3d45ee936917aa4e71bac9394b37966e3212605c5370a8e1a7259bcc0b02562cda93cc1f30bfd) (q (ReplayFast.packedGroup 6 0x306a9decc0f049631ea9dad3b5214211229ddd3bb277a30541238cc4a77b09741228c1aa7773354613824b1a454ee65a583931aa14ede13a8d96a76b12ec25c8448a7670f0c20053b1801e0054061508f8812423a901c40924054ebe0b38dcea337466c06a53ad8652050482e8631092e40ac0b1500588ae11440904f158e3a4012089c50302263c5438f53ab809a008c0668066a753155c2bf83950c7a167a9d3c41526e94b6e19481410dfe144c96d5109810e4422024c4b300912a9e5528aa709dd4e963f28e7320894e8e1578c28a74319bc82152bf895e4afa45dc10b11754e7e31190b2a5a739cc3f2861725a61cb2624c5cd0b920b7a621c3f907fa0e1405f4bfb98922fec22d8c42a73b1bcc749539b865a0aac6ce53998d6a0a7a9cbc5030de61c7a9cacc371a92095c6744105820a04629c9c45108aa1a929c8c3171fa14e3e1968050a16b108485a90f6a71b015c15f504587ce0f9423d9044a0c31aec6e68fd709b2194c39c44c9817641840b384d709b60fec24a815c829f132c0a740c789a21324063814ea7171ccc77983e8a403185c9005377902e1f0415a831306714d9e20a8f7310164d9c9bb5389882a03f607e814ca70f1bfc39c50c583d64992515d0c51f4128660658943143210a451553858a061a34755538386263c147385381887e3f5a9bfc2e906324dea9bec5cd1c154de618c9378a6f70a8c19853799bbe05327b9c7e51bbe3dca07ec78701fa1fac23a83e6a6ef3e7425f8ff6a6eb13dc7ce5097a12e1e1a9b9c133057d41860b39060998f10f4663445f893e117a76bc2ad1dad461620891848e6b101439a4fb789423eda86ec50b21b9441e251910698230a9460853718b521b729b7c2730cbe1a929b6c0c517e94d7e190860f26bd4dae18c860d242136be21591271b5e147a9b3c4c31f393fde0558ff707c94cbe20a93671f3a0c3440587411bbe1f94302932e9b5f11dc6d75369884e46f29b3c4151f3a4d144055365897616cc66386dca4af495c22e53638546449275bceb70a3d4456717833509a244543dc536189660eda9afc80b2423377c73992110e614d7637582e905463a9a9adcddf0b494d6635e86e4a6af202c7ce4af1a1ee1bf47ce4a7594ea2bc29aac70904aa1c3a9a9c6eb0e1d3b5676a8134a6a3115c22a8238a22f1ccc23d9116a69f1aec2da86dca69b02c43d9500da01a473a9a5c4a905524492806c8710162403291fc6eb0e61448e15b923e9c6f3a6471b91230986052a7edc4a9063e1ad47ed50c5a18a21c29a4c37508014d1e009801906b202fc1fd53459bbe4d0e055814ca5a7101c969418b894e062a924c431249107a601f81e89d1f114c7475339a67221c29a0c42b0a3d251e174870a9287251c4a1842b14354cfe65f8ce503aa2e324a3c427084a251a99ec67321954cee2f28d629dc70ac477153399d32147a99bc5b707614cd611181c692ab02c44aa53339ab21c1c6c053318f8e2092997c4151ee542b605490aca65b43cc405532b8e721cec302830d01fa053c26184cf0a36429c1f240fd8f0e377c3f5880b01f904be21b812ea1c7166c87152bd865635ba847c60d211e3ea28dcc0450765421627a91b89f773eec4054fc9880e3f64853851a9f7318344cb4fb18012006c08c4f51855a3b5c7524ca188623d423aac6f302261bea028c281095e3ee4286805113461aac3aa932b0a02373c4ca859b08363b444cb84350c0632844cc4ed188363b4430683bf06ee1fa48428f8f89921db23e9c6631f911d56140805113464af499542f39d3a11cc2598de480a30a042578fb90de6014428092bd1b9e2654729852b0b36106c4cc843509f20d7c98089970cc60efc1bb871f0bb21f4a028cfb90502266c115899d1f1e26641568281232e203c403914113063ee417f92d9132a112c20f8eb310161f942578705019614343aa8131021e0144218922d132d014664682f30f621ab43ac87fd00a2019a7c7c41f232e203c7598807101a1f7427a84af0a063e3c4c182b30262042c7d8899509663b5a7c7c5030d3642ec2ec8f5b0b2a166c4ca806f09663e3c74d899706ba3e1a37dc6fb0e754cae8c7899aa57b0a047dc82f513392abe55784ee9b5738fc95e8dab0e3d4c663c9833485031b1414082b526554b7e339882aa4471efc74c91bc85033ee41158281056a488c17f86ad26323b6496f8856a6330e1c4e48e532532457c4e052238956488a869c48307f5062e426818b10a93c661bb91bd10163c0e3f290a49727434c3df48b786ee103c98c4793894e1e4a3d9c31102991e4e3db87bf031739cc74c818a8d330aac91842f58a023c0a140c6c5056a4cac7dc86f9056a22dc2808dcf0d8a0bfc140850113623c64821428185fe08ec37c85011b9e1c1471a8e530a56322464a87230e4a121494c843f0d321a241408b930e72327c6078c4b0b8e00c42b3818f0bfa1e4c0e487b305e94cae15f8c889d071a6c7064df19c6a121477748bb8cc6383245bd30d116e0ad46f8898a916f08ec98682b5095e032c28683151e160ce409d87b70f7622dc45d8ddf1d66053409881350d5a02bc741532993160b9c4bc530b932604444e353039e9e0dca7e4c5031f913f562818fd4a5bf1f0497d52d785ce0cea95bc60d0c5e32c295ac321029d4ac61bb8405073148762b985711d35478633890caa1bf) (ReplayFast.packedGroup 6 0x32a60e482890af24524881804700724a240d58ca9166d4a265b18b17035604ac5b850bf8bce167a648cc9116e62db40e98b7a988330ec62381d3188141be22d8c9e98b3116c64e48318caa20c219fc33f18b132a60ea906e867f0cfc0d68b38867f0cfc62ccc6f039a312a3e4c4930db90cfe0e48c5903a20cfc64890bf18b2074419f8c0503564a2219fcc590f920cfc85581c90aaa32a40d594410aea1c6414286011bd7151c3524ca983aa017c0d58b368aab07242aa4c59867e42ac0e48ca91bd6155614487a30aaa15d462c4deb99520cfc8558c65004607245ff8deb266250d46364deba15649ea654c1ab19220724a1f943b252a09c40d18c5f052a3132603c12b17fd1f260e487c9180e32a46f58c6d051206aca1dcbff251304aca1f4deb980e37ac0d58c609bd7301c0d78c690d92510a654c5750f4606ac5ff8c7f82563182603c1c90f9215d419f90ab03a237ac6548c8b0f4606ac603812b18fd32a60e881c90f9215d419f8ca90f4642fe94a827104fa068c639943f052a314a654cc0f286a06ac0958c8698b306bc01190bf034649ec0ea8ca9287a31642bf804f0b42209c3ad809300cd49ee635906f87a2319219fd06f067e1f246f5c579039237ac142927a9bd731bc0e88c94867f15e40e48695096a1a340cc80072326136426d833f1bd60b8219fc30b067e4724171527b8e3249ec300506f839250ec9448c9120de510e0498930a0df12d4a218471008e41bca22c1ab0dbd510e94a827d288306bc36f5289a876024c9448930a87b32a41c98c9ca513072425a92890a0607243e485ff03563cea944c2f325123a6a85fc1c9287a42fc648929504fa06bca1f8c8f0d9231b40e88c92991f31a40e88c8ea87f31840e88c7ca17f1e8c2b78575035642faa1ec1c903aa50f463687a30ade31a40d586c918c142fe65690bf19513246a1e8c6b03a23242a1ec1dd03aa318aa1dc1ab035e50e66598cab0d923222a1bc9230ce224ca998c575050a1c642ff86010c6a151c93d86a50d8a16d422c8c690ab60e4c1b193310a5d50d622d9433812624aaa18c1c9013d19fe14291488cbb03fc32e824f0cfd484618c9210a08b1e2c43987870fd602ac3069044a83b12dc21690e721991f362b383630f9a063222fd41d08bd50be0938498a85b024c2f483d687cf0ddc20883e69ff7185c7fd542b877e49322edc4cd0bb53cd635d8f34a8530aac3c98338a84f017c06b5223a4460ce2a12c4a11f0319bc3558f80a847140c237868d23861c7c0228dfaa84305c4028541f865237c2a0ec7f10fca4302a0dc6bb20b950660b58dcc9f4b13fc25886951f6a50047d254179de63ea2a0ac16b1ca5021e76d83290dfe125c04381609efb3df438752e389fe12c4971541382ea325201ac03500e2003404d54118b724feaa07c4b902d214b2a06c1691eb94b4e37592d2a817140c27754098c2e32c2a03c0ad27494386255866f21c1501605492b4a8070c5c8424867856a219a2e8c80722310f1e2e883c68ed31da43df4c49989217f2a00c56d0db94ffe29a85830d4a1b729fec09316f54fee25d83b8a7f30fcc3174d0582821bfc19482de970f2e1c66d81f117792e1e0fc81f3170d2fbe18c8e1696472c8c5f74cf58d561cca591cb2307262fb25a0cd0507262d0210accf5042a2fd29f1c60f27c64bea9fbc5690bf142366b28d011d5b08246794e5189f619bc7284d61a6a213ba518c66314190c1633982b32119045e182869b0a063a0c7da87210e46045c2b986f706de3bd42fe4a278d1e41f2506c2ff1d592826186905c923706140c182e2921b0f4c31b83968fdb1fb419945cf91da173a477ca091462289c33c8a0c8b9f2434477867912350fb62e783ed078d3576307861713ed17b617f85ec9aab1e4c19b46399aba18e46a986371aa935766ab8d5d0c7a35829fac4b50a061612940d2811b154fce3838d44a7e3359c3648d5ea7df47443904753864a1d4a88fc5f1223d4f7630e90cca2cb00942ac839308b60d8c99885a09e9b158c0ed8cc08f9f05a48b24729895610447b48eb31e9a1b1c77646898a024f722f6c6f30a024e7439287290d1217b43e753ed8c1a105c3758a89106e4fae3f28e731f5211ec39649ff8bd2178c4ff53e989523b829f3c41f1f394f9625c82b90a020c148d4868f279a1612983c5ed0c9a3eaa8aed15d10151e0625482a90f013ba61948f948e930b94774460997260cda2edc47b07d11716058817317ad08d625782b50a1a0c443569307262e48ec6ea87b70f7e132c26784d1027219b43328ddf0f521d2411a814d053e18242ed82070b894f8e90887b6818f14341bb80b1018e1cd29eed3dd23b5053e28687e90fde1db43c5814ea7c30afc5d24ee985563ba23a0c2ab1ec1021e0438740a7bf1aec83353dd8de61aec94e8e890e3d4f6e18783311c5a46429ecc6bb270d161639186df0dc216147b553d785523a9a9eacd6319aa073c68053d38a024f462fa93cf8df20c043924da589fe369494853cd8d264f2e2b486de971707242fe4b8581e2027a5c0c0770acb17040e0418f970a2e2c0ee81d3170100be2b28263005e063a9e4c55d031d4f1e2ef83c107654f161548130a787059c8b553c188763f3a776c4ad1dd948ce2f19232a093412422f44c9886a13228ffc40923fd4efe9df82570496347a9dfcc23047e))))) (q (q (q (ReplayFast.packedGroup 6 0x18348be90348efb3b6442a877d1dd9045e0b6811716e13ea62958fc716e13e9e03288089ea70b6ca024a318d320c5c196897b0ac225dc4ac92df208628c44b748bb895e04c445d86ce9d9714042958c6f17ae083c3298cb09cef0fc43174e6b8852103c49e84c913f1388618b91469bfb183c31a872b1bfa38840b3822e9c4308bc26480e91c3718bc6524dfd8a0205a429593f9196137460b48e529b7b13fc76b4dbb8f823d82654d32d1b35324635a940298ff48447354c778eea3bb2639c377080a18449538ff51f5131b66ef880b1b3531a63df8c659d32366a631d0fb2731314e20b8c5298bf1a547064c5b9ce61f943068417222d314e18c8c5298af10242f186eb26a6315630693eb10b9314e8229342989b31344b94c51894219bc9774c4f9e0a1cc2626d12d189a18d428085ff1f1625fa626d09912f53106219852c9877183461cc5e31b1930267658f5c980f0f746ae861114092ffe0b3938097fb1bac39ac6b5063a1cd25f7d1850eda132c8774bcf887e476a404c2af10112f3615790f4970b39042378b7182da2dbe1968000965b12e477a84390b6639dc27f86df09262cb25b6c37717dd2dae3fe87f125e92da6055841106ee420c7764b358b8e4b5484d4b33a3264522597c4ad00ca41ea4eec9e113c6166c4ee44c58a0237444ba8f5f12e6248420882b509892cb61d893fb0aee3bc22f0c49f06be10141bb85e096570074005811925212ca632f93b686c7140c22891c30d1a11bc36f8e2106ae15b40228fb109221af435c81050aa63dac1b14b27806e4192590c45908992c5e27a90b49423004c00e8129241920b618d91909047140425c871f0dba192428084b90e3e427436e4809822241223e3c45123861a3423783670e4204143bfcded08d51136226896e8ecb470c34685031e9e40723a7cf9b27dd1d0e21790cc8d6305a44ac467b82d640c22e0c791031915867298f531f8d15564bf897b112222342f645318a061bcc3a7452f88723f1a262c0651dda02b43b2447d8d063a1a226c11112ed0f26088845e86f73ad49e243639bda1c7a13bc5690c9217ea136c5c7236908ce62180c4837f010470441018ada422a018c63d0d920e542974021a512312c0108c9f04ee08cc0189289008e07242bd819904da07540d18101037e2e145b88b6f052a2daa0dfcc8118ea0a5462a41018392068c0d7857b008e0664136810118ee320c14a8c56820307240d1857b035a011c0cc826d047619fc3d181d50c7a04040df837b17fa316c62783950a5e208c3bf91f882030d8c597810116590d8e9d488230efe0d8c14a8c0323f2321a1b1cc710256300213bc233004200c40e985d9039232446458c7d0af606b488181a31662314c14a8c7304e204ac6024233804200c40ea92890bb2072411981ab188108ce6258dbb04ee440c2bd8dbc80434a2401081ab189500869448c4b0466008433d81c9035e320c1b187a3050614e40d18c571b2e0a5463b4363990604ac6044233804200c40ea844d046606bc59a423383662de4075943082030a540df4021a512312c010838f072600c40ea8101035a2c5a080d43101d603c4599402981d6027a010c03103aa4a240e48101004200a40df823316d22c9c0759081040e2f32119c1bf03aa06b41038362820304042bf85310cf600c40ea81c9046606ac0d18c5116d600fc33f8c5b0aaa08ec12d824322062ff462785391b2d08ce944803103aa07245b483cb170a3112080c3c9020200c40ea81c9089a068c5b58233179d11369448c4a879319ec01881d52512072410383c9104e1d6c0df804d00ce032c22681a3013e2da2226c09f16d50f262b081c90b42312c1bdc1ab034631445b586c9007e19fc62d41bf837e2ca40d18b26837f069c0d68c38820300c40ea85c102f64a240df8207041204041b181ad18950d8e0e48b27162e2c84119c03f202504062b08353009e20244118825104e200c3a187c70eb611341e5836300ce08cc35885e70792128c08680d50ec61d9c3f2810107ca13141bd847c9013158485f467d8f6a167a33dc03103a632522aac6c90ac217a42f3867b105a14ba018c031180e3182018d289187617640d18c4d006231fc6544031a51230ec0188c63035e31a40d18c4d0afe284463281ad1656155415085d918da3e9c12a88090e0e1b243908a148063284463285610aaa0e1c9448c3b0bb207240188ca9035e06b40d18c6d18d22cac62686c90afe49ec2d0916516da20945ff803f1bf900c633e828300622ffa508d289187628440d68b2a9423301c5088c60980f4a240d58c3a94234a2461d8a1103463132508cc07251230ec0e480470af628440cc4555a51230ec2aa9434942309c462f4555a51230ec0d78c69034631342bf93311656155c0d58c610bb215546318a11101231b463fc27318bf0a5462f480984760e4c2ab86c90e0e45942d08bff104a09c440491e918bd28462ec928918764cc40d581af18d2155c0d18c4d0afe15546318b2b072631846548c6d04aa1b2436f8a108aab2cac1c9802906ba31840e4867d195231b463f86c9008615542d08b6d104a37f63e38e1a8cfb0a0c1428bff18da19f46fe4c7f97fe31fc595467d850a31b422d826d04ee317c33e8c609c3700a41c9836308b2048400a8e1aa86b37946325331a51206b461d51f981fe47e2944c1cf18dd) (ReplayFast.packedGroup 6 0xc349c488e51fb2429c9d348df8c0a22b420a936711ca239c37588de921b105448688e527b203f448e490da30a45f49ec88e691c30c5453f48df89ea0efc8dd473f8e7e004c00c80c110f2145c456835706b2237c22184bb0b660edc02f80ad0e0a3ea420a8341102e1dac06b48df86ae1054565888901562fb45e983572386145c0b98e4501fa2ad239fc8ad10f2105428b835706b2111c39f8705122e02ac47088df17c224341a088e711ba204430684bb076220f475f49178a2e111c0098019018222b482288788e7f145c2238013003203044568879082a152429d85f9122e1aec37f80ad17e21cfc47084f5265d1cfe8da8a7f26ce0c3439f51b58bc6239248bc53b0a9217e428b84470026006406088ad082a245c7c98bf501562382822c41517e9316e1898c5a91c723349ef88d909ea21e445684151f3a202c4719406922f24748228916a3370f445e0519389760eda8c2c41509ee3e74969880a8447088c44840fd8162185c19080fca2fb0c6c53f5021862640828b3c0ab17ad459605892b4a2573acc9e250fb8c5a43ea88dc1410f9d2fa630b831d17d1445e0588bf892232444337891ca22319bc48450fd923a245448886ad055a101c337931ca1f718445ea490d88260d044078f69101a1f7427984a506ee0efc1af890d1e3143d61ab800b003a2a0c7da869b023143be1548eeca13b42747ae50bf99ca2f1c0e68d16a17b0d5c7e38d7506be22d2727ce4f26a542d620283bf06ee42f22e8c5d10f0942762428a9b1f55425e21f81670c05421654182891f69420e28b8170a0f70d5c1ac84b708724cda832c4bb057a43c2822c8ad0a92150c31a860d0c52111c6c14be3881a21fa5f0ca9b21652f764059266831f2fa41a1818e91c7185c456418f97c22f8c14a8bdc830f061c0c748df86ae002c00e80190026237c8e188e2a07f22f4797c4f71e5d13b6276871e9877236446a88ad0a92150c29d86290bf230ec46250358c1a214a818c2a31c5d3cbe2798fa89abb1aec7978d5c8ef7002c00e801900261e9443c88a90552128c776806506be1dec3eb92b0a05f10e4565501d887a2b2a7f5d12b19553ea61ab800b003a006400987a5238623527acc065140d3cbe7ca81571c813c8e1ab800b003a2a0c7da869502313c4635d8a109da31404765c6f91bf93a3e25182e91cad39ae38383d29423419c5084e21862644f26fec51502823a3a6aec50f09724832647c49d02220a9488d474f82ca1d3a5c8c4a91ee120be27284df093117ae2df85630bd620bc8e94b8397062e440e78ba098e7466c28d4b85856641525bcc2fb05f217fa077c0ef013d2c8625c86dc90a70ddc1af8852955315e49b74a31991e2de2503c37706be0efc9588f5907c528161bb91672561280e1568f8093f70ab48c08eb5024927e635a92628ecb1d941ab91c293ef4c7c23b8fea8ecb12d43b2474f82821be4761832305f605841a882dd0e9e0b7a4eecfa110e624f63e088b785523d82262c6b5063a42121b1c97f022e0d8c0b38e41189a13247b28501283e13146048971061e22dc2938403127a27745028c7313f527766ae8e2119ea27dc49fc86f0fd6430249eca0713f2280a45bc167181225c4a0f81410df2390462684c91eca1404287847f090e13bc7f483bd014a22dc5038a031cd637f245bc8b71aba1a644fb837727150d8e4bf8117028e0d8c4b886b118110d8e1b189208f8f0c3c4f244c58d6a1ab4503436386c625f415587c712f63d7c262897313020c4c55447c78c6a1f1a411d23d0c851f1e196822e86c739040b483631ebe08ba1c5c6f928450d8e720816912e224844b989e5061a0c4c7ca8980822f25fc4ee895907160cb400084b102d6140408b8363104624f21b1cf510ea624fa08bc50102d63ea408b83630f8d208e196938500011f1e4bd896f054a3d7c219897316d225d21b1c32d000212c4280863506c62244446897d1ea243f44c0436382d6045c280832d0002143c5c291c30d1a0d8c022834b0f8e37ec390444d819605b21c5c97f13ba25644b8816d089a31dc4bb844b062214049e08973071625f48ed843512ea46dc4c086f321661aec302882308be1a3c590438b8a024f044b986350a1a1b14518859b130240bc7df8c0706ee0e2c4ba84351afd37c637c8dab8d1a1c8a63bc16d0aab03e47e3444d92f625c4154897f0a023d542b084b912fa11342aa8a311301113615f844c95530ce47978eec93cb019425682a91e2204d24f1c31318b63c8a4eec97f0a023134720838715520bd463b89e313c2277425586ad1b5627942858c4d0a5610d476889de9b5739042808c07195531de63b8e4112f931de0288e53055a04cc64449f9a36e27e2556d09721ed2aa64bf8c771eba1214280852b1ca631341c38e4115522ab4765895912fe3904626903f0eea25f484a8920955b301c7d58cab1e0e27745eb8133015244446444aa998ee3d7424d8e41189a14048998aa924962602554caa9155a256481f8ea50d6a21343b68eab06ee198c6d189f898ef3134720850112e236ac63b85610a5637c437c82ff1feb195c3924c7792b23b2c490903f055231da765ca07127e41a45024df1a6e64e6c6444dab845e38d42428fab0a0214ac6f886f3253a3c1c39282c31d95301e3798daa916f28144fd859b180e22da226c44d023a308a5b8c377081e)) (q (ReplayFast.packedGroup 6 0x51c38280e727a6045c7af86f90a02032445688a105f63aac486872521ea198c2ec8cb88193039c18488ad05020322314c5010b8b05b429542819ebe22a4202828110f210fc85e4281880a0ddc3bd81372435032600c8309028e004c064832d01fa22b4a10832d028e1712073c30901fa22b407388f90c521d4c480891311f60a044708882920318a43a98309028e039c07e854900a2004c00c80c1115a150c43c80ab21f518a607385490a8618a41848147115a006400980c915fe2ad247cc0e7115a15242a1890301ce42723fec4851f55039e07e83090ffa039c45e877b026e23de155931681cf039c45047fd81ce1b0e18480fd261a2282073c5490a861d4c31488c511b222b430683571af20c240a380190026445c06080db01ce2f241e68d8286131b0c18488bc8f9f02b45f346c39112050400c80130d861f3c3fe48e78cde3bf23fec8e711411b0e3fe88e7115a03f444486c3092e05043bd8e7915363a8457f8227120223ec31f88f68ffb22b407e88890d861ff42439305111205044738019002622843e7c0c30f9d239e45680fd11f2239a481c62915fe32c247cc8890d8623b624b90668ffb125c0ab87fd20ba239e46c87ad8d560ad490046c39112006400986c306523b6c803816701851b0e44481410ef6145407e86c50d86126c25887ad0ffa3b0c6d3890111f2240c1868a028ffb05a445047ad81fa1b1444485150d8612c425b87ad02ce148c005801300e222240a0877b01fa23642a686c50a761a7445683570a92150c319861716be36446c18d790722241a3d6c0fd0d8a222428a86c3096212dc24d81410ef622b46d3830d0f5a0c3446c82ab0016007400c80131f021e923d6c509121e1ab4484891d0896185c1bb876d10da33d225ec7e910da2dc2184c8890612239a236c6ad0ff90c265ea80fd0a2e145436288ad0032004c0a0832317ba059423684bd0186401c3d688a9092e198c47682f7208e0c2407e8a1112210c262a185490032004c0619007092e419c31988ad120a050428b86f908860b7c6c181c706122bfa482c41517c51eb63d6846d92322f740b2832302822f5407e86c506ae0064009834d0186401c243849720ce24145e989f908d924162a185490c66145c48288ac93f32f741a68165064605045ea851701fa22b41ab85490032150c00980c3200e125c833863313f23a6c482c4d9159624142218aff1b0527e633189f897bb0c8c00c80132152030c5ea83232152029407e86c517ba1d3c762906701fa129c28b88ad120a43f428f880b0c2e4e925eec1411d86121c19183570a92006448c8bd305ee2f72476c54d003a23b437c82fb1f952f565ea866301fa129c456835717c212cc2388e9b021613c42038ff30a352f86456840717aa002c00e801900261e9407e84a70a3e203c7598357055a3fc422d81331a692f5607e86c50f5a24642598bd517a52f765f08be917ba11b25f4c2f704ea088489a4be185ee0d5c2a480191d362f768ad8221038d2f5607e84b306460504253835717ba27e45ea846c93f30bdc085827505ba1bfc4fc88d897bb12cc25383571d362f5627890ec97a70d5c005801d02324a9423847ad916a1eb407e48e791ce22224f1c80b1ce61aac81049198a063b2a473c8e711b203f445688a10d56500a483d111120d24560ba90a891cf1bfc6fe84f10652050407e84a7115a419c39e84970c0a058c0528fc8898b0bec3904223862e394207ec0fd1112233447384b90a1e131411189151e22240a48ac223119a391446c48e382d64e02111c8e701fa233445685490032150c009872b0446238c48a89190182278c2908bd30c52185c0588bf297a708a44714acb8a92006499a82de93c7006448c801301fa030439588ad0c2e22b44f18ab581622f524f1c5490a8618ca48cc8e7119a238c39588ad0a92150c0b593810c52502248bc16b22d5245625c835706b2100c7eb816b121a16e41d8490d8816101443f42238446238e26288a0844723344738f23116a233447384b90a4a100ca0c872b115a21e425180ab04461834462902f1eb222a2111c4f9115a0efc4738ff71ee604dc3ed877b1876235492682228ef7143c1ad84530a02414a262c8ad01620cb446688e70972143c78880130a86006407e80c9115a1524319832b17d2236207ec0fd117a238c26288cd115a2434791877b1189243646688e3098a22b49ef88d910f2242e15489e28ef740bc3bd48e3898a239c45080190026030c88d44c5919a22b426288e311ce185c7208bff11aa231437584090bc64fac41b91de91cf03f445e48e381fa059c45e44c5898a4f7c46644c581fa233445685490a8614ec48a8bff02ce24643148e41123a17e43088c3881fb233407e84c511c522de25488b71cfa467a471d3df11b1131626288ac8e7f4e949ab40fd919a1cfc47180fd115a101c27a88891c8a23ec7ce880b1bbe4d3207ec8ad080e222447180fd1231238e456840709ea22247dd8f9c91bb101c07e473f8e7e2334456901d120a238c46e890b27b2185c473490b915a233439f901d120a238c9ec901d12161294933880b0fca422246ec8dd1e3240749ec890b81fa242a46ed01d1e322372472d1bd2422202a471d01d120a22b4302901d1e3222a246fc4a521821f945ee473f919a22b443c88e30e7e02b44868605115a105446f86bb20ba) (q (ReplayFast.packedGroup 6 0xaa47b74bab8836329a5c4cce1175633440ee8b88975707640ed8baa99c32f0c67081d71ab539a62eb82d29b431bac35a831f1cd221ac4368e590f561c24387935522dd1f6e30686eb09fa178c1df93eb0fb621746d04a478c1e184452351298bae13ba31fc6110c7d39ee1568d9c99f312a473d4ccb9762358c0ea8d00996f38e43904b83996e33e45c181cd199539d620c8e749a3f44a468f8cc504b234a296fccb304c6303a894d129199a09346a44f858be2470c75880451f0a37ea96accaf16fe0f4464f52d38006003405050f9809e15fc87c52cd890612142c952b58df20b82937c35b24dd4aae26d82e0a54b0d641ad83f9018118ce2e98632a53b4a441fc47c989061f22948d02b22160fea887c2b9221d46464b4919113714a2693d85529b6313e46d8527b8a061bd43438722a4df0d6492580c0a4c70bec56a525f880e26e2926c4e923823daa844c0152111491e228940a8e2b1c6438a9246a49710dc1fd52478cc23d8a917c0211909486e253851aa41b140c2394b3396663a6a844c007014130569df908918290d160028344a3f300dc08c51f3a72a47cc12c825b182947ce6118263199947a62bc9102a3bf0d3465751bb864a32623fec7fd1eb946d62118ca69b7f050416f4215842a360a05ec0bd1b7d21262a088489cbf4d6c30788370c8532063758fe71cbd31d66228c81047e31d28cdc78b10e63e828c2c60f19613fee0568ffa8df71bfc37d517d8daa218a8b4c41f1f89459e0b38e409d133a247c15159866e1edc3df89f79ce63a644fb4f33861e3cca89fceb324be44d60858b208c8b166c2148644a2670aac98986d2a25308fc1218ce8a22f4e3c4b25111838e442c0a284ee996f2e0c0ea81db196d442624591089f0712ec35d8f82a1ff0af438986de9f473ed47d18e0ca1fb10cc7eb4be186522f8202ac05507e6038c87dc085018543b63288653077142e62ae8d94a13b013c0334c6b8a6a47ca623c6810cc11f1606e87c496f700845bd8c6b039a311a3d1c4b509311ca63948b7683fb15d40fe87a29efb133c2688f7d07b1418e0019062a11333341208cc4a05b0014816502f896a40bc34886dca107081462e4e578946395a83dc1111331414e6e08708a08f0acc08886731841411605689baa05f15b42b58e9a917722ec19b500da4561c3a7ffc66f13113fde35d84b91e8615ac3724ff38d42359a7f8d3c102d933c6103820f19e13f2e1878d4a8cbb009432e4b0985d225ba419c25504a620ca580c3a920292a5e54b8b0908b62c027e4c29515b93eee0c1845508a617342ba85529f2f1144855464b8c96471a7c0c15901be05b27bcc12b14ad3dce0958a9694a32944570479d8f3a0702547c295151d2b2614a8ac89edb00ec10b4f598aba15fc2cf4f1989aa11fc87f4f1181da05d277fc64d1de7171c3164ebf8cb21b9201ec03d2009384638c8e109d2b114422b90de94a32a540958a509cfb11fc9374e5189563752550c4a3154138462b893929bd714d429b862a9baf004c00c80be9b63127c77f4da58846107c4a64d9189261cdc1fc4d3d883a491a692c4d707f132e665c8bb91aea0f3c6bb4cb9997236041e68bc699730f2c8cd4c9b810a02fa61dc3391c561cc2007c00f002a02fa616c62b1c3a3842604c34701ca05640b64bf189de1be46f74bed870e37ea5f4c501238d2bae35d832a85a70b4c5754be3820e046a5f0c14121712556054895497bb0c649f14bd586d6435ca004b718cde4bd25b5c06516b52d861c98b529657194c7ff490989f62422590c4af1fe112f627e84bc9623051c84145e189f217823e6c0330f992c362588da495ff02ac9c4451d89ea1472423c1eb108d2b460b48c08959f1aec5904277849e47e206cc5c704ed01ee06c807a95970f0c9ee4ab58a0244ca47cc35b11f1014e382805295372c340604a4f962203022ebc08b0bad280e56780c093f32b4406049538a1a3db248ec43d26c9244e1528db092230a9c955490f895244fa486c0ad245d24262509168920f108c9054905895e2d82481c0ad259924060a28dd691f7128499e48f9a68e0302470c06f22b123762808f788e5b1cb477983e691771efc74c9126916b092c1278ce8915b14dc6f54883a2523052409c40712a51dee6928c2d048234f2394cca307a2326a365c56323a512f6205942a86132f046c081db19bd052676d84971d41045e1e88d5081fb0c8480640e7897a1aac36540c9887e329a060c0c901fa0d5c46a8117117a0304331866f1f6a22d2060c0e70ef622b407e8309022e22f406080b1115210141bb83bf06ae006442283e30fea1fbc97a878b116a05240a68a831f6a2cac09b830d17d10306456877b115210141bb830901fa12bc0a385090016006400980c110f201c40558065108a1ca4527876c8ef7045c45e80c911aa0c240a388ad0a92006429d801320f623142fc8e790bc6030443c80ab17ed1b0e250844b0a120ddc5b5411781fa22b4064830906ae1b0c08b88a91026129c933880b0fca48b44624117880e045a361c5170612051c45680190026030443c816f22cd045e46a932310161f946ef8e9481cf228407e830901921b0c45e88ad0d5a0c4415580e70f0a4642073c8d5100e3acc88c88bb1169032618488ad0192039c4508753117a237446c40e78192039c280811705033e5c45041178612) (ReplayFast.packedGroup 6 0x1c0638091f0a48b09cc922499981ce2662565c42f1595517630f861b0c4603042a9539fa166186c30f939f018238e2a2dc0e91e0d4fd634693f498a313ec6285429862e50a21f6c4d707d942b621490ac840300f4100446d895e11b2508c5131421438620290e0860b04441824b2f88222cbaa2ccdff07714c9e03e9326a8af18d40cf54558fd64c1aa29c14f260d51461878dd4a89f3b5ca26c7bb0e813c7e15a8f1ea8973ef48424f6f9ede4e42a23c4ff1d7d4e5e30b893f20414cd60528218810f0504043427984f209ec706491b855e04b21f3c61707cd1cfe20a86170e7d1d560a086ff0652246c48c8754a60f0efca234a03a60e195c50152c3902e1f047484f85857e34c2743c35906b64cd2089c68d022516b635d85ad0d063a1a764d2c3242d3a1e74393d8947f470c3468357022712d479485031d9211bc7c286f9022528e651f90c11471311e8e1835708de1a3428184b50d763e5485986f3272e40bc36e87230b8e38fc1608c471f62154a23ec6bb27b23e0c2d6847ca893030421b92a48b5b12d434885ad0db9511e20290169497188c9ec47d185b21f4416f49ff949627fc4bf54419d1641f22d4c46f21ea436c2d44cd1862633426d6d3b11b5950fe18b9158a87b198c36e50a78c4642c27f7c407214e3fbaa1dc31728053cc618991b6822b246408a4e639cc60cd423b8f30a807185c49f91ce9033114490e8dee8b533ec41c5c46f0d1a140c228851502821be41c587230e3e0c046f68f8508d5045637c814105fe481428a85030282114437c84ef08de470c022868d096a0bfca0190bb022a37ec6f6921d1d62154c40c85a9003e1b8c04582692569429e8538f9ca86b011c1da542b840e33caa11c93d102d48ce2049232a83f0fec060500d8bc64032a0cc48702b94cc69988526940f127c2028a06a8170d7c6a844d38a12134a75ec4db1d793cf679e828c9e8310647a05409839e2f1aa03c317066d3c1618986b51e0a4082753c6eb1d4d2a162d984bb1509176e18b86170bb64082a02c3171f420a8c73045db8bb61cc2715cfa11c56460aa01c6f90d7208dc6234b9385522e4a79ecf3d051550063dc833a9fc33f84323515da2ba367a230c7f308c1313e30783170dd6313a8b1c30122c53f0e1bb84050fca3f0a92cc6231e411a9e22c87050cf24962207c40f0d4d4fbe83393a90d8237229f1c2af1e594f766d68238a7a723b40ba93cd81ca4e6a649cc051916116c64953c582ea23b29ccd3991d414efe7d585ef1df54ede17e8d04a7530ca431853a781764e6e83393998652125c803539586520504171538b8136080a995c0b1081a4caa72dce5b263d46fe8df85010d161c7a9c4c54123fd4cc626d815ca4a7128c7abc2a91ead472e05691caa3ff151c31651ef8b2a19028c1c30f066d425634782bb1e85403620f86428ef30aa43bc93c48cfb178c80642778e0a4f4c1b1419f895e0ad418786ad13ca0ce47998dd50f6e1eec3d488071d660a7c90793c5033e156433e827681af019420880d69fe31424257909508220ddc3ba87e5230611b23d3c61708163fc233ec67d0f4d428e18989e49fe347bc81b43e7815a0f9a7dfc30f0bc619c491a482390460cca7a9c8170f821d0205bc0b700b93c5e1908f52922b0ca448a4ed59fe244b26f0c6f90a023b52556c231265d131e28486ad055a166c2078ed906ee21347df87e5098d254e25780651e2d0e6e23d839a8e9f32bc0fc8b7e8e6b179c4bf45a5a1462172073c74f01ce3a140b489c70b4a42644d38ad11d86271424386eb0a5a10cc39a89b28b4b1d3c07385a515a227122d2c9c10e9e039c74289c72236029435a860f1f420c7443791ff107a26cc2648a891255039e3a7896312a6039c7af822d134e24ac20e875327a6271c4bb80930b4a378492940e78e9e254c28089631382039c4958753138e2ab42d289a70f0e4b943f5922d1365039e3a789530a0205ac8b5867b28323d744d389b31386126c2cd87531d56271c33180e692a708a4113821b12a52ab62118aac92a724ac4e289770126254a982c42d0a59292e4ff85e71495031e19080c695471aec8df8aa292a717fc04f89ff178d1d3e4a98753138e26fc982874f1256366c4058e7304523e844e0530592a61d4c4e39305137d254e4e28505137e12a44a98ebf2661254e4e289bf0952258c8ca8fdb12a6271c4c48e45226e270a9b7c2b923524f3455f5365a486111a9adc0f901da2f029abc40126ab135c2748722a68f1b7c35c86a4a6873b0479b9036a683217499ece7325593d4e7a98fd0a66f0d1c6a551478852451a76dc4a71db52bc62158af08dfb43dc37e93408d4f02c435340a7814e5012718ce3125814cd620080c092a7203c759880b1bbe22bc254823b1fb6271c72289c30d5a0ab48c090190636254a998cf71138d45be18982a9095245ba997c30f05354cb6246900697270c4c254833517264f5a98ed15d268128ae2158a2aa60b3f6c4b152f585f24eb2977d3ad1a0945be6688339172713045c94edb9df24d02476c8ed1db53afe37f8ed482bf057c24b8ebea213198c8134ed5828214541949067221218c26add32d26e919de91e864082630c64375937f0cd619dc15787b70f721eec7318e2f1bbe484472c8eb308ee1acc09c813b029a4d4c76a81310b7e0134012874c99c30c5c3758cd19cde)))) (q (q (ReplayFast.packedGroup 6 0x846108822b00a9084603989a900aa272420d8d59043a25e417985e71ac6084484d8d6501d22f9c55f948c84233d3c2b493b880e701541158072841f0f346a84097896e4b441c083b280e7015403980f301ee03ac729916b294501ce02a8073278245ac21d850101ca03b46ac946f17ce36e45d883cf1ac607949418d011dfe083c6b2407380aa01cca3787050a021be439183630e4a15c455f8d01012e33540e68bb101da03c42954097969606ac14482111a5501ce02a8073176203b4078809703f2394c6ac836d294e358a039c05500e6170e07c8c9487db01e41e68d631eda35420e0c041294d0686493835f1255015602a81c128ea027c5d883ed03423bd427f8f5f070e18d42db81b5035a069c6af8d2b165a3354679802b1eb220943c793c9047609647f941a187da01540e0809f176251d40d084330ca6359432b8d63035a1f3c66a92ef03b625d42b2c6171301068604f81a087db070404f8bb128ea01545a583ed096e10e46ac83cf01a6358c32686551aca50741dc8493270e14ca1f6c1c1013e2ec4a3a805507da358c32b807287db2d2c0e0809f176251d402a83cf1ab210cc3298d650f9e05049778533019a32545f38c091a960fb41068d0087db442c1f645339252185c49a43ed95ee2bec0668c9517ce1484705870309dd0b461068d4a8383087c02a41a19f8e528a02ac05528ea086ca09405580aa51bc04f87050a021be43918bb106c61c942b88abf1a02073466a81ab051206b46958c2702562d2a0c6cead1ac901e61e88d51075201b61e78d5880ab072410d805503ca07e40f98d011762335403b807907da136426d850109fe0b84941806d031a085c2b9800317d2359410481a119e506366a892d1031a3bfc3c68d650f32170c0e0406d870e06e40d3806d1eda2f8c6af8cf31aa2309c2ae857f031a1f3422d87971ace1ed429986c50b4101e668085d915ee2bec4a5807916960b446a88dfb25e2000c7298fc70806159427f90fb17cd15960668565125d43ee60491a305be1be49454565819a083c4928643041648f2168c02b00ee06343c687950f321d840e082d30b862f9c1e68d6507e6356203ccd01034e33cc1038be7211a0fcc039cfc725fe356202acd6300aa0b441f684ff00e607c485594a880e752b45a58d011ac6072466a82030d961e343cc856500e601e404d8be70006010496887c487db4b943e78ebf0c5e524c6b289b70c2e2752168c055070e358c0e481df03c633545d88f4d0f2a1e5c3ad87b507a235441688b4b27562f9c87d83cf07d943ee25b838725ca14943e790fb074e3afc02c81bb2926522a168c3870372069c1d48d5f19e6356431e8f5880ab358c4a594af00aa13fc1688203291e430c4d5940b13810b4627f81e317620b445a59495125e034c1f65495a92a0fb66ac8521192901566b194af12960154a568b4b291e0fb2a57c1f11bca52a608b8bb0a91f52b45a58d011ac6072466a82030d96523c3c68d650f321594039807901362f9c02083f3295152b668081ad034e080c67983c1040e2f9a02ac21b0392077c0e181e319aa01545d854ab8426352a168d015022d01567a687970f6a1e543b0802b0ac6252c02a8b4b07a235441698be705a20fb6497806513550b46a4a8d5905a20fcc6af86371ac90b4e03a80cd01290b460db8fcd1a560114108c12b184d01560da81b9034e34ac6af8cf30afe0fb431e863705a635646b282d100aa352c1088be687db267415a859c85a72bdc57d863d0c6e35646b283ed05a60a5c6a554a99ab2529e1e58d50a85750ac5f343eb87d61262a52c4a317993c760988e271e3a4dfaa51cd5917624bfe1e783cd25fd528619a92110f6d527e8e88be6a93b1ad4910549b8bd231426e4c3f31b913ee67dc89a2a93302b44cb53b9a772357aa4bc50124b95256211841b124d4c1625b9304a92718bc6b294918c1e51faa47c1f91ac618dc6af81a91d5928ce204841b1465522e0db81b5035606946af8b4b19aa33cc2ae91d3220a3d623e7d48b0f9d52361078d00a91703145f39489815202c449447cf92c2247c06287cea90f257c1af8962a90b259c4b4859b12bd520e83d8c26a47b48f419b51318222128c898548193a218344dc547f93aa18444de547d86be26c2a3dc1cd176151e60498934a8ef24940558996a8eb25e4496809f28e7024c5d85471933e19bc4cc42f38bfe0bcc6b1546f8bfe1cd46b1494b929611146ac52ff9ac64bc46a84b7d89fa4d4a526c60f12691cd639a897b0bd2274a39ac5e30bce0d8a179c2f30e6a2932500d2ff13990bce2f485e314010a165b18b7508b62df2141c28505060bca9f5c40927d551b60e4822ea8d73f1c07c8e529caf1bac72b4a69864229a48b254698bfa172c86654678bd22f1a993c451264d423e1ba908ea2e3183c30b8a208207040c8b847db88121f6aa32ced710d947de30b840b015a47daa31c23128c31ab49974be58d5a2f92a2fc0c1017649bc54d46d588521b520cec19d053d4f369e688ec9db70aac76d47fb86261feaa2ac66328a31ab49cac2ab1ba91186250866f08c14e460b388eca6271ab41559450a57f4c4c3674dd3a8aa1e1a6ded391062e3982631c4b11b792c9e19a8dd3257d2c365938b0c98af13f462b431f863e318a1f6c4e307d93bde9528ef6965703a459551f18dfe4e5285cc0272171) (ReplayFast.packedGroup 6 0x427a1f6c57127950f7e2fb93be8797076c5d8439987322cc21d7c1c9038d0e8e67e91ad17510e665b980cd17a1013e1c384488047013c01140d396622dcc0698c8c86cb442c3178e1d20560d921c0c02f24b50d962c583fa86ab01e470742d388523692168c2d105a50bce342945c85a7353c1ca8b4485a30e3c1c88b48842311443d1420f86be22a2105c0651361078e4ca899f133230744cb41c1a8e226820c6c54127fd028e5168a0b21d2289203cc515285d01d60888c0480e7122c27287388047008c033406d95e62bb422d8a9480ab0e1c1b7404b819602fa018c65328b637249fc858920cd00be2e9802983c64042013c027035a00c40138029176233540178d5900da01cc02581cd1a0247445f380cf079a35442b9826d1aca36d41ef82f31251012e039802f1ab201b4018802700522ec402a804b079a0df421083ed083e3544490836512f60384136881c80e700bc6ac8cd50062009c0148bb1005601d402a81c9100a1d7c3c883cd1aa20eb46af855d198101b6018802700520e045d8402f99aa00c401380291762015428b84030cae03dc2218447074600bc2ff806d125e24840e68d0123a22afc2b88f2712560d04408883d241618149ab406d8062009c0148bb1012600bc01380550a2e00c432b8443074603dc22384030bb225ec03686050c863194420406d8bfe359403684012766135c27480a30bf901b68e887031a0100be01380550a2e00c40f28d010c321c0c6b2402983f200a2013c031004e15d40f9826d1aca00bc5d880731ab24a9403c82d11aa242ac25981af03460ee4679837f041201b42e68d0080e700c4013857503e6195c93c85fd0b9205dc2e1807282ef42ac7758fbc80e700c432b80270aea07cc13680550a2e05dc93c81af1aca42842428fab00e60634526892e831b00c4013802f28e501ce01380310aea07cc1368d6512f6183c4c0402f8aea07cc136914b007e340480981a319e22f9a013c03100aa009c6ac802f176206346af80730eb2083a0c6cb4b004e35640178bb101a600c403a8cd5072a0f3408b8d510ae6167a039c6550ad206a455f856d19e634041048d65043a3a5a017c027006207e404f80dd17ce00bc03983b5008215cc050826d00fe17aa039cbe71ab200c402a86551d2e35946da83df083e26da017c03103f2027c0138d5916960154039841f045626aa013cb4b19aa009c018865702022ec40bb83870eb235442b3818d039207342cf83db1a0215c42b491d11ace357c5f393ab0eae1e3c9e4802f04763aec6cb8c2682ef00c432b80550a2e170c2244117804e454c85c410181e207e404f40799bca083a036c57502fe4a24300404b880e25d2018cd6300622ec403680311762358c025807919aa305c08b407980aa012c0188bb11ac601e428b83af1abe100c22186350ca635942be85bf03b605dc2ab805f1e9a44341e8878d0f2e12946a887510f6a147c01d8fdf102a16744078d671ed219941cc83551005012e2e1804b00622ec45a58d6302020e1c0e08be707a235441d38d5f0aae033401193ab0eae068c3ae8cf305a6179c87c41c180aa145c5958d650096068c64a8cf3181252aa080c0311762358c02a851704221122025c0311762358c02a804b0422170c080404b80622ec46b18761022d00c66b18055009603c406e80eb1ab22f9c018914b1a02081c0d18cf28063335401881c9039e340403f81c10141012e6b18055013e078ca56809f03e2078c68081c90a2e2d2c0188d5900962f9c1058c95266e05d2025c09f039207c466a86cb0f2e1ed42b181e31a02177c5958d511aca012c104844919e60e1c0d483cb1abd1e568d8919e8bd752346b243af8cb20ebc221456d884217aa1e5c63723c5012e31a86590ca6357c6b2839323c500c666a83cb1aa2100c5a580270d961e543cb875b0f6a1084025856d0aee357c6b383950c7a00c4a458d2a809701045a5908b06e60e1c2598067009601340278be719e606a472e87c4900b108404a475999aa2ec45a580230ae60e1c2cf875901a635640c683a70aba357a2cfccd5169607240e6826d1a0235942e691d1157e20c45f386351abe15742be93ab20fe167a3accbb100ea335401180950ebe1e443ac90b91abe06a484e8cf28f9f3d648828f4c8ec333540ed8b4b00460e1c02a8517079e35641d38d5f21721e543b082d317ce2cac6b2863722191e660ef902a8e0708240d38cf28c332cac0d3942a85a30f346ac418d80aa145c0c68d5f21721e543b082d317ce2cac8e88c951aca340460482d0831b195c03a80550a2e15a455f8d01031a02543af879123a5063606580cd088e2f9c1f981a9031917ae20f894e888703dc22442118c6a015428b83cf1ab219643298d6504220f741158442842316fc6af857d0aae2d2c02a8af515f20f446a88de519aa076c36585eb221a1e343cb918b094a0e3440287b5101e18642ce86ab0ed901d603b8075293e3402080c517089201b2039c3950722357c0808d5080ab0154115821100aa03c46ac80eb01ba01cc57b8afb1392106c20489a9136a407c26b84e907861c0c0fc8831037e0ed2381c0731ac61c9450042f381e63252108c0550b8601541158073176235641e78d63079a35442b9821100aa272420489b5043a09b4a3442119762015410882f307030f3c1e68d631c763542179c0f71ab1)) (q (ReplayFast.packedGroup 6 0xb943c6828300a21c0e38280f90ea11b2e07782e505fe11863ac89a085070d8417282ff0d9503be1b087031f8e394c25884ff050609e40b38169124a0ad466682ff05fa1fd40778921174a17a40e68d4508c233ea381c2f70e05088e26493c30d56088c4d3939713651c0e172836110361c1436584c905fa1c0c4d189810eba271a381cf1f0e051b2e365892490370bdc3fac36105fe26844ed8cf112651c464d789bb1e62274a230d21d10350d861b08461069a394a386cc0f20de32ca230c94b09fa11841b082e501ce2764375870d131e19e483887f510c61c442f4884492970d8423082fb13ad1c3617b836088c30d8417d836101ce118438686a113b619bc3f1c11d261630da386c36101960c0c4ed809f130219bc3f1446186c2039c355836105ca13e423082f711661bac3378bd088c313e4355836105ca1c34459866f08c2455c0b4811112b522ce81e89908e1b13e419680cb05ca0c0c04f88b30dd619bc38688650f862dc43f1800118991f8e04987e29167032c04f896b06c605a4049877d213220562ff8735178d1df63be89ae8ff30ddc70b47579342266427c87f30ead1f8e2f48bcb178e302c70947d981564db23bfc7350fb11df6032835f163e40545dc45e79f6a38341ae810b0ff24ac21b0c361133e0d8417285e70efa1d844d1477d86c2268c06582fd013e0d844b885e70e0a0b942f4809316fa2f1c42e88650bfe39cc3f187c3206e12f43028997086650747e387571331179e1b080cb0efa26844c18301056625c404f85e68efb0d8417f89a086c30d843bf86350ef91dfe1b082e50efe368415a894a8eff0d8431a80cb102a0ad445983010efd22ce34c89da902b032c17f82fd0e6a027c1b187d98bfe4b2a1b0c361033e27444dc84331f8e270c3ec89d708663f1c4e187d901960b945d382fd013e25f445994430bd210745e389ad0c9a50723ecc2ff1ebe263c7d389ac8eff027c1b185e781264f821b0c2e51aa218d41b080cb18ae0c0404f870506c60bfc2808d51082e18d41ee850f05ca0ad419d87b70f76316c3ec88150bce024c76a8451178e050438c877e98af35441728da51b22276462b89d69b230ad44a58d909b4b35446d0c6350196365e17e822e9b23242c4ed4d5185ca067c78289d89167032c04f8bc117d2024c4be8981044625fa457ce2d26f511de6a8899912c626244e388af116611da6a8c4fb0cde2e144c9822313051e364ae878d12d9353e4b489b91a9b0aa49ed4b27856a1ab459347519f8e0b9417e875113323c7c4e347519a9a1d444d14d4d9e3e1d744c04d438d6a3aa480d4b698d7612e4567827b0dc90e6e03284ad056a0e6a597cb691d1a2cba67ec2791c491fe63fc812c97df26749c189d48f47128c225899d136e26ac3d189d4908b0be44be46c786ee104428484af01562da459788450d8e2fba3bec2e506c30d844ec439b88520cec3be859b07361eea4a9c5950cb51f664d889d9126a26f44ea8953056a3cac3ec4ba7974e270a678c6ab05ca13244dd82ab062639848104cc1931248ec4b14c659c9e39c2613c30106c530864c889db055e013260bcc5712c128962118a24980b313c4b64be9a86625da5e8d3410e192ebe72b87db12552e9e5d389d697530a9c4ad4ba7931e395c4ec4b73854e264a477c8ef0d42047461046a7931e275c08886a68b4b16943574b4992ba268c26485e316fa1bac4cb8fb927d621725a2ce2d02992cc6155870505fa1cd41728b3109fa0c447574b3185ca13f462889630d5a0b9425791610cc638340858f5695e70ad425786ad06222bca57dc6ad053d2be608e898d208e270257bc98f12d213f42f18af586220a8c757494b86761ee472c84232432485c4a58ffe95e71de4593810b0cc619bc70689c095db4bec716934c91870bf44c048bf918622fc4c6847712cd289672c894b144928d62648c4f132626f4a3f85e308120a8c411c30f104528ce5198aed146a25b4172878989fa0c5433e84d10f112bb6519870509922bb42f182a905fa17fca3f862f0576350a576ca351467275438282e51ce221ac72c8b7d05fa1cd2505c9810bfe027c9fe48258bc6108c5198e591416209490b89c708b6494a51ac2e5189d28ce3dc9182944b1abc90b89930cf2271a505ce5912961abc2118934929f248c6d089349297178c72c8ec9104b1f7472c93148d670b348944477863211da357c5e316f911de78e84c320610d8671589d0809b0c6446988cf244238bc19a84770d5e1acc26184cf09a204e409d87b70f721eec7318ddf26d648443ee8eb3029a26ec3028607026a029402680251b6e1d341b089ae903b20ec32348159d66264c4e381110fa920161ba84b707651d86355876113051d464d086eb0ea2217499e895c8f8b48ac8a847a386ee142c35a905f1ce11e3e37586ab24723b8a3c6c22312c51d86338890509fa44ea3aec2b50cde0cec3dc8e5924811d6615a89db259225aa3abcb7113291d4627d92b28e0712bc4cb94710c2e0ab477e46cb926a24cc111892a8ccb276430b89b88cc326c44d689af0446269a2efc1c921350b4616885de8c33204c4ab45eb946a28ec2028a428bbf354c5a383931a99170e7b586611b5116fe20f8a328b3f0d641ad941e8acf17342b3459d87de175a2b3c6f92221158e37c92468a832d945d3845b175d110e1fc8d910706) (q (ReplayFast.packedGroup 6 0x257c4b080650eed11e627e86eb0a160b9420580ab08f21f0c26587e3095a2cbc1bb86a920511f8e17c89728f87024c2f484fd0dd6102c7be84788f1b178c4a74763809a03243b180c78efe390417c8b79018d1dfe1a6804c8ec70134064909906962cb20afc15f009a05a40648e5301ce1d8c3bf891709922ffc4d889bd13aa51fc429477f819201340af876302d2394c07384b9126a1dfc4ea85e30f1a4c144d8820b0f86264c98582a520911f0e064804d02be05a472980e728fa24d425c940d05720c0c3b0809f130217fc0498bb68f1b0324026815f0ec612e449a877f13aa178c0b48e5301ce128ca078403137a0efc3c68993261619e47fe80930f470be44c0478d819201340af8763097224d43bf89d50bc650340b4830314151dfe0b48e5301ce310484c89bd1362082c3bbc0ad140d1d8e25c940d13b5057e0af804d0192503c074911a897b400425e415f809a0be40af8777009a03240b48e5301ce12e4a06809f0bfe1cd43b18ec506be2f546bb477d8a16112c43b89af1376128c03286b51409057e02680c902d212e46e684db281e0c8c15e815e8eef0d840268169019212e4a06940f05ca42642168777124624cc4948baf125d1dde02682f9009a03240b49099070e12e4a06809f0efe31323b1c9af124e134c4b94761a1ae3b1c36f436185ee01360648361009a1c4672080f923b516960888c2a809b0d84172804d1346276c27e85a513aa178c3888a3513262bd44b647118b4a03241b0804d13b628cc4d145a584560d82026c04d06c20b944d0822b133a16945a446cb8bfe031e39a8cae809b0b9406483610e2201343658561270625ac4c889c5220e11dc331891d135d013617e80c70e6a0b94388804d09fa3192026c9d312d60aa402640c785ca4e0c06484b906c21c442b083170552088c43b89af018e2f5419582bb1a59031e25c86b50ac22714251896b1eaa135c9c08493018e26ec072924a8d971b2c45f878918091c46064836105ca4f0c0b38bff1ca6132438884c9189e1e8c4e0475d937626bc4e988770c1a11823acc10b08de4c2a381c10b08de41ea299cb0316160f4453d436186c214cc180822e8d6702ac9a2876301ab024c06a453381920d84720816d1ebe1acc49380c923b610cc49482ff0b52248c49581110a66117a359c0c906c239040b691db08663d7c28087050a1e0bfc18085a90282047404f8363012629ec5b386b30cae1c0c0d68de503562c7c0959208850713f41414757883a102c4d24477895a11da3a8cb4d202a35a2381c093171a2e6c32b940889a7024ca33436185ca0d8449a89a313b6134c4c982af0ea21c0c4ea4751944a5002381c65909a70d844d1893513b60b94269882513a9134e1b089a3126a276c15484d31362107477687770fba396486488c289a7088c0644361819212e428782e506c224944d084d31306395c4cc8fc71ca613fc0b681410e06267440c85e30fb6265c2168995161a2daa381c2e51342260c72b89991f8e24942858439086626545868997095a019452a83771a85134e1b080c91342249426982fd013e1dfc4b844d3924a0b941118995083a0bf437584fd124a027c4b880930bd229e47be8bc126a610cc42e84d3132d1b2e4e98c2112d50d8617283611c562fbc4e9436186c2196610f830a86c3032417e809f05ca0d843818093102a0bf404f82e506c21c0c11186cb1f8e09e434a86590dbd1b2e365938313891c0e9c1897e8d97024c9c1877c86c34e0c499422385762cb2077c41b1b0103261728361019203bc111446186ee2142111c93113b21184111447789f204441af8f9f1799118628093c1131e11847e38e53087e10d40b3948112d211dca0a899e88ef0abc18c94a088c326b44c789c3023a04441af8c2b21ae4bc4835422393ae13f44c789d90446245ca0a89ad13860a0e1af849f0cf21fcc22e422393ae13f44c789d91196231c4cf8ba71e3a394c0b3896881df03bc17d80ef01920d841728223282a24d44919437126613f43558e2710be2412111c46101de03241b082e501ce1a8411182830d96276a141c91701ce1aac14188b288c30d8406480ef02d2394c073822302d2446c761848701d214b2111c2e5126a248c72b893281df03241b082e501de088c2308501278251ac23b89932282271a23bc6ab08ee260c81e899888ef1aac15a922112b6257c78d896288c30b941b080c901de088c23084771f8e12c427f8403086a10fc21d87031346264c4ea89b116e645f4979470385ca1d8445f8789182d1b2e50987e28447247c49a892512460c6435582b1243d03be064836105ca03bc9e181671ca61ab41118993138e2dcc78d89b084474f0c0b38e530e061b2c11194710ead088e0b38e5304451c0e0b38f5d090e02cc280852b1ca6050437c8e7d24fa399c2e5871e8d9726444d089af13b62714158920681df24d4492892301de24cc27e84af0f1d03be4928923056224d435582e5095e40f449580ef1b7a24ba077c4b10df237741728f5f1f46198c95f40c985ee03bc4ec80c912d20bfc17e899f0632275c375897d05ca1f12064c0ef13b20d84498899f05ca4f0c0b384c9135a26e420286cb189e03244e846cb85fe275a077c2f701dd0a0e19689990cde128427e8e2710ba219473987c308ba4ab4a4340ef8d9603bc1418e530e0605b2141c6cb01de) (ReplayFast.packedGroup 6 0x3f1402f8595244e42b44ca426f933e275c57b89d082bf25744b5896912ce0a8c85884230bc6057a132c983131a256c3c4899084430354026809701de1bfc172932504420994a44814f863643dc6ef87b726f6267c4cb86bb029d09960269325012e03bc37f82e512ba25a44b082a32162102c18780ad0c0a1fb47ec42218dfe263c4ad89870d7652240a7c3bf24c103be9ef8ebf1b3a263c4eb84ff1852270a06ac0c901aa03bc382830706c503be04b804d01aa3a1436280c905f20c944b783630ce20a9c07785ff0e6a363c6a286a10696394a077c959264a52240628bea81ab032404b804d021e03bc499892512460aac3629311061e035448f410f8e0a309a077c04d012e0b94077810f029e26744c189a1054e1ab427e86710bc6240c8b08c51132e12ac4cc92e31329053e96782ab12d6259c7df895a821f1b144768ebf057e13fc29086a115f2108c08782ab1a7d043e36282bf13060ab483d88ee81df025c32c40d586523e12064c04d01aa03240e4875316f21cd48ef40d5839208bc064c0c9009a4c9406a8e450ea6496c49889b913ae181420580ad0979035602680c9264a03040e480970616140475f862908060354077810f029e267c44e8688829f0c54359410fa64a030443a8689126103be99280c1137222ac34440d5a64a0304443868912d1032602680c91c86121492d834d0ca614b2064c04d01924c940e48097061624944cb85011ebe1d5c1df86ad015a3afc4ca901712ba12ac1bb831b029d032602693250392025c172832d061614047af8ebf055618a420180c9123e4f6c49440c98192257c4b08377077e0c3c05687ed07c5032618a948901a9031e45790f6812f0bfc04b40b986be13e4230409785fa025c05c80c9009a031c7eb84b915461cd415d8f43050e03dc59b40c785ee031c04b80b9019203640288f8d13a103664d0938f13ad032617b80970192043c05cc0b905fa0bdc11740c9809a37345b48fd709b2193c85840b9809a4c9404b80c7028e52247ee409785fe013404b8b69097203645518cfd0d7608840b582e505fa506c9c38735061a181405c899d133216e45ea899508360d7c07c8d728173165425c85b917aa02e433b8336817327044d5835f05520aec69940978442155406c82fd0e6a17fc026822102d6031c0a382e50192025c21a80b904de09ec3c489d0817326bc07789d2812f143c25b93c1087639e426a84d7017249246dc941d06fa037c04b86251caa002400383690252450a064c2fd018e0b9413280c9133e26641568c508193051c0648d4e84f71e24579422185ee0882137c99d132a267c83a89988443365c06cc04d01b205ac08785b516d1043e06381470ac2032c02693250c6a031c0a382e505fa099427e810f04de03244cb899928e20882087c0c7028e0b9417e8265021e09be6a7899e821f03244cb899928e220b425182ad06361e0c3c28e4b0b46201c75987ab021e1174368901915f6156c87c40c9862a03244bb866f164d032618a922b019109964eb89bb13420aac9ed40d9818e051c17b816c8193454426892ba818f0bfc0638e53009a032435d8dcd16d23f5c26c87390c0a193c06c916b086a09944b1896b12ce257c42989608193031c729804d04de03248b588ed12c625ac4b4896720ea257a13ccc9f07a232ba137c0c71ca60134992909904ca258c4b5896912c2257ca4384f9094219bc1df840516e243842f08c1d0fe21fdc2ca86050fca1f5c3f0930725620f4c06685d9123e10fc32d426591da0132110c6ad0d85031e17f822102ce221c444816b009a25ac13284b916d2031c4b385e312ba12e40268aa3055206dc6a242658442059c4b5816b12ba25a4598822102d6059c4ae82b50ac2258c17e896b05ca526c4ac422185fe03620afc60510450356198876901a9036602686ff05fa027c0648b6927be42c406c896b12b2134c48f40c985fa027c02682f70192057c492897112ba267c04993ad1d7e0ab48f884ff04ca09bca388ba282bf0bf404f80c905ca057c4ac891f12d217a404982ab18a22e9413c896282bf0bf404f804d275a3afc9d491f109fe0994137815f126225f42f4809305522e8432685fe82bf0aac5d28d490cde2fa2064c2fd009a0bdc4eb893312d625fc4d093ad01260aac8f882651749031e7bd8e3d04f60994751404d818e057c064804d13b613f43bf8fd71ca6100c0738361132619e43b189b128fa36c43fb87e1044224d49c0843513aa3e244de4221809a03243bf8e5301ce031c0af89db06c2264c33c8763136236c43fb87e128fa3f5c201942d0f45057e17d804c818f1d8c064804d05ca031c23c815f1fae394c72080e70eee088414180c9009a1d8c063847902be0b947eb8e410eee394c073835f05720c0c3b085ff0e6a35da110cdcd09e2394c7eb84031c8224cc21a875d04421cd23bbc403124e26bc4d584350dd61abc62a89a485071ddc21a8283131a40d44c347778506248a0afc479018e057c02682fb02d624cc48f892f06c213f43c644798192013406388e30efe394c72080e712660bdc8748922818f11e406480c7009911e602680c90efe394c07380cb0ec612e487e87770efa11e44d2806506be3e444c382b906061d8404f897501262dd23bec0c9009a1d8c3bf8e5301ce43f4720877c8eef0324026815f0ec61dfc72980e721fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b0c8fa8a7c9187074467d48bf84b232ca459c66f0cf2263a457c08522161754277476784e61d9a432cfbd16650c0e3758302838705140e192b490bf463c4b3456d886232f2169c2d30ada253420d895690bb02a4056896090ab140c68e48519bae3a1a422cf6b22ed20d68cd90f685a71084169482ba066134478b482190420532169c2d3083a28ea412c31d23ed208e33c81111541020648984c30101206e2f19053233d16ae2d59358902b4d1c37247fd96262c0c22d8a9c8fef0d641ab83b08feb01a493447f3855a43aa3f6c60f26851f8e37f8df305bd1f862f78da91d624dc23ebc11d0e191f0e1fd83fd070638723dec4a111cd1e9e4c8898f284a264a3d1cefb20b91e362f189da8f132f1c3838bca8eff46c4806477d93b63f6c4b54777883e27423b7c4a70d9e215474c91948ed3375c54d476784e23794238430389520c0a3b1c68f221e0ae40d78292871706140bf838a8ec32f8c149475d885e2f023abc5430a9218ac952473f815a1cfa3a4c5f5044a4e2a39ec18502fe0a3238fc76f18f51c566448c7b052a3172371c327185e1cf43118dad23d647c497a8be08da3178c50746b38cc6140c7b3429183260a42353c2bb05251a268598f450dbd1a16379918c850f1084143467d978a2e943648bca8cf74fc4695467788161aca32ec04d1abd19660878e048c9f4a3c5804641809a34aa100c10f040102e620280b88bd70ab457d45bf8b7e17aa169c0cb05a518b608791228c53013492a45e1821e3f522d8c10f223d155602688dc8523043c148428f821e0a3a149c10f05250a36087828c8517043c145430b821e0c2a25ec10f1c2100f6087803c88f301349ce4189821e0622230c22912e104c6174813088bf043c89f43e3821e4aba1c5c10f1e79021e28a8086867b13d47f742ff92320e2a17ec0ad0f4d0b1638087130dc5043e17f810e8443181499a410f809a043c16289cc821f0884162810f13b5088611082e517250bde8c090191b3e1972110c221058b0bdc026810f058a273a17bc2f70dd60b1402682e527ae266a162c33d021e0b1417b89a2858b0b1417cc2e5287d0b1627b82e505fa0bdc4b885e926a60c7442e89f710c9076e5cd81db197d0a0e24e8f7082bf05c464c410f858a043c02689cc821f057c162810f0506013417293df27b225943118d4d13690a0e141810f058a013417289c90f122592141c10f058a0a0c0af86bb065a013417289c90bca0ca4750860505520c3c91a83330cc61ef441e91ef05f10f1e15d86930b610d8619b883509a219f2162c10f058a0b941b0934b12d50d86087833d89524c7c40b87c106790d2e18a8608867b0b948c14331830a060c8f843078306444c1dd430389ee396a162d3df02bd043e17b810f05ee268425482fd12e2057c17282c50cc61a14349889d263e203472c870b0bca2674a2e93d8858b0bf44b8815f20fa12a427b82e5263e202c4068ddf1cb20b144ce85e50e1e1344772895c858b12a498f8811107a41f435d804d06523a8430282c505f30aec37184871b4e401c0728174858b16544ce85e50c810a0e02682fd12f1078e99188170f821d220afc15f13ae0bdc0af81e3279a0134077896a83c7078c141815f12664b3c4b5428789ea024c639428382be088617b89a082bf08840af82f704f70134172899f13964d2c4b4426f9b3637046cd8421101a1f748644265809a05c20afc15f04434f340f1c2f7009a4f120afc2f702be0134172817100a6259499182b51e59057e0af82f7009a03bc9e6895c82bf057c17b804d02ea2494991880b1bbe43dc476895c82bf0bdc087c04d133503be0a3942081ab008465740c9a7be05b204bc40b097902063398b84809b025c02686ff019202040b5941501aa1404183822d0ffa390433d8b350e3e399c3168535229903560648081282a05ac04b804d0dfe035425c86bb11c6506c8588fd7067a10d47fb8f430dca1a9471f91fe81ab505435080e7122e04749b980d5208e0a9435340d5931e26444c2866f0d5a41d4361898d264a261a040c0c9012e013437f80d50a024f0407790b123b6181421a808113061c0c4ca899708be311c4cc40818192035428093c101de459c04b804d0dfe42c430291db086a02046238403021e057c154941b061a1aec25c91bf05ca0c0484d83310e3e1edc3318ddf10561ecc05889b282bf257c4b083c912c5043e4c28987131213e4256835f218202e43f385d90b4641cc38f40ef809a020406480d50a024f046038097057e03bc4cf8983055a26744ca946b0b36047483d8c1e81df025c06480d50a024f04040804d180e4e4415f80ef021e0b94154815f28d6078c4e184771359078e188891125ad057e4c7898d130a1ab4257859b226503be4b48ba9290a3502040c04d264a035406485011dbe3d542428eef012e1bfc23f850f1f5639a430f8605087e476c2b089f92782043c18082c505824dcc73e83c7000a005c04087150e3e198c8a481e305522e0a06ac0c9012e087418540c9809a032406a80ef05f2053e722897c81df032408780d5012e013417280ef029e24cc49889251246247ca0d82c102be1e24497415f923e249418884b910ea21e479a86630b5a20ac495414f809a025c06a80ef0dfe0b94110826502be09bca0d830d018e26844ce8423015242c430290f7029e1e1c3b3883d1d9e) (ReplayFast.packedGroup 6 0x44521b1c4a71c624c8a193d3bd18950ace1598671107d0bce24e84f31eee205c3e083131d210b164198338845f1274279881a829f0ff41ff83c309260e0c0a7411394b20532053d07d27b20f1c1794001800225c418780a70003089c00040a792e2029c4bc8363022625f435882c5045e260415a9424845f00049c8822f12b10b164bd80a712f20d8c089897d0d6219bc162897512e200049808c4d02ce256415a8aec82270b144ba80a712f20d8c382804d12e20004089843b087e25cc4bd85ff0e6a0c9c4c086bb1ac60ba44b793871f4a18141cd432786c61f6c306839a8227044c30280a712f20b144ba900b09b242c42b2411392e2029c4bc82c512ea0efc0898363009a00041938bff201625646b78d591b06136426d82e912de2bac0588bf520b640ac1f14327814e25e408983630e0a0c9a1cdc85312ed0b1608980a712f20d8c3828001086a0b14193c5ff0e6a3602162c0a712f24c94000843509924af4089c0a712f20d8c4b8840302262564162897d064e2604375839b12ea104c4bd900b0ac2135c26c84db12ee112c2518e8f12de0f8c94e837521b9104e1cd8975058a25f420d8001200625ca1cdc0a712f20b144be83271302044c2f08958864f25c4089895908060d8c7e38977055243a44b7832715da25d2193c4b90dfe42c435d8891111a189c312814f9d16053a162c971014e1cb44bc422f86c61ac49d089810cde4c944ba91892699044e0008167099231342028974814f0b144c08971014e08bc4be811312fe12a489e42c592e2029c117897d0dfe0b144ba90a7083e25ea162c6ff022625fc448888d081a104c4b9897b097616cc8588f83216e187c30d85ad05423a2c4bb8b091d01044e448888d083e25ec08989772586367a117c971045e50a44c0422f8a2e08bc9e98958845f4c344b8414f85760b12091c6630e0e3f82053c97100af12a4961851e800324840a78979082a25cc21384c113020c74193896f000211844b8400189822604490814f12f210544b984270d6a129418e805712ee13cc09184d1014e25641968001045d015e1cd897b0982260418e86b51242053c4bc841512e6109c252805712fa224444686b902461bac30946b9873625ec0a7897900ae25f4448888d09ee184e089897e873713044c08921029e25e420a8973094a4c72193c4c11302053c4bc841512e612944908327263a25ea193c05712fa0c9c4b882b90982260418e86b51242053c4bc841512e6109c252839b1c4625dc27981230dd641e44bf44c1924210544b9805712fa39143e3897088c30a8c9114415882a25c4193d423064d105602b897d20ca0e6e02b897d0d76260418e86a9029e25e44908891111e222c446839b12e6129421393691dc24c74405880d12fe25ec73987dd0e661cbc309861509821334377811312ee14741af83d30abe1d2a1cdc05712fa1aec4c0831d0d7a1ae4354841511222234193880b1ce642bc3998fa112fe18144bd8f630b6610bc32d4327829e25e46cd892080af053c4bc84a71242015c58b895880af0e6c0a7805716de053c4bc8327130250a44b84327829e25e41cd805712ee367c40b87c10e820c9a1cdc39b13021184476895888c30e6c4c0892106364b3c8dd89708737053c4bc839b231e25621cdc14f12f20c74a148971045f0c8c64c414f845e24840a7897d0736000462686b106c641d4848414f829e2604117897106c61c1420a892108c205a400089591f8e100c219897b0e6a397a230c41509720d8c3828c410d95053e1178971029e1054992897b045e0d8c490839b0d62000483a8c4c845f0d8c117895908c226049ef897d0d621284337931288c333841b1422f86c62484054822f20ae2602117c32d082a4c94117441592ea1b544c0873f12f2105449080ad0552118220ac92112f21054254851f1016377c87b895911da0c9e4b883270002015ca0d897c8e7f1b544c08975124202b439f80c50fa625c45eb80010736053a3e9c32d02da2f5a39fce8512e20c3c39693df12f91cb61b184af0d6219bca2846d592ea248405686170fa625e436a89590e7e1ad43968c4d02d233444b847d3882a12a49d28fb28e7f130437583630e7e25e236ac61726ce25e42f0c0fd0dd60d8a230c921082a245c7b0405792f21b544908175021e08ec19686ad055a13d4210890f2272015c08584610bc234ac2ff93f312fd1b564bc84a7124225bc6cd880f100e3acc5909137233a432c085897f0fa625ca358c9770d6225c41cd941512411ac64bb84b10bcf13fca27444da5ba410c43686631d664ae4706439b89fe0d8c228839b0bce25c42268973056a1ac41b18705009a3bd42ff87351a8a06dc0da922725b51ac691b8980889b179c1cd844d1899179e1cd8c4d123a1ac21cdc91d0fda0e6c7428958873725c425884ff06c60ad42f3859b08520e6c70c86d50e0e20722f3c971056a01943f684ab123a511c4f0932513be44242f347ed930224743f6894f13c2247425884ff06c6149421982fd13bd253e1b18dd112e2253615a92369297519473847ed930210a42cd87ed06c5247648e84b109fe3d444c0491da59e25c4192925b0962032c27f8525028e3c1c88e49178f6e1efc3f28e9923b1244e9ea891319ca074c65f49138396076468b49058a06484a477c183225d0c864d1832112b9239e8fd8ac291bb)) (q (ReplayFast.packedGroup 6 0x43c347872107da4fd44e0807113922754179899c80e3002c39083ed0a0212e42c2401d92ce00667ed89d480270ab417b400b802601c42818019001601c404e88bd0ea623648c785508017002c00980710a0600667658888801722841ad807100260304288800b0de6491c09b88f70aa1002e0a3800b0ed2002c2a8814700a2293c0b8400b8026154406092e7001608b4077835901820d6c005812f28be2222005c105003a043c03880990016006404d80c100264b9c29d820f0002066448c82fb02e62dea107c01d060201c2082c01d00e2004c060851106b60b2c2b1401d8032152400e81c7002601c428193d0803b087c00e80010016006404d82290182004c9738551030e06ac0ba88a1056a48ba038c20f020a21e403886350aa2067c450420f91aa083c038926f014a5124302835901820d6c097945f0aa2236444490370632403a107c105114101c629d820f04ea15242fc88c511aa178c0384275802615b406040718aa201c42a1853b0b7627f46c3420f820a004c0388357041e01342588a831f6a2f4c13a88791142154415a92cf118a48c44448be111b1083e29d85490bf204141ab800b0032026c0ba92d4820b041410d85490a7618048d088bd00260d5c02690850829041646a8551094e086c00983570a920d6429d91a10c020414462919f101e201c8f08899021e10547ad859513fa06b49b041058aa20304107842f086e22a48ce8878813b43d400940998026140c060851106ae002c1ad8453021e1c6478a810508e5007629d826d0505004e009854d00e214ec04c869d0a861464466801d0b7627f46c5401d813a14ec060835725a206e489040138782030404e8433254a1814992837b00e2002c00e80190026233445488d90f4a40dc7268b708783030404e8433254a167c1ab853b25a244841e086491971027604e84128b5b0c5c7f645658f2a40322a8c0711199146604c80710016007400c801311aa233433787a48507195c952409d917a086c000837b050602742f288c4813b027410d85490a76026414185fb01820d6c1ac91a70a310276141821b0a9214ec04c85fb0032002c04e837b11d2146610d80010a9a01c429d80990d3a152400c8bc71b1e173c0878d6303a2071c68b428386f6153429d85510506517492d428381ce0a0c46c437b81322352107c3571971026604c820f06f601c446c88cd1112463c45e409986f60264527820f0ed10266280820f06f601c404c88d9119a219c444420f8a32086c00c854905f61be410745198a323b4445e451986f6002c00e8019002623643d28071119a2284230d3771b3d104e00e8013001600643d2841311790dee1bd88bd003a004c00580190f4a1d4c209c8a11b3e205c3e080710e8223321bdc0c1264a01c414084790cc6002c00e80190026231446687a5260222a2140c50125c9083e0e38113864636fa04cc0c108660a0447c407186f639141078113117a01c43828099118a3ea420f8341102220f41bd86bb1f561814905821d843a00021bdc0990eae026403880e91535083e29d80990a9217e408988bd00e203041ab835b06b2083c1bd88c5234e107c394437b822640fc04c8071018210c407488bd01820d6c1ac84010c0a231445488d50efe1462107c11300e203040b880bb01f2167a089c09900e212e452786bb1421026603880c113f25124937843728be1814052809911c6476c450888911b2235418c86eb02250266038901d115201c44fc88d900e227e4a2f88bd094a3cbc230407180e222f443c820f06f6030421988a9083a42f2038c0991142104c03884c189523882209c8d9041e292c060407180e211647d440718a2e083c1bd8071110a24ac2098111144e21f2038c00b0026007400c87a50016004c107837b00e20d5c260806506be2d42260c20f11520dee0608357150908be088891a841f026443c88c51142083ca1184c0841f083c04c887906f6042c4628565158e2264087801d0026002c00c87a5114208bc0b685ad0a02357439188d90dd233422d6c5ad11a908be46283570a9214ec72088d50bf2178c62c8cac841f026443c837b021623142b28ac711320074009800b00321e9445080c106ae152429d868f11aa08bc04d85f90846178c2d6816d0e523274216820e8b5b4f7c67088d8845f21e41bd88c50216159456388990d1e1304408883d117a231446a8663003a004c00580190f4a1414117900d0dd218146fe88508acb026443c88a106ae116425a8f2308e23ea426086630d2a20342f188991cb2251a260c8bd207e449a1bdc0c10016004c1bd805f00e212ec2dc87f7080610b445e903f09523c3a1bdc09901820d5c005801d0032004c450837b02ea3c8c96887a511520194154904886f703041ab800b003a0064009837b1e464b4408d87a51fc622a21bdc0991142231445e903f09520dec893409986ae152400c853b0436391411481c70eae130479191c30bf211242dc93b5035a0262260c21b0016007429d811b098206643b1853b0436002c26081990572007408d8e4504521da42a485fb035a15940b488eb166d159626081ad035e3914114875706ae4ed2260c2290a92086c00c81c70a7617f404cc21b0016006404c8001082a0d345bd44619f82222220ac5490032071c0c34413925622047fc887e84070c544ad41878406061c000439b8622) (q (ReplayFast.packedGroup 6 0x7248a4472f83924ca22aac55500011cb60e492648e2b072494a43db83920f6a389c1c925251bee0e4902a8ddb07246f1469783924202344c1c913e90a260e482888b2307242c845d5839217522f7c5ef000118060e48d9883e707cc0004199839206620fbc1f7000107be0f7800083f707ec0004301860200020f8c1f1000107d60fa800083f307e400041eb83d600020f3c1e70001077e0ef800083cb079400041c5838a00020f0c1e10001064e0c98000844b0894000421f843e00022ffc1c90bfd17de0e486008143072405045f38bee00021c6c5f300010c2e0e4830a85030c7c04f89c9071a274c4ce89d50502436c2edc19f13a10a064e0898d02223e9c4d582810d1226dc3f4886d015a176a1c6c9d519c20e32344c4a3225511ae27f84b1009a11bc34691c324f61a5c1418721008a1bdc6fd868908d51ac635880008d2f01347a786971f69142e026868d23863d3c7d1431f863e27241c689d50a1624ba361c2eb0f89142e285858599c2274a285c04d0a024f044d5850b21b62632285c4771be227021c6c09f13390c7e4978585013e2724361816713a212bc4ce82b513aa259c28586ab0632410c90a8eb9131a21343ba920f0faa387c2ac810b004a3a0c4e0844b1d4a0c7c3b6838d21f11b0e04f89c913a201442808dcf0d8627a45178a1b09921aac5109171063a24fc39946c393aa259c4d586ab09924e5c4db4585813e27244e9892f13a22754355858522d60144376866f0df613243898a1b0d862882389c2b517be26aa37dc9ed13d20ad45ef46ed9ca627022c2c1670b0a27044ce844d12cd16164ce93a112cd027e4e48585044e274c497821b000217fc04f84d28b0b27542808585131a2b4475589670cc63a9488388071382368c9c289d08b0b23042c289d10a022b4475589670cc6440236ad2c121aa1eca365c2a91e651826173937a818f0c3c06342c5902e18243e082c48d7b102c8fb847b1ff509f613e827f08e1044e37c8112829f174c0ed400b8016053a35cc00b10a91ac600588448d3b002c477468980161f82324c00b0f450c1e00583068b87002c2e144438016110a1aac00b06a9018e005806280f3002c03c46198016510223ec00b08f90f7e00583de8b4f002c2d34613801632da2fec00b249917ee0058eb08beb002c87f45ed80163a222f0c00b0df5173e0058f628a63002c29845bb80164ba2093c00b024d167e0058f348b0b002c9f2456d801617b22b1c00b249d154e00587128aa3002c6f9454d801643922a5c00b1ed515260058e8a8a8b002c71c45438016212a29dc00b1c7914660058efa8923002c6e243bb80160eea1e2c00b1b8d076e0058552803f002c00f41cfa17e4cfc0e781da85671aac37582ed05650e761e2839c8903354c0ee8bba88e7002c3f14453830e071e11281c6882b0bb417389a08827378c0c343cb928628644a243c1991222fc625437b99d207345e54361869a086c107800086b7120424886e086b30d640e5947a86b333540e88b8c86930d2466a8b8d03ba33921a4c3490796358a1a4c1d903ae2f1a1a1c34d06860a941a44357849e321a1a4c34919110d2e61982411a4d0d0e10d810f05f626344fa8b7923bd0cce55b8ab909dd0cc64a883310816254430c4331948610844094283809a3a4a13accfb1a8a07545d24037806e46e208cc021194502760e68ccc803717d40004011813a227408c88950022006c13a9311110d09d617b814704e9006e1988119002213dc00d82e5112a0a0c151888711924d8c9ae839b094a235c3318f8311490cc60c2818323e2004444a935d11ad09d60c1818504ea235a17bc4f7094e1e3a171c4a9055e39fa13ad1f1110d004600888d0841f31bc62581cd16fd006e00888950232461c1868183030a2344174801b11ae47c437f8887041e40c200dc2e9230e0c348ac40118686221c198828305c6225408c801b0012005c00888d704ea0a8c18983330f7e3a646cf82f70f490b8e1a18895023223244438183030a0b8c8f888d685c70ac40c181850df2050495a82e305ca0c3498c434382320d0c17b930d11910d0e08c8895050622c413a849d26c50bde7d8846e8507225408c828305d2060c0c288c105ee221c8f88c4f11ad0bde27b831506c10a0e14188d08573312c63d824d19650a0e15c82830232235c7ed888685730a0c0c181851182225446b8141256a0b94a024283850604640c1818523e24c344434283919204640c1817f0036002400b81850022225462391f102421e9444393bb093a13cc172834a84eb060c0bf8009002e0b9417387490001046645c889502fe0614004801b023201349dd420f8306061409b82e0831f195c0c3409b8136061a0b9c8b51105027604e8349069a06040c28714813b461c0b9818302fe06141a1818f013a094411e8cc4831f05fc0c28cd51a4608fc1a18d2a82e7089c0b98323230d05ce114887b002e004446d80bf0152461c0b98229131a086c000854b030605fc29e88f10bf617945ec4173861a26342a581810a8a06143a988f50c56183c0c741058d6a2092060c5350dd9027610d8001199a34ac0e58cfa8133002c34791a9221e15a410d810f05721a2439e93f501ce176404c84f3093a165420f8df70a350266460810f0d1e1c841f680711d7a275404c89c9021e3f6c4b3821b0646312204cc00b1182) (ReplayFast.packedGroup 6 0x470426d8fc709721324992818307fa36cc1fd86050ba61254249837502c60c34105893512561bac22584a3210d082e2d389c7041626c440486191325169e375873110e61f0443585a3280e30ec17482a10dc2169c33189891b6226123a1c4330b5a402c26b91c11f8e1324992818313b624cc4e283170e860ff46d985d3135e3e9c30c89908e8743f4264893308663f1c0ac8743135e21dc032841d0ea11d0e219900b09ae1d0c37d821e8b5b1d242d6932519c227622d6c749264a1324a2b8935056a0c5c2d6942510da318c4954749899218d44eb819f12650f366b78d6b079a2eca38fc3ff07fa120c87346e38aa20b8235bcb9d04822d9a0a7c583029d1a163428c468d671cac35986ab056a25ac18b942527d2258c72989648d670ad44b5832d12da05c42c28963096213fc4a54609880a35d22c2c3172849112634786a6860701340ba42b18436049c89b899e84cb377c40587870fd6499c23a92f882bf198c093804d05ca057c063858512ca1a34254896b27c64c7a0afc21b12ba087c4ce804d1336057c132866303ee043c0088127195632bc736863d0c6e26646538cb10d061a34348821d28b60ac42a6947717ad0ac602682e51336268c18189a082bf086c2dc85b5043a0ac402681af04ca1b64093815f089231d20afc04d04ca06a40f0821b058231bc841815e8bb71c7c6444585824e013406389651cda258a132c21b04c9049609284f7061e0b8a261c127009a27349ae89ce88c330540934427934626845c8899a8827049c38c81728797454c6ca42b1809a0f2c06382b112c90e6e7ce8eb520a10c161048cb485f3144497e42b3996231bc1048c5c82e705cc66282b31a510bde09382bda5be312a159c26318350ac6158842b084e27b2158c937084a24e214fc1f5021e008401482c70a6e1d5c193812683c71edc3dc8ddf1cb239940a540c785ca4d2c063812705460134172949d139d031e0638127009a078c14f89cb26220c044e6429f818e0c0417292f703c6049c151831113ae13dc19a93630f7e2d142528e99014a26b47ce877724b2497a0f1c10f0dfe031c09382a30622004402682e51c5e130c18081e3139a3abc1cd86630cf226fc25a8a01056238a20f1c2e52695031e172934b03c6031c196830a818f031c0a3832d04c9031e0a3832d018e0cac161812705460c44196810f009a18243db87bb1bbe1ea4759814d294a26fc62382bf1396318410385ea818f0a7c0a38127009a0b944e580c7222e24b214fc04d1f2a273a0f1c6b5024e0a8c970417d8d6e15fc14f4127824e043c026898a824f049c087817d1305049e08781e3024e0acc7228325131e4e343f942b3821e078c0938fdb1325078e17d810f132212a4182810f0dfe078c371834283c708b41a1417d83c6043c0be898f05664f7c4c982f913210ace0f1814702fa043c4c7801105fe0aca0f1c2a9021e049c1728203066a38dc3df417d82fa043c0f1899082fb043c172817d13260c5c6aa417d821e0aac172817d23fa26220bec6ad057a043c15582e50eaa140c4c6817d067626143dd84b31dad0af617282ab024e129c89242b3824e043c15e849d0566086c180898313224f7c710899285670af417b82b3093a043c4c189911c8a0c167b8899285ef043c172832d06163ba45c98992857b043c4c442b3821e0bec4c142b18582167a152c4751e0620da093c10f12b502de09380b7003d0a3e3a48d0485030aa41528982842317ec108424f93362e444d141259726276a089cb9d16ce093c5e540999a0e2ee40e68cd8803b12d440c40198502007404f801901ce13cc4ea8113131a0bec04c89d1055a217c18e828f10160492147c6b50f5239cc14d902304621ba48684113803a027c00c80e713aa08ec08e8111054a13cc35a830513a20af4611401993aa007404f821b0226263400c89670a2a0a3c4e882b313a60c8c0a086f905f6491c39f82de851f00749c282808033007400c809e8227275400e809f02263f6c4b3411382260a0600e809f13a62e444ea4113803a1a6c2818515021e114410d81130ace42ea0c5c4b50d2a0a3c14985b90ecd00764ce89d505020c5c0c5831f0d6a00744e091cd05610076140831f003a274423089d4803b2754140831703160c7c17b801d022a161217bc9d50d6a0a0418b831f05634fa44e9418b85020c7c4c689d50826274417b89d30562129c355818b0f2638cc367833513821be4359441393aa0a0418f898d26ba274c5c982e50826161617989c088271be42818daa85030aa414089d5062e31a419c428193aa27241408585118211ac2ed41c98392104a42ac1c913fd070e0e48df48003070c0004853839222ba428c90500011ae635c80008d3b1a74000484b8392219210dc21b00010a46148800086cb07241b245c38b8600022b3c1c90acd21160e48e9682ef07240bb483f8392512a419d16300011d3e3a7800087bf0f7c00048318392379a412d3b70001206e0e48e089027072484447f7839246aa3f6c1c925a51f8e0e492908fc3072494e47db839231aa3e9c1c920951f160e490848f4b07248f447a3839244423cacc2d00011e3e0e4937c8cff072433f477f839220c232cc1c90cb11db60e4901284db072413641bf839206fa3b4c1c91f791d8e5c380008eaf0724881474ba79e00023a4c1c927591cfe0e4910a8e6b)))) (q (q (ReplayFast.packedGroup 6 0xd8a1c6c991131e0aac2d6898b044226340088127271a453c9bb8d2b1a92264c1758707065235141c685e08b5b169c110898d065a425c5ff8f6513121a841409373132222cc6a445a78b4e088410f898c8b4f248c18781272862024c2d3898b0b5a26441758bb08b5b08844c68f5f13ca26122d3c9232846366a110c221116e262a1f2c6b50ff5088611083e50846248a1f2c4c90812261a110c221130e132449183e5085a261485189e520d2264c186941b131d0f9619682811a7e06dc0da922716aa01944c242218442248c485899307ca24344c843e58dfe049c28087250bb2240a110c61102ce0efc11089910bc6190c41b87e51ce60f9473880a51326131e19490a8844314048b393af131e131c4c241bd922a3a840de82208b4b1a644c9459f89ea4f9a2c2c4330a9f3f1c01a450b881a4ce48e741c78a9e071a23bc4a51e810c862d3832088bb41e49b74453894641421c5c38b0021064632c81f6806700cc0c8414f8306053a000c3010001110e1d7821a87c71cf40084391830a197c0ed432f8de638a49cf859f21621aec79f42f58be6170a111c44300c506362c4818c8433524400c4035806a02cc04c90a302ba269201ac0b3086604c48ed803519c226ba01ac04d013202cc219813121fa032c1968065083a0bd45aa832f006a40547c08cb90c9a1c7a098c131086602cc04c804d0432088c15a84af0d56026421980b3009a0bd445289af134e14048a089850b620c5c2fe847685eb019420e8b55036a34fa111c9d7138626b494c8d3c843304c421980b3013225344e185ad135904c60598099043204c411182fd1359088e382872b00ca0bf44e182f5140d04c610c809901960cb4098816d0166026411189af12be09dc18c86768447102c653929b16da2c04a438c9e8263050409889c3138a12bc15a8222826308643d680b3009a275c4d6850125321be422e813084471aac026850f0a021be439287230cc6375418682df0bae3c6427742198166026485189a48167338405941e3818a102c5fa415d8d6a0aa490040b3a13210e47af8099016626ec205815d03c60c5c6b741e382b241145fa415d9376032c3ec896a8167426404c80cb065a05b477a84d71b66016c26d84d9213201340ac82de813302cc0ae8439124e21d404c804d03c624cc28592990b9e24ac347835f124604742d241e38166057421c892708662ff4494415d813202cc18b91db12661bac361821e82630d7c30440b3865a026425c8bff1eaa02cc02d872b009a0cac8ad40b38e562ffc2d3843f23b602cc0988ce1137626bc0588650826302cc3958bff0b4e0cb425c8f5509b6136421f91db1f8e01342d98b2d0542089409889bb138a02c430b814d0f0a1e1c75987a1294a08644c881bd07c504c619686eb05d6352c19a8aeb287a078a059c72b17fe169c21f91db1f8e258c4b589610dd6500c747895f0446256a04cc72b009a04c404c843f1f8e161430c8edf02ce136c2968487278602cc0ae84530d6621dc070839105d608921c8c6611ab20e445a54453a5e242ac861836b0a6e114a359c167193d161621f8fc70e5601347b285011ebe4a644b4888712be521c4b184af056a1aac6ba903d080a256c4b085b10bfa169c23bd2eb0e450266026893110ea1aac15a8477126614047af89270b0a24ac94c903d06be248c69a85b1272e24a4219805b0bfa1554391943104fe02622c2cf5f124e1aac9739397125111de15a86eb0b0a24ac27f8fc71dea10cc493943b125104c64338319028e1cac19688c7119624c421f8fc7138613e423b89ad1ebe3bd44eb84d909b61bac098898f07c603f402d89b888ef10fc7e389c308ee263c35987830f16168c4398db10cc6283473889d68d6710fc7e389c308ee263c18c81470e560cb40a6814b014a04dc35989b900b60f8c26c84e921a63d52359c3dd232119466e9814c8b9f12e402682830e423ca437a85ce88bb01347fa44118a961c921e6c65706910db626c92aa85eb02b482289b9129a26f2119c9970822265206dc5951e01036602e801e817f267c42c899880f7036402d80db02da10cc05f807b0b8a14b426b90d280f705b43018925010a48a470392a1244e0db40f2807b0e51036621980d882c71cfc3768c4281b710cc10d80d98e7e50c47e387e1070a0df464d83fd0dda00141b6864d197102fe21980bf04361cfc3f08385193619441fe40bf8866194438f85c5010a135c119407b883a265202dc4330d6602140b1807b017e016c81d83af043d01ee06d80d925ce01ea0e3c5490e0101ee763932502c601ec2d3832d08660cac1e640db8d66021421982250df620c432d40d98d66021456581c680f71acc0b1843300f6036425b837d25a201049e392ed01b64c8206cc6b302c607b499285a7010a0294219804d1c0e036c87e82f50c06430c196845d0c3213f406c445d865a1864028814d13ae26b44e18783095a0d7c2d18c9d19161c1c22e46198c3225b2359c21f08661cfc1fe86ed000a16446d9864d1f8e0db465c41318dd60ba409881e326fd113615a921513221e9c2268cc08c331acc4b445ad80ca10741af903916a9169e18a831712d9058e2198163209a2ad423f84830b4e0fec274873f0aa9169e280850f02a2214c13b41638b5a43f43a1816302b20c3c0268d4b04170bac10f41638e8610cc2d6900b09ae) (ReplayFast.packedGroup 6 0xd6622884570243010c1388120853f2c2c0d1845108ae0fb4021829f021e048214fc4e709ca0d640d5829f0bd90fb614f84e709ca0fb40ef81ef05c10fb60d5845104260dc42f681270bee0fb457145f78e0217dc532470184822a3a2fbc45104260dc41e88ad88bdb17b42fb829514ce077457045f795ae077453245ed958a0774530429f82fe139c272803f03e217a40d685ed053e0b840d1807f0eda03622f6c1ab15ca2b6c0d18ac88bd307c401f817f09ce139422b8489091a00f417081a300fe007c0d6876d00b90a7e026829f069a3c422f0c10f0ed207ba109cf97042511760b6916d02e10fb61e88a6686b3077c170434f89ca1354393835900da2a5c1a781dd14ed0d6622889c5133217a41758aee869f01b454b81dd14b6116c535425584aa2a641298ae684ab09541308a92850b139c272845508ae08e41704213891211fc0d781ad076d05be0d786e482cb0a141a3816f0436175c0b2834d004e074467f8d030aea09b40d18d19042633aa191c09312450bee15689d685a7024c496416f84520a141a3821b02de177c0b285d717362f241068bb282df086c2ba8165050a175c1a6835882cb086c0b282290bfd059614282fb06464d543a9834f02de05940b485d7043608a48e887db05a50c8e0b783230a2a173410d85710bee1c5c8e8932d0acd0d3e142834f0b9a086c22e85f70ae215a42ba828502de05942eb83ed28860d34380445d850a05bc0b285cd0bae086c17d845d288608a48d98b8b0ad215c41a7870088bb0bec191816502d2145410d845d0bc20d3c79d873f0e2e45d423e45e18b9a086c2f08b8a82df17b40b7472995822b0c277416f850a089c0b742d39c3a4d941698bc08e0319ec33e81d7199a33a4370c6c919c517861a783ec850b1b842e6821b050a17dc2b885750bc2049c16382b88bc31b8410d82850b9a17dc2ba85d717590a1610d86e10b9a08a45c58571050a15cc2f085030fae039a2f0c6e104521782142c2290686086c37085cd171615cc2b891b30bae20c48e68005002a039c08d82848deb108420c89268dc3086c2eb86e0867f0cfc5bb46e1844e0cfc5bf45918b220ff236ad43104350a161428c928da71544277433193e2255449d402180422cda169c403066236d4169428597f6075c14246c398ce32340e58c448d67311465181d919190366246848908ae036233bc483090e0172330c66103a6076465d46619a16072c66d4619977a0744685460986622a9a2fec5fd172e077468845fd83a607445e145d78bae086a2f6c21b045217fc28085e1a52e3aaa2ebc2272861173e04989328b872bbc53881d7157516ce2ff85cb26aa15c45c545b18c621cec376848b120116b6026850115a9169633d85a503ba074468a422d8436061c11694308b4f01341e6c3cd1f8d16965cd854583a62f1a1acc359173514be41880052189132e114844c88fb1be46b0882888d72a142d9842f0976397401d87652605113605c8982884b101c7c34013867251443db87bb0f7e1ea44038eb31d320a6c369931f0ab2004a18cd423229d0bce64a8caf03b2312a132c07f075d0886065943084070c540588265029902e605c89230442256c1968281244902e61108203089a261423580b90632261a05cc22112b60cb4212898f00a202e44c682f3264a05c2235c22112b610944c780b9131a0bcc0588987264a4c344c5444d8442256c1968425131e02e44c682f3095e03bc992852f1ebe261c4c48991016222cc36a44258442080c05c898d05e6256c0088a4b130e02c418c89850bda11f47c189911312198c27d814d09461e0c2d1925686330884328895a81730bcc37f822112b60044093863506321814212898b089a2644280847927821c9433189850bb2171c265898f0a8a11ac31389890172261a265c2b50b364c6c97d444d8442256c4498897089a08d44c7444d8e0a10944c5863505e6049c25c8aa30bc6358c175821c884b08844ad842505e60c64110859f102220f4302841f1016377c4ad8011024e190c80685d913221c84340868b105a15344c3431986320294110820305e61bfc4ad90b1131e0ad478443198442080c17986ff12b6143418c898b2162263c15a92fb15da3c2c3db8987099611b421a837507fd0c66110895b06321096986898e86334f64179c22112b6264c179898d089a0c644c284250c1e239218cc221089a0bcc4c6899312b61694491935f063236ba2d2c2f3131a11342d2880b0b3d169611082f3131a264c4ad937926d648440528ca1130d1136110895b13260c644c5838d0b4a11344c745a593260e344c88e7110de20f435a85a50dd6262c179898d0442256c18c9025014a169c4918c5315124b144c345a78b7210ec801806f130e423c9fd45a585e626344c9860f130a264c1c689910dd608844ad83190e6221bc41e82f3131a178c20d8642871b262c179898d132608844ad838d130e314c49185a50e22263a2d2c2f30b4a26321c6c38d05e62634491822112b620d44c9438d93160bcc4c68993086a476c34c898e85e7264c110895b05e63f6c4c542f384420cb42b080348443169c11093cd132508862d6898b09ea08844c784a726ee3dda110c5ad13160044110898d071a049c3b2898927be0bcc4c9438d871a16b44c58991229e202c9ef8e731ce2264a1c6c9910b5a262c4c7838d0cc6)) (q (ReplayFast.packedGroup 6 0x18dc69d445d967e075458d40238ab6008a22bc4a91d6d049626182e5024e0134092842688ab043c1c5c60107150816102907a86af31c41ab8c02840b031c0888962828b03b406a407d828a01f4277808b039d06a6180821b024e115468f82c1058e0a9c67d8d31035208146774455843e043c22a86a108b2385486c838708ae043c10d8e7a88af33343e68d3488ab049c8f9856b03ee043c2308de90e361d2a227c41f12c90a9e15182a7133d0d8e02680c712d225941b1896a856301344cd82b113410e2e81683ae87030a843bd825b048630621bdc4cb13190dc620a844c85170a2c608898c86b3496c6ec8018869f13bc39482631539008e1c9857f00461682192c3931afd0be628084b9009a16ac03886810d610b8673386a31716451214fc37b1a3509564ce8409132d00e601c9434845b26840e089a3133e13f48cc4213807e1a5a067cbd7019e2dfa0f4c0931249071e66f81d7178106164eb82eb133d060e28c873882df230c33e416b9a8a07745d2414f8bb2254a08fcce71a3207345e440238726209c3ad8093004503260fe852c80bb45fc02e40bf80fe028202ec1650192086c004804d0dfe0c943a9805d070216c47869245069101760268325230e017405f40c98192390c35f848b04360134289811f0dfe0c9492d814f030e456c3e887d30525053e37f804d0b621bb427f8f0d002a46941498238823f0f8c72186bf0436013437f832524b601742e983af0b621464002801509fe3c3408d862d04710176026832524b61bfc72186bf0926125c2428e850fa2456c292945b034606b40ca805d08e503260b58628817f086c026891280db0744637403d9b1e1b246c3401781e250c2004ce45002e002401e86ff216218943138549017e01b422640bf802e002435d84ff205e1a0c2a6406d801200f425c86ff2162189400b86270a921aec064806d26a2197c7cc82f880db032405f8009007a12e437f90b10c4a005c3138549023a1aec090804d00da0be408f8c3c819302fc0648fd6824306ac0b7403d817e002401e804d28da1bfc85880c1271204842808e4123b603642f786b1088a154c2c593df08b901b6036814f15220974558414f848e091454641218d7600f400b80bf0dfe42c40609389019212e4729852d0d4a111415d90f0823f506c0ab816c81b30134a4b40bf897200f405f8711154502fe0269497002e00f435d84b9009a02fc7e38fd70a4a039407684d709b2136c85880d9203e4e2406086a505761b940a7818715520b8206cc0bf1fae03b435d8fc709722f5465c40bf807a1aec25c804d01e203e421a8dcd09b242c49c480c1017e1b940a781af030d02fe00b803d086a03e46e684d921624e2472980c105761a9204dc3bf0162102482d40758fd60fa200bcf43036e2b3a004c03d097201340bf81830022005c84a8aa3030e0024076916a802f4f7c03a4009830605fc00480171546026a03ac011212a013425c803d11a223040c1817f001214f435d8887114a01d4551836f1f4a061c45885e308360d7c0788d7280eb2294008909511a21aec43a8011089e0aec45884fb093e0e2c87987f080db2b5c559824b152900f6722806d017e4f7c115803d099601342b0816d023a01d449540bf8972013405f81850306036408f836d1ea9047e0c1817f02ca08b206cc03d17fe21d205fc6bb27b2187c30d8549038e02fa036c03d097201b408f832f1266238c06c89a0823f21d45e788d081b30cb425c93df01b20044265832f05463d542b0934f09e22714331905481b34f6430d861f0d76436c0e388d101b101b635d84b9009a4f7c37f8e4528364f64186861f0c3601b417484cb038e3d5426d920501b3152405fc53b159d01b601e93250d8a249444e899712ba10fc05880bf0ca243a44ca89830a923e0a01ed3df1c8a032c0b6906080270ad4253830f00250086228806d01ce06b4090802101da0c0c090802101da07c474a803d01b2074c0f48ad281b3048474a80d903562b947b98a52807b06ac5284021824200fc22884570042047c13885e8804300f41158020807b048410984e30912135423f82550a4e00f401091a70b7e2a9201ec12103e2036403684e508a2135401e82890e4e215458542558242114422b80f121be00860d5812103e200fc06c8dcb0041048606c821308a20dc429940d983e606ac06c8ae90e2a068c1388fc9159903660d581ad053e2a72036c06d01b2048425e8254853f3de4574425588a2084c1b887fc811b03e4a36406d955603640f9857504da03640f9808d000a00fc418812101b207cc2ba81ab08a2084c1b884e709ca1154245847f15a60b84036827302de1a8a036c06d03a229ac2f68a5a811b03640d681f302fe139c2728489091606bc0d185931f760b7c604808d03fb03b4a18412182420362046c4e709c60232090c48b03e61c5413881a3035e0a240fe84e709ca122426a82e11f76164c3268723108d03662288457053e048412a408d811a036212ac29f08a2084c1b8825504e61ff212ac5f706b21144109837104aa07c41f6875700da14dc0e9802915a509561ac845104260dc40d585f709aa0954272829f0e4a2aa212ac4d509ca1c9c1a7806d0436095426580b90da226322fbc29f08aa115c08782388bdb116c53b4359853e1144109837108aa115c1ac8a9704e608e21f6c7a503e1) (q (ReplayFast.packedGroup 6 0x79c185814500fa047c026809d01aa1c6438a88e70226347c12c82c905822b0412d824b0efe1b8413d40d583ce01f40a28029039e0a2423f804d013a0a9c093404d828a00a406a81e7009a01f408f8171028a00a40878715041d047e03e814503ce0c2c0878011024e047417f82a7057e027206ac1ab039d0276014810f04ea2e9467d8715013901f60c880d503220514050807f0052075407d865700fa172c5c58575041d01f60c881e7023e0c2c16487190e3a1be403e8021155d07560f3830b023e0b2438c871d0df2043c0ea807d0e5a008417884ee83ab02842e581d50aea08ac5c541d583220514014820e8323079c0c880a1023e0394160810f009a08ac1ed93dd02e106460a280a10052043c0e7876905a5047e0a281e706160284014812703aa06440e781ab04ea1adc08f834a8323049c087804d0e32104c3968575045606ac0d780e501f209b45c580390b960ff42df819083ab079c185812701aa1c6420981ab0481035601480d4828b07540508029028907560f3804d03aa479c10041d5814203b40f3830b021e07fc38c82f680fb049c03e84ef069e2c4a0e6c0f901a906461c08d3e814302841a683030141047e2f0802903de07541e88d06814302840148b7f18de047c1078c4b03ee32bc5c0879b0f223d3208fc1ef03ce00a4087830b01aa1da40d787190e2a06ac36f920d0e1a50e44e140a18daa00a4087804d02ea028408f81fb03fe035208fc127021e471419382c104960afa050c10f205a364a03fc07f03ea01fc075943100ff06b403f81b5174a049c0878b8d04ae08fc5b38b9d020e47e203fc1b50142086c03f81ad024e047c18185da823f028410d807f009a05d408f80a103ee06b40878191020e370c13c4191a38a049a08fc1b50142086c03f81ad024e0c0c1e040a1835a023c01483610141044e014829e814306b4014808f039e064404781ad0052069c0e781130c9a047c05081cd0609044e0d68029011e073c03f8343032202840e68303189501fe08981ad00fe07340798c4a80ff044c03f81f701c22fdc0d3820719ed044e03f81ad011e00a468b81f701e6083a050c029197e049c68d8259036a33ea03fc0f701e60f3c653402980520782015c02b079501f60938b150e52098c54f4029805201f432c811280fb0594014c28103ce0b3416582c3021e1cfc014867f0af2001437683af0c62151c088869f0d461c6c73e884a80531cfc0f382cd05960b0c08782bd0e36092c73e807d00fe00a47338771014101f616181e7057a092c38d873f059a0b2c163810f11ba491c73383af068a049c56f820500f90af60f3830a8503044c0f3c2290685044e161824b02260b1c09382bd04820a0422a81e6857b06ac1404113821e0a040f3838b0502079c087852f0226023c3b482bd05a703e465c42bd8502079c08781130ed20c2c093804d05ca48340f4943305a60a9c8fe411385020b1c093914b02250a0616381271a3e043c15f424f8ba61922125d41b0221090e247858b0a850816093812595ba2b041258a9c822308140af8111024a043c00882fe840b057c087801102220bfc4d0804d049d044602682e50222090c14082a1057a08144e342bd85ca013425182bd139e0c4c3bc42bd85ca47f2140c10f023a04441408c228487049c0268999191e266a088c12720f6043c1728127009a04449858205972626fa0afc127021e01340b8815f023a0814607415f82be0b84237830b03dd057e0268171024e057c23782430579057e0268171096a049c0878469193e470c18581f702be32bc15c83d11c062dfa170c10f008611fc39a815e84cb30cc61a86371861070e24290ce83332fcc6048ca4811b476c72080c901ce0232064c0c923b6195c2d640c98972066400b80c88333066402683cd0996039c0e18265082a002426580e7009a0b8401a947926162d92170c1e920f62d92132c1c309960024073946b082a099417080352746271a170c4cb01ce0134a41426593b600d44d041c3823a169c0ccc83f097206ac2da88150af2424a073c21b01ce20fc02685d7082104ce00a873f0baa050c27740e780ba089c10d804d0a2e04742618769033208a404f81af026611fc0e180e702ca13b46ec41c39dce04ce13284c3035e08a409981c30d4212e440a419984520b840e182650436066400288ad08850b8602e8517013e099410d8199000a1da4113804d035e1bb4418835908fe13b20e1c5010266099410d8011009a0594390832305c212e42d540e780ba099410d81330eae1da40738227009a070c0d788490d4a11fc2d284d5131d130e113821b2862086c026841182ca0d22191c04d0a021042132c21b04ca20fc08e805d0a2e08a404f84c3009a09942bc85750ade086c3b4883f0a6a089c073943102660c8a276c21b2862039c39084ed0ce61352276c21b2862039c344898f0cde173c5e343238e4213b41918a1509a62502191c3230cf913b639084d50ce6169470e8dd889ab510c2a082ed13ad130e13285790a7214dc00885f484cb059429b821b009a130c13289128987086c026834887470134379918d28d60044298946c83a70e8c30c81dd03a62e5225eca030e4111fe0d7944488d311a4232917305710d5e26d84ec84b71c746f642438616057a120c357048630341208c788487090c12d8c0088e7009487c44618c7a) (ReplayFast.packedGroup 6 0x26b451f84f5134e289c006844d009a26c418b849d058a367a009c6c51352004c4d6418b801a51b2098c131134a26a44af82b5229e202c3d48229031626c2114c9a913c6453a098c9a50452257c4d386c5056a09044d881310f7a18344d54241856a19bc25086ad258221343d48aad069908a64af84ff056a114419692371361089e00681748437202c8ca89ca841f3e844388e990b3d062ea31834c82d30d341188f3282cb00344d04163801a2672051c00d132a0ba44d7405d801a05d4125404d801a013435d8011065e0024265821f0456009c17382ed12924f7c37f9387145a27ac50490a70c0a2bfc511404d80220594525805d009a12ec25a800909964f6430280a305d2017402684bb096a1aec00484cb20ba0aa4186827b066a1b6c3db82790fca19e451c40a3947a29241e48a4480bb292c9ef86ff009a12d426580111c520c3402e84f505c60ba4173816313e6080c520405d801a38a4186804d097612d400484cb002201749cf830b02c604740b882e70701017605182e900ba28dc10189ee81470a8c740404d897612d424d86bb0012132c9ef86ff214e05a400680a3009a285c8748a1c809b062c02640a3801a028a0c5c00d0dfe43a450f932b13cd01360068a2d1452288c279804c82d300440b2d39f0885058e00d939f01a904ce0c986a6825703e41074129801a0dc208dc00d0556266a073c51300e61ce46f68518813f4ea4194824f040102760e4821c810b0efc8e5405d8a3a09847fc400d844e0032011ca5b03ae2a32006c165001a043c10d400d8daa00340138241068e086c5bf81dd03a232bc1ad8c6e801f049c140863705b10036114800d0daa0b4410d82b7004e068c120818b057a211c04e816a801b086ca1880e7056e0a9c0b4821b001a03140b2800f00fa02140b1400f81ce0adc1538169001a003c0ca821b032e03140d781ad244e0dbc3e2811b1e0e05940d681af01ce0adc02e8517013e008c13281e7025609ea006c16501ce0adc0d681af00420a9c0b48195032e017428b809f0a1e05fc10d82710a46148403e821b0e7e04cc1338e771c3a1bb42e98589001a1e8c094882e84cf498c133840107060e1424886d284cf086c13385e504323632138c05d043601f41b2871f1f8e42ac02e8517013e18bc011834484cf0cc45238bf884830b440ca8197035a009c0b29263235e008a0c5c2d104e6062c0b284c4813b090414b809c8317086c168826702ca05ac138818b05f505ae0b5827a84e309c4168826704e60d6c0d182d70436009c120816b0f12077414b8cf686b708a4423427184e2086a16bc21b059e09c60b2807c83170b44139826704e21b7c1ad818b043600840b2807d0a0a0b5439f82d685a3086c0d680270ed2008a014c02905a1110e01484bc831f00a40c74415805223ca209c02919a5074e01481d2850b00a4142441180524c0a145c02905150fd601486b287b700a423543d1805211f21e7c02914610f3601485b286db00a41b643cb80521b8a147c029051d072601481c8878b00a42404071805201c21e0c02910a10e6e01486b8873300a43584391805219ea069c02901a50e2e014839882ef00a40bb43818052324a1b1c02917110d8601492b486b300a43094351805249721a7c0290f290d360148be0869700a42984349805242321a2c0290c710d0e01493ba865b00a496d4327805229d2191c02926650c7e0149186861700a494c430580524942181c0290ac50c060148f4e85ff00a457e42f78052456a179c0291e190bc601483c485cb00a439142e180521c9a16fc0290e490b760148d5685b300a46b241878052061a169c0291a410b360148c24859700a416f42c980520b72163c0291aa50b0e0148cce858300a463e42bd80520b62158c0291a010a9e0148350853f00a45d8428980523562140c0291abd09ee0148d2a84f300a46b3425b8052348a12cc02917cd095e0148d4a849700a464a407d805201f466542419ae207745d9423f9a1e07445e0420b8d92346a009c6ad0025081e01486c2840b00a467f4201805234120fdc93113b2428c4d641f78aba3802011c21b035e068c0d5816502d6086c01181dd171e2dfc14b83471765008e5ad802302560a2461941f59a2607445e241ef83de18d408b41ef845224920f3c0291695009e014802683c300a45a383cf163107560148cf2839f042c22b415f805207140af8be0839741649a641a980821a5a0c8c73f2199057e2b58390828b121c6f290ab03860fd2093c0291ac5047e196817511da247c18a87811259045e497811f022e24ca08fc029013224d400482a910ea0cb42b68f5f0a624a6415f81a11a69045e014892f013224d4004893104163254014832d02da045c49a83291f95045e28b872b01321a6418f41138052337c6ac81cb1a1d0446014933a821f50c403f40d580521c82063c0290b8607640ee8a5e814300a4179409d971e077467b407f80520d2203ec07d1a2e07745cd407d83a21512026c40d073500f621184211391008e5ad8d771b0e2f1c67b803d004500a603e804d043601fc026821b021e049c15382bf005101fe9ef81108053013405080cb00fe00a45a18cfb03ea07bc5d281a9199a01dc08b8d4080fb013410d815f009a0c04026821b04f6049c03e895d12d619c41b1407d809a086c0638301056101360148127021e))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc35a8f8e80f312941148317012e26e405d83ff0c0a13d473a406b8452025c4dc80bb0146276418b843708a2272c464837d25524924259806b0952181403c86a9253e086a051d2590061013600689cb04520c5405889c301fa01344eb84f7014624c40978013094a3ddc40b87c1066e0614112412f812e26e41be84b311c1028e4e580a918da028a07ec9cb1fb62762058c9cb093a13cc0588fc113b102c64e58d9f102e1f0440687dd1016377c279849d04520c5404b89b90162275c05180a50152496449883370026160420c835f0a3a0ef473540b1812e26e44648fad0606124c26b812f162e24c2051c7b30451025e11480a31396080c04b40a38452025c18a80b10146274421c843f00261fe449840a3814624c404b922d0fde1e2c87b40a3816208a404b843b0146004a058c09707ba02c433289d900eb03f426880748163053c09886050452025c18a80b11fb21fbc3c5814c829f04c43028229012e0c54058840913a20efc20584051262004c25b814d0f0e1fac03783e906ea43b2098c13113a208a43088097062a02c420481991ad904c604b80b11f8e0efc4e184f90262004c1bb8405260e0d7c24f87e70fd21f747b483d3029e0e5a098cef509b21ce466380970162051c1ee81e31261037e2db8cc70386509c4984097812e25a41ee8665013b18149d4409792d2025c11a89cb07ba08a404e89d10262037a04ec09d139610f41388930826318d40984271815a0cf211ac969012e08d44e5840704520c3c1948d6e84830c3c11442358452025c4e580df9922276204ec9cb0452004c018840d094a276418b850b07c2147a04bc22912d2027406f80970062153c4ec40979ebe275c84c8167126202b404b821e81bf274420480df02ce0f749c88e1a81bf2744498841701be2744498841724d502764b48403046a09044e8809d24d624c2120c43f087200c4498801307ce276211ac969046a10fc21c8031126204144ec42358806274404e80df9262274411480ad2466275c3f5886f0fca20dc43085d901b20f944ec409d845225a421d801300623cc44ec4075816203f48b28a69099a1e1c23d807480d712cc0359040809336e47e3804901be4bb2024c4b706fa01ac1d9804700820da492484d70a0243348e3809c806f00dc0244229801a267a100d35b194e03c45bf41cba19a004a0dec6f905bd067e17380b88147072c2074051801a0142026c6f3231a00441a540318026028c0268329033e00c40de87551fa60a3c41986050c4609dc33189b5183a26fa0dec0311bc2028c026819f0556004c4e486ad1db221343d4834d0462057a018c19f014601340188013139a4e44499834d046243bc3ba87a902bd067e1a6823101460134009819f02be3c948de419f8832004a0afc2ab28c104c69f782008147003405193cd1249028e01880a30025045e00689968147003406580a3278a045c9928ebf273614040528ff11375045e00693df133d028e00683290146267c7ca8164814741a40b14031a79a004c1a68231013e00c402682ab0146045c35692d9109a1ea499740a3a7524f3404f80310026013425586050146166c322883b100e2f92051d3cd013e00c40cf804c8063419c0068009133e0034492801327520a3c1948497200e1b041008031043e3f1c4cc866f02c610a4051815f1b09028e214928c813f419c0068329092e05d46d3408186520c7c318939b013e02ec060404da7be013404083191395020600993910f8e24c2026c04d010223244eb89cb08f203642b8809e8103002477489cc809b004c27a84a50832508c28d4013809a028c00989aa809b004c4d5800d009a004c1388241114a26c49928009134a0a3c4d6895f062a0aac3568561095e269c9ed808105d60dec2b689ae809b00340098271048226ac4d88229009a4c9400489af134a26b409882ab0d5a051c2b0934d0ba2269a051c04d0481004e00682a712be004c493827b135210ac120827113620c3c76d89ad0d7608d44d784f726ea22ec40580a305d61e7c22681bd10490a9e009892704f626a421582a7135a08d46ad89ae854f09ec0098927135210ac12093091f5d09ee13d824104e226c400489ad00260a9a13dc24104e226c400489ad12be09ce1a68231056a1ab4799401384e209044d88273135e004c4d68009063226a2139c013135a08d6120827113621a144d380091352508c6cf4013801a09c412089b10026257c18a8235135e03bc257945508f108d6009895f0482228c45382348027090413d8273002509ee0a38271048226c44d793a7026109ce1208271136211e4280835102ce13243318f5d0a5617644d282ab0936100c43086ad1e921b3a138c2c504e6090413d8e41135a09c40cf8099135509c616282731c8209c44d64229848209dc11442b79ca600d2038c3e300e109ce13d82b704e60b164d786eb19a2090215bc00d0482257c13d816d019602644d582a917b90a9e967892684f709048b789a884e7090428086f904e626ac01a8fc704f3195c16f42738482145c3958273071a436c34c89ac84e7090437c82af04e226b42d489a70506198c83642718d320902133c68f0119093e34782bb00e109060068994814f003463b8e52809b003411489af002626b4053844d009a4d744d840a7802626b445280a7045226bc4d484c1136108a600989a9114a) (ReplayFast.packedGroup 6 0x7ae5b08d7283c729b40eb833283c3050417841d5a326004a0d4c0cb031504fe32b818a825704ac17f40b7827e37fc05b4191876e004a069c41f081226d2068c6fb032101c61338070818b3f1c8554061845600a410f806100263794062800500820344418841281a3049c1848363072a0782062cde51bf6043a030c029043e02e40ea80d10352034c60481e300c212cc1b380c527621fd40aa830703d619341a441eb830e06ac13a41e383c6000c00280c300b6089a0f1d0ab042e043a068c0b903ce0a24068825883ab08ac0f180b903ce075414480d104960964604829704ad078e32981d505b208241588297052a095c167825a83bf44c4724822e80530ed4014801283870e4c00941b3a44e004a0d0cef91fc9047e1be8012817302e40f14115855600da05cc115126a02e40f780ef0d6a0c4c15481c2822b045448f8315017207bc0778009006e1ab43a082ab0f6e1eec5768ddf100e24a40a68ed9014a36e400941158172002413980368173047c0f1892d126a02e42608932817306cc08f81e310ea02e40778a3f125624d44968c9112520f6c009830b0dea068428e8d750cc6195c06a40b983661be408f81e3126a24b405c891f149a31fc035892a8173047c0f189350366077c05c892d022a457449541df823e078c49a86b506260a8c0e1c1e31ede24d20d9c11f03c624b401b94291269047e08f81e2831f12dc009417f9f9e004a0a7c4030836072a077c00d125d039e331810b04620a42053c2bb006d0206006828f0449003600689c9010200640738f9513a2129c0b184f5019603bc4b38031069a0e1c11882b51eee202c40787a9100e3acc3568f5b13f64b0480c80a7053903be00689c9010200640738f9513a24c340b140e782c600344e484f50032020437988c10652259c101930d136e00dc03590b31382189c3128d9f093a0d64406817f0bb21f74801801308323b4a053c55908e5003600c80810a024f0400984790cc6029c3f88db11382003410e40a780320204280814f12ce0c6c00489d10d5a0ab406c84790ae21bcc4608ddf0f52052c416829b026e26dc11880e7086a189431383610bbe3f1c2dd81eb03f604741454081814e259c0408018814f058c4e981b313a20ad4077850d0d5a029c4e0844b031e3edc1c48909109a017c009835d08da10ec40240a782c606cc4e880ef028e029a0d9c0190012272418a8780831f006400489d10d5a0ab46d191190cc611e44e9417f899e12fc723414fa75e00c2097c4fd029d016e0e1805b025d01ee115943080b7070c219817f09fe42ac0c781b3002606b402d821f035e0b4202dc22b02fe13fc28084d703864c94219805b03be01ec3f081af0356120c24a84930cb61b941fb9007061a08b20d9c17f09fe42ac219837d096e4b440d983b0831f07c48a5817f0992136c26c9325031d07c6a1881f082ff087c1158433038606bc0bf8213058a196a168c02903a617f41c7839508ba2d3a162c79900f9003600683a2845b00341164255801a09520f4c00d03d10afe0069498854f00342264233801a08ca152c00d084d070600681c084f700341904271801a1c0a077c00d01dd094e0068e7a848300347dc423d801a51c211ac00d20f508a60068b108437003447f420b801a23f20b8c00d02e105b6006816c83f7003415f41f5801a266a0f1c00d1249076e006889e8333003444d4197801a25720c2c00d065505fe10f8433035e3bd46f28013035a00a40d181c303c60b7c0bf8129032e065421985250e3e120c0cc86770c3a1f8c0c281da83c713a480483fa83870034219864d0e3e47440e180e518120bdc29285c5090605441fc84e90595070e296852b090634920ccc6212599063e006832b0595061611b83ca82eb17341d7878f000a005477b416f8d5619bc27d814f8dd63f9c8274131801a268a097c22b021e087a07ec3231b0901b60368b7e81bf19f41c881d102de082c0fa40bd8d36035202ec2e700b902c6006870302ea04745b140a3831e0bfa04fc00d06be147433180d50bb2006c0f483d6812f003444e40798c221594152900c80d7140c34682e480870034644824b0086312c128844c80870034125804304a61132021c00d049600446079063205a010c00f810718f608f4226404d876a004a024c4d709d20b7a01bc229012e26e401b8049264a16144ec4049848208a404b89b9006e27440248931084601344b4806b085a4c146dc81591add01ae1148097137200dc4e880491262108c0268969006207ea026c00d028e0c54054816d10424c1403280128093003401b80971372132421a804d096e45ac0248ed4809b00344e88097137200dc00984351f8e270c20d835f051235d410e830b030900de114803713a222dc4e54037809a25a404b89b9006e02ec04f822913b245bc4e54037939600dc4e184f3045201344b48635012e26e446588c70146276418b8d9f101620344078e730fba3da47378e710d6a133437786f113ae1ccc30286151e42004c1af851d08320f4c33185d90abe41ac3ff84d7269211da01bc9cb006e27648b78228806f2324026896900d624c422889cb012e26e428880310c46028c1be881f085e12cc05e80a509ae10846cd8037102e0d543b580de80d701344b48097137202ec05189d9086e272c283806b0026129403c837519f2202c4078e730452)) (q (ReplayFast.packedGroup 6 0x27c2ba81a31716008404c8ded0e261f6c2a5803f035a009c01180b701a2020c05f817101f50346389809f035a06bc6ff80d1076a0514a2c40d1813e026401087130fb615d42a5803f004e008c05f403f807e07fc0c4881a813f008c02482050202044a044c0b90192019c00980cd164500be1e28d7a8047008c04c86f903da0b7a011c09f2366026437c809f004e1cfc4188089000a17348e8818b001a00bc05a8049018e03e406887a3248e12347f48023234a03742248037271e25843088a7303ae2af206ed1a5089200dc028c051032d008e0139005033e008c11a82a681a3144c0c48327033e0902063c83101121be439f80990666078c0eb8a6f0acd00be04c802f0ba6479437c87a300420344063802681a302d40608abe816b0264288818b016a1be406e802701a2174c3d18021018e4a5c17240d18316034407480b50df21cfc2888099080212242b382de81a3062c05a80dd0df2012404c80df01ca03848e880d1004e0c246f281af00ce077465140df8e7e14443e183fb07fa189424487a281bb1cfc06e80f10b2102d60c580df01e21fb406e85110132204c3fb80ed004200fc00f8ef7103602d437b86f3070618aa076c0df031603c40768049040d037e0c5804901be06bc09540df840a062c06f80f70862004c07c8de50405037e024823f004d02ae01380ab00ce07445a040ab858e2eec0e88d088093012400980ab083a02e2055c049002608ac20d800c813f02640de40498092027c05580492862033c05c80990126102c21089b50a222b2c1138a5d10b61be43d140ab8156012405c80df021f10840fa40df809202aca1880b908060264049842114f60a7c53e872f0ace473410290ab0191033e01e80b88157012404fcf5f0315012604c93c10456003404c80d3013e039480f83cd0091027e115809f001a034c80f84eb09d2138c1be8511080601bc80180fb006e06fc0f794190765027e115800d01a602ec0f79003006d026626b85010132100c055822b001a034c04f901f1d3e0df407280e103de504401b40ab8a0602ac8558099080602e420e8013019306b40d783b48157026428084d7019202ac11380ed040a4744115800d01a6407c04f40c98132100c28084d701560324115800d01a6027c866901f04da211407083010769032605c9431040a474406740ab8132140426b810f080608ac00680d3013e433480f924901ba072204fc41b0025026604f8099015603e404980b88157026401381dd195e027c055865701ee062a055c099004e075c04f808f0156081459e91d117b6033405c80f9173102ae0d7857501321c5c04f808f0cae2afc05540bf81f201b2055c1ab0155027e04c808f013e0a240e3823f0aea068c8e8826d0429027e04c802703ba360204cc0990a06027c00990c3002e35d405f8113035e06b41928b54817f07b41448d81060a07648a58cde816703b408c409f813250c4281822b01e203ac04f858d076a06bc2b48abf0225027ea1880eb01e203b404f83b5035e0fd204fd431004e03c48558041017e198204cc20101720264280850309e2135c4cc81f50682127440688110fba20f40598163013e1d7415f8286813f026426b84f10a0208040fa8503133212741a0880d0fba204441e80b302c6027c00940b383ea02e431a8907258e18141df8117045a490a04cc2012862026409f8bc0815711fc06f803681330804a18807f040206ac01382e7054e50c420a811502d5019e5da8b1d17760ed40e1405781ca02e2018c06700ae25ac01888ed13b500c6018806702ca026415b89cc81331cac0644057828e015c04c877d1399026602b89db0d6a0594188803100b6026405989bb0156385c00984750449015e018806700ae2734004805b213200dc4dd80130d8e014405c40578062015c040c22b0171015e0b28311006229fc96789bb149600da018c06713a602044dd8031256e276a018c057006e059404089bb13a600c405c8417208a18443a08f7f0f6d015e0b280811376274c01880b9082e00244e6830f00ad00c60b28031139a22dc4e9403182ca274c0408067001200dc9c7896b006210ec9878ca6810304b405c817502be02044e6415f80ce0594264800902bd05d64e989db02ea083c4e64175825a02e403384c9086a14ac4e989db02ca183c18b8067030a0bdc64b83650439057e4b5938f006d04b609689d313b627740b2412d810227344e98067025a25ac018842d236904b60048037259e059207fc42d002502064e988b702c9019e0b28067139a05c411380c9116e0202064c16522de276a033c12d001200dc35684af00ce059418782a91e661d044888dd504621eec15386631d664ae4148406782ca04b40048037289a05940968009006e1ab418782a911a6233c4038eb30f5603243ea815f033a009407f8231069a25ac0b680cb0456274c76c931700ce04ec3a2412d82ca276c4ee89d300b6026408289ba819305941548135203204b42518037021627140048c5f13b603244ee89d2816304a401340618bfe01fa02ec21f00c21a3c265868d045650c402e81e90161018606a801b045650c411580b901aa17c400d826d1e7611fc32b8655144e06d40d282050f92018400884cb27f605d40e3805d046508b60528286844b0ddca2942138aee4e4a101cfeb167107c62c3858307fd07be0068051089d) (q (ReplayFast.packedGroup 6 0xba40a08131032e13f464040698b36431c40e403b8aee039433180450c6a00c4023835d254600ec62f8037218e01a201dc04500760a9c2f18065167609745924007814e01140038403008e38340728539018a0a9c11c8172818b01140188047052604cc15080370956166c2f186ad1e95029e08a80310bc6011c02a85730aee3f34024840306ba029c25680650dbe00dc2cd839c814f06d40328b5916762d5c12f859b014e0a9a024c1150092031403281e6818b148c29083ad0c9e06d42bb8391033d01260188049007601542b981be809300c431a81bf0a1e15cc94285f900aa03942e48003000a010422884ff09de0e2c0a09154808f15ec0238055018a06bc0c9804900620a9c03e80ff011200640e182e9038f243408b41c383e606fe2f18126818b03140d7c193022a04ac0d5804283530fcc09641a381fe004a0cfc6df006d067689b81f48237034400c40818102006204fc011013d044603e8018821f043c205811a805f00bc02640fb806203ec088418b8b12162c0c58498832b47b4653418b8a2a298c42e8a86802b04ac0694001802a472400041898a02057a0c2ced70fbd016e02d80ff236a00620b1c18f02c505fe02d801882ef046429384d701760fec24a933082eb135c27482e082db0dd40c8416b8c6a06a2017c429005d059600c81910852013c01740d382ca024c0698fd704960594006803102ce329c040841f003105960698fd7194e0594018811500ba108c00c4165828a329c0b2842b0229059631a870501a605940518fd7140232bc0f981f925062a8c1a79185139d05966538165083600620b3c2eb03e90596653841d0101034e06980190102024c10f411b80b6045a049c22101262dfa069c0d3001a05ac65340d3806e329c018816702da034c65785e5022a06dc215811b1911034e018816d02ca18d48e393f70b96034a0b6cca7195618f4657863501ee05ae211811481a7059c65380d307f22eac08f4165849615a42b5816482cf329c296841b031d059665787071965041e083826923f1058e08f80b901bd057e03e817e8037038400d8012807333d491f803882a3047c05c83fe828f0e4c0c84145843e006209fc0a3023e004a065c12b11d9006600c80cb027e4f7c01b413f8032058c13980ca81df047c1fd40cb82c6259c07780a9062a2d14748404f8196013a096c0cb088d030e06580c28257032c11340c7819605b205cc0c7017101be03780b8825310d405c40f981f202e2078c0f10171038e07180b881eb03d405c40eb81d602e208cc1670171045610e80b8817702ec05c411389fa41da084c00d05f1018600680608207003417a410189ea1092058c00d016103ee006812881ef00342ff4001801a0002079c00d078103b600685ee81d300342f940e5870e0daa009c3b9002503861d8801281bf0ecc00940dd86ce004a068c42f0025033e1d3801281930ea400940c78862004a05fc39f002501be0378012817b0da400940b78b5e004a05ac3a5002502ce259801281570dfc00940a38976004a04fc00d073102661758026811b00341ef8350805f00bc5aa408b8b72004a044c013087602e203ec439002500e601c803080f71ba43758031001a155203ac00d04ed01c630b807480db41d498080310cc611e2034c7df10c63d1a028c00d07350126023857b235e00340f981bc807f144c3608498803700ec208850308a20144008801b035a0eb401d800d00e202e410f81b5034e01b41c383a907560e847938069007e1be48358551264e1b9c343868d09de061c045869d003e01ec02480cf1bc2108c00c407b80f6042412984991a7234dc5cf8cc919da162423087ce80f73054153406d803600ec03640718a06006c01d806f00db3f7c83540518076014420840678ec20a32028c0bd00373db48e6801a809305b429380ce803738ec1d083a9007600342f991af1eda06b400d868d1f8e01241298c8901e6089a024c68d03f5006e02484b31d3a0044006801b0be617bc0fd806f007e040c1084049896645cc68f82a6807f143c26e84df09c2144454086088073017401b402f9afe0e4c6ba40239b0e00865ad83931aed0036006822b2862009c0248021047e0084006865700f9008600680990df209e437c80210092026401182e10af200bc3b480470d360dca017c1af005e06b401380c900ce004c0ee81ea80470124006822b004206b45aa86f9035e47440bb80888043003411580490132008437c802305be195c0638288804701ec0064021a862028a006c18b001a008c02480210166074a010c00d00460732006c09f001a1cb40d780510072008407c818a8043027c04c87130fb615d42a58027004200fc011806c80a3027c00680990e261f6c2ba854b0ed206b4013819f035e008401f8b8b004602d402480130156110422280f90a1e02346f6803702820142006c09f032a027c2ba8b8b004202640c48ded0e261f6c2a5803f035a02dc0068177096e027c0d78713035a0ed4789927f087601c40b6815102a60eea038c099225900360d58071006e06bc01180b50092004c1b780ab088a003407c859b079d02de04f8575035e026401087130fb6152c01f81ad004602d402480b7002611041b780aa816f026404f80210e261f6c2ba854b007e008c05a8049016e111c113833e816f027c2ba8b8b004202640c48ded0286) (ReplayFast.packedGroup 6 0x1a0f3c6af000d031606280068187030c00341e3a28e001a0eecaf1000d07667e8800683af45a400340c18182001a0e9d1d7000d02fe05f8006816b02d400341d1a0ea001a0e6d2d9000d07268718006814f029c00340a18142001a0e1c903000d06fe9538006811b023400340838106001a03ec07d000d01ce03980068377480c00341af921a001a0d4cf4b000d0696918800683432a24003419f9f42001a0cdd1b7000d062e7c9800683134774003406980d2001a0c0d069000d05fe760800682fb3ce400341799bb6001a0b9d1d5000d0596303800682b7166400341558b2e001a0a3c60b000d05162ee8006823718dc00341118bca001a06fc5e3000d035e6fc800681a3106c00340ad8c76001a049c41f000d0206215800680f7190c00340758b36001a031c647000d017634c80068073108c003403580c6001a00cc48914ae2c0c0a38b06800f001c0498131010200640828116803305fc0408007003200d408d81f50126467401b805d054900660038019010100d60038081006a019400a817f022e0afc5038fc7133100d60408ca7018e001c00a817f022e024c098807b031e00d401b900b160a0afc30b86bd17ea360c1868155031618cc17b4035800e020400a80d1006205fc08b809305fa04c2003c081000e00540ad8093000e273c18b8081080600d408d89b50c2e47dc23d8038806b056c0498007139e428c040400782fe02040498007137a102c0568035138e01d408880d1051200c4175814480eb01945034035810205fc0498007137a02b427f80df216a1fbc3b580d6800f01d4018803509fe3f1c06f81650076001a0b2c3171f6a05949ae837a82cb198c34a8037055a1aac728415f89ca139c165415b8102145c0ad803700ba00c4137814482b702040a4cf531b35024e049828f0289024e040814923da024c0a24153995207d20a4c009006e02040bf814902a64b3c4b04153829202040bf8a6310ba102c3a08bf50f6e3f0c0884149810205fc531885d032e006408b8bf50d8e044201cd417007104f60c7852c82670c6c0a6412d831e038201fc635007d043e31a81a88033043c00c407b80f6006201cc0390031013e31a804e81ef18d409640e78c6a086206fc15f0031037631a816481a3062400c405d80ba0062030c63500c100f631a803c819f18d412a4035806a006200ec6350039033631a9296819318d407b407580ea0062062c6351545030e31a8818818318d46f540bf8c6a0d3a05ac6351bdd029e31a92a2814318d4941408d8c6a4a12041c63524d901f631a917a80e718d493840698c6a46ca031c6350c550166940828080ab01fc0fe80a0807f160c779403b801a0264018401f831e037a002c11727da04c2001c03b003e01f400c80ff016a000c002803f00aa18bc71a8f8b0061015601d80b5003e01f400c8003000a00fc04480ff06ba3d742948e530062136402a80090e7200dc35481c700a60aac484814912c5015601d80b5003e000c002803f1eba01f407f8054807f01f404480ff0a42031c01f832d037a015610c8019187200c201fc32d0c5d0016001803b003e022407f807d017e02d40028ef3014e18bc01f85891c6a3bbc0ab80c6800b15cc001803b003e01f404480ff0a1e100c0028521018e176400c89031156015410c808d00c6054c6f74055822e176400c8643127a210a002c5d90076007c03e808901fe03246588059043205245314003803e00ec03e8451011203fc064800500e603041b992750005012e3088116800b08643178b0e8007000c00280c300a9007e08a821f003200ec06780c9016a100c023804b0376066c034801f03ea13d47f2880b0f5217ac5158037216e04c200fc069007603240678047009606ec0cd81150256007c15482c1187e0ce404187b7054e1ea41228298810704ac5a18c83187e321419c855721721edc3dd87970f52117c3da817d0b4101a608a821f061e0c340958019080603340fa404b822a04ac10f80190806012c0348083018a03367f284a9101639cc06686fd032d03367d090a902622cac0a440c5822a012c187806881070c3c0fa406982563262025c2a1022a087c00c804b03ea48944b2832913ba273a025c30d0542045420181a11fca202c4078ddf0f52201c759804b054a43dc194819680970c34150804b006e07ec6d18b210d5a039c14d404b85420aec1538271121d007e01d85d9022a032400f821700060014041804b00d1020e00f82170b1a00ec06280d1019214442b985d9022a02fc05a8047010604ac02c81e507e6056c6378cb1041a3262041c0cd0932020c2e3858902f20d3a066c12b1555020e001848b025632c40f28c6f0412163c62e401f822a04ac00f803b022a03242ec805880d347b402cc74f167203345eb401f80760314068811501ba0fbc00f8b2b03ca04ac159401f8a2215cc0238181034a016403481330106007c09e804a80d3118c2328068826711445f840c5822a195c09640a78ae6192a034d1f305260a9a01dc03b022a087c027405594f6295c0668a8a80830144313808c807700ec00c800708060d7402085d90ae60154072804508de383401b866300d101263078130808316b4003403b84ee001e0a28115014e011402080490c6a00c42878403008e0d7400386630aee039422884ff0076061c2ec8def00d200dc0048c5f054e)))) (q (q (ReplayFast.packedGroup 6 0x10e12f82888057008c0648047000615cc0c4802b00aa010c16e405581920152015c04700e603240f281b7004600c415382bb006e19b4015805580720452015c0c90ae6062400180311afa33746868bbf00ea01dc005802b0002071a023c0230062003c00c80010072068427e88411d3200bc023804f85760a9a023c00f0062032401181b7003206844208e99009e00e427e8001005e19e44cc80470ee5013e01c84fd000200bc02782a70cf20132027c4fd0002100c15d802e809b00044cc8fb5096a11c4026804e80a73a6c943836c809b041c09582b8808f06dc011804700520b0c083824d05a5011e12f8cde8087097c66e403381a2024c067803303e900be01b823d24363ed40fa4023836e003c6c58019000201cc05080c90062003c0f981b5038e008c0178009036602fc024806516b900be0278014804700040fd82a1057600dc03a86ad023e1dbc0fa818f034500660648114802300048cb81f4801f06dc00c8031001e00dc00882a1022a198c064803b022207f407580f10d5a05e43b7804d03ea180c93b40198022006413f806102290066007801100fa03ec08a40118062037c01c800f006e13f400080110cc60a8400c81b5019a1ab45ad8d81038e44e403280ff03e90066007801900fa06ac0c340198002025c01880df0072003c01b84fd0cc60a8413f826b030e0af42b880d70b96062418686ad095e071c9399139035204c40fa807501fe088a008c08f001e198c1508031006e00e406f8113109e3dd42578036801f0aec36c86db036a003c1098018801f014c01882a7001e0fb4039805501be049a007c2a70062014c36c86db002222b40218023001e07bc12e824700ba037c5548d2680470a9c0188605031a00d4004802705d226640fa849d03d900460da803100a61b5c36c869100d2062415380b10db200445418023004e00bc02680b905d207d403c81168023074c00886d70db6118c0238343030e3e6c16a8243093101a615380b1006201a40018fc7004e0ba49c381f50092024c6c14069950600bc08a405d99c6339c08d8ce480ab037c672825d1865014e36d86d7024201540298691023900be027802e80ab032402a405380a6062437386d9022a06d4017804f001205cc07f80230061014e37386d900a6035c08a81b5005e013c0048031007e037c6c64053915a119c008853f0a8e1b6c37386d9022a06d40178b29009e14a4063869d03c1008e06f8022809f013c0ea40438ae2035a01fc001009100f606481e48067047c096401d9e6e0682005c573011a06240e54001807200f4000801d007e00cc00480310076064c15d81e911ae12e41548d45014207e405f9225061e06bc4b689e5137a016c07f8d2f02b2002a01fc00119c200c200ec001006200f401982a7055e0ba419d87b90b4639648388ea700620a9c17480090a1e07a44e381270e1613fc00e8663028645e2000c033007a12e400480010b2a00ec28091db0006470c02188d7138e014c01f819100ba0a9c08e8759055e06d4611405da1b600ca029c0331f4e093c1534043a14600f401990db006600f425c80010b2a0044021828301aa1b7437b80e90bf5010e01e803b0066476c00191c3054e00042ca84b90a0200fc0c8805f0036198c0ef815d136500fe3e480ab0d1e1a2c340809e807b00fc01e401b831e03fc00d403d806200cc000803700ea063c2f386ad0066000403a818f056a165401c803b007a031c6538053000603fc4b1896108963edc88c850900be21340b6846c807b1ab402e82b5007a19bc0b489c6807b12bc9894001807200040188043006e0ad4257803d0d5a06a201ec037007a0ad438386cd127a215a01ec2b5007a00ca021c0330012000401880390076010c034806310861f041548339061a0c7c03582f305ee08dc0e282bb0aa63502035c033000200e4004806900c6210c3e082a9067200c4021830d00120aec6a280a704f6057c0a082bb0a1e35141e380b480d300c467081e880870a9c15482e900790006019850f0a021be402184b921b6476c7208011054e031c0de828300d605042b880ed0d0204742fd8001010201a40ab80a909dd01a69a8828500d20492054c4e307d62002040c1410df20b2c16493dd0b3a0f42021c0370d5a00dc15a920f1b76215a01ec641036e1972019c12b007a0204653804f01ee047c01d8003006600dc0a4803c8067327c36280a30116037465581b5034e06b40218c5d189608ec0fb9105006500f6087803d034a25940ca80a9062a013c04581ff00be20820ffc04f0076075607b8003023e07520d2c1ff0196273a087c0370072080c10282ab061e06946b789cf2752043c9cd401b823e006a102c203006e0aac0d28329139d080e01b896523da014c018803f806e1d043dd8eb3226a00dc3a0830f0d5a003425793950d962444331823105220a9a003c03f000d00160028006838f071c003404b8096001a024c049000d043e08780068137026c003404f809e001a036c06d000d03de07b800681f703ec0034085810a001a100c63f000d05ae0b5800681cf039c003402f805e001a06ec0dd000d053e0a7800680c3018400341ff93ba001a03cc079000d003e0078006807b00f400341ef84ca001a067c0cf000d007600e8006819b033400340c98192001a0f6c565000d048e091800683d720ac00341e98f1a) (ReplayFast.packedGroup 6 0x176400a81f5012613d490d8811107a012c03d401583ea024c27a801b0c0a008401b921b102220f400a85d900f5005604b80050262006c3128627004200dc0fa84a7002200c404984f52436203c40380270046006400b800306ae05d40b083fb0256005405c40278cc616ec86582a6804707d404984f5004200dc90d880f100e202c3d480050262004401886f30d5a006c3138625012e0c3439b8023133223ec15385bb01aa3b74081402381e60142010c0050262006c302800303ea12a40108f9503da00c2010c005065204c200dc019000600149cc8130803300140988003019602ea00bc37503ea465c40587e5002e045c02590a4802f00640fa8003000a04c408f80bb002a4e641f88017001a045200bc483002e00c200cc1f5232e202c3f28493092a000c0028131010a045c1948ea107ee401a001c01b0006006401881c7000a04c40048037001e0ab401880df1a8a00760508117019e00140988009006e012c77f8201011234ea00dc1970006006401880df001e00140988009006e144c00d84b109fe0ab476b87851dca04dc0618d448037000c00c803109fa00140988009006e26640e081d10036031c02d401b800a04c400480370d5a006c02f90268037058c0d9835d01b5006604b80050262036407480ed0a321bcc0c184790a02002401b81970136045c31380410b7626648a082a6800705c40014017818a062a001c01903ea465c408883d101a39643ee880b1bbe001409880170d76024c27a8197194e3b9426784d1000600c400780df0e121c3c1e9835f133212d40914003800a04c400686850006457c4cc401983ea465c4058ddf0126065c0b88ca702a602e44168116802f07d404984f5032e00dc008921b0d5a00c4405880f001a1ea44038eb302e20ab44fd8da3194e042c3318003241a266400b8453054d005e148823106360a6a00ac1f5012613d401b921b101e201c0e640138026000c0c840058032005408b800500e2065c0828118802b005c00a80050e5601246c185210a4604a407f82d902d601940018b5f037206b46bc81b51b12339c1af8d4700ea09444cc803710d20a9a00bc0970e5618140608017025203fc2568065030200dc0cf886d10de3acc41e813503420a840848030802f181400a801d006e006c0cf886f107a05fc0df8016803b1cac06091db0062062406f8d8080371aac362803101be04bc7e3823c802b00143958403007203440678119023e00548ed801b006e1aac00e83c300420ffc0f880348043065c39580a504f6053416d81d8803b034401c840300410056068818f019e100c01880df002a00dc2928fc709ae26640a7860502dd00562018fc700621bac06f800f1332208c153801d0d26005200ec0d101160072010c05701dd007606780d1080600cc778813e802b034420180b7006642ac05e8066800b0074002840301a204f2002c72b000a065c02480150062037c766886f107a01ea00ac01d000a065c382800d002a1aac0f58114803b00140cb8fdb03e90016002801983ea024c254851f101639cc0cf40058282001400c80cf022e0c740cd8089194d006609480bb283205da002c72b007e0c740028019003a48fa00cc039006200540f1817d002f165400d40058e56001408b82bf037600560188e41006d004600c81f5002a037c00b80110452034c657824b0192000c64f819d054e0bbc0c987b10b82312a008c0170436082c00a809309fa037c0ee831b232e202c4068ddf0fba052c09984cf027604e405783d307b200b43a3875f012a03240088d80802f00dc9868015806e024c27e80df2436204441e801700f6008400a8196804318149d480e7017607240a84017812613f490d8811107a00040d08197013a0122008c0f9195d003e0db80110062003c02c8017004200440188023000606d408a80010072071c06f8b5300ca06ca011c01700420d740088031054203ec01d8111057613f401b80750d5a063c484899909fe06d40d980cf022e0efc0c283d2802f008400b8011007200c40078023002200c411084d2802f00440188027035604540b3807f002e062a011c00301f900860088031001e008c06f802b036200a44cc802f006e01646c780210ce202cc13e82a6805f003c7da81f501260a840e787728057003c01480110062037c09381b500b233946bb80210f9500a600880310046037c00784590086363a011c0310033000400ac0990229004606481f3002215cc06480030056003c01e8bed01ca011408a8e0d0029004600c80290056008c06485d90062003c000803909fa06640ed80631072210472c8e99005e00447da8009133204c433a86690cf205940a381e710061ebc1774043847a266415d8679054d00a60158023019200c400782a1015a00a401b8075007a0454000823d1f6a02cc23881cf03e900f606480030016012c00081148053013c01580ad036e008c0418031001e19e43388037005215cc01e8043008e0b0c131824d059a4a1c16940438062003c02640298062008c01580ad036e003c0218047005101361748999096a014c3b94047819219c401b8679009a0062014c02b015a010c06b85cd0b7a008c018866b0afa15640db804704be098c1268029059a041c16940478192176466b8cbb0ec60d4c0bd80770f39010e01180830192000c02182c304c2092460992871985)) (q (ReplayFast.packedGroup 3 0x3600380050262002401b82ad019e1c1400780df038e022400e8d38800f000c0fa8093002e00540038031002200349ba4011802a045c0fa804b11bd003606f811703ea20343ee810106ba204441e800502620044051800d01c2064407b80e301ea131a006c5950096075a003c1f50006001c0098037012613d490d880f100e3acc40687dd1016001409886f3001a005408b850703b606647ad8da3164240640aa815b0cc6009417085031332112c333845b021a11b408083d506f205143a680910229004e0028ee90261001e0068015022e005c0fa80050262176400c80372166012c00381c311be028c03780128033) (q (ReplayFast.packedGroup 2 0x60008003800a04c40038009006e000c005806d1332114427f8087001600140988007001200dc00181810231002e0038003000a04c40c7800b0062036471a904d0bb2046407f81c3022d002e003818f000a04c400480030e0a037c007800d023e03fc0bb8039002234e4005812d0372007a008c2ad006d) (ReplayFast.packedGroup 0 0xc000803b0229)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32918 : (runProg 6 (evenMask 217) (s32918,get4 s32918 0) p32918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h38 h64 h76 h78 h84 h87 h88 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s32918 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1141,Z5499,Z1141,Z1141⟩,⟨Z2048,(R Z7177 u16 16),Z2048,Z2048⟩,(R Z2785 u102 102)⟩,⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,Z6112,Z1349,Z1349⟩,⟨(R u107 Z2227 107),(R Z7356 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2973⟩,⟨⟨(R Z429 u11 11),Z4584,(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R u93 Z1554 93),Z6638,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2358 109),(R (R Z7604 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5101 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z6933,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,⟨(R u88 Z1241 88),Z5770,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u38 Z2064 38),Z7255,(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z2819⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4152 u14 14) u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1413,(R Z6244 u16 16),Z1413,Z1413⟩,⟨(R u43 Z2245 43),(R Z7383 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2995⟩,⟨⟨(R Z510 u78 78),(R (R Z4753 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u23 Z1592 23),(R Z6732 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2476,Z7699,Z2476,Z2476⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5155 u14 14) u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1867,Z6997,Z1867,Z1867⟩,(R Z2652 u20 20),Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1310,Z5841,Z1310,Z1310⟩,⟨(R Z2096 u102 102),(R Z7298 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z348,(R (R Z4174 u14 14) u78 78),Z348,Z348⟩,⟨(R u93 Z1493 93),(R (R Z6346 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),Z7434,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4835,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1654,Z6812,Z1654,Z1654⟩,⟨(R u113 Z2512 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3263⟩,⟨⟨(R Z1067 u29 29),(R (R Z5179 u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,(R u49 Z2688 49),Z3619⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3875,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1326,Z6046,Z1326,Z1326⟩,⟨Z2178,(R Z7322 u16 16),Z2178,Z2178⟩,Z2942⟩,⟨⟨(R u88 Z385 88),Z4240,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1517 93),Z6534,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2321 109),Z7479,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z774,(R (R Z5066 u14 14) u78 78),Z774,Z774⟩,⟨(R u38 Z1743 38),(R (R Z6883 u64 64) u128 128),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u49 Z2528 49),Z7791,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3378⟩,⟨⟨(R u88 Z1123 88),Z5218,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2017,Z7125,Z2017,Z2017⟩,(R u38 Z2746 38),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1161 23),Z5611,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u38 Z2052 38),(R Z7183 u16 16),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R u23 Z2791 23)⟩,⟨⟨(R u65 Z237 65),(R (R Z4124 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1353,Z6160,Z1353,Z1353⟩,⟨(R u107 Z2232 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2979⟩,⟨⟨(R u65 Z446 65),Z4616,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1563,Z6694,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7618,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z904 u20 20),(R (R Z5121 u14 14) u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1841,Z6941,Z1841,Z1841⟩,⟨(R u113 Z2612 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5777,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2068,Z7276,Z2068,Z2068⟩,Z2834⟩,⟨⟨(R u23 Z308 23),(R (R Z4156 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 (R u12 Z1419 12) 27),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7388 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2999⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4761 u14 14) u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1614 93),(R Z6765 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2484 u128 128),(R (R Z7732 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5160 u14 14) u78 78),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1876,Z7003,Z1876,Z1876⟩,Z2662,Z3572⟩⟩,⟨⟨⟨Z87,Z3848,Z87,Z87⟩,⟨Z1314,Z5855,Z1314,Z1314⟩,⟨(R Z2101 u102 102),(R Z7305 u16 16),(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z2867⟩,⟨⟨(R Z352 u87 87),(R (R Z4178 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1498 93),Z6386,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2307 45),Z7447,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3067⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4866,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u88 Z1662 88),Z6851,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2516 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3323⟩,⟨⟨Z1095,(R (R Z5183 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u38 Z1949 38),(R (R Z7035 u64 64) u128 128),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u113 Z2712 113),Z3637⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3881,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1336,Z6072,Z1336,Z1336⟩,⟨Z2201,(R Z7327 u16 16),Z2201,Z2201⟩,Z2952⟩,⟨⟨(R u88 Z389 88),Z4356,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1532,(R (R Z6566 u64 64) u128 128),Z1532,Z1532⟩,⟨(R u109 Z2325 109),(R (R Z7488 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨Z813,(R (R Z5070 u14 14) u78 78),Z813,Z813⟩,⟨Z1773,(R Z6917 u16 16),Z1773,Z1773⟩,⟨(R u113 Z2549 113),Z7797,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3397⟩,⟨⟨Z1127,Z5273,Z1127,Z1127⟩,⟨Z2022,Z7149,Z2022,Z2022⟩,(R u38 Z2754 38),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1165 23),Z5622,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2056,Z7192,Z2056,Z2056⟩,(R u23 Z2797 23)⟩,⟨⟨(R u38 Z251 38),(R (R Z4132 u14 14) u78 78),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1358,Z6190,Z1358,Z1358⟩,⟨(R u107 Z2236 107),(R Z7366 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2986⟩,⟨⟨(R u12 Z475 12),Z4692,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u27 Z1578 27),(R (R Z6708 u64 64) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7623,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3183⟩,⟨⟨Z908,(R (R Z5125 u14 14) u78 78),Z908,Z908⟩,⟨Z1850,Z6961,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z5786,Z1254,Z1254⟩,⟨Z2082,(R (R Z7286 u64 64) u128 128),Z2082,Z2082⟩,(R Z2838 u87 87)⟩,⟨⟨(R u23 Z320 23),(R (R Z4166 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1426,Z6306,Z1426,Z1426⟩,⟨(R u107 Z2269 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R Z4765 u14 14) u78 78),(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6770 u16 16),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2496 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z1029 84),(R (R Z5164 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1884,(R (R Z7008 u64 64) u128 128),Z1884,Z1884⟩,(R u84 Z2669 84),Z3601⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1318,Z5994,Z1318,Z1318⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u88 Z2873 88)⟩,⟨⟨Z360,(R (R Z4182 u14 14) u78 78),Z360,Z360⟩,⟨(R u93 Z1506 93),Z6440,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2311 45),Z7456,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3076⟩,⟨⟨Z752,Z4884,Z752,Z752⟩,⟨(R Z1674 u128 128),(R (R Z6868 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2520 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3328⟩,⟨⟨Z1103,(R (R Z5187 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u38 Z1962 38),(R Z7059 u16 16),(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R u113 Z2719 113),Z3652⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3885,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1341,Z6086,Z1341,Z1341⟩,⟨Z2205,(R Z7343 u16 16),Z2205,Z2205⟩,Z2959⟩,⟨⟨(R u88 Z395 88),Z4462,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1541 u29 29),Z6592,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨Z2329,Z7536,Z2329,Z2329⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z5092 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1781,(R Z6922 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3417⟩,⟨⟨(R u88 Z1133 88),Z5296,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2028,Z7159,Z2028,Z2028⟩,Z2771,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5756,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u38 Z2060 38),Z7242,(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2808⟩,⟨⟨(R Z294 u78 78),(R (R Z4140 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 (R Z1381 u11 11) 27),Z6226,(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨(R u107 Z2241 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2990⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4720,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1582,Z6722,Z1582,Z1582⟩,⟨(R Z2456 u64 64),(R (R Z7631 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3202⟩,⟨⟨Z934,(R (R Z5151 u14 14) u78 78),Z934,Z934⟩,⟨Z1859,Z6967,Z1859,Z1859⟩,Z2639,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1304 u91 91),Z5802,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2092,(R Z7293 u16 16),Z2092,Z2092⟩,Z2843⟩,⟨⟨Z333,(R (R Z4170 u14 14) u78 78),Z333,Z333⟩,⟨Z1452,Z6328,Z1452,Z1452⟩,⟨(R u107 Z2274 107),Z7414,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u45 Z631 45),Z4780,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z7755,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5175 u14 14) u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1888,(R (R Z7021 u64 64) u128 128),Z1888,Z1888⟩,(R u84 Z2674 84),Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,Z6032,Z1322,Z1322⟩,⟨Z2155,(R Z7316 u16 16),Z2155,Z2155⟩,(R u88 Z2885 88)⟩,⟨⟨Z380,(R (R Z4188 u14 14) u78 78),Z380,Z380⟩,⟨(R u93 Z1513 93),Z6506,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2316 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3093⟩,⟨⟨Z758,(R (R Z5058 u14 14) u78 78),Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6879,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7786 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩,⟨⟨Z1113,(R (R Z5191 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u38 Z1967 38),Z7078,(R u38 Z1967 38),(R u38 Z1967 38)⟩,Z2734,Z3660⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3980 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1345,(R (R Z6097 u64 64) u128 128),Z1345,Z1345⟩,⟨(R u43 Z2216 43),(R Z7351 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2965⟩,⟨⟨(R u88 Z399 88),Z4568,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u93 Z1547 93),(R (R Z6599 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7593,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5097 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1802 43),(R Z6927 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩,⟨⟨(R u88 Z1137 88),Z5491,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2043,(R (R Z7171 u64 64) u128 128),Z2043,Z2043⟩,(R Z2781 u102 102),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z5503,Z1146,Z1146⟩,⟨Z2049,(R Z7178 u16 16),Z2049,Z2049⟩,(R Z2786 u102 102)⟩,⟨⟨(R u65 Z231 65),Z4036,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1350,Z6116,Z1350,Z1350⟩,⟨(R u107 Z2228 107),(R Z7357 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2975⟩,⟨⟨(R u65 Z434 65),Z4588,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1556,(R (R Z6650 u64 64) u128 128),Z1556,Z1556⟩,⟨(R u109 Z2361 109),(R (R Z7611 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5117 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z6936,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1242 88),Z5772,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u38 Z2065 38),(R (R Z7256 u64 64) u128 128),(R u38 Z2065 38),(R u38 Z2065 38)⟩,Z2821⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4153 u14 14) u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1414 27),(R Z6264 u16 16),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7384 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2996⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4755 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1601 93),Z6742,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨Z2479,(R (R Z7704 u64 64) u128 128),Z2479,Z2479⟩,(R Z3207 u128 128)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5156 u14 14) u78 78),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1870,Z6999,Z1870,Z1870⟩,(R Z2653 u20 20),Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1311,Z5843,Z1311,Z1311⟩,⟨(R Z2097 u102 102),(R Z7300 u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z349 u87 87),(R (R Z4175 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1494 93),(R (R Z6348 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2301 45),Z7438,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4859,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 Z1656 88),(R (R Z6847 u64 64) u128 128),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2513 113),Z7763,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3317⟩,⟨⟨(R u93 Z1076 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1930 109),Z7027,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2694 49),Z3620⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3876,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1327,Z6048,Z1327,Z1327⟩,⟨Z2198,(R Z7323 u16 16),Z2198,Z2198⟩,Z2946⟩,⟨⟨Z386,Z4246,Z386,Z386⟩,⟨(R u93 Z1518 93),Z6542,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2322 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3102⟩,⟨⟨Z776,(R (R Z5067 u14 14) u78 78),Z776,Z776⟩,⟨Z1755,(R Z6901 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R (R Z7793 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3392⟩,⟨⟨(R u88 Z1124 88),Z5219,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2018,Z7134,Z2018,Z2018⟩,(R u38 Z2748 38),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1162 23),Z5612,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u38 Z2053 38),(R Z7184 u16 16),(R u38 Z2053 38),(R u38 Z2053 38)⟩,Z2792⟩,⟨⟨(R u65 Z239 65),(R (R Z4129 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1354,(R (R Z6166 u64 64) u128 128),Z1354,Z1354⟩,⟨(R u107 Z2233 107),(R Z7363 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2983⟩,⟨⟨Z459,Z4620,Z459,Z459⟩,⟨(R Z1571 u78 78),(R (R Z6698 u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7619,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z905 u20 20),(R (R Z5122 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1844,Z6942,Z1844,Z1844⟩,⟨(R u113 Z2613 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5779,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2069,(R (R Z7277 u64 64) u128 128),Z2069,Z2069⟩,(R Z2835 u87 87)⟩,⟨⟨Z309,(R (R Z4162 u14 14) u78 78),Z309,Z309⟩,⟨(R u27 Z1420 27),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u43 Z2250 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u12 Z579 12),(R (R Z4762 u14 14) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z6766 u16 16),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R Z2485 u128 128),(R (R Z7740 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3211⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z5161 u14 14) u78 78),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1878,Z7004,Z1878,Z1878⟩,(R u84 Z2663 84),Z3575⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1315,Z5858,Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2869⟩,⟨⟨Z353,(R (R Z4179 u14 14) u78 78),Z353,Z353⟩,⟨(R u93 Z1500 93),Z6392,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2308 45),Z7449,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4869,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1663,(R (R Z6855 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2517 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3324⟩,⟨⟨Z1100,(R (R Z5184 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u38 Z1955 38),(R (R Z7036 u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R u113 Z2713 113),Z3639⟩⟩,⟨⟨⟨Z180,Z3882,Z180,Z180⟩,⟨Z1337,Z6074,Z1337,Z1337⟩,⟨Z2202,(R Z7328 u16 16),Z2202,Z2202⟩,Z2953⟩,⟨⟨(R u88 Z391 88),Z4364,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1534,Z6572,Z1534,Z1534⟩,⟨(R u109 Z2326 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z823,(R (R Z5071 u14 14) u78 78),Z823,Z823⟩,⟨(R Z1778 u102 102),(R Z6918 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2550 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩,⟨⟨Z1128,Z5275,Z1128,Z1128⟩,⟨Z2023,(R (R Z7151 u64 64) u128 128),Z2023,Z2023⟩,Z2756,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1166 23),Z5642,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2057,Z7196,Z2057,Z2057⟩,(R u23 Z2802 23)⟩,⟨⟨(R u38 Z263 38),(R (R Z4137 u14 14) u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1359,Z6194,Z1359,Z1359⟩,⟨(R u107 Z2238 107),(R Z7368 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2987⟩,⟨⟨(R Z484 u14 14),Z4696,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1579 27),(R (R Z6710 u64 64) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7626 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z920 84),(R (R Z5126 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1853,Z6962,Z1853,Z1853⟩,Z2626,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1270 27),Z5797,(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨Z2083,(R (R Z7289 u64 64) u128 128),Z2083,Z2083⟩,(R Z2839 u87 87)⟩,⟨⟨Z328,(R (R Z4167 u14 14) u78 78),Z328,Z328⟩,⟨(R u12 Z1429 12),Z6314,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u107 Z2270 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u12 (R Z589 u11 11) 12),(R (R Z4766 u14 14) u78 78),(R u12 (R Z589 u11 11) 12),(R u12 (R Z589 u11 11) 12)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z6773 u16 16),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z7750,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u84 Z1031 84),(R (R Z5172 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1885,(R (R Z7015 u64 64) u128 128),Z1885,Z1885⟩,Z2671,Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1319,Z6014,Z1319,Z1319⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7311 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u88 Z2876 88)⟩,⟨⟨Z366,(R (R Z4183 u14 14) u78 78),Z366,Z366⟩,⟨(R u93 Z1507 93),(R (R Z6446 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2312 45),Z7457,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z753,Z4885,Z753,Z753⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6870,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z7782,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3337⟩,⟨⟨Z1104,(R (R Z5188 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u38 Z1964 38),(R Z7062 u16 16),(R u38 Z1964 38),(R u38 Z1964 38)⟩,(R u113 Z2720 113),Z3653⟩⟩,⟨⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1342,Z6090,Z1342,Z1342⟩,⟨Z2206,(R Z7344 u16 16),Z2206,Z2206⟩,Z2962⟩,⟨⟨(R u88 Z396 88),Z4464,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1542 u14 14) u29 29),Z6594,(R (R Z1542 u14 14) u29 29),(R (R Z1542 u14 14) u29 29)⟩,⟨(R u45 Z2330 45),(R (R Z7538 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z827 u78 78),(R (R Z5093 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1782 u102 102),(R Z6923 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2554 113),Z7819,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3418⟩,⟨⟨(R u88 Z1134 88),Z5301,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2032,Z7160,Z2032,Z2032⟩,Z2773,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5757,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u38 Z2061 38),(R (R Z7247 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2815⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4149 u14 14) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u27 (R Z1383 u11 11) 27),(R (R Z6229 u64 64) u128 128),(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨Z2242,(R Z7377 u16 16),Z2242,Z2242⟩,Z2991⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4724,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z6724,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R Z2457 u16 16),(R (R Z7632 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3203⟩,⟨⟨Z936,(R (R Z5152 u14 14) u78 78),Z936,Z936⟩,⟨Z1862,(R (R Z6970 u64 64) u128 128),Z1862,Z1862⟩,Z2645,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z5807,Z1307,Z1307⟩,⟨Z2093,(R Z7294 u16 16),Z2093,Z2093⟩,Z2846⟩,⟨⟨Z335,(R (R Z4171 u14 14) u78 78),Z335,Z335⟩,⟨(R u84 Z1454 84),Z6334,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u107 Z2276 107),Z7417,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u45 Z633 45),Z4782,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6789,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z7756,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u84 Z1039 84),(R (R Z5176 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1889,Z7022,Z1889,Z1889⟩,Z2675,Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,Z6034,Z1323,Z1323⟩,⟨Z2175,(R Z7318 u16 16),Z2175,Z2175⟩,(R Z2887 u128 128)⟩,⟨⟨Z381,Z4202,Z381,Z381⟩,⟨(R u93 Z1514 93),Z6518,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2317 109),Z7475,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3094⟩,⟨⟨Z767,(R (R Z5060 u14 14) u78 78),Z767,Z767⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6880 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z7787,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩,⟨⟨Z1114,(R (R Z5192 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u38 Z1969 38),(R (R Z7081 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,Z2736,Z3671⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1346,(R (R Z6098 u64 64) u128 128),Z1346,Z1346⟩,⟨(R u43 Z2222 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2968⟩,⟨⟨Z401,Z4576,Z401,Z401⟩,⟨(R u93 Z1549 93),(R (R Z6600 u64 64) u128 128),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 Z2335 45),(R (R Z7596 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5098 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1807,(R Z6928 u16 16),Z1807,Z1807⟩,⟨(R u113 Z2558 113),Z7833,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3436⟩,⟨⟨Z1138,Z5493,Z1138,Z1138⟩,⟨Z2044,(R Z7173 u16 16),Z2044,Z2044⟩,Z2782,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1159 23),Z5505,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u38 Z2050 38),(R Z7179 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2787⟩,⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1351,Z6140,Z1351,Z1351⟩,⟨(R u107 Z2229 107),(R Z7358 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2976⟩,⟨⟨(R u65 Z437 65),Z4596,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1558,(R (R Z6670 u64 64) u128 128),Z1558,Z1558⟩,⟨(R (R Z2381 u78 78) u102 102),Z7612,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5118 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),Z6937,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1243 88),Z5774,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2066,Z7259,Z2066,Z2066⟩,Z2827⟩,⟨⟨Z300,(R (R Z4154 u14 14) u78 78),Z300,Z300⟩,⟨(R u27 (R u12 Z1416 12) 27),(R Z6270 u16 16),(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u43 Z2247 43),(R Z7385 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2997⟩,⟨⟨(R u107 Z551 107),(R (R Z4758 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1602 93),Z6760,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R Z2482 u128 128),Z7721,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5158 u14 14) u78 78),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1874,(R (R Z7000 u64 64) u128 128),Z1874,Z1874⟩,(R Z2654 u20 20),Z3559⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1312,Z5845,Z1312,Z1312⟩,⟨(R Z2098 u102 102),(R Z7301 u16 16),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R Z350 u87 87),(R (R Z4176 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u93 Z1495 93),Z6366,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2305 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3052⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4863,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1657,Z6849,Z1657,Z1657⟩,⟨(R u113 Z2514 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3319⟩,⟨⟨(R u93 Z1077 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1931 109),(R (R Z7030 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2705,Z3632⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3878,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1334,Z6058,Z1334,Z1334⟩,⟨Z2199,(R Z7325 u16 16),Z2199,Z2199⟩,Z2947⟩,⟨⟨(R u88 Z387 88),Z4248,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1519,Z6554,Z1519,Z1519⟩,⟨(R u109 Z2323 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z811,(R (R Z5068 u14 14) u78 78),Z811,Z811⟩,⟨Z1771,Z6908,Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R (R Z7795 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3394⟩,⟨⟨(R u88 Z1125 88),Z5221,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2020,Z7141,Z2020,Z2020⟩,Z2749,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1163 23),Z5614,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2054,(R Z7186 u16 16),Z2054,Z2054⟩,Z2795⟩,⟨⟨Z244,(R (R Z4130 u14 14) u78 78),Z244,Z244⟩,⟨Z1355,Z6174,Z1355,Z1355⟩,⟨(R u107 Z2234 107),(R Z7364 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2984⟩,⟨⟨(R u12 Z463 12),Z4684,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1572,(R (R Z6700 u64 64) u128 128),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7620,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z906 u20 20),(R (R Z5123 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1847,(R (R Z6945 u64 64) u128 128),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1247 88),Z5781,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2080,Z7281,Z2080,Z2080⟩,(R Z2836 u87 87)⟩,⟨⟨(R u23 Z310 23),(R (R Z4164 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 (R u12 Z1423 12) 27),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7393 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R Z4763 u14 14) u78 78),(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨Z1625,(R Z6768 u16 16),Z1625,Z1625⟩,⟨(R Z2486 u128 128),Z7741,(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5162 u14 14) u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1879,Z7005,Z1879,Z1879⟩,Z2665,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,Z5864,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u88 Z2870 88)⟩,⟨⟨Z354,(R (R Z4180 u14 14) u78 78),Z354,Z354⟩,⟨(R u93 Z1501 93),(R (R Z6398 u64 64) u128 128),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2309 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4871,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u88 Z1665 88),Z6857,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2518 113),Z7776,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3325⟩,⟨⟨Z1101,(R (R Z5185 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u38 Z1956 38),(R Z7053 u16 16),(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R u113 Z2714 113),Z3641⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3883,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1338,Z6078,Z1338,Z1338⟩,⟨Z2203,(R Z7330 u16 16),Z2203,Z2203⟩,Z2957⟩,⟨⟨(R u88 Z393 88),Z4448,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1537,Z6574,Z1537,Z1537⟩,⟨(R u109 Z2327 109),Z7525,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z5072 u14 14) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R Z1779 u102 102),(R Z6919 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2551 113),Z7805,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3401⟩,⟨⟨Z1131,Z5281,Z1131,Z1131⟩,⟨Z2025,Z7152,Z2025,Z2025⟩,Z2762,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1167 23),Z5650,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2058,(R (R Z7201 u64 64) u128 128),Z2058,Z2058⟩,(R u23 Z2805 23)⟩,⟨⟨(R Z268 u14 14),(R (R Z4138 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u27 Z1362 27),Z6198,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2239 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2988⟩,⟨⟨Z495,Z4708,Z495,Z495⟩,⟨(R u23 Z1580 23),(R (R Z6712 u64 64) u128 128),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7628,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3193⟩,⟨⟨(R u84 Z923 84),(R (R Z5148 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1856,Z6965,Z1856,Z1856⟩,Z2628,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1279 u29 29),Z5798,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2084,(R (R Z7291 u64 64) u128 128),Z2084,Z2084⟩,Z2840⟩,⟨⟨Z330,(R (R Z4168 u14 14) u78 78),Z330,Z330⟩,⟨(R u12 Z1432 12),Z6320,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2271 107),(R (R Z7410 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R Z4767 u14 14) u78 78),(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6774 u16 16),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3237⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5173 u14 14) u78 78),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1886,Z7016,Z1886,Z1886⟩,(R u84 Z2672 84),Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1320,(R (R Z6025 u64 64) u128 128),Z1320,Z1320⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7314 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u88 Z2879 88)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4184 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1509 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2314 109),(R (R Z7460 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z755,Z4887,Z755,Z755⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6873 u64 64) u128 128),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2522,Z7783,Z2522,Z2522⟩,Z3339⟩,⟨⟨Z1105,(R (R Z5189 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u38 Z1965 38),(R Z7065 u16 16),(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R u113 Z2725 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z3978 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z6092,Z1343,Z1343⟩,⟨(R u43 Z2212 43),(R Z7347 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2963⟩,⟨⟨Z397,Z4466,Z397,Z397⟩,⟨(R (R Z1544 u14 14) u29 29),(R (R Z6597 u64 64) u128 128),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7556 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z5095 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1784,(R Z6925 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3432⟩,⟨⟨(R u88 Z1135 88),Z5441,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2038,(R (R Z7162 u64 64) u128 128),Z2038,Z2038⟩,Z2775,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5759,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u38 Z2062 38),Z7248,(R u38 Z2062 38),(R u38 Z2062 38)⟩,Z2816⟩,⟨⟨(R Z296 u102 102),(R (R Z4150 u14 14) u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u27 (R Z1384 u11 11) 27),(R (R Z6230 u64 64) u128 128),(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u43 Z2243 43),(R Z7379 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2993⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4732,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6725,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7688,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3204⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R (R Z5153 u14 14) u78 78),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1863,(R (R Z6991 u64 64) u128 128),Z1863,Z1863⟩,(R Z2650 u20 20),Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1308,Z5809,Z1308,Z1308⟩,⟨Z2094,(R Z7296 u16 16),Z2094,Z2094⟩,Z2852⟩,⟨⟨Z341,(R (R Z4172 u14 14) u78 78),Z341,Z341⟩,⟨(R u84 Z1457 84),Z6338,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2294 u76 76),Z7419,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u109 Z657 109),Z4810,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1652,(R (R Z6792 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u113 Z2510 113),Z7757,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1042,(R (R Z5177 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1890,Z7023,Z1890,Z1890⟩,Z2681,Z3617⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z1324,(R Z6038 u16 16),Z1324,Z1324⟩,⟨Z2176,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2176,Z2176⟩,(R u49 Z2902 49)⟩,⟨⟨(R u88 Z382 88),Z4220,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1515 93),(R (R Z6530 u64 64) u128 128),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2319 109),Z7476,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z772,(R (R Z5063 u14 14) u78 78),Z772,Z772⟩,⟨Z1731,Z6881,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z7788,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3373⟩,⟨⟨Z1115,Z5213,Z1115,Z1115⟩,⟨Z1996,Z7092,Z1996,Z1996⟩,(R u38 Z2737 38),Z3672⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1347,(R (R Z6100 u64 64) u128 128),Z1347,Z1347⟩,⟨(R u43 (R Z2225 u11 11) 43),(R Z7353 u16 16),(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,Z2970⟩,⟨⟨(R u1 Z411 1),Z4577,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u93 Z1550 93),Z6620,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7599,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5099 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6930 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z7834,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3437⟩,⟨⟨Z1139,Z5494,Z1139,Z1139⟩,⟨Z2046,(R Z7174 u16 16),Z2046,Z2046⟩,(R Z2783 u102 102),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1160 23),Z5507,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u38 Z2051 38),(R Z7181 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2789⟩,⟨⟨(R u65 Z233 65),(R (R Z4122 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1352,Z6148,Z1352,Z1352⟩,⟨(R u107 Z2230 107),(R Z7360 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2978⟩,⟨⟨(R u65 Z440 65),Z4600,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1560,(R (R Z6686 u64 64) u128 128),Z1560,Z1560⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7617 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3176⟩,⟨⟨Z883,(R (R Z5120 u14 14) u78 78),Z883,Z883⟩,⟨Z1837,Z6940,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5776,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2067,(R (R Z7264 u64 64) u128 128),Z2067,Z2067⟩,Z2830⟩,⟨⟨Z305,(R (R Z4155 u14 14) u78 78),Z305,Z305⟩,⟨(R u27 Z1417 27),(R Z6272 u16 16),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u43 Z2248 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2998⟩,⟨⟨(R u107 Z556 107),(R (R Z4759 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R Z6764 u16 16),Z1608,Z1608⟩,⟨Z2483,(R (R Z7729 u64 64) u128 128),Z2483,Z2483⟩,Z3209⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5159 u14 14) u78 78),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1875,Z7002,Z1875,Z1875⟩,Z2659,Z3561⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1313,Z5852,Z1313,Z1313⟩,⟨(R Z2099 u102 102),(R Z7303 u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R Z351 u87 87),(R (R Z4177 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u93 Z1497 93),Z6372,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z7444,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3061⟩,⟨⟨Z724,Z4864,Z724,Z724⟩,⟨(R u88 Z1659 88),Z6850,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u113 Z2515 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3321⟩,⟨⟨(R Z1091 u87 87),(R (R Z5182 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1939 u102 102),(R (R Z7033 u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R u113 Z2708 113),Z3633⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1335,Z6062,Z1335,Z1335⟩,⟨Z2200,(R Z7326 u16 16),Z2200,Z2200⟩,Z2949⟩,⟨⟨Z388,Z4252,Z388,Z388⟩,⟨Z1530,Z6562,Z1530,Z1530⟩,⟨(R u109 Z2324 109),(R (R Z7487 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z812,(R (R Z5069 u14 14) u78 78),Z812,Z812⟩,⟨Z1772,(R (R Z6916 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3395⟩,⟨⟨Z1126,Z5271,Z1126,Z1126⟩,⟨Z2021,(R (R Z7144 u64 64) u128 128),Z2021,Z2021⟩,(R u38 Z2750 38),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1164 23),Z5615,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2055,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2055,Z2055⟩,(R u23 Z2796 23)⟩,⟨⟨Z247,(R (R Z4131 u14 14) u78 78),Z247,Z247⟩,⟨Z1356,Z6178,Z1356,Z1356⟩,⟨(R u107 Z2235 107),(R Z7365 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2985⟩,⟨⟨(R u12 Z474 12),Z4688,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z6706 u64 64) u128 128),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7622 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z907 u20 20),(R (R Z5124 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1849,(R (R Z6958 u64 64) u128 128),Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),Z5785,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2081,Z7285,Z2081,Z2081⟩,(R Z2837 u87 87)⟩,⟨⟨(R u23 Z317 23),(R (R Z4165 u14 14) u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u12 Z1425 12),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R Z4764 u14 14) u78 78),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨Z1626,(R Z6769 u16 16),Z1626,Z1626⟩,⟨(R u49 Z2490 49),Z7742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5163 u14 14) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1882,Z7007,Z1882,Z1882⟩,Z2668,Z3598⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,Z5957,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7309 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2872⟩,⟨⟨Z357,(R (R Z4181 u14 14) u78 78),Z357,Z357⟩,⟨(R u93 Z1503 93),Z6420,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2310 45),Z7455,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z750 u11 11),Z4872,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u88 Z1668 88),Z6865,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2519 113),Z7777,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3326⟩,⟨⟨Z1102,(R (R Z5186 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u38 Z1959 38),(R Z7054 u16 16),(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R u113 Z2718 113),Z3649⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3884,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1340,Z6080,Z1340,Z1340⟩,⟨Z2204,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2958⟩,⟨⟨Z394,Z4460,Z394,Z394⟩,⟨(R (R Z1540 u14 14) u29 29),Z6586,(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u109 Z2328 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5089 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R Z1780 u102 102),(R Z6921 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2552 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3412⟩,⟨⟨(R u88 Z1132 88),Z5283,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2026,Z7158,Z2026,Z2026⟩,Z2769,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1168 23),Z5755,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2059,Z7238,Z2059,Z2059⟩,(R u23 Z2807 23)⟩,⟨⟨Z285,(R (R Z4139 u14 14) u78 78),Z285,Z285⟩,⟨(R u27 Z1365 27),Z6218,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2240 107),(R Z7374 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2989⟩,⟨⟨Z505,Z4716,Z505,Z505⟩,⟨(R u23 Z1581 23),(R Z6715 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2435,(R (R Z7629 u64 64) u128 128),Z2435,Z2435⟩,Z3201⟩,⟨⟨(R u84 Z924 84),(R (R Z5150 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1858,Z6966,Z1858,Z1858⟩,Z2633,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1287 93),Z5800,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2085,(R (R Z7292 u64 64) u128 128),Z2085,Z2085⟩,Z2841⟩,⟨⟨Z331,(R (R Z4169 u14 14) u78 78),Z331,Z331⟩,⟨(R u84 Z1450 84),Z6326,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2273 107),Z7413,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z618,Z4775,Z618,Z618⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6775 u16 16),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z7754,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3255⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5174 u14 14) u78 78),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1887,Z7018,Z1887,Z1887⟩,(R u84 Z2673 84),Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R (R Z6026 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7315 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u88 Z2882 88)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4186 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1510 93),Z6498,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2315 109),Z7468,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3082⟩,⟨⟨Z756,Z4894,Z756,Z756⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6874,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),Z7784,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩,⟨⟨Z1112,(R (R Z5190 u14 14) u78 78),Z1112,Z1112⟩,⟨(R u38 Z1966 38),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,(R u113 Z2726 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3979 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1344,Z6094,Z1344,Z1344⟩,⟨(R u43 Z2213 43),(R Z7348 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2964⟩,⟨⟨(R u88 Z398 88),Z4556,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1546 93),(R (R Z6598 u64 64) u128 128),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2332 45),(R (R Z7563 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5096 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6926 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3433⟩,⟨⟨(R u88 Z1136 88),Z5490,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2041,(R (R Z7169 u64 64) u128 128),Z2041,Z2041⟩,Z2778,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5768,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u38 Z2063 38),Z7252,(R u38 Z2063 38),(R u38 Z2063 38)⟩,Z2818⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4151 u14 14) u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u27 (R Z1385 u11 11) 27),(R (R Z6232 u64 64) u128 128),(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u43 Z2244 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2994⟩,⟨⟨(R Z509 u76 76),(R (R Z4751 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u27 Z1591 27),(R (R Z6730 u64 64) u128 128),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7696 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R (R Z5154 u14 14) u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1864,Z6995,Z1864,Z1864⟩,(R Z2651 u20 20),Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1309,Z5838,Z1309,Z1309⟩,⟨Z2095,(R Z7297 u16 16),Z2095,Z2095⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z347 u87 87),(R (R Z4173 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1462 u76 76) u91 91),Z6340,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 Z2299 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z659 109),Z4812,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u88 Z1653 88),Z6811,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2511 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u23 Z1045 23),(R (R Z5178 u14 14) u78 78),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7024,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u49 Z2682 49),Z3618⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z1325,Z6042,Z1325,Z1325⟩,⟨Z2177,(R Z7321 u16 16),Z2177,Z2177⟩,(R u113 Z2928 113)⟩,⟨⟨Z384,Z4232,Z384,Z384⟩,⟨(R u93 Z1516 93),(R (R Z6532 u64 64) u128 128),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2320 109),(R (R Z7478 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z773,(R (R Z5064 u14 14) u78 78),Z773,Z773⟩,⟨(R u38 Z1742 38),(R (R Z6882 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2527 49),(R (R Z7790 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3375⟩,⟨⟨(R u88 Z1122 88),Z5215,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2006,Z7103,Z2006,Z2006⟩,(R u38 Z2742 38),Z3674⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4016,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1348,(R Z6108 u16 16),Z1348,Z1348⟩,⟨(R u107 Z2226 107),(R Z7355 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2971⟩,⟨⟨(R u1 Z414 1),Z4579,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1552 93),(R (R Z6628 u64 64) u128 128),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2356 109),Z7601,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5100 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3439⟩,⟨⟨Z1140,Z5495,Z1140,Z1140⟩,⟨Z2047,(R Z7175 u16 16),Z2047,Z2047⟩,(R Z2784 u102 102),Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32918 ok32918)

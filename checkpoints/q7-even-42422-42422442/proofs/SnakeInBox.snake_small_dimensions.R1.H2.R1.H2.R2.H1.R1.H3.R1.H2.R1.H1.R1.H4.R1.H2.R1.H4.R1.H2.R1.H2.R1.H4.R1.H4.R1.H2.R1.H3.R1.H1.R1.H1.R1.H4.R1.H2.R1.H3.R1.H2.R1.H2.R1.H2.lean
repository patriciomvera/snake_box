import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s34851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 900825488791502872) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893165191) (lf 950340894765252622) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 747687701318516772) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605869320014209030) (lf 774711505823563816) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 954875281792467020) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 14966784056) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590573) (lf 936856480001851440) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113810124972175) (lf 123158390112352) (lf 113810124972175) (lf 113810124972175)) (node (lf 352295) (lf 9298077842039919706156) (lf 352295) (lf 352295)) (node (lf 102762974726248130400632900) (lf 720654015100207116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389615731)) (node (node (lf 954862087049461892) (lf 1008906381753581584) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 1135030263614505056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 8781397854696597929998) (lf 2056395) (lf 2056395)) (lf 3408169))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 810740302507049000) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 950360686377500692) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 129753378816036) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261177481) (lf 100067639058484) (lf 110512261177481) (lf 110512261177481)) (node (lf 828755251310133384) (lf 864790095776350248) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405532684431) (lf 1071984269629177960) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958097) (lf 134152767569976) (lf 1958097) (lf 1958097))) (node (node (lf 26939175837705) (lf 1135023662652096579) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619602099) (lf 1008908583192756276) (lf 102816619602099) (lf 102816619602099)) (node (lf 1827033) (lf 10738565132) (lf 1827033) (lf 1827033)) (lf 16980599021)) (node (node (lf 31337759301641) (lf 9298077826646756917264) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 1135023666813173844) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 828750302298963988) (lf 15101305037) (lf 15101305037)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 102266662273076) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996939) (lf 130856850292846) (lf 5167996939) (lf 5167996939)) (node (lf 128108474212521) (lf 129753513033766) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476885643) (lf 12886392899) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 1008911880922333224) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 10738532360) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679253) (lf 8781695121958818873412) (lf 7852679253) (lf 7852679253))) (node (node (lf 114908697043081) (lf 810734804009386000) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864371) (lf 9298077846437966217268) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385289) (lf 936825693676109836) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 119307817394313) (lf 8264898033328603856920) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526433) (lf 1135030264285593696) (lf 12953526433) (lf 12953526433)) (node (lf 15101272225) (lf 7674674278363839266836) (lf 15101272225) (lf 15101272225)) (lf 3391829))) (node (node (node (lf 13356032135) (lf 98966986539060) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 12886425758) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 1044951123167608870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 134151828045866) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 116561320296532) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 927841590339813420) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085556881) (lf 93467615510536) (lf 123709085556881) (lf 123709085556881)) (lf 1135041812513980628)) (node (node (lf 3556974613) (lf 864785696119160848) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025317) (lf 116561118937172) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 134149814779916) (lf 680011) (lf 680011)) (lf 3473689)) (node (node (lf 12550627467) (lf 9297969744653746339864) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 1004403881100640264) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 11409817642) (lf 1990851) (lf 1990851)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 1008911879848591384) (lf 106113677861009) (lf 106113677861009)) (node (lf 40136939708425) (lf 1004393985898496014) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 93469494558756) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499207) (lf 927848736896958504) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 1008919576832639054) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898083468) (lf 14161576004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960527) (lf 1071986461069115440) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600770206283894702214) (lf 1135017070347386952) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 909355) (lf 105565331554356) (lf 909355) (lf 909355)) (node (lf 134705007206549) (lf 78074720927756) (lf 134705007206549) (lf 134705007206549)) (lf 16980598971)) (node (node (lf 1677910023) (lf 927843787484020752) (lf 1677910023) (lf 1677910023)) (node (lf 31339638497305) (lf 116561118969940) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810525) (lf 936826793187737614) (lf 1810525) (lf 1810525)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 878300893047848976) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 900812295054622760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 119310502109321) (lf 122606553661476) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 8560226089090658467876) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 107215270084660) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962468488) (lf 105565331456040) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125265038) (lf 6124949611188743929864) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1908945) (lf 130855037943876) (lf 1908945) (lf 1908945))) (node (node (lf 10035244958226898321416) (lf 1135030264486920288) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133603213615283) (lf 927847088434823220) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728711) (lf 90169349013516) (lf 1728711) (lf 1728711)) (lf 1139548161054703836)) (node (node (lf 10330573028832560988180) (lf 774706007527227416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495992472) (lf 954873085050912840) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 6567806583544469602324) (lf 16980353229) (lf 16980353229)) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 107214867202072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 927840489888661556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772278987) (lf 122606552743972) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 11408900138) (lf 7449976939) (lf 7449976939))) (node (node (lf 3020005387) (lf 113262785380430) (lf 3020005387) (lf 3020005387)) (node (lf 59926403964965) (lf 8265042157312772997160) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448525) (lf 6125057697579801018376) (lf 14027448525) (lf 14027448525)) (lf 7852564565)) (node (node (lf 7674566190327676371080) (lf 954849992085504016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339638464533) (lf 8265096207105371308084) (lf 31339638464533) (lf 31339638464533)) (node (lf 794713) (lf 97865930522636) (lf 794713) (lf 794713)) (lf 3326217)) (node (node (lf 7969714099905612644488) (lf 864785696656031768) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 9298113888429124780108) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 129752305074196) (lf 1892581) (lf 1892581)) (lf 3539285))) (node (node (node (lf 40133315338247) (lf 12483584158) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727112241189) (lf 116560716087380) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 14161362986) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590572) (lf 1062947375842476080) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774698310208405636) (lf 138551552852092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 105565599924268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027399313) (lf 1044909887320358920) (lf 14027399313) (lf 14027399313)) (lf 9298262528114529304756)) (node (node (lf 5704687637) (lf 864790094165737488) (lf 5704687637) (lf 5704687637)) (node (lf 1098979476296319140) (lf 954873084379824200) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696388744587329562) (lf 747685508603494414) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3391773)) (node (node (lf 156136825372692) (lf 918834389742878744) (lf 156136825372692) (lf 156136825372692)) (node (lf 7822338331541218279556) (lf 1044957718224109576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 127554087092272) (lf 7315726437) (lf 7315726437)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079192) (lf 8265060162915189489688) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 14161133582) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 6789203550022498926628) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84122371432581) (lf 107214598930476) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 1135030262003892320) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322785372643846045710) (lf 15571083368) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040943823) (lf 8707691962986127622194) (lf 16040943823) (lf 16040943823))) (node (node (lf 927828394254614662) (lf 1008918479804039244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449403407) (lf 954863188640956468) (lf 7449403407) (lf 7449403407)) (node (lf 9003002018649834406036) (lf 6567707499954620760076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072701)) (node (node (lf 12282175639) (lf 900825488254631952) (lf 12282175639) (lf 12282175639)) (node (lf 1405154423310975000) (lf 1008916280176803912) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 794717) (lf 107761669537806) (lf 794717) (lf 794717)) (lf 3227955))) (node (node (node (lf 4630683653) (lf 107215269789712) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 100067102146604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7969930299079227113608) (lf 14966587440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258185) (lf 936839987327270950) (lf 7047258185) (lf 7047258185))) (node (node (lf 2885787659) (lf 927848737702264884) (lf 2885787659) (lf 2885787659)) (node (lf 129204227498123) (lf 1135007172930797608) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412365) (lf 7231754255613330292744) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 134154378182736) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389090457605734408) (lf 6641512492847125954576) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213598867) (lf 7527172400960118521908) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023647) (lf 7674593209172499939340) (lf 2023647) (lf 2023647)) (lf 1843393)) (node (node (lf 88520954929289) (lf 105563720712216) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816351084699) (lf 954875284074168396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 801722100888240148) (lf 1843297) (lf 1843297)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 954852741401444376) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 12483739806) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162629) (lf 1004417077119418404) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 9002812842170206535722) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167521805) (lf 12886425635) (lf 5167521805) (lf 5167521805)) (node (lf 59926672416781) (lf 9298167911833444024360) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858284177) (lf 8560027915313891016712) (lf 114912858284177) (lf 114912858284177)) (lf 112434676543674628493180980)) (node (node (lf 936836693155217544) (lf 864783497095872528) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11363716797751741415444) (lf 109963646517320) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 15101272277) (lf 7674674273965792755724) (lf 15101272277) (lf 15101272277)) (lf 3440913)) (node (node (lf 7969822190145161560200) (lf 9297933715856727310360) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 55531042054213) (lf 9298167936022699835476) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 11007164452) (lf 1876131) (lf 1876131)) (lf 3375457))) (node (node (node (lf 40133852209157) (lf 109964250300488) (lf 40133852209157) (lf 40133852209157)) (node (lf 31338833174537) (lf 112163072229452) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724033677) (lf 122607894986800) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 1044936275599491120) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828891447050372) (lf 112163273834572) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288686607) (lf 1135009372222488620) (lf 3288686607) (lf 3288686607)) (node (lf 942163) (lf 107761266884616) (lf 942163) (lf 942163)) (lf 135805928259766)) (node (node (lf 117110136283283) (lf 7822230214356251344912) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 954875283403079756) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2056413) (lf 882793497424855054) (lf 2056413) (lf 2056413)) (lf 3522845)) (node (node (lf 88521357582479) (lf 1135007171857055768) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 1004392886252634124) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 13154648132) (lf 7852630117) (lf 7852630117)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 8265096191712208519192) (lf 319523) (lf 319523)) (node (lf 99135754527523827993837576) (lf 1071979316391034894) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 8560118002699601379364) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 107215270019116) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168319113) (lf 864785697729773608) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858300559) (lf 15973736558) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958125) (lf 107764488110136) (lf 1958125) (lf 1958125))) (node (node (lf 44531361898509) (lf 1135020368882270286) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 900822192135667764) (lf 26941055115281) (lf 26941055115281)) (node (lf 729111) (lf 738678309214519308) (lf 729111) (lf 729111)) (lf 1711436586065690716)) (node (node (lf 12282224791) (lf 1008911879311720464) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719529) (lf 954876383183142990) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 130851414065166) (lf 8389369933) (lf 8389369933)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 1134996725959720976) (lf 11074084997) (lf 11074084997)) (node (lf 99517145063557) (lf 954857689606422572) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443753096) (lf 116011631378500) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257833) (lf 8560118003799113007142) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624254603) (lf 1135006073083625524) (lf 13624254603) (lf 13624254603)) (node (lf 1053936882281627786) (lf 900825489865244712) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412305) (lf 78074452492296) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 134156257230956) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417992841) (lf 7379382255796850196496) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061901273685835922) (lf 9298059832039456702516) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 801717702841729036) (lf 2023575) (lf 2023575)) (lf 3318163)) (node (node (lf 119307817394325) (lf 819747501359038488) (lf 119307817394325) (lf 119307817394325)) (node (lf 137451504287898) (lf 1008919579114340430) (lf 137451504287898) (lf 137451504287898)) (node (lf 193520556802128) (lf 1062930883168043028) (lf 193520556802128) (lf 193520556802128)) (lf 3359055))) (node (node (node (lf 10134610055) (lf 1134996726496591896) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981128999074) (lf 113261912768590) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114947140) (lf 122606686961702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 114360618450986) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000834017446539126980612) (lf 109964250529864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 8264952087519248678956) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 91268592222216) (lf 123709085556937) (lf 123709085556937)) (lf 139104664461525)) (node (node (lf 12013756563) (lf 9297915697060171284496) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 138550948839548) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272217) (lf 114358605185036) (lf 15101272217) (lf 15101272217)) (lf 3293461)) (node (node (lf 10671579283) (lf 7527082313574408159256) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 1004392885984198664) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 91270202916902) (lf 1892515) (lf 1892515)) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 116561320067156) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 138551351296124) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 127558314950704) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 15570108464) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 116561118781524) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449485351) (lf 954868685662224428) (lf 7449485351) (lf 7449485351)) (node (lf 1990867) (lf 130851011411976) (lf 1990867) (lf 1990867)) (lf 206715971371064)) (node (node (lf 117110136283269) (lf 105565331259408) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 1008919578443251790) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 1071944681774759950) (lf 1826971) (lf 1826971)) (lf 3309861)) (node (node (lf 999887088878010510) (lf 927843788020891672) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13893181639) (lf 14161117196) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 15973220462) (lf 7852564517) (lf 7852564517)) (lf 3408249))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 918839887301017624) (lf 106113677910161) (lf 106113677910161)) (node (lf 15503777927) (lf 116009215311886) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 6789149506826970382372) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869320014209028) (lf 107214598897704) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 1008918477321011276) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707800064226900869260) (lf 936849883133509688) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 1044942872669356080) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955787) (lf 138551552901244) (lf 113810124955787) (lf 113810124955787)) (node (lf 2886000655) (lf 9298113870836938735660) (lf 2886000655) (lf 2886000655)) (node (lf 102762089264516544363790356) (lf 6124958620587021942796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389615723)) (node (node (lf 954862087250813060) (lf 1135007171320184848) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1107986675685179542) (lf 109964049203272) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1663131) (lf 93468018163726) (lf 1663131) (lf 1663131)) (lf 3391789))) (node (node (node (lf 872488965) (lf 107212988088336) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 100066833711144) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 14161182740) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 130852890460196) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261243017) (lf 100067638272052) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468516) (lf 7527082322370501181480) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092566125297862) (lf 1099005866588143720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941737) (lf 114362363281476) (lf 1941737) (lf 1941737))) (node (node (lf 44531361882121) (lf 1135023667417153620) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617462112403) (lf 1135009372759359540) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777863) (lf 936836692819181580) (lf 1777863) (lf 1777863)) (lf 16980549869)) (node (node (lf 31337759285257) (lf 9298086833846011674640) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 1135030263882940512) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 10738630676) (lf 16980386013) (lf 16980386013)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 878300893584719896) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 105565197156404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893214411) (lf 134154579869812) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 130853024677926) (lf 15638012073) (lf 15638012073))) (node (node (lf 13624500363) (lf 13087801526) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 1135012670488936488) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 936836692550746120) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7852679221)) (node (node (lf 114909770817677) (lf 100066162507792) (lf 114909770817677) (lf 114909770817677)) (node (lf 29140480991253) (lf 7822347327737772490804) (lf 29140480991253) (lf 29140480991253)) (node (lf 729173) (lf 1044912086343614476) (lf 729173) (lf 729173)) (lf 3211529)) (node (node (lf 119309428072601) (lf 6641602569237720039448) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953518240) (lf 9298113886230101524552) (lf 12953518240) (lf 12953518240)) (node (lf 15101206689) (lf 9002839851673342902292) (lf 15101206689) (lf 15101206689)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 107214464598068) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 109963646320712) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 1044957720237375526) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792478797) (lf 9003083058147849257002) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112709673787525) (lf 123157785895008) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753983303844) (lf 954863188104085548) (lf 129753983303844) (lf 129753983303844)) (node (lf 14027432081) (lf 828737101985349640) (lf 14027432081) (lf 14027432081)) (lf 1135041812513980596)) (node (node (lf 5704458261) (lf 9297933711458680799248) (lf 5704458261) (lf 5704458261)) (node (lf 134702591025301) (lf 123158188703840) (lf 134702591025301) (lf 134702591025301)) (node (lf 1007691) (lf 7674728317161321299980) (lf 1007691) (lf 1007691)) (lf 3490073)) (node (node (lf 837756402512576650) (lf 102266796441624) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377247941) (lf 14161084424) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 101165807632432) (lf 1990819) (lf 1990819)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 1135012669415194648) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259986953) (lf 1004396184921784334) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 828752495148138532) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325703) (lf 954870334661230632) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347826477860678565896) (lf 1135020366399242318) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1695823) (lf 14966882372) (lf 1695823) (lf 1695823)) (node (lf 909419) (lf 1099009158747635760) (lf 909419) (lf 909419))) (node (node (lf 927820697673220230) (lf 927853686511222860) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449436175) (lf 900819993112412212) (lf 7449436175) (lf 7449436175)) (node (lf 134704470204565) (lf 7674485122781442850828) (lf 134704470204565) (lf 134704470204565)) (lf 16846315707)) (node (node (lf 10268893331) (lf 954865385248292880) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 123158188736608) (lf 3825639465) (lf 3825639465)) (node (lf 6510321749) (lf 1062927584633159694) (lf 6510321749) (lf 6510321749)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 107214598701072) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 1008898686111711272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595131529) (lf 116009618112550) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 93469628776486) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 900818892459933748) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962452104) (lf 918834390816620584) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8781650092016033906830) (lf 630578717843881992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723298000) (lf 127557308317776) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10035389073414974177288) (lf 711652313672122384) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133602810945683) (lf 954868686199095348) (lf 133602810945683) (lf 133602810945683)) (node (lf 2023635) (lf 7231862344203410636812) (lf 2023635) (lf 2023635)) (lf 25636585582)) (node (node (lf 10330573028832560988168) (lf 810734804546256920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 833265998702641304) (lf 1008916280579457096) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843423) (lf 6789167512429386874900) (lf 1843423) (lf 1843423)) (lf 3424585))) (node (node (node (lf 1105927) (lf 105564056256536) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 954862087652933684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 1004403882979688484) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 936842186350526506) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489035) (lf 116561320263764) (lf 5167489035) (lf 5167489035)) (node (lf 59926403964941) (lf 9298059825442386935848) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858316945) (lf 738665108900970504) (lf 114912858316945) (lf 114912858316945)) (lf 7852564533)) (node (node (lf 936828446616682632) (lf 1008893187614048272) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 9298113875234985246772) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288921) (lf 9002812825677532119052) (lf 6510288921) (lf 6510288921)) (lf 3326221)) (node (node (lf 7969822190145161576596) (lf 7379472332187444281368) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1663171) (lf 9298167931624653324364) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 134150351650836) (lf 1925349) (lf 1925349)) (lf 3359063))) (node (node (node (lf 40133852209159) (lf 13087752350) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339370061863) (lf 123157785854048) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886871693) (lf 14966669354) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 1098976173398310960) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918813498284261508) (lf 109964049014856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129753983254668) (lf 918836590108311596) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101206673) (lf 101164197019656) (lf 15101206673) (lf 15101206673)) (lf 1135041811574325428)) (node (node (lf 83418980840614172431630340) (lf 7379508356586416799760) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098979476296319124) (lf 1008916279908368456) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827037) (lf 765699907113009166) (lf 1827037) (lf 1827037)) (lf 3440925)) (node (node (lf 156136825372684) (lf 927841588997636120) (lf 156136825372684) (lf 156136825372684)) (node (lf 8412634141899923931268) (lf 1071979315988381704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 134151156957232) (lf 7852597349) (lf 7852597349)) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079184) (lf 9298077831044803428376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874249) (lf 14966439950) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 97867541135396) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454789) (lf 105564659351587) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335497) (lf 6641602578033813061672) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920481182758551566) (lf 15839420524) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 114361155321906) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1135019269370642508) (lf 1187857) (lf 1187857)) (node (lf 909327) (lf 1008906384169500724) (lf 909327) (lf 909327)) (node (lf 9002984002601856041108) (lf 6789068428839538032652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347548)) (node (node (lf 10671546515) (lf 918839886764146704) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719541) (lf 1135017069743407176) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 114358739402766) (lf 6241820749) (lf 6241820749)) (lf 3309875))) (node (node (node (lf 4630814725) (lf 954852740864573456) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 102266125402156) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560226109437932765320) (lf 122607895838776) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 1044926379994775590) (lf 7047028777) (lf 7047028777))) (node (node (lf 9597722763) (lf 954870335466537012) (lf 9597722763) (lf 9597722763)) (node (lf 129205167022219) (lf 105565599891496) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523155985) (lf 8559919828922833928200) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 129757942218856) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 819738704729014288) (lf 79724190736521) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 7600959377255090946100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1826967) (lf 8560036924712169029644) (lf 1826967) (lf 1826967)) (lf 16913268928)) (node (node (lf 101715631349911) (lf 954849992622374936) (lf 101715631349911) (lf 101715631349911)) (node (lf 138001260109995) (lf 1008918479602712652) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401323098192) (lf 828743699055116308) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 954870333587488792) (lf 10134560903) (lf 10134560903)) (node (lf 127004935774343) (lf 12886392990) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388872717) (lf 1044957720103157796) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 101166478721066) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217707533) (lf 12886425763) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 864790096044785708) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206735) (lf 6272640657369000624136) (lf 15101206735) (lf 15101206735)) (lf 139104664576213)) (node (node (lf 3422724115) (lf 7379454313390888255504) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 112162669772876) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368585) (lf 8781478918390379118604) (lf 14564368585) (lf 14564368585)) (lf 3457297)) (node (node (lf 1269787) (lf 819754098428903448) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1004379691844468744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 882795697656070180) (lf 1925351) (lf 1925351)) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 112163273556044) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 113262583857230) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301325) (lf 1728560) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639725) (lf 1098979471933243440) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648401540) (lf 113262583898190) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485355) (lf 900825490133680172) (lf 7449485355) (lf 7449485355)) (node (lf 679955) (lf 114358336749576) (lf 679955) (lf 679955)) (lf 7852597305)) (node (node (lf 99516071190661) (lf 8264952072126085890064) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 1008918478931624012) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 936836692953399310) (lf 1810587) (lf 1810587)) (lf 3178789)) (node (node (lf 8191075032088930599054) (lf 105565599760408) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 950350790235832332) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 13959954512) (lf 7315693637) (lf 7315693637)) (lf 3342709)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 9298113859841822457880) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 116009215361044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 107763145932836) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111941) (lf 1135001672419213347) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160357) (lf 8264916056523206393896) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717255) (lf 16376291444) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040960209) (lf 114361557975096) (lf 16040960209) (lf 16040960209))) (node (node (lf 26939175854089) (lf 1008922875703066708) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369121227708629008) (lf 918836590645182516) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 581655) (lf 765699906978791436) (lf 581655) (lf 581655)) (lf 14020088513050675347548)) (node (node (lf 12282159239) (lf 1135012668878323728) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719513) (lf 1008919578711687246) (lf 106115288719513) (lf 106115288719513)) (node (lf 761933) (lf 134149948997646) (lf 761933) (lf 761933)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 1135014318145765392) (lf 13221568645) (lf 13221568645)) (node (lf 125906229469349) (lf 1008900885134966828) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 122608701145156) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 107763280150566) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403045515) (lf 1135014320561684532) (lf 10403045515) (lf 10403045515)) (node (lf 8633913990596238000266) (lf 918839888374759464) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 738678308946083848) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 134156391448686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059465) (lf 7822104113566684741648) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 7600977391653600460852) (lf 1482805) (lf 1482805)) (node (lf 9076798002143725928598) (lf 828739301008605196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326211)) (node (node (lf 101715094446217) (lf 837761899868520472) (lf 101715094446217) (lf 101715094446217)) (node (lf 137451504222362) (lf 1135020368680943694) (lf 137451504222362) (lf 137451504222362)) (node (lf 193520556769360) (lf 1098959680723877908) (lf 193520556769360) (lf 193520556769360)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 1135014318682636312) (lf 11208351879) (lf 11208351879)) (node (lf 1035920284480454790) (lf 116560447651924) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344237589254090412032012) (lf 1004403883113906214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 127554758180906) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743115) (lf 112163273785420) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125925) (lf 9297969755648862617644) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027432137) (lf 8560036922513145774088) (lf 14027432137) (lf 14027432137)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 6641602564839673528336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 109964049170504) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564270233) (lf 127552744914956) (lf 14564270233) (lf 14564270233)) (lf 3375385)) (node (node (lf 10671579275) (lf 7600869289869380583448) (lf 10671579275) (lf 10671579275)) (node (lf 125907840344261) (lf 1004393985495842824) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 11141382182) (lf 1990891) (lf 1990891)) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 123158389833824) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 927851485004939336) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886822541) (lf 130856849883184) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 15838576688) (lf 16980484301) (lf 16980484301))) (node (node (lf 113809185431691) (lf 116561118134339) (lf 113809185431691) (lf 113809185431691)) (node (lf 401423) (lf 1008911881190768684) (lf 401423) (lf 401423)) (node (lf 1728659) (lf 7674728314962298044424) (lf 1728659) (lf 1728659)) (lf 206715166064696)) (node (node (lf 810731505810817156) (lf 918834389206007824) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 828762948696850582) (lf 1135020368009855054) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1728715) (lf 90169483231246) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 999886538786652302) (lf 954865385785163800) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503794375) (lf 14966423564) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 16375873652) (lf 6778560549) (lf 6778560549)) (lf 3424633))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 927847086555775000) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486430125394151096454) (lf 122606285078542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 91270471270436) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432583) (lf 105564391890984) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728186064937) (lf 1135019266887614540) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854109071898132620) (lf 1044957721445335096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 1044949469739221040) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124955783) (lf 918844288233209928) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449436199) (lf 9298167914032467279916) (lf 7449436199) (lf 7449436199)) (node (lf 102762974726248130400632852) (lf 639588116121894924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980599027)) (node (node (lf 1237015) (lf 105565599694864) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 112163072458828) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056347) (lf 828740400520232974) (lf 2056347) (lf 2056347)) (lf 3457325))) (node (node (node (lf 1409359877) (lf 756694357259911184) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 102265856966696) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 14966489108) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015))) (node (node (lf 6198790635083801870468) (lf 107214598996020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044928033423917192) (lf 8264952085320225423400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8191291231262545068174) (lf 5239505895649074839560) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906709713) (lf 127556503011396) (lf 15906709713) (lf 15906709713))) (node (node (lf 44533509398541) (lf 1135030259721961507) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602945179827) (lf 900825490670551092) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023641) (lf 1044923083876270092) (lf 2023641) (lf 2023641)) (lf 16980549853)) (node (node (lf 10330428896601853558792) (lf 9298167898639304491024) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288604825) (lf 918844288031883336) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832804045) (lf 90169885884436) (lf 14832804045) (lf 14832804045)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 100066498117656) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 900818892124389428) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772262603) (lf 1004393987374891044) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 7674728331454972461094) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 109964250497096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 7527172394363048755240) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858317001) (lf 1044923083607834632) (lf 114912858317001) (lf 114912858317001)) (lf 8389566549)) (node (node (lf 114909770817673) (lf 102265185763344) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987412517) (lf 8265069185507607035956) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 1098955282677366796) (lf 5973385241) (lf 5973385241)) (lf 3227913)) (node (node (lf 119309428007049) (lf 819749700382326808) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 9298167929425630068808) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 107762072190996) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473749))) (node (node (node (lf 1122313) (lf 12215148702) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 112162669576268) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082829) (lf 1071979318001647654) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 828760191729549360) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552868493) (lf 123158390063200) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 1008906383632629804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206729) (lf 9127198728) (lf 15101206729) (lf 15101206729)) (lf 1135041812513849524)) (node (node (lf 46732801155093) (lf 819754097892032528) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 138551351492732) (lf 134702322458773) (lf 134702322458773)) (node (lf 614427) (lf 8560226075896518934540) (lf 614427) (lf 614427)) (lf 3522841)) (node (node (lf 156132396138508) (lf 105565331324952) (lf 156132396138508) (lf 156132396138508)) (node (lf 117111747289221) (lf 14966390792) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 1310768) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 864779649745617040) (lf 8265042148516679974936) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729796874309) (lf 122605076348942) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 11006246948) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 1008898686447255592) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716168335525) (lf 1008922875367522388) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806735) (lf 14161674320) (lf 61028331806735) (lf 61028331806735)) (node (lf 909415) (lf 101167015591986) (lf 909415) (lf 909415))) (node (node (lf 927828394321764490) (lf 954875282128011340) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 319503) (lf 918834391621926964) (lf 319503) (lf 319503)) (node (lf 9003002018649834406084) (lf 8781289767206029213708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846250171)) (node (node (lf 10671562903) (lf 1008908580776837136) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 138551351525500) (lf 3825639449) (lf 3825639449)) (node (lf 6510321741) (lf 97866064740366) (lf 6510321741) (lf 6510321741)) (lf 3326257))) (node (node (node (lf 2483134469) (lf 107214867136528) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1134999475678314536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906121) (lf 122606687879206) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 828753594659766310) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767399558) (lf 918833290969448500) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102815948431499) (lf 954863187835650088) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 6789032397843495747592) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 129756331606096) (lf 1990771) (lf 1990771))) (node (node (lf 10035389090457605750796) (lf 6198790635077291409424) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 1008911881727639604) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728663) (lf 747674507178983436) (lf 1728663) (lf 1728663)) (lf 2072801)) (node (node (lf 10330573028832560971784) (lf 100066162573336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495894168) (lf 1135017070146060360) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827023) (lf 93468420816916) (lf 1827023) (lf 1827023)) (lf 3457353))) (node (node (node (lf 1006706695) (lf 107215269855256) (lf 1006706695) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 1008905283181477940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 14161313828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 1098971775351783466) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957189) (lf 123158390030432) (lf 1140957189) (lf 1140957189)) (node (lf 26941055082509) (lf 7822338313941447966760) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 90169080578056) (lf 123709085573321) (lf 123709085573321)) (lf 7852433461)) (node (node (lf 936836693155233932) (lf 1134993977180651536) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64325255864341) (lf 9298167918430513791028) (lf 64325255864341) (lf 64325255864341)) (node (lf 729161) (lf 101164465455116) (lf 729161) (lf 729161)) (lf 3375377)) (node (node (lf 7969822186296669536392) (lf 7822194189957278826520) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 8265096221399022469198) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 765702107344224292) (lf 1990885) (lf 1990885)) (lf 3359067))) (node (node (node (lf 13745036271621) (lf 12886237342) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786663433) (lf 138550948642940) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 1071979318270083114) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484331) (lf 12348489776) (lf 16980484331) (lf 16980484331))) (node (node (lf 7527046280383705464964) (lf 109964250579016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288686631) (lf 954865387127341100) (lf 3288686631) (lf 3288686631)) (node (lf 8265082710607389065360) (lf 7674674271766769500168) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16577880247)) (node (node (lf 99516071190675) (lf 7527082309176361648144) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 1135017069474971720) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 87970460073998) (lf 1810643) (lf 1810643)) (lf 3473693)) (node (node (lf 156136825323532) (lf 954863186761908248) (lf 156136825323532) (lf 156136825323532)) (node (lf 8412670170696942895236) (lf 950337596096102412) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 12349341752) (lf 7047258181) (lf 7047258181)) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 1008911880453030032) (lf 8265069170114444247064) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99135754527527676485877828) (lf 1004417075643023374) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 101166076067876) (lf 7047274567) (lf 7047274567))) (node (node (lf 110510650499205) (lf 105564660326444) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160359) (lf 819749701456068648) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920481182758518798) (lf 15839518828) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 131407344877774) (lf 129754318340146) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9346855575561) (lf 954876383787122766) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 1135007173736103988) (lf 3288702993) (lf 3288702993)) (node (lf 9003002017000365523092) (lf 81373255860236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065756268)) (node (node (lf 12282159251) (lf 927847086018904080) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974313) (lf 954875283671515212) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369941) (lf 127552879132686) (lf 8389369941) (lf 8389369941)) (lf 3522869))) (node (node (node (lf 9463472261) (lf 954870333050617872) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 105564660285484) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262138234951729288) (lf 1728672) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 1062940778772693030) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403029131) (lf 1008905283517022260) (lf 10403029131) (lf 10403029131)) (node (lf 837764100167843978) (lf 1008908582387449896) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412361) (lf 720654014831771656) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846348531) (lf 130857453863016) (lf 16846348531) (lf 16846348531))) (node (node (lf 88520417992845) (lf 837753103238496272) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929043885775664726162) (lf 7822320306140008218676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023623) (lf 8781397853597086302220) (lf 2023623) (lf 2023623)) (lf 3252619)) (node (node (lf 88520954912905) (lf 1008893188150919192) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816283967642) (lf 1135019269169315916) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401323098192) (lf 9932505108) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 1008895936929988632) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 109963377885256) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162573) (lf 1071979317867429924) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 9002839863767970807850) (lf 16846282987) (lf 16846282987))) (node (node (lf 3020005381) (lf 12886425667) (lf 3020005381) (lf 3020005381)) (node (lf 11068262641749675245580) (lf 7527082324569524437036) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085573265) (lf 747672308155727880) (lf 123709085573265) (lf 123709085573265)) (lf 139104664576181)) (node (node (lf 10403094675) (lf 7600815242275805528080) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 116560716283988) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368537) (lf 9002839847275296391180) (lf 14564368537) (lf 14564368537)) (lf 3490065)) (node (node (lf 221203) (lf 837768496938385432) (lf 221203) (lf 221203)) (node (lf 97926681115941660810297348) (lf 1004380791356112904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1044925284241702948) (lf 1990887) (lf 1990887)) (lf 3440993))) (node (node (node (lf 40133852274697) (lf 113262785183822) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 116561118740564) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 1826864) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484325) (lf 13153894448) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 113262785462350) (lf 1171471) (lf 1171471)) (node (lf 401447) (lf 918839888643194924) (lf 401447) (lf 401447)) (node (lf 1745107) (lf 127552476479496) (lf 1745107) (lf 1745107)) (lf 206715971502168)) (node (node (lf 117108257235077) (lf 9297969740255699828752) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 1135019268498227276) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 1044923084010487822) (lf 1827019) (lf 1827019)) (lf 3195173)) (node (node (lf 999887088878043286) (lf 900822190256619544) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6912811079) (lf 1004393985764278284) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 15570567272) (lf 7315693605) (lf 7315693605)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 9298167903037351002136) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485861384) (lf 950349691261059092) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 114360215797796) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001391241) (lf 1135001672419401772) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 9297933724652820332584) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813078204559) (lf 16376389748) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958121) (lf 127555697705016) (lf 1958121) (lf 1958121))) (node (node (lf 44531361898505) (lf 1008922877850550356) (lf 44531361898505) (lf 44531361898505)) (node (lf 1378130076700524562) (lf 927843789899939892) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 1540279456575832086) (lf 87970325856268) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 1711436585663037532)) (node (node (lf 6715326495144419672198) (lf 9298059812248247402512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 1135020368278290510) (lf 101717107875993) (lf 101717107875993)) (node (lf 1024093) (lf 8781713106670514438158) (lf 1024093) (lf 1024093)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 107212988153880) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 1135001674701570092) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302231115) (lf 122609506451536) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 114360350015526) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476787339) (lf 13087752374) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 927847087629516840) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388905489) (lf 87970057420808) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 8560226106682844512324) (lf 2007157) (lf 2007157))) (node (node (lf 114909770817679) (lf 8264825971336519286800) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339638579237) (lf 7822338320538517733428) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 9395634188) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 119307280490633) (lf 864783497632743448) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126002723126591642) (lf 1008922877649223764) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305049) (lf 97866467393556) (lf 15101305049) (lf 15101305049)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 107213659291688) (lf 13355835527) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 123157517418592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947084) (lf 14161330214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 129753781469226) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787531) (lf 113262785413198) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 105565331488812) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 765686706665242632) (lf 114912724066449) (lf 114912724066449)) (lf 139104664330421)) (node (node (lf 1220629) (lf 819749699845455888) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 112163072426060) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 129751768203276) (lf 1007709) (lf 1007709)) (lf 3408153)) (node (node (lf 12550660251) (lf 7822230218754297856024) (lf 12550660251) (lf 12550660251)) (node (lf 112713432342661) (lf 1004396184519131144) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1044926383753330726) (lf 1925315) (lf 1925315)) (lf 3539297))) (node (node (node (lf 79791760605864921497911300) (lf 138549405139068) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 1008916278297755720) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629901) (lf 134154579509296) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 15972810800) (lf 16980484269) (lf 16980484269))) (node (node (lf 87420906365063) (lf 116561320345684) (lf 87420906365063) (lf 87420906365063)) (node (lf 909361) (lf 1135012670757371948) (lf 909361) (lf 909361)) (node (lf 1744981) (lf 8560172030501967134728) (lf 1744981) (lf 1744981)) (lf 2056315)) (node (node (lf 954846693886673028) (lf 927841588460765200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986675685277862) (lf 1008922876978135124) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2056403) (lf 91268994875406) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 88521357598865) (lf 1008908581313708056) (lf 88521357598865) (lf 88521357598865)) (node (lf 13490512007) (lf 950373879980359692) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 936856485370658884) (lf 15906709733) (lf 15906709733)) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 954868684320047128) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 1004392886386851854) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 8560036937906308562980) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454791) (lf 900812295390167080) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 954876381304094798) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 1071979319209607224) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1071971067906097200) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 927851487487967304) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 352271) (lf 102266796671028) (lf 352271) (lf 352271)) (node (lf 119311307415701) (lf 6789041407241773760524) (lf 119311307415701) (lf 119311307415701)) (lf 16980599019)) (node (node (lf 1677910035) (lf 918836588229263376) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 113262584086606) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 9529851918) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 810737552788455440) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 105564391850024) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107668906181) (lf 936830091924209684) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 7674728330355460833316) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 105565197197364) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 9297969753449839362088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092566125297806) (lf 720652915320127496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941713) (lf 129755526299716) (lf 1941713) (lf 1941713))) (node (node (lf 44533509398537) (lf 1135030259721961539) (lf 44533509398537) (lf 44533509398537)) (node (lf 102816485367955) (lf 918839889180065844) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777815) (lf 1098966279404814348) (lf 1777815) (lf 1777815)) (lf 16980484317)) (node (node (lf 10330573011789929414664) (lf 756691609017712664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845495992488) (lf 927851487286640712) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16980353237) (lf 7674584206371291693076) (lf 16980353237) (lf 16980353237)) (lf 3375433))) (node (node (node (lf 13221798021) (lf 107214598766616) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 918833290633904180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 1004396186398179364) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 8781713119864653971494) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 112163273752652) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 7600959370658021179432) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 1098966279136378888) (lf 123709085573325) (lf 123709085573325)) (lf 8389566517)) (node (node (lf 720655664502898824) (lf 105563720646672) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412501) (lf 9298086853637220974644) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 6789203536828359393292) (lf 6510288969) (lf 6510288969)) (lf 3293449)) (node (node (lf 6789122479188201341064) (lf 837764098891808792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 8265096220299510841420) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 114359142055956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490133))) (node (node (node (lf 13745036271623) (lf 13087719582) (lf 13745036271623) (lf 13745036271623)) (node (lf 22542605918217) (lf 113262181204046) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 1004403883382341674) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 11945787440) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 138550948683900) (lf 112711552835717) (lf 112711552835717)) (node (lf 129753983303820) (lf 1135007173199233068) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085524113) (lf 882780298319101960) (lf 123709085524113) (lf 123709085524113)) (lf 1103514964915290292)) (node (node (lf 5704425477) (lf 837768496401514512) (lf 5704425477) (lf 5704425477)) (node (lf 828761849185206420) (lf 918844287360794696) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1007643) (lf 81373390077966) (lf 1007643) (lf 1007643)) (lf 3375389)) (node (node (lf 1279072873453092876) (lf 900819991233363992) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412670172896167502018) (lf 936823494854443016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 114359947362352) (lf 1876069) (lf 1876069)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 9298059816646293913624) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120437257) (lf 1004403881503293454) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1044925280483147812) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111943) (lf 810742501865848876) (lf 110512261111943) (lf 110512261111943)) (node (lf 92919941079177) (lf 1135023664934125652) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920481182758551622) (lf 15570985064) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909391) (lf 7674674294856513683506) (lf 909391) (lf 909391))) (node (node (lf 927828394321764486) (lf 954875284275494988) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 909351) (lf 927841590876684340) (lf 909351) (lf 909351)) (node (lf 8117540287063797563540) (lf 666609713886167052) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135045111048913082)) (node (node (lf 10268893319) (lf 1135009370343440400) (lf 10268893319) (lf 10268893319)) (node (lf 3825541145) (lf 954873084648259656) (lf 3825541145) (lf 3825541145)) (node (lf 8389402717) (lf 7674674275065304383502) (lf 8389402717) (lf 8389402717)) (lf 3162419))) (node (node (node (lf 2483200005) (lf 105564056190992) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 810742501530304556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443769540) (lf 14161281072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274569) (lf 11140464678) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454317793767399556) (lf 918841538447507508) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129205167038635) (lf 1008906383364194344) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523156041) (lf 76974940848136) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577896691) (lf 130855843250256) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605750792) (lf 6346364587667236257808) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 1135012671294242868) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827015) (lf 91268860657676) (lf 1827015) (lf 1827015)) (lf 2072769)) (node (node (lf 88520954929301) (lf 102265185828888) (lf 88520954929301) (lf 88520954929301)) (node (lf 864792845361676440) (lf 927853686309896268) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826975) (lf 9002776801278559600660) (lf 1826975) (lf 1826975)) (lf 3539273))) (node (node (node (lf 2617319431) (lf 927848735823216664) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 1135006072748081204) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 14966620196) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 6789203553321033809962) (lf 16846266603) (lf 16846266603))) (node (node (lf 3020038157) (lf 138551552819324) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416805) (lf 9298086847040151207976) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448521) (lf 7231862342004387381256) (lf 14027448521) (lf 14027448521)) (lf 68727329169461)) (node (node (lf 936836693155233928) (lf 6641584550441164013584) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987297813) (lf 12886425782) (lf 64324987297813) (lf 64324987297813)) (node (lf 729113) (lf 7231952416195958210572) (lf 729113) (lf 729113)) (lf 3408145)) (node (node (lf 7969822190145161576584) (lf 8264916047727113371672) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 9298167932724164952142) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 90170691289124) (lf 1876163) (lf 1876163)) (lf 3318163))) (node (node (node (lf 40133315338245) (lf 13087801502) (lf 40133315338245) (lf 40133315338245)) (node (lf 57727649128487) (lf 109964048973896) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 116010825220144) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 936849882931986480) (lf 15906726093) (lf 15906726093))) (node (node (lf 918828891648401546) (lf 112163072270412) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 401451) (lf 1008908582655885356) (lf 401451) (lf 401451)) (node (lf 696403) (lf 8560117987306438590472) (lf 696403) (lf 696403)) (lf 16577781943)) (node (node (lf 117108257235091) (lf 7600869285471334072336) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 927853685638807628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810635) (lf 10738581518) (lf 1810635) (lf 1810635)) (lf 3490077)) (node (node (lf 88521357615247) (lf 1008906382290452504) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172895966150788) (lf 1004380791624548364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 882806692772347960) (lf 7047258149) (lf 7047258149)) (lf 3342701)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 9298086838244058185752) (lf 303139) (lf 303139)) (node (lf 99135164195684672269221896) (lf 1044957718626762766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 7674674287159932289060) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 105564659540012) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 837764099965550632) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920480632667160590) (lf 15973638254) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040960233) (lf 134152364916786) (lf 16040960233) (lf 16040960233))) (node (node (lf 26939175854093) (lf 1008919579315667022) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288670225) (lf 105565599989812) (lf 3288670225) (lf 3288670225)) (node (lf 729159) (lf 9002677717688710758412) (lf 729159) (lf 729159)) (lf 1711436586065756252)) (node (node (lf 10671546503) (lf 954868683783176208) (lf 10671546503) (lf 10671546503)) (node (lf 101717107974297) (lf 1135019268766662732) (lf 101717107974297) (lf 101717107974297)) (node (lf 761941) (lf 129751902421006) (lf 761941) (lf 761941)) (lf 3178809))) (node (node (node (lf 10000343173) (lf 1008913528579162128) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 918828892587393068) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769480) (lf 1826976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 101166210285606) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476770955) (lf 1008913530995081268) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578930204834) (lf 1135009371954053160) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535523123217) (lf 639585917098639368) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 130857722298476) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059469) (lf 864774701002719248) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061900174174208146) (lf 8265042163909842763828) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1630359) (lf 93467883945996) (lf 1630359) (lf 1630359)) (lf 3293443)) (node (node (lf 101715631349909) (lf 1134993977717522456) (lf 101715631349909) (lf 101715631349909)) (node (lf 137451504287914) (lf 954876383585796174) (lf 137451504287914) (lf 137451504287914)) (node (lf 193520556802136) (lf 936830091722620948) (lf 193520556802136) (lf 193520556802136)) (lf 3490125))) (node (node (node (lf 13355786375) (lf 1008913529116033048) (lf 13355786375) (lf 13355786375)) (node (lf 819747502366670982) (lf 112162401140812) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928551661581) (lf 1004396186532397094) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 107763548586026) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 13087801530) (lf 5167751181) (lf 5167751181)) (node (lf 11068532859376786292748) (lf 7822230229749414133804) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448465) (lf 6789149491433807593480) (lf 14027448465) (lf 14027448465)) (lf 134706483601589)) (node (node (lf 12013707411) (lf 8264898028930557345808) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 123157786050656) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272265) (lf 107761535320076) (lf 15101272265) (lf 15101272265)) (lf 3522833)) (node (node (lf 221195) (lf 864790094702608408) (lf 221195) (lf 221195)) (node (lf 97926681115943859833552900) (lf 122606285029384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1098968479770247204) (lf 1892547) (lf 1892547)) (lf 3473761))) (node (node (node (lf 40134926016521) (lf 116559172583508) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 123158188507232) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306960629957) (lf 114354779979824) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 13959299120) (lf 15906676941) (lf 15906676941))) (node (node (lf 5301739535) (lf 116561118134307) (lf 5301739535) (lf 5301739535)) (node (lf 3288653839) (lf 927847087897952300) (lf 3288653839) (lf 3288653839)) (node (lf 1728707) (lf 129751499767816) (lf 1728707) (lf 1728707)) (lf 206715971502136)) (node (node (lf 117110136316053) (lf 102266796376080) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 954876382914707534) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 1062937482520002574) (lf 2056415) (lf 2056415)) (lf 3227941)) (node (node (lf 999887088878043278) (lf 918836588766134296) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4899528711) (lf 116007872364556) (lf 4899528711) (lf 4899528711)) (node (lf 7852564549) (lf 15839002732) (lf 7852564549) (lf 7852564549)) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 774711505488019496) (lf 1368227) (lf 1368227)) (node (lf 128106595147973) (lf 950350790772703252) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 127554355527716) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 100067638149155) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160329) (lf 819754099502645288) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405532717199) (lf 1098992666072997968) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040927441) (lf 129754720993336) (lf 16040927441) (lf 16040927441))) (node (node (lf 44533509398543) (lf 1135023662652096547) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289920812058490978322) (lf 954865387664212020) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1777875) (lf 828750301762093068) (lf 1777875) (lf 1777875)) (lf 16980599029)) (node (node (lf 1253401) (lf 8265060158517142978576) (lf 1253401) (lf 1253401)) (node (lf 106115288703145) (lf 1008922877246570580) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 738678309751390228) (lf 15101305045) (lf 15101305045)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 878294296514854936) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 100067639017524) (lf 125906229502117) (lf 125906229502117)) (node (lf 7181279307) (lf 127558315409512) (lf 7181279307) (lf 7181279307)) (node (lf 15638241449) (lf 127554489745446) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624270987) (lf 12886392867) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 954868685393788968) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 828750301493657608) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566579) (lf 8781587035567761784900) (lf 8389566579) (lf 8389566579))) (node (node (lf 88520417976457) (lf 9297843639466133225488) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 8265060178308352278580) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 882782497342357516) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 101715631349897) (lf 7527028270378879615000) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126002723126591642) (lf 1135023667215827028) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304993) (lf 101165002326036) (lf 15101304993) (lf 15101304993)) (lf 3375445))) (node (node (node (lf 11208417415) (lf 107213927727148) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981061849222) (lf 138550680207484) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 14966636582) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 130853293113386) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552835723) (lf 116560716128340) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 918834391085056044) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206733) (lf 6789167505832317108232) (lf 15101206733) (lf 15101206733)) (lf 134705544077493)) (node (node (lf 5704425491) (lf 837764098354937872) (lf 5704425491) (lf 5704425491)) (node (lf 101716973625493) (lf 113262584053838) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 130851279847436) (lf 761883) (lf 761883)) (lf 3424537)) (node (node (lf 12550627475) (lf 8264952076524132401176) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 122604673695752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 93469226172458) (lf 1925283) (lf 1925283)) (lf 3162467))) (node (node (node (lf 79791760605869319544422404) (lf 138551552622716) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 1135017067864358984) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132676) (lf 14161477688) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 16375513136) (lf 15906480301) (lf 15906480301))) (node (node (lf 113809185431687) (lf 123158188548192) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485327) (lf 9298059827641410191404) (lf 7449485327) (lf 7449485327)) (node (lf 64327135043605) (lf 9002947931467330224136) (lf 64327135043605) (lf 64327135043605)) (lf 1024123)) (node (node (lf 954862087250813074) (lf 954863186225037328) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1107986675685277846) (lf 1135023666544738388) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1728667) (lf 8707610878401625505806) (lf 1728667) (lf 1728667)) (lf 3227943)) (node (node (lf 106113677910169) (lf 1135009370880311320) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503843527) (lf 1071979316256817164) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 1098992669026058320) (lf 16443580645) (lf 16443580645)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p34851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee47c883bb03f602f456e832f065a0c84569838b1f2e1bec37c8af90c661af427a85a70aaa14442868af30b0e06dc0ba83df0cba3d0254cc67b0b521ca250fc4f51fe10df61be880a9103220480d8a99040e287a54ec38d02c21b1c54dc54f20452a5e2a7859d09de058c3628505152b402c37c4a938dfe40ca440ca97152a2a6c8158a9d0dfe40cc54983211101404e2778163202540de0bc8171004140d62d7819903ba07ea440c3b5152a220450f85af033207741dc81fb017a3c3a819c6c7200d40c629b853506fd40be2d38728a05b03440f3502b8e5e2a62814c4430b0d409e0b78020a04b1b6436985e49f2f152476986cd1f2d408e0d48f850df10df640687f886f70dec29c837ca0431dbc3ed8812a037406c54b501f832240762aa81caa0372a547da8a1ea0330e4c1e150178ae215cc1dc501589de404e36285049f6b16bc7da50118aaa3f3a807c0d103d53ef62b9856b1f79403604f8f00a0173bf43fc40858122021401050098d9a1be2803c5491f3b163c7ce47cb902e1fda28ec8190f961472802c5550a21400e35e86f8a0031fec2c68fff8ffa1f542db4ffd903e1eee3f887ba9ff719ec27184849ff33b3c2b281ea9fef058c0d44ff58a9216442db4ff389d6043a7f8c1770a213fbe190836a9fdb0d340d34feb89f2161a7f4c4d709513f9e0b081e89bfb0f3c6fe4fe58c06091276bc5af1dad3f8e2d78fe100a207e27f0c5af1f7e3e3c0ec80209fbf151c26085b49fbb16447d94f7789ea3dda7edc5a109c217127ecc5910a963ecc0d48fd78faa1d7e3fe875e9fab00f40bd801701e13f4e1858e7c9fa304042524fcf89ea16942884fcd89ea14427e5c3d90a193f2627a850c9f8f1f6c3ec4fc5832e02be1fe853a815b02b400280ae9f3f058c2778f9e9f870c841da4fc186420ee27dfc5af1f7b06640fa4fa383b603e40f947c19f461f027ddc7d1102f206440b4fb986420dfa7dbc1691f4d3ed60cc8ed69f67152c2db4fb187f210da7d7c80d10153eb640787c30a093eae3e387db10261c5a7d4c80d0f511f0e3fe87c29f4f165c277853f0a0a3bfc7694fa590163e8e406881a9f431f04406875c9f3f14143e187fd0ed607a27cec7170b6e3bc6778880a9f371af438b4f99901a1da27cbc6f91f2b1f643ed88009f271bfc38b4f91831a3b5a087c5ab021d3e3e0ed81f4845b00cc1164f8d8b4a0f642874ee188963b823bec0b71e491d0603e877d100a1d027c5c6290c4e14ea3f9c21f0c521fca7c4c5db0bbe056419b4f87807a03c27c2c8010fb61d8a7c1c0b701d13e06300841f0c893dfe32980b705ba0aea3c3c7870ee93d5e30f8f5681e703042c340ef81de001c0794f338c4a1964799825e9efb194c15b4f7b8c161b8a7bcc10700b214ea7bbc59f0a213dd605e82b89ee7161c765846901e13dc600281069edf088c1ab86b306691e8e3e787a29edb03c47b5c46b08fa161a7b4c3fb086d3d9e0ab8f65807a05ea7b1c61b0bc93d861fe80209ebf0f1427f83d49ebb154c29d4f5b8ce217923f9c06104b91cf639e87f28fcf1fd43f34f5983c2077c0104f5780b6097a7aac05b0572174c12f4f5383be0ee27a8c65b0b0d0fbe1e3847b07dd3d3e2a985108f1f11dc23385868ecb20143c7473f8e7e1d923f5c581090919a632486130cd2171c3f588050fbd3d361e383ee9e97018429d4f4980b6096a3c3c8070f0d1fbe39e87ee9e8f20143be477f843a011c30782488e6b1cd43bf47e38b8e1cf43f14f4587920174250862308093d0e32786510b0d3d062f2802104aa179401086ef1e7f066c1c14f3d802e0ab419b4f3b843a1834359824b00120cd279cc6b30dc53cde002800704b6174c15c4f358ca60ae218ec15306391e5e3c788050f2d1d661e380470c1e0faa39cc3c7008e183c1f6416b82d61ce43ac4f33801e0ae2244c5270705120e244856f09053cc622384849e5f156c21b47a18fea1e82796c7eb0cd53cae35983369e530874023860f048d1dde3fa87769e4f197406182ba9e4b196415c410f8b3e15442e2410d821a003c0874f238d660d6c3734cdd871e2792669cf2319a60bd466e4f2386020bbc66a4f218186161a78fc6b30bfe1b8278ec0bf0b0d3c6e05e865305793c66312864d0d293c5e3f887ac89cf16ac2ab84e70b893c562d584f50aa214ea789c26f04c63342788c5ab098e110c2524ee38b5a3b8a20fc427083e14ea787c65b05713c3629d85871e171ad43784f098e1a1c2c2f24f079db207ec782c1db004110e61fd83fd04bd10ce21c85230865195e32b86550b0d3c0e2ad81cc9e03156c0e74eff8fa63bf640687c09df7076c0624ef98b2e140c0f38ef78f861ff43b54ef58b22079c2da8ef38ed23bc640687d29ddf10f422d4eed889612aa775c557099a0fe4774c643086d3b9e1d1817703993b962d683f9088613142524ee387f212a2770c3f90b5613342524edf8e121ca276ec44308fd3b6e66a8ce304e633a21dbc6590579074632e8586838f074429381c6876b0edc2c283b49db3064c0ec81fa8ce719cc34085e49daf07740fa4ed58392072c04e83a69da714fc2c585b69da307d40ec817a9d9f163425f845a9d9b163425f85b38a9616ca765c0b50172161a764c5df0b96010c1254ec782ae0cd2762c217045934ae695802d004e32c2695cd2b0046333a761c03d01d5) (ReplayFast.packedGroup 6 0xc841bd505d9f923f340bc83ea9fd301141f54fe387e20fcc57b8101088612927f0c23b04723d327ebc3f9085d3f167eb8fdc9e6716942418f331f913e7e34384a89f0b00dc01d850e9efb066c7aac0570a753cf602185129e6f2ba481a8adc9e671af433087129e2710dc219909907e20f6457b8af5087a12c4347848e9e0f06540104ef98aaa422a773c1991fc13b460cc8fe29033165c7cf480d8b5e3c1a403c4ef1df120162d78ed08ffb156c7c247fb8a8241723fac5ad1fd108b62fd822c8fe316747c947ed8b5e3f123f0c2211ea91f7e1108f7c8fb7088479947cf84da3c4a18ec0191e79086e10d831c8f37088479b43d38aaa3b9a18fc21b063d0f161e283d287ab0f141ea43d7878a0f5a115c217045508c610b82308a0b13bc282450189de1402117c217045d08a610b82288f2b1e6c3ca47558fb61d523b7c7db0edd1d163fa87448f3f201c3cf4775900e1dd23e6c8070fd91ed63f887b48f0b1fc43c247538fe21d4a3d9c7fd0ff51e9640687b28f0720343c14569903215a23ccc7990f491d1e3e787468b8f20143ef85c68e771f842e345698f9a15a2001c73b0005093630b8219843209327e5c5530b4a3f2a84fc18d03e914362d3850c9fb716ac7ed50678ab6419a7c7c5af1f1d3d5e10f8f569eeb08847ba4f49843e3d223bec2210ef93c6e1108f1a9e4718347914f2b84463caa79dc35b1e7510e610f84389e1f08847874eed8b5a3bb21dbc221076d092e10e824a8493087412443e7878e0f9a1f6c3c707d91aee27c86ba82b713ec0ad4245843a0912123c21d048d090e10e824284bb087c12e425f843e097a15ac221056917162d585c484b7087c12d4259843e096212bc21f04ad145627a85148a1f13d4287451389ea144a226c3cb08990fa61e383e887d70f1c1f544a58b5a1292202c3c908090af611082bc856f088415b42bb84420aea15cc2210571129e2d684a6894716b425144a98b5a12a2255c5ad09550cde11183368673088c19c433584460cd2199c22306653b1e1118ec683f316bc0fc41f38b5e07ca0fac5af03e907de2d781f689b3155c26c4f7f84423dfa793c2211e4d3b662d78ed8a13b062c0e4505d897a41720fdc5af03f5426e1fd853aa1330fe42688436a12f152c0d58fd70b6542562218484a0cb3e8c0105001806a02927c6c4ad09b6133c8328af49017163c37f880a8a1b13d436c850c8a2313d47c685110d7a2bd480086f8a12716b41fc853aa1230d341a78e14a11b3e8c51a508b8396073c0b780849f4716bc7d1508583320dfa7d6c6cf1f5913662d585a109b2171283cc8130f6f1f6c3db4fad89de16747d64fb38f8e204a7d4c3f31dde105c7d487b29f5b1c5c0b48fac8fb33ecc3ec87db100241c23d6c0790f5941d607c80fd0041404e2a7859d202541c62a7838f20e141967778af69f0b13a404f81c90a6e10da405c54920f11d8e80d8afd110241d44e4838f0a9e2a5c57c87630aa2154c57d8af320ca3f723b1d075210a406c57e89c911020e3c54b8af90b3e13d42a7859d211a258403987ad15e61d8c37c86bd0a223f2c0ae8af5034a03443ae8769901a1da40f6476389ea1bfc2ce87f9100220343ed880b0ec606940ae908a8f5b13d42a7838f0c663e1437d851b0ffe20043f887db0f5a1d8c20c81a5079a0574287508d9102406c57e838f152e2be4846908f840a28d27c2c54f071e01e431981ab1f0a1bea846c10f09d6137c27286a912c22bd40778af301a218cc6925085a0361cca83ad07515f64214574508b9f361442844c5ab0b8a13ac26f896115ea03bc0688d20a10f1684263847ea10b2b748408a34a107160c32f508184023ed283fc20114693e462d582011f2141f637f859d0d8e41e283dc6ff0b3a150c36290798df21fe4406880b0e2d41de3fc86f4a0eb406c839c5b10e653f9610e8fe4a0e318cc37d506f8e0e1c142f2506d899611fa835c5730b0a1ca23d5c7fd0f5541a67eb81a48cdb19d433647718f361dc2336c66d0bc9419e0c681fd013e0722832c63320c51e463fa8790a0c73e5437d5049a0922582830c1d91e09417e0a1847e9fa316bc1fc84d11fa141763198077079e10727f8c5551fe1406e80d8ae8a0b712b42d78895113212ec25a8af515ee19ec080844303e6129424281d903b6100482cc0e30041140e27785029fff3ffc3fd505780ee04c23a6c7b90e9941560688d3aa05b166c8165053843a0da2828c5a90b4e2bd41e78af8a08f0da4823836a8e6f000c3e787369fe31b747f84f2584423c92802c4f50b4e4012827c0c7029541361908368a09713bc0ae8504a0932bd407780d1097e348a823c043048d41160c88adca08715242db50418a6e072280dc72d20351f1e3ed87c68eaf1e6c3ab47b990321ee281fc7091f81272e039807713953cd601a80e8835b088479a41a5835a14640d2503d8ace15740f4503b89b6120a81cc4ef0a8605a436685970a093f2e27a8fcaa05713d47c6450d87be14327a7c4f50b4e1b747a74ff78a8a3fda7f8c4f50b4e3fc276dce3305123b6a80dd01b1101408e2678ee2a0371c2444c8afb112a28d42a481dd203627241c78fdd0fb21f6c1dc88010df618b43198af315ba3ed481a832d0642085409c813d01f22b4c07e84331f2e00841f08af8a03707742d785910a92225444c8709031a16dc3ec87db1002)) (q (ReplayFast.packedGroup 6 0x258403a90cd15f21d8c20d84b715ee110c56e839508320c8c1f281790a1d0c8e22186ff0b3a225444c832310363ebc3898ae90cc240d424287a7820603a2191c72b0d0e128c253805d2062040c191441997ce2b4c37f854f0d7a3f347e4815d079a1ebc0d381a50a361bcc20c87a90f4d1ebe37f875b0f53205c395868715d2128c1909030883727245f38ad315e601c44b08075219a2be42a78763112a226420d87af030a146c56e87a9082e0f342878a9d1f912f9e2a790c8953b0e541ae837f06f61bbc12790c68f531bfc2ce87a70f523c5c40b8faf0ffe416a3d7c9c90a9e01c44b08af300ea433457c8add0dfe167454e8ad30f5e143c7e4815d02f20d740d3875d1f5e3ccc57480e9016e0ed23d7c19909ea1bfc4e4807112c22bcc03a889511320f341f183e5219e069c0ae8fcd0dae1ebc1f883f30a762bdc377844309461a442f247af939201c44b08af300ea105c3d3851d17ce029c57480512069106e37f89c900e2258403a854f0d7a3f347e4815d079a433c0d281a715ba1bcc28d841b0f4e1ebc40b87570e562ba481a80f505fa04ba867c75b0ec2205c78b872b082e1a1c1f883f30dd62bda866c6ff0b3a1b147d59012a1970774190903507720ed43868f74a18b27242d0854f089e1d8c13088951132101c2ab8643218a2be48158fcb07b210bc1fe83fb218e2b4c864c38d20f9431e36f86d7206e1794223866f08fd431637f854f0b3a1b1480987bf1dfa1f0c40b87f9101e1cac324c6f50e26184c32485e90c6a1f3633587cd0fc9430e3dd8492a18318b435550bf8dfe1caa85ec1dd03f542ee01b80a6a173005c0bd50b7806a120285ac5d50dc142ce05e8f24a16301c410a50af8a36105a846c19903f5127e32b849f089941761fc84a49fc70f3c7894fa1888e1202747c3f30921385e29381fa80e3385c396905d15ea01c43b184ad1fc6272470b810f15f22bf48558af3095e2bdc747814f029a01940498fa101e2061484650ab8142190c0a8814f08660104847c0b301e13c1e0cd8f06a0bb385c03884ad13923f8c0878fdb15f214f43968afd0b2a1b1480986ff0f7e3bf43e188170ff2203c82dc72b0dea1c4c343862d209f19843554fe3a11e385e03884ad0ec62bec70b8af5097612c45798af70142190c84c84330aa62be47f18151029e010407f8f4d0b92183c15282ab04be0e1c1ca8ff79f2e2b4a7f1c07115f6385c57a84bb15e612b43b180a10c8610cc2588af704223f44080844b029601040784e1795f601c425689c91fc62bcc25a8af708863fdc8278e1715fa19ec2d484850266129429b905b1469385e2218e16a09f3a3c0a74ff780e22bec7f18af3096a2bdc22184ad04220404252853703f607745744fe38ec62bec03884ad139202843218433079a0f6457c858b0a963b4c3e98efd1e6f058c2814f138b161b147698ebd9dfe140270bc58f0a96385c747c1011469385e25386870dfe16dc6dbc7d1102e1caa6d3c50319ff3bf43e985b699db1ed43e245078b161b342834c9f8a06320e77e87d30b6916ce2d9876298ef064c0104c27a07a1c5a3c8c80f0e2d01c60388add0f1b28d47da8ae88f17182c1f546eb8886128a372c6eb0b9a1b923c3c6c50b2a1cf654a85048da33b142fbc787063516ce1ca8adc8a0f16d477f850489e3064c0ad44098f160c6a1b6c5150eb20dc2038c0710b860844038813d1e6d068639b873a80e3423c03890ab1392153c3b18afb042216442d987d10fa61f543dc8efd0f561d7c0d08add06da069c28d840915f213d42d3878c88131414379841b15e60284679436d93922bec0d0838d15a62b741c385b30faa1eac10880712156153c3b18895113205740b18af90b4e1b747e685150a46154c1e68af3082e10741f98fe30de62bdc3ac8cff020212941b680870126112c191c323004106864e485b30faa1d7c3d5859100e242ac2a78763212e069428d815d02c2058c56e8ad315f20e5436e85a70a2a33b41e680a1082e2bca038d0ab0e5a019485587111392153c089876304c22bec10885910b661f443ea87b90f561e4457c85a70e7a06841c68ad30dba01c46138af31b4e148c28384f1081610241f98ebd15ee1a7408084a889e3147464184f118ee327c2fb86d09b4f2bcc1c38fc9079a320c7f1875920ba18fc1554c838a3a10543798c9e984f154c3218f1280e327241c681a103461d8c3e880650a9e044c1308c27209e36dc28a8af3063601c43c4851d0eee3f8c11487591b4d1cf6855879115f2169c27a89c915f616cc3e887b904221cf428d8add0f1b2ba42d781dd0e1240d42c380f5020210ec2488af68e7b1d8c3c88af913922bec2d987d50ebe1ecc3e8859100ca153c0d4815d02c2413c5698af315ba0e5464186fb08161472368c6d106361cf43c6479193922bec2d987d50ebe1f4c77e87d10b2201942a781130ec613bc0b185030a0a40e41e680290d821e440d0851d08122bcc32184328f232b4c4e481630ec609847fb818715ba0e546e08e6f06361e243bb879104520c7c70b83591d1d42b63d9854f0df542ae84787329f43153c0b190131f42069a79fc24f1e7d42a605b80f0a09f1f4c3d287d10f72154c3219099205610dc2198af715ea0fc41e6843d0922116c07a904ea14f011c307824aa14b1f442dd50a3887a123a850c62d055516ce2c885b2a117) (q (ReplayFast.packedGroup 6 0xa9c316841507e62bdc34e86a90dd50a9e2d7807100d22ba47f8851102ea15542d38fc907c6092c7968fe3036e06bc0da901b09ea225444c82a71f1642368378728a0a316bc57d8af30a8e01c4034855509ea225444c83f1082a18b41538f8b00c21014010825f03b6040c8464fe38cf619d41f54f2d80e214440db81b500d205d4574901b1fe21554286864304960aaa288cafb0b222ba403880690b4e15542878fcd0c161af42a485b70faa1ecc3d5910d0a2237bc82281cc9bdf2bcc1e6901b00d2169c57d807100ca027404b896107d6130433d841707e20fcc57b84c9088612142528897816603a2288cae9203601c4051889715f62ba403485490b4e01c42aa851095d301a457d807115fa163c6f78af30a8e16dc3e98f991dba2ba4789c15d02ee2b4c81e90329dbb41140384ae995fa1d8c6f78af315f6151c2c785b70faa1ecc76e87dd0eae1eac03880690aaa0734032809d012e022c4b08213098216bc57481dd1e5a03d409580d115ea169478983e30a1d3cb644a889910193c4e57d854700e201a42aa84f5112a22642d2850f079a105c1f883f30a762bdc26484430946161c3108f089dbb01c41d1910d0d8e2b4a6f7c76315f6163c03880690aaa190c05185490b6e1f4c3ea8f990f6643fc1e98ad30d8e40cc886903d02ba07326a9c535086d33fe03881ed146a03440fe8960993f44340388555014643d47804c2787f2128a44bc071070e411478148938fa61e9e7cc8faf184d15a621e85688ed301041f447038a72072a380c583090916ce020860b07d911861f990a2887f162c29f84bb079e327a20eccff0a090f461f68607090901a6034815d0ed22bcc57d8af90b1614fc76987d31dfa140c28283cf15ea0f4457e9051087d0f4657c858b02ba14fc80a40698ed22bcc57d8af90b1614fc038806907a22bd425d83cf0b6a1f4c3ea8efd0f5614043668ad30b66071c032841d0c661bcc440809707d237ba1e8c3d100d21da45798afb00e219ec2d48461095a130425a896115ee110c2e3848500820fb42e486010c1e1d8c04e81c7054a053c1ce866980b6097a230c3d10b5219ec034876915e62bec57c858b0a7e01c42da87d10fa61f543ee87b91dfa1ecc3ab86690a020f342e38af707e644340e3806508c2258485880c70882121a334c70307a110fe33d843e88c3441403840698ed22bcc57d8af90a7e3b4c3e887d50fba1ee43ab910b12c213041e88069079e414457a867b087e1ecc1e69051079e2bd433d85c715ee0fcc2208487018e42c420886f4888310ec07b8490887f1af4380406fa1be1ca2034caf915f614fc2c5876915e63b4c3e98efd0faa1eac885896109820f443d288971126140c28086c90d82118420e841500de01a41f883f307ea2bdc3348af502be034476781a1888210fc0d046698cf616a426484430b8e084c252848500821e9a230caf915f614fc2c5876915e63b4c3e98efd2216258426083d10a021b3456986c10d921c443d28071112e224c31986f311020e8c76e8af501de03442308d510cd21a846a94edd95f22bec29f858b1da61f4c77e83d10a021c0e35e867b0b521c0676f8ae88b8f132476e43d195f61da45798af91da61f543d987d31f5e162c29f889711262bf43628fe31e260f4437a862f200e1c7438087030b8e3cb2887c7b30de944361c386f8a21701c4884c1fd1469441e2088cf2a20b02743b150ab813a071a824c09d039d369e19786ba9907148c29b81cc8ed32bec57c858b0a7e01c43b186430ed2320c0ae8da715ea3fdc25684e90b6a258407787d301a2349477e850520721bcc56983a31a3d3fde85590489907190c03880a30ab6162c29f81c703920e8c29b8ad3086e40e42568c828ed31d8c321807101462bec57c858b0a7e43fc7fb815d036e369c57a910312c2034425f85b50ed21f4a881c64309d210cc15580452203183c7a64da78c8601c4051858b0a7e136c21983cd1b4d3fde03880a31fee3c0a87fc55b0a6e063421b84e904253fde038838707463fda87ec3671e3e0dc23ebc7bb0fad43ee0c681cea1f312c485150f58a6e43d287bc1f3146943d621a90f38c5a1bd2878c05505453cce2a985a70cf6136c81583d91e651e36068904e80e32b74038878ca1df0f647eb50ed8cf6136c23f90eb8b021ca2874c04107d5439e7d98712a187430c40f50e5891e3ff439550e3816603b2870c4cf20b9437e2c08486a1bb0944377862aa1b700ec05350b181ee04aa038c0710b8642c23b6c45d0f6a1db286cc7bf0f92205c3b8872b0ace079a86bc70915d1435602880a6a1a7029c868c01102f502be02c80aea19f41bc2c350c988ea03b2825c6bd2095431e1c686f880e342c43968070a18b00ec01a8482a0b711fc02083eca09f166c7cc87a503ce159422d4f3388fe120c2238a9d807a03a24e4c4450bc910663dc88170831203e81c86cd15291ea637683250d75106624783238ac61caa038cafd216201c4106832315ea03bc4b080d108322bcc25e8d5888332bd403889610ec6225444c85570c86106457c84f515ba06643d484b315ee0fe4849842f0dda1bbc1ef87af883617923d4caf500e225840688d588837112434884a288331d8c32189c90dfe167436290130f7e1f0c40b880f0e561c4c343904e864716842d589c9218a433457c855113922f9c5698af300e2) (ReplayFast.packedGroup 6 0x14dc2c181faa057154c8154f0587320e7c589480f8aa610da331d0030a25158601e80410a1d14768a59075229607e40fb81971e0913ce04980870041116601f912480d7203c398839f00d60e64589440b8166042a065d0a7054901ae1cf880f22ce0e6458840258976163c2a5909703520094205806b082214742b084f308b6116433180cb0e75459e8b3854b070e3b4c3ea87b321fe1cbc407839f07322c528b3c39f0e5e203c39883a5070e277c4ee89e122523c4e3628f130df145962c0847ea2c707741dc516183ba07da8afc4dd0865457620080ff094944fe050913ea29707640c981f4883b162c20e51438ec60f12278c1d909e1203e8a183c122ba0e1c1d28731101e44a4397914a901f44a4407515d82c2368a8adc63500fa45663a387e8a2af07642c35155816e454e01a80eaa2a312c48a7c43d0925453618a8d3ca29741f450d4a9b8d7a2a6a8a4c543101d0a9e2ab82a6a28f077c19a4c77832e31da6bcc68f1af145161c381a8952b1b1454a8500a2870e941cf817e9f573eac28251418cce1c6289fc643227b13a4219480b8d8e202a89dc6c70d8a2d2289cc67d05d5360617d82fd05ea3602899d133227644e4724513b85820b3469b5139858e34f2899ce0d2266382289bc2c1059e397289ac2c91cf544ce1618d28a263010c897c60d049544a62a49128a25b01147a6512b9f7616d2894c5430a9e2862893c61d0c3614ea892c60905be092a891c6cd0b261cf2890c3cf0a05447e7d98f92a23b1b344ba4f958df23e542da511b87723c3c1da5119800e0ae264fc3cf193d445e16e81ac9f5b0abc2f247878a861e1a3cac79510051cde36686c71435032e065873696070fe4267843695d3152477a49cd8a922ba24e2c069138a273256bcfad085d27364e68ad714712bb60b08fd895af1cbc5818be715ae2b8c8658aeca22b19ec2e351138642405a4e2c0690e62271277fceff207144461c7910d80e606920c1c5a90cf611fa0bfc183001205fa885c0650555442625f80d11de944160b18fd8a1ff1b1437c50458c3e097a4e2c0690e5e165c4e29045139e274476986ff0fa63ebc86fc6c50e2d411687f9045160a3b4c3e98efd20722b6c8658af0a08b2f9c82287d31da6437a87fca3b20a228f27ffc4e3029527167ff89c4a1ef001c05350f582c20e347ec50df95b2432c57750d78f32000a858c03f01d1422605e80208fc302f43f0507f8fc6019c00150519da61f4c822cefd20253ffe5728fdd0fa63bf48098ae69fef1a1c26984a29f2f0e347cb4fe38d661b9a7dcc4c9094d3eb601d8f4c9f1b0f2c2c34f2d8c1a1b82789cf951da53b7635886b3077137be2c585b495fb18642ff85e495f3197457bc0c305712bd629385251f712bce0ee903e95a7182451ac03f0495190631d86410bc9272630289618c9a17923fec56508b91d8e3cc877a80e3181c1f5406980e21d8c3fe80690ab2167c8444895880a14ea3b1c0690e5a272457a8af90ffa01c457e8a35031a2b4c6f7876300e2063457c859300d215641d18895039e3e8c0ed8065014625840f98af301a212f40818541079e3ea457b4ad38ec62bd457c807100d215640e481cb0146025c1d18af307d22b4c1e781691b8937be5698cff8a8633b637f8fac993f164c7778ced0a012bee2808adda0161bd24e4c7fd00e201a42ac88998b42137c2e2489580e201a42ac8895113205b40b980210ec6022c1d181ce8ffb01c483f80688a23175437142a78c86139421b406980e201a42aa8afb112a226415385110b4e1d8c2a487fd15e616444e4815d02de05d456e8edd039e019404e808b12c2008426085b70fba1d5c64f8cff1dea04ac0e980f521ed33fe06380d115ea19ec2238486993f2bec2c8807100d214443b18549054e155456e8edd039e02744b085b70faa1eac3e987fd15e613044e4815d079a1e3457a83e31bdd2b760388763073a2b724e4cafb00e201a428885490b4e0a9c2aa8fcd0d7a2724886901f15b9272657d85910a923ffa3fecafb00d21d8c2a482a70b221ff42db87d50f66272435e850b193d272657d859100e201a428887630a920a9c3fe85b70fa605742d385551f963f2457a8ff7079a12b4274878d12c11ff657d85910ec601c4051864300d214442a485a7054e15542878fcd20561ff40e383cd0d7a2bd47fb8961221a03443fc87a51f191446153807100d2155457d8afd0b1e1d8c4e48af30a8e14442db87d31f323b7478981ca95d33bcc2db49c98ec62bf4153807115f6028c28890451e0114462c7807107462b4c2a486c71ffe4432220c6b10dc50a9e0348afb00e2225444c8ae91fe2169c80d851102ea06d40db8f2d15e60a9c36986d90a16092c22084c10976258457a867b139111062888afb0b223cb457985470b6e1f4c7cc815d088233fc57a444180e201a45748ff10a2205d415386d90496142c3698afb0b223cb457985470b6e1f443dc81b7036a406c2d384f5112a226433d85c715ee0fcc4e48961042611042d7848701d2435c76549c989c60aac23f863913910a9e57d8f2d15e601c415384c122122582153c07100d2155457485a71f923cb428881b7036a05d480d82a707d61d6430082aa854f2ba403880690a2205d479685550b4e3f241e6901b15f6164457985470b6e1f543d581b7035e06d40b78ff107c6092c885821320a2)))) (q (q (ReplayFast.packedGroup 6 0x3f3260cc5ad0b5e47b4150813923e13056089820e980f301c11480c718292fc65f88c1898a31a5c90182a297e30bf45f84c1998320bec63d4c478746084260ac5ab22721cca604c5471751301e5e985790aee0eec2bb856b180e0b6c6044c1384b600542f24c0b8aee15ac604c72923f5301e5e985790aee0d6c1dc4bff84aa0e025e9c23315652b1602a85f78c4a096a114cc75188e2f4c2d685af0452044c08d8c15021a1a8460c4229857e31d45e9833b158a009c2fb82288c6b104c31a4bd3988e31d48fb85ad0b5e2f4c17182e117fe02cc5f7811117ba016c1768bda97ff16b45ff8f19180e302c1768c08980f0bc48f94bff98da0bc460c4bef8b5a16bc6034bd3988e31d460982dd17fe2fbc5e94bf5817a04425f7c5ad0b5e3c645fa82f717de02f46284c13988e31d48fb82eb016e16b42d78c9917ca480c62f82f7182631460288110988f31d46238c5105f20bfc60985ad0b5e043409a91ed185930562d685af0226049c60a4c5198ea314462346138c2618d2628c5ad0b5e0bcc17c82ff18ae302c02d80b30221311e63a91f705c20be417f8bf523da2fba603c13302192fc61878c5923da0c4c6064ac5a3ee48045628c4718921a741798c54958b47dc9008c4717e216b42d78ac5240a301c0868c50980f0e8429985210412073c6248133180d481662385ab0b5e30a4109813518a33124603c2f1180d2b162d585af158a4812564c5af14a12b1661485ab0b5e2b14107839f027e0aaa562cc530b5a14bc2d585af0a4230a410780e5028604fc628843717b2104c5648ac709622b12084c0b3021148161088c28a40347dc5f88c49240247b4603920305fe3152901c5ad23e948062d685af2402301c08681351851480662282f7189147d632c91f4a3ff16b432c86190d2947f605e83b6a3ef47dc16c8bfaa3f716ac39951f9839a084260ac10d182937be29f8deea3ef08cc2bc85770b5e0eec51251f58c4a1a528f9c2f718ad47c60288108a3df18947a451ed8b5a16bc8f451eb8b5a16bc17782fb18da30648f4c0bd23cf016c0884e639cc63214638827b18953a2e1a48e249cc7398c63c827f1891398e13b828518a539367318e4d06123a2a731c2ef05fa398a8f2c3690a160d9a8f1c06100b612928f0c72f0d09477e3ac83eb00760aaa8eec7990e913f6e2ac820b1fb5476e3598334a3b300d4099889ea3af1a4c1ff84a2a3ab169422184c90cee474e1f1847ea3a3040c77d50cf8b52433a8e7c42b0c0200ec1f651cd8a8e12d42da51cb82aa02ec01045bb8a8e16ea8e4c4d70d5510662a383f3096a1a3c2dd84190fa1471e0cc820303f1208640f88210f763f1c24785170b6902462aa809102ea07228e2cd3d1c1a0b4c73d51c3856e0af405b82eaa3830b6401f80f0a37f04fc0a2848093730e2c1c689b899a346fc70c8e0704e233428dfd1bf04ca09f466d51bf99de099c71c51bd8b4e16a47a65191801600640744cc9a32209ec1378287199146468c8828104d233528c8d19119953dc67b880eaa37718341b086e6a373002407551b79cb6387c1608e78a343387c6ad82cd1cf10b268db91a11a6e0b2469451a1859646828dbcd5d1c420b1c72e51b5800e005c0be51b3800a00440be51b1a35a161a8d7c26904de38328d6c1ef0176041a575c01b001a03c24afc95f01a22baa8d5c609048d46a63ab87dca34f07fc0fa51a581a204c28d1c60d0489261e06b80cf130d46861698e08a33f00fc1214e9180d60eaa708c0250755351e16082c50586384474884591a8d46767658a9ca3373e640f251998cb20ada8cbc097011600828c8c2751c0143be00b8180a15f3b2c2b080e8a12f18241224669807a06020f6c6250cd107960f2855f03d9400e30d86f09ff31b1c4ff4025874a0e7c1cc802513a53c163218b028cc716342da4025804a0e7c1cc866312c92c2e08281030041228e020889f816603aa331c7311e0a3f743e987a51f3216441e0806b073e0e641c38a3f21de42bc58680d11ff213f42c88fdd0fa61f5444f88a3215e2c348c8815d0fba1d5c3d990030ae6198c585807522d6425c07a818503e5198e7ee87d50f66152c2a98662a32303447cc91910f1942be7ee87d50ebe1eac3d985910a9642ba877c4ad097e130425c8b0d161643bc58750af8b4a42bc801815d034a01d437c8b0b232b1af47e550af8a960f341ec8b0b00ea42bc84b50038a96400c28a51918ebe06a40f390ad034a061c0c481d70bda01b403a9190a32702dc0754ff9879a3fe28c8d0d707a9463e10f821d054946360218514a317010c023850ea0c7418c2da48a58ba2002c2f1817b0dc63f32012c7311e0a152c035839f07320e1c44f88a3114a228451f82031fba1f443e987d5102e1e943d9875f0df21bec35e85eb2316149c0c28fd902ba3f3c2898fcd161a169c58a86ff0d7e1cac309851d004a0f84585518b84063b5c583518987b244fa8c3c553160543be321855321dd06a62a781a8a30b1acc8c1c6050dc546062a8859f22f33f248bc8fcca2ff0774107517d8dc6182c287517b9f9a3f240ab9179808a05ea8bbc5710ae60eea774c4e91dd145d62748758a2e71bfc3e5c6f90f961caa8b8d06f088145be00280eaa2db3e2c12f516b81a212f409551699db2459c0fd880d0b06100425251678a6e065c25291258896008283ac4a9094e) (ReplayFast.packedGroup 6 0x1ecc863524587f2439a75ec4bb079e3af42da52438c1a1b8a891c38d22450db67e6855306d9490602a825ea47f1104371832f077148f610e8366a477183439452399f0a072291bc005000e041a91ac557099a3ec2918d2311bd948ce37783ff1e2948c62e18e9a86fb0df4389522fa45e1b1c3628b2aa45f2cbc3668bbea45b0aec2e5824aa4570f2427b853aa453036c0708020a13b15540b7909c9fc33f841555227864e062a6a2cd4509fe343a912c5cb0ba619120c5c18b02b51c0e2928702a4471a8c22c82aaa40b39d473f84ff1b6941062919040a3ff0ff40315009813e48148ff4083886e10c43008f4c8103150c80440018102000404152219ffa453a90fc191013a0e740e7521d874642aa433c86510ce008282ec4d120b9486e2ab84cd0b8948662cc83cf1529448e2a7816522453ece7d98500a42f148c2e2521589aa17142918527094a160c0f951218b264482609c21f1825316e10f8c5a92bf261c4af500f8b36403a24fc56f093d43b62d490ec8a0f152428351f3873e47ca745c34d1d1544d61609134990f182c64351a7831a469a8e8c44b23a1470605b91c095eb02f415a422d87262bd210bc2170459484e0c6921299171544645513186ca44c2286c5530a19449625484a7080244928f5c321047608e48f5521383fe3b5a7aec4f51eb9123e25a83f3091d48462c3849f817e127a907c5370a4e190c3508436a41b015c2108404988f311c1b8520b83ba16bc38485a90b0d48260ee81f2a40f3a7c6a684571d31248e74f8eb906963882459c92311661b1445d52058bae173c664864492471b3436389229f571b3c7d5520387420f0a843c3c70796421a900c5510b3e3f228fdc3c70bc2173c2aa850f1f9205dc37151f78e1e161a664c4e923f51f3e66491f70f9e381c13c8cdaa3ff0f1c1e4855b0869060e006801b01d203c427181829217470c17149078992060a482c905096212ec4834905921612d44824183878e0f2c0c151fb878e0f2404f91f98ab610c28fbccc919d2383c1338e32a3e708cc15551eb86f6093c1288f591e120ee288bc23306d1439e07d844b09491c6e7cc8faf207a1c6a7ebc59521ce141264ec4cf1fad322e2cf850e990f142c1f64819800a05ea38ec54510311c5630c86550bc9157638a855d0e3931066188c0505fe310263ccc3323d5313e1b88605188f0d9c35986e0987f316478c8c249867309462c80b7222e3202612cc75190e31aa5eccc5f17b10fbe020860707dd14c663a8531189e08a4034853118b20b046408f1918d514c62d585af184a30dc6238c25186e14c461f8c329817177415c453186b2302c2984ac988de1d62298c5790aee14c429983bd1591302e1b2822918f21f7c6054c798aee0d642bc83b895930dfc5644c258a4208a4794856b18f20d7c287836123e6309464e84ff191547ce2d78a7498f308a463c8247008600e46198c36a3e32afc3628ac2a3db00140038110a3d708a42d791eb1cc628ca8f5c5af146146ae111822107793c6605b911697bf197c2f24bd997b22f7a650c5790aee0ee2648c221057617740104c878582313a642c00b01e1320664a8c75059e313a63cc6090c1a302a636c03f2355319e05b82b498cb180c631c03f048d317e30f825898b32fec624cc49189d314e00782b898930b3463a4c458bfe191261fc5ab0b5e30341094c178c06305a619c5ab0a6616bc29091f8982f0a745eec039048d0a5e14b8bdc981b02741084be980fa1d1c3bc4be597ca09e46274bd997b22fa413c8c5297b309ec5ec4bdf98922f7c1408c7897e319f43944beb94ea0f3c5374bdd8c3e2f5602a825c845308a41308c7517aa2f7463a82f518bd2f7617e8c0f23d52f5663a822917e20e4c60b8bd504c20bfc1788beb24061894633825b050601545ee4beb84c2321c606828317d530366508285190d2fc65f88c0d04512fc65f885790aee0d4c60cc3b91889305e60b85310a660e0a60bcbf10a6214cc1a9838497e331d41148c1717e2098c60c82fd18c92fc61148c75182e30645f84c1784c2305c12c82570c3e01546198c5317b30a1c5ec4c3384c209ec13c8c90982f312c1c98e631889303e312825897d731545f54c0d98ea318c6368c8097c3016c12b4bd584c216b42d78bd5181a043402d8f4904ae187c1c98c7918e20a245ef813918612f561308be11866305c30f825904b60e4c02a8c0f05062f52619c261050a0a1c6078bd5072631ea5f0c2610b5a16bc086805b1e92095c30f839317c204e461f828518652f8662c8be117d131661438283190931162d78a6097b72f6c62c8bdf04ce31225edcbdb04c609b45ec4bdb97b609e46224be1850a0a1c5f04e638af215dc7e04c5b8c3e304a625ce631896316c638826504fa3c62625ce6304c23124625826b0506311462a8bd898b70984131827704f2316c62a8be09e3309847318c5918aa2f7a64cc05504b5324612c82570c3e01545f44c7b80aa095a636c26b18bd318e1308c7519020a0c1428be51922315602a8c518c3e096a60ccc1905c647fc9018c06983316b434b8f19180f301c60c8c4504f6318a60cc26f04c6314a603cc4918f209a462c4bf1988a0be462a4229980e08a40638c6d04660bac1cf82e1078631445f880bd183131b62bc857718da0ee419085af144531b62d78a2498af15ac290835906b6)) (q (ReplayFast.packedGroup 6 0x110c26493070dd54b7e96f89e4a7730e547f0538987464e22922c6210de113462689244a76318f49d852ef807e4bba9dbc52707094ed61198366a7670e5415553b18c6e17929d7c67f090a111494882e69f1b13dc7c653ad8cfe12129d5c1b505513cb67968366a75326449d3c4b9174d4e9675c8e61058a39fa9d1c4c1096a26529d0c191073a0dfa9cfc08b25d54e762c78f92a07719ec81d539b8cf6136c23f5399865a062a91ec22324793c0e0468f02a72f110c253539581ea052a9c9c6830e5143ae24184850a1643aa9c8cef10e314e3e2c58500a71b13ec27c8338a717110c2648484a713028c781538789b61aaa405c38d10154e1626492e107921baa7dcc4431f714b8627a85ad088613248eb92e0a05316b4814538387ca143a9c0c5ad088613248eb85c70cee19bc7f54a9ba0563f2c0ae8a9aa6ff111415c537d85f639ba9bdc23f05d5131622184c5184d4de603a812ea6ef16b48eb8feaa5c3475497053758992110c8eb85ad07f2106c7f5867707b6171a7f5c5e51e123faa9b9c4c90dd5402e1ff87f495570e3c55546f78d9a40e480586f69ff716a47fd519ba3361fe256ecadd0a094c8e1d19322a6e30ffc29d536f8e5a2cb277fceff1da54db6319838b0df54dae0b18504a6d3002c00e817aa6cf3b2c078536582c610fa981c0a126054d8e7e685150aa61d629b0c3e50a293d363038f4ca6bf4d7c4de838b13ad4d7e1c6838f15414d7601385f5045d4d6e0ab935980860602115c5f50455321e0228c86a6ab16a49aa53578a1e1e2c7e6473b8086090a1ebc73b0f460f5a9aac67b1dbd489e0b69226a6a7156c0ba930aa6a31b4c6d3534f844608841da530389ba4c0a817c6dd205d4a1e2d39286a69b1a9c76f534b8cfe0baa9a4c5ad088647548eb8f090b0e4d1e8ae8f58a68b0e2c83e5343a13a00829a0c6070c0a3f2299fc03d02f94cee2ce933aa59314d4292864325914cf62d28586a677199c98f9021a0421c6299cc6bd0a254cde34390bea66b0f942404fab8b2a3eaa999c4dd07b212027f0c0a10c863f8489f53318dae1ea2997c3fd02214cb60288020a657156c26e8436a1ff150c87f52198a9a4862994c4e302a14c9e06883cf100d489e0ef922687a30f442405325813a073c15582a1031e4112991c09702e6071a990c4e1021d4c7e2cd80d703d505ae271848282a7086c0a9816a82631304098531d87c6145298dc4e302994c662f782308f270ab41de416b82d61e4a98bc0cf03d54c561c283951e914c4e0508150a623016c083530f872a096a986c56101d54c2e1f08f850ac2462c0244461895e1182984c54925ed40562ca9014a2bf0f6404f915ea60f14a42c3530587b2154c7b0808908614c0e0728150a42f168426392170dd54c0611b8610a5ff15642e252fd9eb2161a97dc3e324014be637285810ae211041f1860508fd4bde2c785b69f2b15247ca45198a321be27bdc50f1ef63f32966c51b25994bd634e84a68edb03443b6900ea5e70f3c9794491887a1242952c3a325494bce2a185930a0144ee0518f0497a32f4489d8b4ca5e31bbc84d52ef85b203b2976cf8503990f9e30383e6a5d706441ce81cca5d30644051839d1e0545062cc9140a5cf18cc57d4bd1867644ec3668bd0a5cb1b6c36a85e4882b15342c983cf0a021bcc20a4afb8a862bea971c65d08993bbe2598eeea5c33c242c34fb38642445a2aecfb30ab9117e83c845e892312cc2484f778aa23dda266c55707f213342184f6187923d8296fc38d16114b7621e8bb6a5b715442b0929495af13341fc855715ae48d296cc6070bfa10ba96bc4d522b94b5632186aaa5a713540874fab82ca3eaa968c39504664a32043c08700411a0636c86810e514b3e36c86750e514b363dc8496810f3c1c127808701fe4b2e2008062a593028421b52c78ba2178c37152c5807e4972288c5c90a214b0e70a8e8d068636fa960c6a702a14afe2e785e10dc54af631282a8a577175c2f086f1245547de2f085dd079647da7abc2a11eae0aaa95cc5d704b51cf62a1873ca56f12ac35084a4a56b02cc959c051020d4ac61c1837b0dda0cda880c04722014abe1c68b14a55b0d7c955c04304914aa605082a8a54f010c93052a584660dc2951c5cb0b9a1c3a950c157066d4a7e878808f05554a763ac9200a5371abc37185c90de14a6635b86f0a52f095c12c805f1f154a562a88f770f16322a949c25b00be0dfa948c0c305794a3e32982baa51b021c12782a0a517087411082e0a513088c1968f40a50f1b741b652858a4a149c1c0528384660baa940c157077140562a1901493870e3c4e1527f8c12092293ec5250a4e0dfa93dc6b10e1d49e61fe808f086949de2e585db0dc549d602880a4a4e7172c2ed86e0a4b349644ef838b138149061519241055549c62908586a4df1acc921526d8c0a181c28a526b8d1e03dc8a7526987fa10da933c5531e0949962b78c26a4a30ab492852638962198a881c0a1220544f6032913ca4c3182412540ed816e03b292fc2ad077549763068248a4b71a9c0a65259871a0e3c552525789ae129a92ac6050dc10c7e0a9831ea4a716b41fc8f5ca4a3093c0104939897612fc49c50f1a1e20aaa927cb6d00ea260a926c23d05d512262928488a49747cc11990f1a1e2029a924c39f0785034e33380d308b9491e2a485b70faa) (q (ReplayFast.packedGroup 6 0x3d7e6f082c51bc900c60188f5e8433013c30b827504311fa62d2918c8fcb029c3bac00f01d101fe3f287e90eea1d1c03f5471807601c26e6d46d1a3751c46f24d199b9a346c1608d189b9b0b341618dcca8e334841618de0a8df176c342546d857e03baa35c2051f6951a60bb8f768ec717ec1ea8763042d41fe036907ea8c7518c890518d808e4632a33cc770a751ea61f984b70929034e21e80d2891f1c143d44323a39a1a3c3e887b9102e0c8c24754658d8a1072a31c7bf0f72118283cd0790e31518610183c2a63f4c7c2b39140a6d707742c347c38b2e4daa3c8c7c30ace1e42a2fc1792615517601a80a7001e03aaa2dc59702c6079a86bc2fd0e551ff63d28f990b221ff43c6902d0be20f540ea81d721ad3a3e25b8e8ea8b316140f954578dfe4fc2a2ac5a70b0d514e0ee9451831a07f40fa5409831a07f49044c9f8a9a1b1464f50578632415a999c09703994c16a0485b8a5931af4964413180ea04c27d0d4510b0615cc26e902b26663e840aa93e701ba4c1481b54518b0615cc26e83dd01c61202037c5a90d0601baa20c18d28814aae30692aaa89f088c10f837aa0c718cc831544d805234aa8e3c5a507b211fa77ac38f1cd91ff606887fd1de93c061d180a31e0141a683485b6a26f47ac826473d8d9a0e3439e42bb9e4e194c07982baa26b1b1c863511d816a03aa009c0130032042a68ec7491a39430e0c681f29a3b34745275091817e042a3a4c6c70d9a2a3a03dc7990e9201ea68ec6c514950b1e6e78ddf058e3472750cea11065108e211805708093a86362911c9c13382489b91351c9138267068e21058a3822746c101238d265e0ed81f2931736fc8488ea092ff25fc1a0834b1c2525fe70a83451d1925c60108f5924bd25263488c268367070c0d9853a927706341009208906b1a3c07b90c30e5520ce4bf898b132e20cc1e08fb5129120ce41a893b106625c40b0817f071a36faa25c2ad004120d64c5899724262522419c98b132e0c841c9883510660da48f58949289340d40cc92149067262c4cb8393064220cc37794489067265ca2586ed0e5e262c4cb83932116444c41a88330dc217fc302860b129240d40ee90cb1e92016c94191f308164e048ec544b93160c844cb8393289342144a4544783fe0f0aa20c2010ab251049f0544587b63c22a21c06104b551060e781f4a87f02dc858543d8cee17929abcf8526ad50ee2cf8f85252950e606f80e7004149b693685151f9a11ec2a990e8a86f187c7a44bdf89ee13e42bd857d17bd50d66d18dfb069a37b2a19c60107d90f16228840f0789130e24684c2a85f149c1ba942ea86319fc241542f8fe6097402f853aa85b10aca0f542b975650a625b8bb8a84f003c00380a8a84b37446f282631bb53a5e74b8da51c4a0d1c7094e979d2e36f41a28dca9d2f0d3c1a18e96a847046468e442d801e001c05241c5838a10b4056542191464764218541f8c021912a0ec55b1ec200840468430a7ff040426b93fea8370144205541983b207ca90ac3930642422c1bf86271e91135626a9214a82f063c0fe80fd03e53e8604f855b0b4a0f6481584dd26a610c40b78f6101ba3e82a0ac35d1d8d1b8e2ff86e2a827112425554118022005c08550638a92418aa07cf990fa616e25eccbd9252d50363bf82490c0610d28a2c2031dae0f0c0c2914489cf0814273540ba7d250268d4812c9f373e6c7bb54078bda104400091dd0789073e0e781cb00a200dc8e554058072500e3018248a80313ec27a81808e071784006833703021c0c1bf52398aaa05d491c53ff831a3e8c0f9814f03b20212955c365255518d62f486170c694f7e0df80a48eeb17ec3ba879f27be08ba9fec0bd05794fee81b8f76a7f340e40b487c90ee207926e9c00702150b4e1698dd2943f155450f530b8aa64c2a159d1eb06420ed41bd836706d2094412790370dbe1b5c15985e4a7ef196c15d53f59d2e389419e8ea0a7e71ee440b8492a2fb15542d2917d1f9d4fc640b868f0e554fbe329864f07754fb625184a70802041a8e2cf25001e096a70cc36124b9382e02a828f0155375e7058e1904de380a169c2d3238a0b346ae42d385a60b3c69e4dd39c424f2c8e24d9f9bae367c27f8dd2912b3e2c44a53eb8cb60ada9f4c58d097e16e29f3c15502f54de626093789c2338441d453e589b60f7423f84810d4600d421944938646124a90ac101242a08142b78573094a14dc0f953e3873640329f0c18d040207e29efc16507a94f7616d9260a7b705a468a53d98ca63dd2796c209243d3b46796836a813307fc0c8839b1e02026476853998d8a401a949c37b0baa1bb49494e919d220ea290ac2052429127e2c1849ea71f077c9cc52c98a7e4e3a948c4e92591369e3768da6a2431504890465d8cba4a428f5c21d23d542be27a90ae914b007445250c78a9e431a38dc59d0e35459e0c99166a21f15348874fa9895e3ea2374c35b0d661ba29ddc4430e1246ac33d84c927764e04394860b26ed4f5e05e9310a7ab05747d345bb898216ea9e9c6a90d46120a9e8c67f09b612129e7c3fb085d4f3630686e8a7970b4469453c98fa216e29e3c04304954f1689892a70e514f0e1e08e0aa63b44bc98e824aa5130cbc94453c18dfe1c627f6cfed0355342e68581211b114efe27d84f906694ef6305847ea7771c3434893078b5a) (ReplayFast.packedGroup 6 0x213c00d80150cc6080c085903508322312441cfc906ca143a41fc35906b61452400c17b0a29198e00d801522c2042c7da88010cc63a441e14663883a005400692490156173c2eb864522c203d44008fb504be3b5c0c283c707860e1c33190f3048e1f3c4459105107d198e2a4884f120a198c3e888498d1e4fca400ced70a4e3ed41e3801f107a3f648a2441d909e212420e86bd1106080c76b85271002231c46548018406458476b8527214218b42a483c7079213a421883c302660e1c39793d30df620047e39263121e1b1448950a1878e0f24217813b0869232e41e85532289220e20e86bd10920f1ca5088830aa64afa441c849083a528439788cb0d8a233a42fc15d1de51076424841d107a154c8a2885f0aa60f1c00f88831f6a3f664638fd90a1e405c7b783c29fb30d8c1e148c7878e144c7e4901706aa0f0a441c83d0aa615242d7884f078e003400d8203294250c4441902b0a1e03ac2c490170b6e0d6c3e987a5119e20ac46384b9087a0344069845d11221984175488382ba0d8c1b292bb030a15247ee8fd90faa0e3c3d9875f1106069c37a8065214150c62a983c7257f3f2c289815d10563bcc4635145878e003400f817b257e144a20ec849228a107410188672942232a20ec5491f6a1074465514590be2122454c0cf1ac1217e00d801510be080ca18884690bf3ed44234849909e212442f88a911d222f6a2b8fdc91532124433914511c1219e2a4841d82c6107242fc85f11c21b1439788e890bf1af41e385531f96144c7e488db02ba15cc45e8fbf04063bcc416471b8306235c2d8871b0e6620f62d388748e3716c43998549109e0f2c27b920b11e223f493187d31dfa40e44548af31185060e00f800d002a006c433871b294e21ec435884f030621fc41e83c70dfe40cc80394a910c5060e41e8ff50fa63bf4a558edf0d4e19f433d885f030621cc06b84b11ab152ae2d3911310f240e443148218962208241ec83d10e31cbc437483d8d7a21fc37f90068e37529c43d8549109e20f4a55887f0b1e1c6ca2b85b490bb1a3c85f482386420e4c768471b878e0f2c25684b9096212d4411887310e244fc7ee885d0fa60e3c54b88791f9640ac8e386bd02ba198438d54ab8e5e20f443d800d003e084420c8871228a21e40be81631b4552a6362949510f1529e398886ea7934fcc9e454a58fa240d407a93f299970a1413f8cca90431a3c2c6843d10421caaa2bd4570fa1528e27f8dc8a943006c00a9431821640d29fac6c5123945162a985a7078e003400f91450a1d3af61cd83c29bdf3efc75e46638cc637bc48750098ab6487c804532184660a92806c1fd031a40328a2cfc90dba05ea879c4e301ca50c283bc5a523f5377e18582ff1bbd3e362aa85a70a1d3c4e26d867f238d3af60c692ba92330814990491789d608140874915991644c490049098e2e3ebc83b48f5842a07e246ec53f1d79232642d8075121122c64bf93f490eb1c2443a484f909e23d2444c5550a1d21d62d781dd1f19213e427872f1231213e46e94a90fa63bf443a8915202652844274875a9521f4c7d794a5122e163c43a88b10d8e3e4a43ac8dd2946213ca568f13294e1af446e94a90faa1d7c3d994a5122e15241e385dd00360e3c464888922260c8428783b50572057443a81a700ca43cc8f9487591ba529448b94a90faa1d7c2a4801b002a061443a90bd228a042aa53d4ab11b93c4ea5487d50f6623747898915294e1af436388b1295752aca56c22d119152ae1e388dd1f92444c46454a9a94a3fd448b54a7a94a245c2a486f89e27529448b85491e2551962a49464a94b2374464947d10e9528e46e94a1a42621d2a4dc59f23f552562aa9494a80b0a74a02516f8afa15dc29d504781c6411604a8150a04f46a49bc501d8b4e3f227bec14301dd3d6e33c8f5a806317ac208803091273f740b088928dd318343744ed582ee40aa6e9c0b322de102a582c181160300146e94aff8f6a116a403c163100d2bc60bb901c95cf414c8234adb999a09b47024a3d807202aa4e8c2a1208a0aaa4e2d2270041258e2aa8fa31f6a077476a9417204d227621b843307ba3d82052cf7d1f0a029239ec1610b2e1cf2132c2651ce1123e36a848e8ffb01a43fe8b049137160c23f47fd947a01a45738af11f6a526c4e88fdd0faa1ecc3e985910a96227444d90cb0406271456d896309fa43d40b0838d0312146483486bd00ea01b457f8fcb160212fc3fe549f875e47bc1c14b058e622c12a4ed1010549526e51e806924262bc2a4cc6ed292f0cbc1bf5489a9124fa2779c0d127d23bcc0f2549582ee144aa49c55904022262a48c73100d1523e25c93f2a91b462c8974f4b843e087415148959e9622528abc4fb22ad522e0719432a9133bcc80741d183a20efaa43c0b327d944562d49114a82b1acca0a4af78b5e07742c38af7077552162ea86ef066e0dfa869c03721a541260598ec28e9b08248244495813a084a097c07507e603dc25b812f0e9a1252a41ce3904f638b2181ce2f1b0e0c0c7244fa9879e3ea2a40c04507d14b862d292e0994f133c61349cb81a2272c653547f8baa1912402c5531f923f341f08804a8fb081c7da547ba346463412154638d1e518aa3cd3ed021951de25286949ee701047b954758c0243a203dc04d005217cc20783c5023a01eaa39c5551f91))))) (q (q (q (ReplayFast.packedGroup 6 0x3eae7c583849b8722c40db8e968a8b15147d54165871a05943668dc28c0318042ff8fc883530e340d4530fa45e372a813d0270b754ad600480a8a0b708240c893e29fdf0c2473e4ded810a0722651c5511ef5325e2aa8f7a98c302dc1694c21831a08040fa4c1f80b645b260ece2f062239f2600c2e122661ff257ec3a91bd92726263844320b64252496c397039900b601682fd192d08c627c84f504611e8e1b88723189d1de609286d08e9713e427a86e08bf306fc05644f785a2324a118c7230dc102c611084f909ee194c30485e4805b02c463485f9005a08c461087791802088406384f909ee0bdc60f86250e9600c67ad82ea805b02c463485f9006200b23bcc5f9016231a4018d0b3018e1a64175402d983a24b42fc802d046202c463480c70061036600382bc80630afc32c8221067613e427b8c7f189a3174175862512c217944e48c8f01b2181c1b78c9b0ef232241b987a3006209641498be2925b08c40588c69183a31fc62e874b8c4a3c943ed800f261d17e63a58353016231a42bf857d077247f42fc8659044213e427b86250bca08fc8cc474b98fe08c60588c6904621d2c15f857f0afa24b41ad83b9233124b60588c690e960afc17a838706d631748cc83210fb51d2e1188387016231a432c822109f213dc3a586250bca08ec11f860d181e3fbc8cc474b846202c46348659044213e427b874b0bca08ec11f860315fa22023a5cc5d0e96186411880b118d224b48598c1c925b2bf40588c69044213dc27d82db046608f41568021183a014428f83870a5a0734063857b09ea15b46478c9317c64ad461a8121270624b4644813d090a44023a5c0b10e9631a260ec2f718212bf6135828518c108c61c380b118d20884063823106e20bac4e4862505ea31723a5d1fd0bf3304417b8c5c84630e1c0588c690cb208841b3837123320c843ed85f904620b3462645f989f213dc57e40b1a7361a8405842318546099444040d9a63208c42fc8ca2805b00b40158c1c8163308c9cd82c3016200ac9ef8c8d19260494325845501b21d2c34e87ef191e17a433553df8d324e6a4e4c4f909ee27229e5c28f19314eee1768c5ca7370bcc64b538580720a649ef538388ae40829b6c4db086d4d6634e861f17bd4d460b189fea69704e493a532d8536500a992c4f50a52147c21a843708e2440298ec4f509f64d627a6c03b1e99258630c89608f4313e427a87a092c313e427b85fd12c14bce026811b00f94b8e01b8d3ea59f13d427d8037259d4b6e01a84f709f602cc99652cf836a05f295fc4f509f64cfa95acc2303462f8a938c51f24e1130e08e84c2a53f169424244c388a2130a165ce7b1a7a0b2c724522b8eb24aac7e4521f847e0da28fbc0150036041a8a1c5ad0a5212742c3512b817a041a745c7b320e1262e25e8cfa8697262c7458da50696372a7b1cbad079e2efa3dec011002e041a3d0c5ff0dcd130e1e2840f0f421ef42614d458dda3d8a69fc15702f934666a28d3e858f346416350fd8b1e152489590be9f773eec85f50eb902e42fa850c6c525e5421e20883d4a08f14e4a1750218052501a723c5a91c8d2a562ca8a94901f00cc40740d38b32034a26ec4dd208d1d8e01987629e6f151479b500f8aa250ea1e2c5f30789402616793ca91bb163446e4ffd80ca51324a4c13325691f0e2a287c2853f11244a441c5853e0712705c0391c151b8e35786e29b4f1c2c6d3449f8af6127a636c2df18d93f6606192e29f8f421c0c14907920e060a7a0c31500d13ba67a485d31ee93b6ea278f409d13487c9924e718b4e43aa723c907277538e62d2938495bb150c56e4e35800a4a7a54ac543152938ce2d2931c9c1f15349b64e0789ee47da701c0e5269538062d4939a9baf02847744da78dda4d426cec59f25b535fe2d392ce9a6b1cac7fe87a88f6b0a8c0df82a48edb12fca0545638b361db42b285632042403a3b6c59b01a211743b687b50ace204438c4d1781a216647cc8faf201e07942b3815d1f3533be0c680910a39336e01a889699af1c2c6d3480f8bf6450c10b427f80820fbc23d880f00e109ce2d2938284e309c41398edb050a0a0c66d427384e2335c71682871c7109c6138827304da09bc677427384e2338c13a8e7084e309ac139827119d1099613f82651bae09ac1398e0e84ff345ca41827704fe38ca68bce031c020a14703426584c609a41324d138b5e161c29681f4927324e449e84bd141934466898d1706823442069c4b301a534366868e4705fe35fa686c2f905ee3672681c2d11a060be417b8d0c9a0734d417f8d029b1738d474483111b1537be0cc92b095d3376c6f282f91bf1241653c86c514e9232e0809160918f039433f84e321e61aac8e7814a8e9b0e6c0c885550e9923161d085dd0bc2006c2eb85cf2116444c19091fb076a1b8460988c38642445c15c488b8dfe4cea38dd3f51251198e2c88892883b08cc87e418383061074472873111ad060e331841d119a198c20e81831f6a1c6c10189008e3752840c146638306006c00a871b1f6a198c81a484f8d8a45ca38dc7311185198e102810a883b060c2d7884f078e0f2c2f085d70a921c6c20e9213031a07fc33188d90ab648ac6f7857303a61bc41cd9009039620b40ae84b922122ba446d80c709b61202331c419109d1076331884f083a106446c4663883a) (ReplayFast.packedGroup 6 0x4bdc3ea87b30fa2205c55690bf20e21a1c3478b69098a2dda5d8c42d1e692e56101924896e3080c4654b3d8782379258fc9ed159a2dfc4058b10959b1cbc5b04a81819e0792487cba113f6202c58f490d972a24345408fb516e124365d88b7126c61cbc5e4890d00d60e6c1c98acd22524d1459e490d921a1cbc5e49363178e1bfc8198b3c921b4d943978b71121e24341908a81210a1bb4411936ba1963f0c1568ec3226f0c84a648e63045a422c0ee8199206a0ee47c58f491e1244dc3029282a6cb080c54053638e622ec284cc09f213148ae3478d34a31f033c0945075a2ce41d28b4cc6705a5459e3ac8882a12322547c586f09bdf3ed46f75075a31648ac92e936282cb3a44372816483931564100818d039122362d09028910f017429485872286424200ec01d001606dc0bd4825843a087c8c784330f9e209444384c111190cce2d7833506664efc35c936aa04b35ec1a78d66810f040426b80870d3241d2805d13305c2220251ac6932015223e1328271007249fa043d4d72a2a021c4478a350406040426b84d50296409434e8fb9094e408c3fa856f0a460ffc62283af22f205fc1a59364a04b00fca014a35840628d2447c08729ae080c4478a35827e5014a8f488fa9ae080c447821d044238241718068911f040426b814b010e18fca6f888f0522459c51a488f8202135c0a5888f057e382457c877d094d223e043810129be135c0a594d7040601a4070869d2249021ea6b82030202537c26b95130d561a448129169111e463c0a582ab010e038415c951c911f04fc27982d305d6223a043d4d70406545408094df010e0ea2812c4d72a260404a6f916909ae0404a6f951529ae544c35586930d22546c81282032a3e04fc7b29518a04b080c26a91692a3e04fc8c790250e65547e16982eb00d1546ea89810129be546ca8f84f30ba2178c373551f89ae0404a6f94d70406544c35591690d22545415583a9206a0edc485951d9c1201a2a8dc4d70202537ca6b82032a2654540bf951709e645a4a8cce9706960a941b983a8aa2f088c10e8e96a2d3040410e84f3029600fc8b45513a9ae545408094df09ae544c8e486912a2e0874a8c83b705ce03848b4536593ae2c9c5968b2526ca2caaa8cd51529ae544c8e486912a2e087408094df09ae40d43f99167007245a2a8bc10129be135c17582e3121604fc11090350fe6459aa89c20309ae544c09f94c50d560b4c349888119320ebc132551389ae545ca8986ab0d261df412d919f0f9e382444055178202135c0a554d78202545c29b94d70b0607daa8bc10103f1545608081fd031a07e2965d4df09e6053a8b3c10102960384914916725951fce60787f30fe90b9635182e4aa274574221915aaa23152c834550f8ae60ef2a86ce251cfe0b346b04c3f987e2202a85c55503764d5aa84c5552a0f13d42b09366a9f753ec70e55058d5e1bc2a3fc5cd28fd42ae10483a52155540e636839f08b1456e002800f01e1185e027861722b5540629185250c5553fe72f82ff1b0553f638483bca9bf0f2ca6f54fb9cb20b0473b54f99ba237841608de4a9ef0f241e584a3030553d614d8c64a9e739b46a682d11d3d53c61948e909ea70c9c7a954ef87920f2c0c184d729d153b632c8694a9d71c249f554db816e536aa74c4a329cf42cc57c84a4a9cb446412354e39c2a394c1608e6ca9c338ac1608e2ea9bf0f24a6b81829a673f549364c8580323212659ce7f1ac20b0c7304ca9995209bc1368cb2995332a41438d329a5b32ac69682751a8531ae2c091d720dd2fee63a8c6b05862fea165c2cb29be53841618d5ca9c33974a6fc2d1058a34daa6ec017001203c2a6dc03501e1536617b8e2aa8ab13d4a2a54d789ae129292bc00b003a060272ac011000a0602728c5551b75393e08092569b77169c853948d203936c62d385149b5f0b0c6d88dbb068236ca6d5c191039a14941bf4da99b5236ac72a83471c9d36a66d48daf067e39426d4c34d068236a2a6ad48d1f9127362c889cca9a71f4c8214f6d801205647b654d1a24e1912a67cf8b224e0992a66c017001203a24e6c9cd03d543be00390eea997183451a54c98a5a14ac1bf54c785223f92a62c0390485530e06793f8a983009415554bf824e046c68550b58b9242d23d3d3090f4e1f4aa5ec361234546e600b91b8a977040c77654b98e124e4e2d49392a90b204c3b781e4849317341244defa29606640fc8def290a3d22a5bc55325e152d62d38edea9670cec1d0802501593c0e0c78f02a96305a428250998ab64262a57c39b295b08241e1529f8cfe43cc07284e31c060b9c39c865d253d2c16a088b048293160c2b980e309960404240803b0291415e0679056a0db110c8365197874a465c0e354ab8fa64fa269fc17f1a7e0da2a54c2b915f20adc0f08586a94f3b2c7c3533387464ccaa50c6cd1f4d1e9e2ce87a6a90748047f48f76a8af02f4085544da87633cc6b9811b1bcd50eea1d811f024e32d2a1dccbd023a35b2661cde7198604846914ec58bde0a0476254318b52121235dc32b0d7550be2d29028a81f169484a540b8b22503c0f250798aca159c83c845ca80f1b7c7e651d38b0215c48e953f58aa245e29f1c897000a102a868c00521a14f7e33f80e509094e6e1288382a70705a40b08a06a173001c85c5319a4864a72832d41720c9)) (q (ReplayFast.packedGroup 6 0x10e4a4e427d84fa383235fcf8b1e9119962bf81f28c2b15cc0f945f1891e4b943368ede85af18b48e441d789be4eb20d1c1a303ab019c53a41a380ce281c0d18bbd01323f743e88b89102e075c5b08fb5206a2bcc07a81d525ba2c7a0ebc06714362d847da903503ab040410a41a380ce281c48d872d03ba019c2d788fd11f22efc5f38b2b123e20cc5b08199206a0c8407a87511752155c27281a3121a27745db83f9053e50840ea8069202e2e849bb823f25b20baa0eac0d10dfe0c545cf91410cce206c40890bf0f0a0c2416b41a389ca155c5df8be716562d8419086ff11f623dc47e88f90b424dd45db8a1b0d1e206c40e881f1f323ebc3d987bb0ea6068c034867f07722e842be847f25e251120d1c59d0a9e0afc98b80cf12421c6438b81e50aca07540eb85f10cca1afc0d1849720fe185437d4751977e247c4198b61206a03d45f38b2b0642066403a89b3143642fc269868713da24348b587510f6641c455f8ba1072a40c425149ed89a60c8422186eb23ae14d498a903093bb1a3c25988789367207c3a9881d0f6640d407a832111fa23e403a916b20e2243455f85a109be0e5484286ed0dde2f1c490911717424ef4370492180d23d048c7491fa8d62d8248dc0671711243e33f86aa8b87170c3554879a44242fa3d4c0f70f5121de07e80628f1b221c29d465f8892197a033c72f00ce1e349098a5b00ce1e34909890f151e21e443b891b121a0e6c0c886ff295e4c2481987d314962e7c731822d1f86422c190891f14720abca64837f02e60ab47c586ed01d617947ad937a923f0c84411891d8dda0dfa487c73100ce24743c648cb84664a0c3ccd19305c51e365aa806714d21db60ff8ebc8e9308cc74440678e62019a2f9d03108bb2e84251438987124432033c72f00cd01b6068876c80cf019c4f6806716fe01b4033874908ba20cc748946088bb246c0368067121a2f245bb8b1080db019c4f6806716fe246c486806d1fba1f4c5cf87d50ebe1f4440b854b00ce1d24487845d1066034425f90fd151a0c4c3b6445da69e077410188cb22c2452c0fa83c3030603e407e818518ee0e1c0d5806515c648a411e81510d4e0baa036cb7d00cf1d24487891b1366019c4ee8a1880cf246c4878749136624347da82031066034481a80f50b362a1c25f93e90a961f4c3ee87a50eae04ac036807500ce370448f892116960584884878d0aca07540eb845d000617cc3cc83d49b833ed41018833206a03d448680d127d21f4440b8a8d0ed92dde0b08ef2951b0bf485f4a879236243c3a48b7713673ed41018199206a432c1908393242a4d3c842911704661bb437083670b9e4daa3a4c9b314b62a3c5468749151a3f7448787d1102e0c841c990311742217485f8a8707861a1c25184d7041d2f460639282974316042c183b8973f3ebc7cc931e921f243c3978ba093f7080c80c490f973e1c444878b55123624345cf89fb1fba1f4440b90bf07260f0c53482031066034418982fd0ed9246e398844f01322e7c48d891da4262a3248dc44f01322e7c48d891d15192f265f38b48923b3ed45be491b889e026448e891b173e1cbc5e4820307822ddc5e88b7c9b6f3a7c1678e1497a307743978199206a0c8488990cb226e422c1bf921500b6445c376840b0dc2182c9c04bc9889e02645464b8f8c5a0e3c37d4b77943205fc3728bd1169205846e548e18ae2160424048df8bbe0082449c1211bc521460fe8fb48133224c428890d171229a40ff818d11c2237c5aa839b01323efc8a58f8f03f22e3c0e785250706016c7738b7702160214071932896ef07fc0c681f907363efc0e785250706016c77385831f1e452c74684c923ae20cc7a484c1012e4c8c8cb86691985224e428890d11262dda5ccc3a304722e625e3c66f28792f0e073924c9733025c1504b7796c216c439987090b52164453a81dd1f6a40d42a481fd01ea16dc41987d116ee391ca478bb696ef1a1c3479307176d2d0e33d85a909c63feca45847e955b43cc3bf8e02912724344288aad0736484c3978a8f16860c8481886ff112636dc9844b43a4262a3c5498a4a966b033c9824aada426296a429c4db25a921464298b8910a616c4428873294372efc42e8bb690a3214c4288aad0b62243450d8fb5206a2bcc10a80f5020204d47fd843b163f16445958bb7071a1a3c8218aed259a1f4250dca7510a72144556890d0e5e214c50d8ba11fba1f4440b90bf0d0e0bf4347831317323a342628833204e2e3a566c4c120ad286e53488538e5e2144556890d10a606647da90350406286c19091130726432c84283b506f60abc90a86ed017a016c461810b0dc2182c30285c6943705fc7da8203206a20cc7ee87d1102e03d41e08a1b17ce42fc34382fd0d1e409c5a184c51669286e2a58591169605841c6906900ea2f0c6d984db024e3702429caad0e5e2144486885307260c848188fdd0fa2205c54790bf11271a1c3479373150d214e428872f0e9316445258a8f0e92224a428ca07121a2ab439789fb10a621444d981dd03323ed481a820313ba0c84889839321964854842837b222e44dc12786ed0dc2039c205863f26ea492a4eeca1b15262772556c90d159a2c7c5568b6096d3037482c4aad93da2dfc2a592f70fa2205c52d8aad172a20cc85f868705fa1a3c1898b77204e13145b44aad8a96) (q (ReplayFast.packedGroup 6 0x4c2a20fca09136a40d40ee8fb501ea080c49e8a1d0b3a282442a89df0d8e33fc7c980671012204c40b8755217e217434382fd142a38e45088e7f01a248fc09686790bfe12b435541c9883e108c3988a61040206442ac85ab29264f846108fbd1f1e15fc2e284e509d6134c353810b000a0174028911d0a76072417586ed26322c12211c41f0e6227ca20fc4232102107c3988a42883f1cc48408a790b3a21b443781910ab216ac3638f931012204c40b876f0eaa1f1c85f885d20721a1c18982fd14e629d47d984d309ea167c4a3844d14e203440f28129025a057403284bd19163dec20f8a6e889b13d438192e1098e161444644238846275ca3e89aa88471cc44d8946b206a07740cc893701ea282c2ce884b0b561b1c67f8f93140e202440984f50b3e154440b876f0eaa42fc42e868705fa281471c84d3140603440f28129025a057403284bd19163dec500841f8dda107c7d8401380262d5c211801313de484c52e442396c6004e211873113e6294c9f08c210ab208042b985c503b615fc0c685ab29264aec27584e509a61aa4009810b039e016c02e8051074e14ec0e482a525364a7458244238e6227945298201031a24eca4981dd084648bc3728dfa884715642d584f5021e108c26984e50d421c2c8488ae8884716ac2ac92bb0b3e043c91c858709a602fc211844ca77b034455d53ad9cda0b3470a539b8dde4e6a62dcaf9077519ce286855325e219ca18ecf0724a5090633e81990e12077481a8fb5269e0ee41dd8215065e0cb418e82af26f604f409a80fd2272008411a8241075e1794377949f0706316c35552fb8dba4bea9d5c23714d14e4e1908ae2a71f1bcc7d3501f846e0baa24ac39d0aaa125480f537199ca39dc2078e74a5d30a4435547f397c21fca881c39d22064ba2024c23d00911e36384944f10a240d40ee83b907760cbc157937118e61e329c3c67d1dbd4dee0c1810129bd4dce6d383bb055e1e329b8c7092726391c3738f2328ae18fc02d82a28f1b06342d7878ca6d7339408a8d86a6cb19fc9c3536383b607ea9a1c09126852b4e15f82c1058637445698d20a6c31bcc73c533999b602cc85882a0933f033c4cf533381de1694857407180e20baa998d0b524814c9e35482a8a647169450f531f84661ed26bfc1b727551e362aa85a71afe1e3298acfcf0eb14c1e271867b0d554bee33e94b4a5bb1a840a552d981ca4ca296ac1790b4a4d82969c1391ead3bae0518eeaa59b150c3628504a58b320c218526f978e11fa926c15d00ca0722211c4f50ba6177c2ed86f10a76017421193428ce741bc339524b9f5a0eea3c6c5e50dde1e32807d0d3201d488603a8077137533be0fe8ceea3d70e548f55125a9ee4492798c0dd1e6130760fe8c1c898700a4261521f826a225a843c5ed210d411e29690468c6b09d431a4ec5804e3b1266dc13319b508c630282308e9717fc3a54f3786b649ba748c5971e6d0f1601483c48e071554748429f899e0a7a24fc575093d007e00f870285670e541595215873e492a03fc02f00fd327e2578c9ea3ff167c2a882eb05c6464e05b930ca31f1bbc3d7516b9ec210da8a8c6b3192d451e765930c9fa709441bd4fab83ba167c2a885ab09ea0c840cc934f1f56378e38593308f5f14d437687ae89c34b842c281dd09c2083240cd0b91bc620640854fab9fa61bbc7d5513b83c2111c7f5492d832224b289bd0a71229443636f83df2401442636f92faa20b0c9c2784ff384163fca87ec17904e543ee0b7938ea0ff221c78a488d911a10047ac44e189c2167c27a8443111a4b5c0ef8b69266a3d6216ac59d1f323ebc16a8f9a8f531a3c3d450698cf6416626d8ffb238d3cc62718f308cbf1a44157865ea0af16b43779370a09712e434793c88faf1a3c3eb4ffb888e40ac1ec84db02de50726f6c18d03fa3e8c6f641539fe21cca015c02b02a519ce339902e9fa73c240e885e49f67082c9694f3d8306135ca7b4ee782ea0732767c4e327bd117e33380d7267645042b2845e9d2305d41394e89876a451c1dd40a589ea02926f1d4111db137069f48ef3291237043e9815d0ace0f347d793390e2d370606893e929121f4c2b287a51d9d31be33f88528faf12c43eb9150810f439c04348df831a07f47d185af03ba1c245a594170b0e237c22647d78fae16e2617c047086530ae8538f3c8c2b18542e242d582ba0792112c22505a9075e2d081d691870e544614c1d8746027487d4c13872a3eca3a8c09d1bae44fc3218750980750640434bf18ae616145f84bff899e0a7c8eb92e48dd71bac1b44bc986423f0c1bd927d29920abc7c58c1296ff0abc15685e500421bbc5ff46db8db6487a5bec55b2275125624a92ea96ef05cc11e836696ab1e441c1499f81ae267a232c46501dd2d2e0809408963f31bc94b8e2c80df03940374b11830a44124e4c5a113912b8e11991170dd7412c1b344c7898e1baa3c8c53b1f16510a38ec5970e3a1e443e1479383363c1c7ac87928a0b447c2824a8f84a20a8a3a4c55904161d22543c541264d1d261d1874894d3172431f924094b705cc9994a4b8b4228e6263909494371af44334a199b4637c427f8dfa93db361c4d9cfd31c91248660e8d86923f065c8ff48fb9bb237a413a8cbc91f300d4a1380ea91ef30ac61782f71805204617192c505cd1e163be82d28ea3) (ReplayFast.packedGroup 6 0x4b431788e3295a0e1c8a480670e9e29723aec6cd27491d6e8d18c2b04851d3e2aa85af031a4aec677473f866e18bc4fe471d98961e4219bc01f025a0cdca57812d003e0cdc382862f13691c161018fb4866f04b431789ef24260cda367c5cd28dd0cde3178a5c81a71554033401f825a1cbc00f80d3025a3af4317833701a50d46113838b06a10cde52e812d0c5e484c5ab401f81a604b4317801f00250a2e2aa90a7291a51ca00fc1ff149a252c54880cf0b3a1bfc00f80670aaa0cdc54186672676117c5cf9079079a1e0425684bd096629f454483f9193a190c218862d14560194113838b06320a2a19bc1ff1296033c0ff8a910b3a293436393f90fe2019c4098a6b0b4a1dbc0f581e503a605742118c970e160ee2069c12d0e5e18bc19b8a1113be04b40098a1d127a1bfc8a088130f6e034c50a87c71012205c06790bf20721a1c033914110261dbc333859b08be4cec0f283cd20f205742568939184e154c2b7850e866f18bc19b89b4803f05a4a42801e866f18bc49e8337143a1cbc09643378026033c31789df025a1b1c3f888130f8e40e403386c70fe2204c3b788090f72167442a885703d607940e9856502ba27f48158a0d13de4b8481a8a1501ea3a3a096c62f14120cdc53b81fd02590cde00982bf066e03bc31789991766035c8a643378c5e0cdc53b46898996110c9a39028866f18bc5048013066e1a24096c12d16c51a265968bbd03fa530c4cc43378c5e282438183370d12240447f8b8b031a258a344c337002618bc50486891332033c15f85550e0606343828dbb0b523ccc33d86cf17550cde009862f14121a240fe8999019e0afc2aa8dbb0b5e16a45968f330cf62eac19b86cf8d9e4e2ca1447058b5e4ccc44b94588d9f356435382d28d131ccc317c7310c5d19a6710833d1d2918be009862f0e5a19a491786e50d1237ea365c0cf01ae264a344c201148629e467f8a748cd31a2415f9137021e15647f988990d4e19a2344c2010416251c067872d0d110cde6dd94cd26661c14384871f066e370a344ca430b3e29e42ce86ff0d8e1c5c53088130ede07940f5815d03a6108c64b8f770d620ee2317c9b10e5a275c15f8a0b0b3a1bfc363871710261dbc3e39039140e167c2a8862f2296043c9fa84df0d4e523448b866981de0b4a317c59f141616741028937019e4c5c0f281d313e605747bb8edd19451466381905889c31cbc3fe44238aaa108a180c3011c9112468a982aa889b3d640108f0924bd108e8a88fcc883f039498d424189ea451a018c1f90dda4ec41ef8c9c802700c4397803126de01a401880130e5a29dc20f819f08460ea40cf82411715108e211838d16c605842268b8b0b5e1c240ee903528aa0eec0808fd8889b2e2c07286831f6a40d46df813d1ce1108e39e8bbc883f004c018872d14ee2d8c0cf8215025b3ed45c54079819a254403c8990819b01d40398ab88063004c0968731019a29340188b131642105e1e08fb480632b645898b2128c206642d788b5116e067c0ee8fb5206a073c018939b1eb60f5c31f8237298238d417182eb055a00d40758021014e0cb480b937528ad0f5e784924a806325cc45a88b7169a067c552925900e631fc54b8ceb00ce02b49a5855325e200d401c80308353080c6f740cd802604b439880cd17ce2a42066c0cd17ce26945d182031f6a2e02066c16117ce1ff41c6873d00ce03345e2855307ae2f2c06881e50ece1dac3dc875f215a06a40d2862d0a3601945818bcf01ee12421ebcfcb07b219fc26d8a9b0d7a120c28c80c72335033639e838d0a9e249c492816100ea06943ad875d0ec21cfc40b8f991e2e200c81e81e50df21bec39580c7019a034436186cb0c5a18bc3438bcb0b4a19fc9c586ab179e12b41f9868907ae105a172c163259905960bf8164825b004c0e4812d17822f9c59641c994862f9c53c412d80d2067c0e4812d034648bc3e18efd0ff21c748638b2e825b107c58b891712d22cbc2cf8551033e22948a2819903ba40d47da80f505ca328c0ae881909c248cc5938f5b1a2e03443ae874f1036444485f8aa10d0e0bf409685c3097a190c592441f97ce0e340b08b8d122e266c2cf8551033e22948a2819903ba40d47da82e51946206427084d3176a03440f2876b0ebe42b40d2862d00ca01d47d88bac85cb167c2d586ed0e1641fa0e7c6ed065e42120e4cb0917ce2d92009c0130e5e0724009872d00d229dc0e78b8a83f3133c3d79252839f240459681cf177a05a481c91490f7e1f241c3838b16c6205c3b88ac110a226649fc903d01a21cac5d982fd0f19073e0ee8709120223fc27a8b63206a21449b941c980261cb43978a088027004c03481c9139e28ec9098aee8393004ca4841bd8aaa064464b8fcd0dda1acc1bf401f8d9e1fc2009c0130392107c4fe8b8b14d60e6c0c881ff1f7e513c7de914b1f1e37bc0fc92b1049e108c00f9197039e472c33481bd24fa010c7c482ab057a0b92211c55523f6073a20fc41f0846484c5268a910b3a484c43d934f07361b1c7c988091026205c3e390bf20720c3c189830905fa019c87d83c31b0e38bc7248209246e016ca25442397822cb453b903501ea21444cc81dd0b3a240447f86c719fe3e4c5de8809102643ec40b8755217e217434382fd177238e40828103176600840688175025a12b425e8bab24ca)))) (q (q (ReplayFast.packedGroup 6 0xb0c6ac4e7183265062708ce111a11384e6c381191ced36fe3298dbf0fbd384669e811f1ab137be00790f69b97049408b8d92859b313463982cd17f136fe38494a89b7b0b7c05990c892c7258c6394dbb9a2a355c27f8d609297252c6728d3d024639da3b1c40f0ec522365d584af1771099e133888d1c5d36c6357924293db0b6463348e391c627b2492c9251cf239b41448ce4914b22947068ce5050239e25e2c819178a33926d1c6252389314e2e485cb18a6096a5e5c2111bed0ebe70c804706c24aac1d74775800a1dd249cc2bf05711f3649c8bca8c9704fc8a946358bd218d432587cc9b1b02dc16c90b0978b2f1473b424d9e8e0932574c0531ea90c0e57483029b0704fc6fb4d33857e03a2694c99b00ee2eb244dc5731135099e44682671c1901f6027807c9a2f091412185cb22311fae2b887ea99ff4e0c4eb47018ae61c02678c18d03f51cfe333873e83ef08540fb4c9796423de2644c44323c50d261a48ea5082633c2625c4b1158d0d26206840f19e90cf619e8e13067e369219ec33d069236f2611c55120e92fae93990b50d292f3e2d085c684cf099c6724bcba6d634f25e2c11d1b0d036692e80d910212ef6051820e969307040d8853a968b003c00380aa95b71d64a07873892972b6c4a54b37857e0ada590c5af28cd2c1663b81fa9607188434a4ae995d2360c1768d7c95d30bc4a6c4adb824e04846ac4ad98c32180c3224a158d6a45ba508d1fd0cb21974a3b4a0d9af636341a18d6690332064679811f1971277e1518625248118be31782aa80fb008c03e49cf8d8a019a4b1c02d17f10ebe8dd8f8d075d252e657812519e524e649c8caf022e32e249cc11b02423422493cc9b191213fc6114925924a33d41418e9c924b0a1c1428cea91c753fc17982f11b3122de1678eb2914b229466682871c3d229613d827919e9223656d827904c6336243dcdd1059e37da228c40d08a1215657a8f75262207747a847c988221f2240cc1270236364a40ac1431bed203e16c877c900706fc10a47e580b6515a3e4c0290bda4bcc8ac86128f8f0ddc29d445188a2203a3dbc377252d1ebe30390e88197028489f864301951e365d98bbd079e2eaa3c0c5ed0c251dc632d93fc8edf24dc500807713791d864a380f714e51d3e329865d01e60af238bc0cf01ae268219bc65b0e1d0b962cd859d17690b565f58a7083532e243628b8c803f251c0688a708027004c096872d0e5e2cb2009c013003e04b40d482e5033e05fc2d382bf066e1c8439182d51a6600f423d846b27ce49c480e42d585ca004c15f81a9003e0cdc953819f21720b520bdc17b27ce4a0219bc12d003e067c0bf85a72172004c15f87611faa00f49f38337278a4f1c38491d3245a158e0a183459ebe37da19bc2bf190238249bf874f28a90b96009801f025a05841a28db502c2067c0d185631b920b9416782d1058a16a46d2833727b50d1615f85a71b6a1c5c15f82cf05a2369468a90a7299636c2172c2bf1b920b3c16882c51b4a4f6c6d6803f299602dc76f922c8353007c0b0812d033e004c39681a905ca05fc1a2806685cb004c00f819f025a0afc2d382e521722a743b092a705a91dae1668dd08ec30afc16582d3278a1d3e38493f685cb169c0b082bf1b6a0b9438bcdc90e4636c493690a71a2a0b346d242e5857e0b3c16882c51b4a0b9468a43459b6a0d146e485638e461b346e54345857e0b3c16882c51b4a4f6c172d43f1b59072601a87e4825b007c00981c9025a2d342ce834505ca2d221a2c013003e07240968b4d0dfe0d143a7819f217205742ce8b2d057e25cc54e80cf03ca34843b883c10ac620546a68d3d0e2e1c6437990091ab6429c9e943458026007c0e4812d068a1d3e5268013003e07240968b2d033e080c1e18e110e0a2c821a2c013003e07240968a4d169a1bfc1a2856392e6033c2ce82bf167e03bc333856308be357425e84b3079a1a8c59b8b450aa632721a2c345205625cc59b8075057e2c4c18a8ce51642336c81a462f806a43c21a2c973019e453219bd1c11b5904b619b812d0026007c0e483450c5e1d3c3b0803d0eba348406b8bca8ec324a40cf93690a3a2a423aec03d006e4ca23a7c203152118be5f3801e868b0cdc00f81611b460f043178dbe825b007c0b080130392067c15f812d019e0d1485c8a9d22990d1618a8db4866f004c00f81c90e650b560d6913283530afc4cc8215019e368c0d48d2083931cc41a2819f05aa07241a283368e7f035c6ae4337922e290a0e4c345033e072416ac17f1656058c39f41c9868a2cbc37f8969019e0afc89b819f0392057485c8a9d1a520cdc69e41c98a9e2cbc37f80cf05aa1fe42a8859f1eee3dec35e86f91612072458b8387039d0d16398819f0e9e1cc40e48161033e0afc48b875d21722a7448b82bf226e15442cf8161033e2f9c4cd854f071a033c69481e50ed61ecc37c86bd068a45ec6a4475d857e44dc2a8859f0b563ddc6d28ca30d6242bc68a82cd1b691d3e0bf81610e7f1b94987462f871a007a2a2c6ff0a890cde2ce82cf059a521438c41a9a1722a72096cbe71349007e317801f066e2c8200fc01f025a1cfc19b8013057e1d3c1cd81a91e5a42ac04e855500ce43bc15a876122624a9c3ae4761a266488c70441a9803e04b439f874f07360cdc31781a914d51d3e39f8337003e) (ReplayFast.packedGroup 6 0x3e2a0d3c065073e2e549a781dd0b5e20ac4be81a70d7a1b5c38983d70cc20ffc94194bb22a5069e119934f222e0dc4194815d02f20f5c0d3863907fe061415190f10c4e3d724bdd34f03ba38e40c1895da69e077433f92e12506037c0738ea316092246119839f00ce311c9718ae2844b1bfc0fc8821126607ac1cf8fdd0fa63ebc77e87d1102e2e542a5934f03ba16447e18c13206a422c11293930d7a1f9400680670e561c4c34386611c72232a0f5c39f1fba1f4c77e87d1102e2e549a781dd2196404c03390bf03d622444ae8a8d10ba0c4c570806d25c22b7a0f5d0bf173e25ec546830903d525ee415897b10ba4b844be4977a5c2019a499c1f92892453498487d1102e42fc546830f1c5d06aea24914d269e0774101937b28c23b5c8b0851d070e149c0c280f902f21bec37c81ab223618b435e806506a61f3c7e68513110245dc02081ad05a5236e2a58fc5269e080c9bd94610a3a3b5c1c380e1047a06140d582eb00ca4b02423c0f7097216440678315260920860fc882126121f4440b8b95269e077437f90bf0d0e211c11288db26121f4c7d78f890345211e0fc8821172a00340c1884729ee132486586a7119520860fc9449108e4d3c0ee86ff26121f4440b872b10424e6403388dba6121f4440b893310ba2a3418989eb00da4b844f448d99f5e3e22410c1f92892211c98487d50f661bfc101946110420e1c87f81a290433b5c2939449269e2dc428e90fd0f0727ac41089e8844b0e7c0fc934f0e22432c60982b3039e1af40d193d5104507e60fc82251fba19263e88817217e0bf459e422583f20e4c4f141f98f0608947ee87d1102e07e45ca8977217e2a344c48687062601b48138b5318de2d420fcc2250f0616bc0cc944f273651840fc89bb057e3f743ea87b30fa63ebc7cc87d1102e152c13087110b221bfc85f8a8d0d0e0c4c036902711b2079c35e864891b3060c46c84c511b527d611982e3250602dc429864322a647ca0f3c23306e20da40ae8157064a3d6c94182e3018e02dc99f92bf007a0cdc32e81e701d6074c99e49bb8f0626267ee87d1102e42fc416ca8d061241e20fcc22528c206649cd944f0f063f743ea87b30fa63bf43e888170a9620b485f885d151a404c34383091312019c83c823313761af436f86d70dea07e47ad862d0c5e4a0a4ddc23328c206649cd944f06e20da40b88179064a3d6c46582e31f72041487b49358fa64c223c1c2250b22518449a90430fa2205c85f885d151a1a1c189830913f201b44fb84c509923ee44fa84c11c964c1478d8bd115e908964dd8fdd0fa2205c37f90bf151a0c3c2a58f9d1cda421c71786f300b6314473c41eb8f063e64067822503d5271e25f91a49377518449a93090fa2205c4dd8a8d217e2174343830f062627e403689f70cfe3ee426484c5020a1aac05689f518a2488466a49bba6121f4440b8591138e42fc42e90b713761a1c4fc84c513ed41e68438af51c9107ae2c881eb03ca159c0ae9079200d421e1898d86a0f31af41b847c58b1e1f12834c555210d131e2d084c69d2b02d474a5047888e4dfa39bc4fd0e6d1f5e1e587d6920f241c8344c238b3e308a6dec1371b791f2615f8f408c270a1c3e445e98bd2184a32fc70d0cbd39467f88e5098af14cc82347af88f61eba5bfcc5718f1237e1108b7e90eb21d446f4ffb803244ea3a8d1030ea13db600b8f6c8faf1c0c7fd458d8b1a1f5a834c70320d1185e13a8616904b12b4412455f8abe41e20e8c70d03a134b60fe93fe93bb03dc4ee48878a5e221a654cca91a593816a708e04911f09844474ca38b3e328a8a8c59d262d2ec6039838f19c62ec469d467389ea123c3394f57a32a019a0cbc23313a23d5c0cb514d97c2095c0cbc1972179052622184cb22ba40a40ed81d902920082097c68f025d42be33f80e509c61c027efc58f0f8a401c33390af14c926ee49a89f5137646a47ef514780ce3e9637f9398959b3e9442e49bb937624d456689f4a08b0384822513789722eba88ec6950d55446657a93630569411627490449de33bc49e04c098a7e302287bc221211220327c7c80d004203e410a8f8ea1d7154c0508dd70c8610e499050df98a21aaa864c4c1097e2e9285bcb9f295542be35e86c52646019a57fc6bd0d8a4b5403347c5a7224c220b2c19f09fa05922b2c7c50aca2bfa848c6cb00d1164e2a0859299ff13f40b18cfea10f06d49ab5009a59a293a6f4d0db216d015e02b8f109473165480444c794721a642634dcfa41a2d2266ec38d165132fe0cf8cdc997b32f46f482811b9d224e65f88931a3d1b3641986cd12d10c76268831ca10b0f7c0fc507f888e037c0eb5075824a338a7e3c4df1f8e416634c94f69f5316c400945938b263ea26fec4bd1bf9331e6ff8deb024e331a804c599121934162a186c50a0b16542824ca5823e04946524123824634127f9c7ad13213e4e66e8aa888bf167422f4f8d90123d1c8754f898b2a437a7bcca01140a1bfc9154f558952129c291856f0b893d1e3478a729c23104c5f48ec486930d2470847c78b923d1a1bac3750f8d3d4630482df0d093d1e2e986849e67194c16d860929c93c5e0b88f4e911b223425d84b1174d3b760149086977312cc25f8bb89d4704cca0d4e95a99a078a709ce571b5a13fc7304e119d5633cc2088ea29b9738446e58e129d1f)) (q (ReplayFast.packedGroup 6 0x3e5c85686f9030e06245b085eb0d7a1b0c2d3938700d240f40f2872b0192035400141ab8102064c2c881a703ce152c7ee87d10fa61f543af8b650cc61bfc0d593f116bd06ae0b08f9903ca031c08084d7029601947f681850355079e0c9808113c9069e0378193161202060c9806f0b5e069c0f381dd206a3ed407a8101026a0fd41fb87091fba1f543d987d10f72152c0408f970346515421d868f092e146c87a40818e12337437c80810d7a2edc2d39455270e316a1fbc59107ee163434793c9096a202c5da8bad1f2e491c8ca81a287ef202c5dd43f59fba1f4c77e87d1102e1ee4594868f0926163425a8b27164a22f4597903b079a0f6474881a283cf069c7ee87d31f321f443dc8199032616440f381611f2e43d49238b890a361af41fb83f5170d0fde080859103550fd6347841921f22e0c7e58b848007000c345868d0fc5079e0c9806f162d069e0c9806f0b22275c425884d034e40d47da80f501f203f40808135140a1a3c2c693c9140612d45008a93141640ec1ee83d9004205fc19684f0834f27cc0c9c06f0406064c1fa81a71dae061487a41a783ce1cbc0d343f580de064c0f38203010e1cbc7ee87d1102e0f8c85f8b1487c71a3c58741e79fba1f4c7cc82030b223efc0e98fe704061c14043872f1fba1f4440b8b1d10ba2c8a0c9d37b03ce080c03780870e5e164442289f113d6147419186ff13ce13743c1408789ae0f8c29b8193010d0f8e0808fa31805079e0f38e8d0e0a1cbc4fc89ff1ff22b349ce42258b2216c403391290e6e52c20f3c06f13a61c144ea41ab83d2074c0fd41a790162d62037c06f0356079c5798225034e4bec0d188670d7a52e45ae83e302c63bcc4bc43e38356079c0d3806f25f6068c112816315e63f7443386bd29722d7421f93870ade1f4c77e8e91079a2d6c274913f1fa20eb45548b5f197e12c49be858c844b069c03781e715e62792037c1a7169e069c0f389f307c616c40cc81ab0b5e01bc10a822487c71af436e8867171108965f881f480df19f47ee87d5044a2e2450d806e844b234c46b902f0ce61c1c5c1890b1d162f4a037cfdd0fa63bf43ea85911712058c74883cd00de16ec5c193b915660e3c112862d21590ade87983d9253d01c63ac807083434dec418415f8b2210fc1e784bb11ba0fd41fb815f08b61b0436481a0835706ac0ee81a70b5e432c15b90730e120f8c0d184f50b4e40bc6df83ba87c71c247ee87d31f321f44034886702c61af49aa8b5d01ae10fca2d8567102e4fc45ad8b5f0e561a1c1dd8af9194d0ade0d590cb034e27920d5c1e70356069c2d78fdd0fa6102c46b88d3169e066424783950cda068c27a83e3056e2e0a1f1c6dd072a06640d388d311ae01a42c885b106462e1c1f18b85250e035c25d815d02f205c482783cd203a149479f8f8e8cdb3f743e98efd0b2216c443381631d221af41e685bb1706190c89f90ed042a257c0778d1f0de634922ddc323087e2e1c88a8b8487c7169c33d911507c613246358728881706ac7ee87d50f66079c2a581a70b5e164446b88d315660e3c3ec86fb169e2e0c3168199091e08940d184f5056f14342a992f120de19b48174225871e1f543af87d31dfa058c7489111034a0f3489e898483cf069c83941ab93e6069e39781ab044a08cc1cf81e714d2069c2c88b95056e152c7ee89830fa61f7477e875716b2065c0328891119e25745ba84bf01a216ec17d812a856f079c0d389f083cf06ac1cf9461289e066411281a70b5e164415b854b1fba1f443e987d5102e3e6477e87b303ce07747e1903521160c849c982ad01ea016c08583b9276a019c37e90370e5620ec34382fd1c7201b448941e7873e24749cd944f046624cc4748f5b03ce179494182e30d7a196437a89f50c5a18ba15bc1ab073e066448e822527365184a278233034e216c4ff8f5b03ba304c116903521164a0c1eb85ff00b6102c3058c9d0c5d089639781a7035625f415b87fd073e2e544c18315108e2d640ee934f0ffa033c11288cf16f62db432184cf131234ec6a08d43097e1bcc5ba886712ed26260778ee5098a07b499c42b78ffa0e7c0cc90cb289e51849cd891d11d2263c0678315108e08945ce8b93053e0adc2f2823b1c1244cc33b80ee92fb069c4f881a7219627fa48ec325123924ce2e5823f11b719e448541ab8e5e06ac0d388db289227c44c18ab10b22410c3ea875f0fb2444403983171265236e0d581a7105727fc2a585911fba1f543d9875f156e263c18b838f0fb2444403985bb0df22e4c9a88f57172d06ae0d581a70b221cbc101937b10564d3c5b888db0a3a285c8228323141d20ae4fd872f034e2d620d5c1a709c21cbc4158393070e069c2c88b5913e2410c3ea875f0356260c2c88ab10fb20c64039911112672db42dd815d02c62dd481580668357164482187d50ebe1ecc2a5820303563b5c58880669057069c27089332196069c1e182030e5e27c44c180cf10562ac2499c1a709c2069c410872f28c2263c55b80cf10570c545d848218e5e27fa2ddcecd2352271a112c5bb235204c20fccf8900cd07ae794883e834f20840fc8933073e3f743e98efd2026019c27a81eb04661f743ab87d50ebe3ebc3e888170786152c2d785910dfe42fc1128687032e29a44bd8a8d10ba0c4c0d3937900da2d9c5b786430aa6408c151924103e2) (q (ReplayFast.packedGroup 6 0x21c0188b830982164482187d50f561f4c77e87a50226152411288d511a2000c5c49039162e05240b28b850ff6034446e843f079e2acc35e815d02ce0e8c952815f06e203bc20a91011a9d05965c485a9222a19ec1e687392716140c2d9815d06e20e5c5a74149806216441fb40878062234c11280030b222614037818703fa3fc404383f681970e245c3406f800601bc0a481651696032a0b2c031106625a43668fb68197000c0b2855b0062214480683a70ea216bc001818d201a214404f81dd282e419c2ad8031074e064c0fe9303019505960188173106625a40fc816482e7514c00141498062000c2c888d7130a2e2458b9149070e403469683f680df0894018800302922bcc0378b4b12f101be0018149044a2bcc018818302e601bc4bc41738306000c91381dd00621644248817309ba141e4ca8323132113760c681fd20c91246001922715e600c42c8849116b60c8c0c1818d0b6226545d781fd1f460214446921d038e2af41c39062892316440188af300062d6c19185a90306489c38481dd031a26540fe8fa3282e02146f68b69243a071c938867b25b24d540348af90daa0ebc16441498062000c0c6859111ae26145c481fd1f4601bc5c183f7020207cc2b9857f0b0616140ec8149010a2e1421f815d20824ada205c91d1da10d4676a8350812307740c681fd1f4621440488ef9282e4d0c010809d244e0e9a1fbcb8306462e1a1fac5911b810f8e5db838981ee412a1a8c55b120e136c2d283d91f961f5c24092f91e264cca112c03120e507e69d193a883cf419c0bb8187114e057404f81fd2312457c7e592d9110a18b435e80690dea1e541a84187999233ba037c09f201a419c2ad818d03fa3e8c780817302da0e5c0378186834f088c82941a58f320baa0c9c295087245b421a80452801061e0108f6110ed05960b48506806300c4001921302ca0e843978b5915262c1a0b2d447000501be2d78be10cca4a5a018c76d000701bc018819325be05940c381610b62000c10a83a91b4242e4868817f0a9616447ee8aed2a221f544bc8b4f030a019403a87b30df648245ad862d230e042a0c9c06f006216c4001821502ca061c7da9073033205842c88fdd0faa26143d9838d1f2e431ca8881a30d7a01d42d388051705061e2d8800300620854037818725be2bf20c3c0310b62000c10a8fb513e50596018806f161200c403780030b6208547da8b16826300fc07540318e5e00c206ac3c10555020611b85e48063064c018818701023f743ea875f0f66152c001806f0b2204c40b080d5255e059487a86fb034a019c0c2862d00ca493c85e918701ea412c5bd40d581023f743e98f9902c22a043fe81dd0faa1d7c3d9800300de16440cc903501ea412c0f383992736073c06a81a7020607e48a28553071a23240d241f9a69e0f5c7ad92e10c7e08dc24882ea834f4d3c0c181a681ab4d3c033817f0dca219c1a588b301a9079e1c4854b159e3e5c1c680670df60694316806500ea461c56541a7871a0f5c0d2863f046e442a098c1dd01023f743ee87570faa1d7c3e98efd000601bc2c888bb11722c540cc903501ea412c5a38103034e019c0bf86e502c63a4466b9111079a2a9c012939b02620f5c7ad863f260104c63fe80cf062a34640988f3521622ce432194c0834f22e445d8fdd0fba1d5c9708b4101a212fc036812b062e019403a8aa724ce2ce20c9c031030e07740408fdd0faa1d7c3d987d30a96000c0378591107220ec4ba81611306066481a80f51f2e0e3486380670df6069435e862d00ca335c0c989a10b1a268c8c3899d0fb212ec2088959209e0e649cd82ab0e2e03543fe4193907620e47e592e1133a0c8c4d140318102202c0c3819303ba02047ee87d31dfa1f4440b806f006242fc4508a8d20261a1c18983e300da019c71c8b0c806307740408fdd0fa2205c001806f0b5e16440cc903501ea412c828806709ea42fc3438a8d00da409c0d388af115a2cec598855324a60a7c97880308357421464e41a7834e38e426288aa834f2ccc81590d12172042a0c9c1870102202c0ee80811fba1f543d987d31dfa1f4440b854b000601bc2d785911052209c4b281991f6a40d45469013217e2174033830f12de4b84081896d173e256c0d386f9070e073c0c941a7904e21744b7882925c242fc1878a8d12ca1af466b83c10327209c414819327360f5c7ad82370c7e0bac8a994c0832713d44a7838f0fb238b44b594b71e91061e0c3806f000602044c78fdd0faa1d7c3d987d31f322c8c0b08a8111d2239c5ac87fd033220ac7cb838d218e0e6403390ad034a1af4316806500ea0aa41558b93049e08d42a98fcb1e0a20345cb8b9d01ea16320c3c081000601bc0c3880b1fba1f743ab87d1102e217454690bf163a1a1c189806d26f22c6c2628b18830f1bfc8198966819313d4a1740818e5e02040648a9313e1020606481871fea1f4c77e822501023fd442d8859000624fc81a80f503ba16448258a1725c2284c0c4c06d0fa2205ca44856721ad061e54980c881ab08dc1eb40c980de274c0378003126202040ee903501ea27847fa87d1102e1f4c7d786ff1086210442e8a8d13b601b44ec92e103f102060408a931041020603789d4800706ac040819300de079c2a58fdd0fa21f4c3ea88171f321ecc0d38161117e23045a792df15da) (ReplayFast.packedGroup 6 0x5cc1b3836902f205c436f8eda82e73f0c1568e63269e08f411f8f071791037e1c9832117423f0c9a7911309c63b3ca77809505663ca48f2409588fe3c6424040498482012400181728093000c528800301be299498487dd0eae1f4440b818907260f0c024855502ee0824496894500ca2a344e340498726000c98487d3173e28cc1e187d1102e42fc4358869031216442d889af041e24cc546885d06260c2453384d7231e012453184bb0fb2392c6c48a25026a3c6c9414049a4a6134418e819b206e02541f080e10091037e06f800314da05ce5498a4081bf090411281e7031205dc2d285550a1e40ac50f86bd0006298c7fa87d30faa443c7cc862d0c6605cc5128a33046619fc17582e301be11c41db86aa8483000c53642258b62000c0f38113041e000c80c8a5083f329149a28a2883cf000c5368003128a3fd43e88817031242fc15b882c83430b4473b41898e5e0242065c011256902460338eff0122000c8a38a4e8123451c0a4914701960e840c48fc30122044c001908b27ae0c845d090310b224adc0c9c38915150626001914714d905ce00191510ace3f7a065c0cb0006019c0b989ab1a3a219a065c0670a7e000c2c885b70fa63bf4065901514d9061e88889b68197000c0b189ae81231cbc065809100ce3a847db80670122032c7d289748197024403380030e5e3474001872f01963e9452f40cb8e5e3edc433853f000616444d58a4f20b61bfc52290091212057431990ab14410246033809100063e94397894c8123032c397809102e7019c001859102e605243628867135905ce033853f064208b41c9908b1cc653242db87d31dfa057c3759293104646cc021825b02fa06547c54167841e40620b2cf3327963b7c1b2892c82bf0e4c19086eb1f864e4c8f5801b181505260018a5e8197019c001894500061cbc536853f19da29043628867135e02461d094ac810f42d412d40819eb6197c040406f819210048304003800616bc2c8808703ba02442ad806f0196089438485a728aa10ec0a493e9097e03443e987a503250526001808703ba024403780cb044a0524286883d031a00c42c888ef07122ebc92984cf231e2d720a4c7092356241a065c06f00060244043818d0062089441e850d02be113c065882f0a9205944ca9253099e05220b2d26309621a3ca52897882bf057c065899282bf241c417854903cd032e2d3935309ea07f404f909d10e901be0018091010e00c4037815f01960fe40b28099099e2df40b98b6082cb024406583f9010e000c0af806f00623b4c3e98efd02ca133c5be816702e640e4584417381a212fc08980030ab606342d7903501ea50840368bfd25e20bd47a48d3082cf000c048806f044a032c0b28b7d1da61f743ab80870ab600c45798173062e2aa20b2ced30fa63bf4043822502be00c40c340cb80de00c42c880cb07c5057e04381dd044a391c2278099019701bc76987d31dfa089404380310b220e240af406f810e077401885b100de088c11094fd0e65024604381dd000600c42d785910122032c0b28555031243242dc87d30f4a089438485a728aa10ec0b380d10327116c1e6885f0a1d059e0b282250b4e000c7f88087107a02440658189006243240b385910b721f543d988ef164e383c55d8b5d0aaa06347da903521f60e748348ee71615059e2c88031219216e43e980030aaa13d40ee818d0b5e23b44758ba5044a03440b387090db21b4ca2a84490bca415c5ad418989ea110c905822482cb021c001818d217a00c40488165010e08942c88c090b6e1f4c77e80f5031224340c3d039164e2bcc5ae4165810e032c11281dd1c8d032e0488591030e0e242d781650122044c043803103f2089438485a70006155412085b109da0774a2a843b0b2216e43ea87b30fa61e945d38baf0a8e0344065845b1a461af483491070de9061e048859107120244018811303f208940b280870006063485e8031000623cc0ee87090b5e515422384450e06169c2aa84f50306044c07a88871642061ca5c86d90da617943778b5e830f16440348f4116690596018859101220f8c0488591071216440488031022607e42dc87d31dfa021c112815fa0722ca45798b5e8123021c001803101222d2c0d0882f044a01bc0af903512f1057e2c8803100062d2c4c8854703ba20bc9708993097616d43e987090b5e51542d3855509ea06348a184990a76032c36c8149a31e25e2065c5a702ce4e1c8484091810e000c0188591012223cc475882f096a4734a0487d101ea2122048c087030600c4001859100de024428340878062000c2d7859111a60894043811320861f4c0a4815f17123fc458b8351170a12fc06881670d7a3e541c58ab316fa032a0afc0030292156c0188591010e410c3ee87570fa63bf4469822511ae40e458b815f170e05945c28b7d15660c5c0b9c4bf099e01b48d280f500ca408c34e8fb082cb13142d49115088619ec34983db17fe42320afc5910712021a0a4c0310b22021c82187d50f661f4c08988d3044a235c001818d0b5e2e0c260815f09ea3fc42aa8b171c1e2acc0a48165170a03440b386d90da62d3c82b91710bca1124a2a81d32911059e2aa9005203a05741e6904e82cb15542d384f5031a16bc381844323aa19ec26491d7090a31ac867933301be07640108b0b011610048f1806282bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac2e7800d078e1242095cfc3055a061c845824f206a042c1288321276a073c6099113269e0774119844903264a0c30593811d85026e03680150932061c0cb93ab242608cc2ce86d50062026c0bc8187032e4eac9a7921303ba08cc466898112ba064c4658b730c721a644ee82a31c6a48545bc8439297640da04dc187032e01949d5934f242600c4119859d06ce0dc419483270d7a10fc4ef9241054638d44bd85d70c521bfc4c08b7301a227745bc94bb22a60084941809b0cc21a9c5b58713095212f440980f50eaa04aa36ac067188e1b140ae803715ba34fc3169330893301b400a818709320f0c190908b289e3f0c1078b77049e0ab436189c48933061c24c86cd841e0f0a364c3ff1dd91266036801524060c7400a806d00ce08cc0c393ab188e05740da91f30c5a126218ed2030452061c27a8555063a1b7c36b843f23e64c7c045868b836245b224cc59d0d8a2b72036c58d00da00c4009406d802a061c34583c3041e004c0c3818921f61b0c24c817500da1c2c3768f3f061101b62aa8191289e01b2361c3c90796060c8fb92b6874f407c1d344998aaa43ec97581bd273e025c2b88308889b1134361849919ad1b0e2aa90fb03224e6c226823700e610fc1278d7f273d1a2e0098003152628fa094c2fd062604a22a3c0190466061c1908c13045a4ed435e815d1f4e019c0bb82b31bc6479436f81790306124621f8c9d242911360c8844d0dca43ec24882ab012e022c0da83090ae206f2248c63f0dc6525c21f444d99ae0d2c0da8490885b0dc40ab836880e74d3c11b8235089900563988073002a2b440b9c00314590056398817300e6199400a81ff0062151ca248ab4802b01cc512807302e6199410780191456061c20a8191031200542aa806c83572a4c4a041738e6201cc3458aae81b30364485408782e646cc043836880e71cc40394193a69e3c241eb832922c501ce0c980310cca07fc0c381ab134a2874039838f062e338c5c08ba3289240d45a6934b02c200dc6d941ab832600c43328187085a1b0c0d58317131906ae77a81aa8d8700c4a248012885b064c0188b57006219940ff89ef071e2a5c033842d062e2602216c03103fe061c4c0807319c602b421686c31e263f2c815941517411b0e5b9915320a906ae01881ff13f9064e0c98a6b0d86064c0c381ab002a004a0d5c1870d8619941078193082a064403385970a86004c114832121163f0c46286c117922ddc5d081731dfa19e41fb81a506d21fe435e85ff0dea4d943198a7c83271b0c332820f0092061c0c48015082a513c2aa84f50b2206447fa85490faa1ecc036887f129a293c0c9838b1c1e415c37d8a7f0c5a06aa036c4f515260df44a088630d1e0c4c17e8a4900da415c5238f5b23aa197c2f246c394ba199410786c3062e250a361c6c3071606242aa84f514be28fc1be8229061e4a5c71746c3831215540c38c71163e297c187837c8d83061c20a8015064205cc37580668d1b3e1493a468b8006288a339c049156919b60248b568ccb061c1e14663812228aa324cee122a516ee2e5823711b516e69639516830f1cc43978187009216e41c98b568b73061c2c645b3809229aa2c6c0490025105e18b8ce880330064005821d04424a2c075867f05c50eae65e85b319760a1c6ea43a58b2254420c3c72f030d0cd62a1884e830f1cc40c3425784b2095c2ea80110669061e0c384170b1a2e041d281870b1a16ec8a6921307560e1c54b8067155e0f0476b85270b7250922ddd21313dd1636001818684931bfc124437d9f763fd2124c6c506fa43fa0c3c187025a0e4c52e418784920e942c6818707820e942dd83931fea1f4440b8a5f217e2a3442e830f1bb21fcc52c45bb8782061c124859101220e941c385bb136e293c7ee87d902c21f5453f9511215a13a4032862d050e10cc3bf8cbc8b770eac37f84f50b2215247fa8a930fa226ac40b87d9151a4fc485f81f918622924187855307f20dd46ec424987820e94124839b144509261d0812d07360e8404884f50aaa09242f59424830f061c1d285bb0b1b16341c98a22830f16ec0c3839314ba16ec0c383930c92297a0c3c12d1fea1f543af8649129a26dc5278161030d19263248ff48b770e1c1d0839b0b7517ae63d8bd88b7704b42a48ff50faa1ecc52f86f90d8e28fa2dcc35f06c20d4c80b8fcc8b6b00dc0bd44d1803616d2124c55509a209222dac00f000e005c18445b3997a09ec13c8cc48b1b28b451089a7101628aa2a3caa513822f9c568451b84da37721d2c72f074a0e7c09645078d1e21e21d2c72f074a00941cc84dd800626b42a580030b2216dc3ea87b3135a44d452f44d18efe4aac92e850f0012476c80b42498aaa1dfca398513202e05d41248ec689334d3c11b82351e6e36c4220879306fd1246155863f087d11263518a8f1eb510fe9a786a90d3a1a8c31c94f70bca0f5c78482af21051056197929287ef1a848fa91e30bed0f8e7cc8934874f4d3c17382eb055a0abc11a85e51e0e4e6a1c4c3a102ee48f42aa8321222623144968367280e0acc5ee431da44e05dc2aa8a1f292a0dc41b58571078e08f41128f0306134d3c4b842b787820bd46ed424195f23c94255422586b24c5428941e787264d3c00a82b329be3cf409a869925050056190837b03ce005495c41e79f860abc15683211bc6) (ReplayFast.packedGroup 6 0x6ac2d886c1041e0f5c1cc928d289e1c4400a83bf19020b4c0f38e09027e3cf405b8af905560ae4787863f0c8649dc20a8fd521d20d2c289853d25ee1f4c5cf8a46882b13d42d280e325f90efe946944f0b1e1c4433086a70d321a8ca7b82a3055609440498f59077e4fbc34284150a7a3bc497b43bfa89e13d42d286770cde2f1c78483be83570f5c1cc8711002a06442aa8f2d29321b04305828b214e490c2b585710a264ccc0da8ec922ee3dd40d5460b8d820f5c1cc819129321c4428cc39903224e6c2aa8f2d289e005437182d301de146430546e38aaa1a9c34c86a3230653dc1558bc7014606d4a3885128d830f5c1cc83c287af1b041eb46d990f62cf2360c3c1167a163c00a86c10eb6090c29e803f25ee1f4c7d793c10d9b0b4469046c1967a374416786c28b6b36dc73643d78d8200541e1820907ae429c3ad94c50486425c7f2853d007e4bdc0b587d3173e2494551880b137d0f5e36083c30412513c388801507ae1b341698e091efa2baca6e915b1faa02dc01080410b6a1b5429e855309124bdc30f87d3188a2e7c1a58a468dab143c28985730bfe48fa2dac6ab0d0e0df220ac6070c0a4d042b885b50a250f5ea2787110b4a0f5c1698e091e62038ca778f07293210547bd927d07660ec457c9270882b3c3c0bd43d78b4a513c27a858f0e22198433786991e7a0f5c29085270a7a49f4244949925ee0cb45e387d304aa3ebc5b4871922661bf4a5443d7882a1694a279183178e1bbc1eb46cd8cc21b0e37f87c48d8316c436686c107860644a4c80150aaa1d6c077871105a644cc8c186530d0a181c28981b5035a02f40d5c7cd03551b06a2787110b620f0c107819129321b0428cd0770a311b062d281912932065c00a860b8e06182c314c2d31f063822305d0770aaa0644a2784f5178e460c3779057074e0e0c44a847b18b117ae1ec84db0861146628c91831f9508961ad82248a9f45a470444999e52220a226d1a118ce46da20ccf3706250efe1979499077e14cca5443a5a07a40cc5174313a31a2002140d0171e6e144c615817a8453429ca6a41f98716270a0f3c7851c11021e497880b12b501ce0ba92ec802b005439881f90e5e11345484015802a1cc403981f90452021c4fd8a6a810f0054039822913f607e43988187295e0f0ca27908b1f86079c15681a3225226d40b186ff010e4b4460982510d7a3f5c330928301c204fc09a91f329be18fc04d408780e60c845d08015030e0f0c0f38fc321161cbca57841507ee208c79e8086845307e4398844d14b907e6018872f009201cc00a81f90e5e199404881e714bd07e639780490b1e01cc3988015030e07e4a5783c30642079c8458fc31742019c8948ed30fa63bf457183f71e7a1b020fcc073030e00542c784990cca0df4114823303f2380c52b8a5509760c8c18982fd14b2135c9698d8884531cbc0c380910b1e01cc114837d135a288c3ec838f14aa154c18782fd163d093e271890e83f308cc70190eb1fc101ce127872f0502151c140849903f2005439780490122000c4d5886310c23f743e88817074a01cc522885d151a292426b8419148e12ec73b4419a15e4b821d2c281000628fa140c72f009212640fc8a930e5e11340c3887f136e21f40b08fdd071a43d426e83a50faa42b40c2807300ca18b4a4c939b14fe0aac0408419151501ce0c3944f002a44fc948864301424aa41e38f3f055608d411b82510136005c03941f983f2093e397812c83f300543978187049e52bc1e181f90502151e0018a4e85033fd43ea87b30a9200543978003145a0e2c70786fb0c5a26dc53f816109d20e940328281050e10cc3bf93c283f300540c3872f049e0f0ca578091000615247fa87d515260df43d98a2113560c3c17e83130d1e41c41c78e2d1b0a29240fc8139286e461a127c72f0932093c24c8003147e15244dc907c89330054248c2090cc9113600a8449830e518221fc72328e510e60f082ad29f90f5e8bc917b032a0dfa1d3c5a528e50c762f58264856305ec28a41cf846e08d494441978aaa1dfc8c5925d28e504ae8c5856105d501b60018980802b1cbc398806d05620c740e7819700da00540c383c3041e151c494812a863b01b400a8197039e0ac40c3922706423f0c462944f21162ddc92841cf80da073c0188b80839f073c0c386cc839f01b40e782b180922e8a0e7c06d170200540cb831d0311065e398858d032e01b41588439169a00540c383c322fe083c0e7944f03324e6c036892907ae08dc50e90351eb618fc1d382e3055638d439e945723b247540334439830e0f0c1588003041d0ac60cb921300da2a449098015030e0f0c03680910d86113452741978026065c036824f8006137452741978b1a484c0368a5e8327369470d84ff1c4904be39c847f05be0f42094c08f24d1026e7848f5900420ee419883d680db1cc400a806d013601240c98439030e24cca27901903fe06649cd891d046608a44c688e513fa065c22485e525060b8c32d82b10cba19644fa8b910c5e18b435480c703fe27f42a788e5131a513c09486f50d7a1b141b880671d864afc81b85a51e7e093c2c3918f03de2e6c6c0812e82531fdc3ff88170ea604a485f4439813619b20cbc06500ea47cc3218b90832716cc04dc06d002a061c24c92130136422c1168fc3039e40d412782ad0216)) (q (ReplayFast.packedGroup 6 0x52440348ae5000628c2034d49100d2021c0ba8a3a837712aca7484d727ad06ae25c854b27e642920bac0030026000c577800321962b920b9c2c51cb639840b3c6f31ca5059621084290a7505862d3868082bf01841ba414784423eb206cc0dd088e50c2039c6ef0322155427a80d91ca201cc1c186ef1f16094438e8c33110101ce0c8855509ea0e6c0398f8b06e615dc2bc8c1880e70e741cd80d91ca215542d38073028e057c0b08bdb180e06ec215850e82c30364728839b073a01cc61f814682bf39442d3815f110231643d7843e82bf169c5ed867b2a15051e640901a80e70e7406c8e510dde01cc0c885550b4e13d497891270a76188c201815f028e0b4c44087cf01524c1ca85414780e603641ce84f50aaa064497891270dde14ec20181470e3e057c03980d909ea15540c891270dde14ec20186230bb2175c2d38ecb2a1200840b7850f08e21aaa0afc07301b20e7427a855503224bc489386ef0a76100c39181479ca217242d384f5200a51cc0b781bb1fd21f3c440814708f636fc80541478bb2175c1698b690c51036637785d90bae17542e481910aaa3fc42d384f50cfa036476f900528e61ca40b792a10aee45bc9788f8b08063fa41c09439073a4ab417540d98cfa00542aa84f50322415c37785d50b9201cc7f881470a5e057c1ce83af05d605841b980d917de2f6c0b2862b0d4210dc0b341658aaa13d40c890570bb2175c2ea85d30b9201cc35493b102cd03660b0837305d60e7440880b70a5e155427a819120ae1bbc2ec85d70baa174c0b9862b2762036487d816482e70bac05b852f0aaa13d40c890570dde17642eb83b721f600840b9808d00c505861ce816082e717642eb802105d614bc2e481650d3a1a84603816700c606fc6168c3105ee30120b3c5af057e13f45f78167021905962ec85d7004214bc2d782bf0b9213f431586a902ca2fbc0868bdb02cf04d407283eb187a30ec614876317ad05962978063037e31020b0c5d3194203620afc6ef03220dfc0a385770cfa175c2e985c900e63fc40af825101b21344944415f8dde06441c1414780e613d42aa81910dde14ec201867d0bb2175c2e9814705d60b8c05b802121f6470a0a3cff10b4e065c0c8839d273503be0778117023e3542077cd8f024a341a039c5550b4e15848c5913902ea169c0c8855500e60e74802839b2316158439182d3203502960018012810f1cbc018804880f70f0436c40318e5e01ec00a80a500623f0c04394ef23d5021e05280310732021a018c015028e429c0528399006201ec38280ef0ffa0244140853d24fa0cb479b85910a8e0c4c2db85a50fa626dc7cc816103ca035c5424147806202941cc80ef012213d403d8705002a1ff42c88547136e3f740b087d31f3207a40f281d3018e312406b924705a63004542897f0d4e2be41d985a50f1e1202052c03100f600543fe80a5072605cc0af94c50486425c7f2803f07820b2c0a38ee911f632a41688df682bf00c4052839302e600543fe83c10a8e089c6e840a5802a0294889808703560242043c3212992444c7318fc3002a00c43fe807b06ce0da40ae86bd1f4e019c06f81790dbe021a052c031002a05cc05294c51fca2492052c03102e600543fe854707160292077d4af00f700542d8807b219603bc0b38393064253248898e6321163f0c1168ff10322019c7c5853f0b163b4c3e98efd02be059437540ef80f6005486585b102ce005403d8389012101ee018801509c21cbc00185b100f6083c018800307860e640b98de50632253203dc031002a1384397839b032252640c48555033e000c0188015037a0f0c28c90a7083208a492183a722ee30ac28980ef0e2e4f740ae81b51afe4f5ca058d57195e357403d8d08837b00540c485550eb60e6c0018031037a15ac2b885730b4a45dc99982d30d464fbc3428a2d18a6223a0dec39b0062062475e80150aaa1d6c0c881bd00e606d431486a30006229451640738aaa01ca018c031228d06ae24c81eb24f9029673685b51c2a1a8c13d8e9c810f021c3868f0f0d0a3182043d3672952194c169403180620e4c3888015009208b41909113269e021c4418499078e0aca043c36906ce1af40ae87a680631c440248087035600c400a81f90e9a02920fcc087073206ac0188015056202967fa87d31f320e9451781611351021e0d58031002a220405290a70eb65314121873b23463f9428a85550aa600fc2d28a37010e24941e08015048600fc3ad85551fca53148538711028e0f5c6608ee911f60a1c28d40878b62083c4e58086814b06ac00a8881014a07e41e08ff50faa1ecc1c38b3d1ba209ec1df41f987860054104888103f23854736827b04f2098c74e8ceb1c6e1a8c30f942d027e05ac9038a36814b06ac00a88810b620f8c1cd820f07362cf4a128dd1186e0dcc1bb827b04f2405c6fa8cc1038a02921f1c015035616c41e1820f05630644a4c85550e220f8c158917c87c72a4c56a83f512b50efe2a486fa856305741f183a483571c4402480310355079e05e8af91e1e161a0d5c01503ce06ac2d886c1041e1c441df82b1050214f497b87d3173e2a4c5234281a14e08a42b882808833429ca63863f09124f1c36a43d7876a45dc19684188563429c27185a502d611fca65803f0b020ac21dfc015214e49840038009035a0ed48bb841883cf) (q (ReplayFast.packedGroup 6 0xafc90f47f3857e4f8a3f1c2bf251d107620e80688fc3231c03445498a9201a23efc2bf1fc91f7615f93d88fb743cc03447d9857e3dca3ebc2bf214d1f1615f8af68f830afc8d147ab857e4fda3d3c2bf27d51e7615f8af88f37380c0344799857e38ca3cbc2bf225d1e5615f911a8f274ebc0344785857e49823c1c2bf254d1df615f87de81db0afc07644b9897201a23b6c2bf182d1d8e15f8c648ebf0afc648475d857e46623adc2bf21651d5e15f8f248eab0afc44b4753857e425a3a8c2bf15e91d3615f91308e7f0afc573473d857e3f5239bc2bf0fc11c7615f8f748e370afc7c34717857e1f6a38ac2bf0ef91c4e15f8f288e0f0afc7934705857e1e6a37dc2bf1e751bd615f8f0e85bf0b7c0344235846a01a211ec23d00d1092e15f824a85b30b6403440e781ce01a216dc2db00d10abe1578068846708cc0344245857e0912123c2bf048d090e15f8242856b0afc15a46718ce201a233fc67f00d11a1615f868481e30afc07842eb85d601a211bc23700d119e633c8068847f08fc03442e185c201a206dc0db00d103860708068855b0ab403446838d0601a2072c0e500d11b062278090838f15fc2bc8585016a467479a81c68a27005403485130d8103a63ba80e9084202dc1dd46eb932e0082371cc6918e60b0462646d9a40a384c16294a31d4d0ade4418228849b0a6c14c828d04c20e7c03582bf214e0f046fa83c109fa330415b8e751c5e3b74027824d0f390e4655589be8437086c3cb83908dab3a7c3798eb28d8319f40334689996648146dd82c31b5a13fc72b422d845a4e921fac0e307e91a0600189568cfb48146dd82d11b923a9c27f8eb88c8300541398068882b3ab470e82cf1ced08be5f4822e84e737dc6e882cf1bc9037e32c83be81230e240488013082a09cc32084910e6226d4866806701be29aa320c73114ba09ce20a80130406406439883c3070e41ec0338b57269e09ca20ac0130e62105410183c307262e0220ac731152100360068414839f00340e74147801a051a04dc00d01350206006808080df0034037460b801a50e22f8c00d16150c2600683088bcb003487b45e3801a42122f0c00d192d177e0068b208bbb003458245d9801a463a2ebc00d24dd17460068ffa8b9f00347d545b9801a237a2dbc00d0f25163e00685f08b1700345b4456b801a2f1a2a7c00d1a8915260068f5a89e700342794547801a510229fc00d1f4114f600692e48a67003463b451d801a47aa159c00d0565146e00693fa8a3300349d84505801a4e02270c00d26e913760068fea89a300349bb44cb801a4b8225cc00d245112ae0068f068913003438a443f801a433a214c00d239510860068f58883300348b843f5801a14721f1c00d0c810f5e006906e810b003404243cb801a40da1e4c00d1e110f1e006880c877f00342f24021801a0082139c00d04063b5c28e852704e5024600184910122021c4d64323801a138c2d284f5269102461df8087147e0e241e3800d0b1e1bfc04388650092024427a85a506fa1f1480386870cc21af457f8fcb09c6295435587d9144618e431f8f090d120c8c52c43c7810e297a1dfc491010e1372139c75d04e50e261df873115061cc41c48b3f040640645b943bf810e000c52b43af8e5e021c09643a59c3e22dc73c43998bee1aaa14bc14f17aa0a5c3e386aa871700542a7806887130cec0094373802a47821a3c00d0a6614b402c8f591e3a008218eced9206a476a189c26106390b1e00a82c6859736a416582e685d316948c18514858f0b1c03442cb869a0d1c16542e79b5e3442018ca23006228aa171c01518cd0b2e6a38e64856319f4034401d803a000c158886c803b0b2c15888ff0e5a087411082b905ce007492b85510b3e0b8a173c2b10b72229a165c2b10596229a171c6a70b890b2e1658223043a4b1c45842cb8562229c10e822311620874110872305710b26110821d251644cc03442b985c6382403442b18442087400a8069226638242e885df0e5e1a1423d82b10bc6460ca8b9369074e495a158c731116a000c43041e98ae245920c1c00d0442422200dd097048600fc140400d859207a439982cb056207a415c81830b5a0f1c00683cb0792006c2a88c8b2402167ca4d84d3021e45141ae8365256e53dc10681ef0d32381c0d2911a85974dec0f4886e85633f1c39981e985620b2c00a80690bba173c3428aeb03d224a439f891083d30ae41e3891503d10ac600a82b903060f1c006801b0b4a0ac417380e88597021c16588ce85630ae40c183c707960ac2165c0150572060c1e3800d00360b2c57580e90b4a0b9e265905920d90b2e15c8183078e0f2c16582b18b4a0ac2165c003002a01a42ee85cf0d0a1cfc43942b985720b24165873112050b2e15c82cb1f8e0ae439888f085970ae40c184d329ee1a1c165873111fa23b416ed0bf0f824282165c1830572134ca7b844f0b9e1a7456b42b985ba0b2c15c42dd92020b2e00a80690592024449480670a861c6c2f085cf0dc2003400d812d0a0a41ec0ae8163070e215c6238247215603a44548836859321c439780030e5a240215cc00310dd0ac6264848083d3177400d82b903d10a06165826385ce01a2116d3611cd9089e16e90a884131c8c37241f99ebe37dc6f08ad31bc907a617482c900d106f62228f4308fd05d61d482a880d3) (ReplayFast.packedGroup 6 0x15ec2f085590b82068c0be8a189197155c28c80831196043a0adc33102b5235e34e84c4823b047465b48d5846a0baa091c51b0dbe173a08ac1150245234e67b8ce5059e3332468cab9097a2aea3b5cde50ed63482467c2d30c5251b40208bce919b194c2fe868491970834464c6d728d1231e0ac836a8fc71f8c16d48ad8c1222b2462c0bd0f2a1d42460c0b300b600821dec4210779186630c94bf19e522fe3ce8586917b14949db4619a97e329206fc61901bd22ee0018b629173000c4cc48b78eb6053245ac7dd029522be02b8de9014d015e028805691571ae438748a1836a085244dc83313220f3c4c94897921a20cc25f84b31799047608f81191955045608e81148247342c0938122912b12ec2588a7a836f06dc10841179bce348c08b8d72900f3d0c30386848fc313a4989458b82c61f0c20fcef7150105960ad8020822b52fc68581151a810406072887681f3174c222843e81b303e42c580d9083e081408040d989c6162c33f80e50fd603e40a588b30fb608742d785a901b250c4299857b088a201c3bf902f0e521f8439c853d0c420592403c58b0d7708cc052458b81f2138c2c5867b0d76052c0b587eb0fae1c4c81788a08d77162c10e84e30cf6036407c88b30d7616142ee46bb8b161aec3eb84e30cf603e4459889508d20f3410e80d90a66226c09f80c703fa1cb42d4872f112e40bc00891290e72190c8b5927103a6000c0d1880714111aee271858b0cf603e44598895043a0364299889b027e16a423f81e9088a1ca410e880b06c214f431c86bb260d22562d48713048e07a491d458b81f2138c10e8895040639c40a6814f0b16226e27180f91166087445581f30e2603f444d489589c603e444a88af0c4a4f2c45a814e915f03e444a88af0eba0c0a457c21d09c603e445a8e71029a053c904858b80a6162a44ac0f9043a138c45988af112a22aa45ac2050e6522ae271814d01ba22aa459c03f0072052a457c0fd048e22b630186aa915739c496548a181421ce2195c62b077d03e607c85a90b42113c4564101802a1cca07cc32b01f2002407e810110fa1f6c0728581088a1dfc1408f5327f9040619580f9001203f40ec84fb0202138c2d78713048e06f42e48603223903f630482470cfd03e6271821d01fa162c07c8021008e00e445584828657029407e80f9065608cc11c821d004207642d784fb03ce08cc140813506891aee31c92bc880b000c5c5432b8cfe19ec271832b08b21e1401c88ae86571a8c07c80fd043a08e40108405065604d429381d903e90cae33d840509c60cac2ab80a111410cae202821d0cf603e407e823900421aec271832b051e22be0a88895840a225235dc3651e6e13c2195c0f901fa00840ec851f0cde19ec2d786bb079613c4882851506561c3c3c746bb8a4a148c27183d10b021a6431586bb0ad5101633d844f080a04e444c88ad81221cca202c0fd080a03e427188ad112e11ac455c151040a22aa456c4e30b4211f40a888ab8406229e33d8732912f16bc8ab821d0042162c44b440589c619ec2b8840509ce028489f847b1143054444ac2030e65101627188a10b0219fc10e88950d2e1db431c8e4f080a14cc06e80f90295225633f860909c622841258c1d0b0208742d788950a6e14e429980dd01f2052c77d8e0b114e22a634c862a914f19fc30485850b0215c4337821d09ba2cda44ac67f0c12160410e8895080a1a64727489589c622842c2857d0b5e3e2c44a80f903f522862c08571007e225e0238480912b16142c08571043a092c01088950552225c39c83d1237e1ffc0f94897843a0f2c11284f0912b0d7c1a984f0880b15ac2028a148bdb17b4208861686474d0434242bf829a30340a5400d8b4a475426b844322ba475c2d683c90646003499a41c7857e071a074c2bf01d10ade15f82b691230afca5e488f857e53aa14bc2bf052d1b3e15f86ce80370afc00d4439857e467a034c43900d1079e15f81e6911b0afc88c4883857e51ea0b0c16100d1126615f8498825704ac03441bb857e06ea0e7c1cf00d1051e0a38068849f093c034444d857e1132114c2bf045118a615f862891034f44034409b813601a22ddc5bb00d104be0978068803300640344081810201a2305c60b00d121fe5e1806890fb3b3c03441a5834a01a20f5c2bf03d5090615f824086130c240344015802a01a2038c07100d121ee15f90ca8f8f0afc3e34879857e438a43bd28300d121d6857806883930afc0e44873857e3cd2438d07f00d121be15f8da290d70afc68b4869857e314a433c2bf29b5219615f91908eeb0afc3ba4863857e36fa430c2bf17b9217e15f8c6290b70afc74a4855857e215242cc2bf208d119615f84648e770afc39d4857857e4f1a145c2bf0515213e15f8a9c909b0afca83465f8cbe01a220fc41f00d121269908068908f4d940344845a70e01a2421cb7700d121069c98068907b4bec034483ba3fe01a22dcc5b900d116de2db80688db71b6c03441ad857e06b241cc2bf29c9075e0eb80688e931d240344837857e423a418c2bf298920be15f94dc905b0afc642482b955a01a2414c2bf22b5209e15f94f490470afca734821857e53a2409c2bf294d204615f919c901b0afc48a480b857e532a402c2bf2161200615f94a88fff0afc66d47fd857e53323fdc2bf1ed90aee15f82ba8fef)))) (q (q (ReplayFast.packedGroup 6 0x154411294d11742098c8fe85c2832f19fc175416f89be155c28c889c80f3044c03c41038e2603f424140c9864e0cb41d4400980121cc40898755019e1f2469e400980b207bc00481131601002e14088050571002639680592926044c2d084df0886041400580c900121d5424083d921b6252a004c551001243f497c91808017016408184df0886475c39881130b4205bc0058197100a213c02085d70a0a13e481486b90d620dbc74b8b16832f110c2d084df212a12040d683dd0e7244ca0b7c4430b42137c3aa83d107f2131a02cc73100b20fa422181130b42137c39683e10ab2226400f828b0cfe21c40eb80e70032171c15c841d27da1ce40cb869d06a23c4429a84010c1605bc21193a114a50d4627a85590b5612843de85e1118236c46bf8f768517137c00f83e90886475c2d08351212a1204899873905162324164856a86a3110c26f83e9003e0d4426f844323ae168434886990b8e121415c88650c1e1ce41f2828a883b0fa426f844323ae168433f88710b8e0ae49f6860f0e721a441f2c8c9077d0f8626f85a10e620f841f2909487c31cc41f08f110a46083444c43e181661cc426f83e908861684a3c92370d32007c106875507c20ae21f4c4df0aae3b941fc88d7086e252426343e58d32083490b43e1821e04ba1a8d4871f710cde22185a1115d071619d812c822f137c0d18731041a043a02cc0590e5a1cc453c405982261cc402c81170e5a16ac539886d10ba0d4440d89051f5e1fc208bc73114de1cc4089876114e6043426f84b71b250166089873109be1cb4106810f1132136408b805903461d847bc86c50b15045e10684d9015a04343b080791969016633f8113041a04341308117289a039c05391b300aa016414c81c505721aac32c86950b9242d41f681a30ec2367c6ba8d771ae611446b8405980b208cc20e82a280b308343729435034648bc02c406380c600820bcc3590f0505c63ed87390f35056e3bf84390ea6120a091d411118101e603c876e823b0ecc19b4119989a324c1678c72820f010469940ef921a12f45d44095976a12f45d6406f9a4e37fc0928dea80b32cbc4eb8cff0b2e2b74809862d0f7e205c99b86aa80af16c4396812d09a6016420d85510b3e007c02b9193021e1cc427a85ab044201bc04a80bd020a46b49fe81e703e20f2c28d84d1024614ec5d0910519161b5c8b6835b1ede17c480183e1007621245548cd10c662d6a04ac4d309521a4c5089035012901be26985510b3e0884a0386df02e205e490085f10c1e01bc254409580ae134c08782010b3e1cc427a85ab044202544118a1100de0774119823f075a0f2490889791f26037e0778d3b1b0a04647374095821e154427a85ab095252ec0f8853b2a0a041428d406f90461a641754059803e14dc02c849d217a197202cc3ff080214dc2a8859f003e134c08784f50b56088402c806f03ba161c0fd83c909424d0430085c280df0af41db865b2362129a02cc4010a6e007c00380170bc9015e269859f0442110c04a91d523ae0f9402b806f0cb60f2459b88710579015e269844323ae0884788841b104202f4082809b27f9007e26985ab003e110c8eb873100b213d42a8810f23aa083408e8107001e015c2008c8901be4fb41db84c70a76051c34e8d8d0d5e1adc15287cf28d2370c550410789a6110c08e85a1012a0f948ea91d7044244ac25386590d320efc52580b700420edc0b781df02b501663968a7909a6007c2d08443012a0f34396859d120a07542a1911f0a01007e398869714ea134c2cf87310e5a29c4083855900b216c41728a79128e007c37f812d02ee51a4a038c8b0dae0f3422f8a61055a0fa40a3881b07fe475c34987a5087612a422d92b3246a186a37bc6af24891a5e398872d14f2041c39884d30dfe150c6768a4314c20fa42f9c8d910350fa685f8a530d0e0e5c0e6c3210be5047629b818f22561292083c1070e620834269810f0e5a01644a38697039a083408781a3128e02f491b93d71ee24acc91a83e9023a1b146618cc711a21b943e7836104e11a5e0e680bd27ae4acc42486e5245e331a0e6d44d22aa045e08b81cd1a0204946b641cd823e508a083c4d30e620834396879d28da037c410800f000e02f41fc80a71eaa1a6408a89931336199c6fb40df8f3a1d5c9f640598e621cb402c80df020e48dc35181a4820f134c083869d0951041e34e83ff07f214a429a85370a461cb402c80df0d46069400382eb22a6010401e883b09a616ac7aa820d039a0e1c083863f0f220474538869711362a5441946978c360b5430c461b897a29ba30cce811d7e0be4722411d975a2ed47b1899b158634a44c54107839a0e1c316864514b6075437b8a4281bf233446740598e5a134c97780590f3a1db4410840107f21d64406912b094e045434b89931336226c3338ea680b3047405e810700b2037a08ec72d09a616c4110811d0c3200e434e80cb9dc6032c8924619a5de134c08a8946823b08cc0964115822a33cc30c811c81bf1cb42698221017a041c959805d08364ff406f82a70c720a6c11980810c3613e4083805d246e4acc30185ab0bc236c435b94831caa405c0e6820d0b89186e2a885590dca48bc1068dfa81bf134c05e810700ba106c9fe92370f7a4acc30192ef0e5a16ac1109403119601c4611947f01be051ca3c861b216a) (ReplayFast.packedGroup 6 0xf745978a43122e1354a358b2b16521a3c7c892df06690f761a8936f07b70d441e8c00314850ea658b8351869e1cbc0098491002a021c4e98fdd162a1f4c5cf8090869f25a43988941000625ca19bc6bd10890cb605b8938863b0024a3642eb853e13d42a9925320ae1bb42f1851919390b861ec8fcb1c0214343698445077d03e62e580f885a7470c15c42a7805217b2126c24d00290a2e04f932a84c7126411441eb83d6220a124c595049108ae42c801483cb007420c411d8d7204720ecc1352091075e10f88c0839f19c432f41a9807e36f20d3c9390029065e0d3801c830b088c35983be82df00fc16f847b01e1057e2cf81d4825f02f442a412b872a210208bc4fb0ff5042e1f391010ed2040616982ea80f344cc17040598ae2543a008c59f1916367494a875905a604aa006c5510b3e002427586a709ca459c15c883b23260b4a004c009001a1cb40088059219a20cc2d88731025a44240cf8117130a173c4bc4059801a00243968731133500362d087310022067c26f872d0b5616c403c81a309ea154448b8a7910da04b4884800d144e0e3c3d68a6f15360f647e5853f030a294c0de86d725e20efa006c5b10e5a1cc426f8917025a21b40808059001a298202cca730dfe167402c815d1f1a3e6a02cc6ff0b3a168442e881b1f323ebc0f28719018e198402c40798e621cb403c8a7916ca51ac5c641018cfe040203cd0cd0021017634c86a30ad6437429b939a80b312143ce828080231cc400484df0e5a16c40089493126e282c42582051232036444c8a070026149c682907b02ba0e1c62781f507ea1c02008c9b100123f6c4a3400980b21cc4a4980091132149c0088ed713e5004600484d909be043c39680590e62524c0d18011219a2eb2008c10f0346136408980751be6330425b8337219a2eea005c775078d0026097805d0216002c00480592926044c26f8dcb05b22f14053801100f20cec869816f032e047c7068db5069e0d0c73f815f1ccd065e19d8e1d1b8e0d3c1a18eb102be3a4a0b7c33b141a40946cd815f863a3caa03cc0590e62524c005810b0226137c0048bc5014e015419b807904c201740978dcb05b216ac0b781971afa304417c8d990cb2057a0cbc11f05ee38f20b7c0550cfe113c2d58d871c1a31cc73d8e2f0bea08ac3bd87ef062219ac73e864702bf17045818ae880f3044c03c412f80ba19fc005800900b21cc4a49811309be0ae47d4823300f302b403c881919c9017602c84df29260024005805c8217137c02c94930016042c004805c821719fc43f8fa880bb044c6e581c91789002e00484df1b96002c34c80091e32238a005c10b00ba002477280590e5a1cc408985a109be16ac00585c3090a11fc9f291c70e2a34cc31481db0e262fac09186570d2a04bc1fd8299054d04be3e4822c824731a463982c51925042e02e81130b42137c3518643001612149f287630c51002e223879d001501763968059292601747d488710cfe155c00481130b42137c2d5801910fe042c42386370a66177476c83c70afe160c3f6847f238e10ac0be891f04b2057c1bc86ed1da1042e0898059003221c47d4867f10fe14cc004855709be1a7485e8ed9078e0edc44e805506050176438867f00123b942ab80590226168426f85ab0c8604a400c810b10a6008429984fb03b2195c34a8b032135002602c81130b42137c0f881ef001219fc438816f0032042c02e85570c8604a4429802109f6504434985c7212640a41ed85d91e150176004867f02de042c02c81ef03e2524c08990d502463ea41ca85c100ba1a740f68848824704bc1198122825f0164a4981130cfe042c86a887105d60a840d4862e824701643989493022619fc08590d50032168426f8237025e1e4c0cb92df2736073c4e4941102464ac20e7c1130032168426f85ab09ea154402e86571e8a1a542ec8f14832f098c145412f846e19fc08588710e5a0164a49811309be04bc0cb82d92822075c2418ba107da3cdc8c0412f8b420eec1da85810e161c340e78ec7194604ba145c32d19c60b641778cde84c739b40938e9a8217039c46a405d89be19fc355863f0c72044c00c887100b2017435d82b880bb016408985a109be16ac0cb810b000a0174131847f07da13d478a8f0d0b0e196c2a742638af6111432e85df077e1adc5d041a98c7e0a4402d82b90216065e02b89c882df137c02c8731001219fc396949304c6044c00c816f00f207bc07a8ce5062e0bf455c8ac3137a42fc37f881b156634d477e8abd2026132c0d1416f8b82044c02c80090032137c3968731292619fc13181971f5207bc2d085ab02de0a2c44384310bd610dc234869d0b0e1d2c1a881a918f90d4618b82fd23e23aea145c72d09be01643989493001219fc131811303de3ea400c816f0b02471c0cb828b0ee221c42e0889d0d3a15f430587ed0d6a4a8c37081a91c990a2e089828b053e5042145c0090cfe137c396811300b207bca498fa904c600640b7857d0b8207c438786b5212650420b7c8710b421384145870b0e1a50440b7428b90e20eec1dc8f53055e0d42131d0c52695065e00481d7088a137c33f87eb1f5221c40cb821d0516098c5d08f5306a30ca40b74263801219fc0eb844510e20af4131432d99e641d4656428b801201647d48197047e075c2bd867f09be120c0f885ab0e72)) (q (ReplayFast.packedGroup 6 0xdb48e04089811212e2211c963083313d420c931d084600e4215879704861e14051867d034510ae27c84f508561834373442ba63a108c01c84f5085649fc0518927034510ae2b680150afa13d421544238846005421644238a3e14a42118434885b147c2948431086a1a9428f8529086a1e842be84f50ada10ae394922f1935108e32187de883b1a7c31b8bde883300fc294851f083210d4321940c883314a428f9405085e05041b692ef18d2087496d8c7307eb0bc460843db86e631a21e8cbf717e60bdc5f6437397f20b0c639436d89b615ec294856d0a3e11fc2408431085e1db416f42e78efa0052165ce5b058639e2163c34d1a2909361658da905ce09341618e6b067e39ca126c2cb07b63552084c24d02120dcc1e8872f002a1b3c03c86090d0a193c163801500f21cc44cf808707820db44c343d18d320f421edc2cb1a220cfc6a543d182120dcc6af8d3705e634f21b6c015076a45dc7448f3706b20db403391010d110eae043800312850dce329824d02120dcc30485fd0c0a0e4e00a950d23421bcc1e08391a75a3532160c197085a055c458801a849b042400a824d0ca61cbc342860907d1093635383c305820054126860910c204240a88dcd00290dbe72c8e8f1ced0b1e06b83888583042416342698d12019a12dc421017610a446381e2821304243978f510c9a005401f88372382238a084c015105a042439787c70d9e096c3298227077e00f4302819684b70054a36810928c20092084cf19002a540c1e094f8804b005415c8079004a1c8c134825b0f8e1444227847d08f60a5c0488108852f05dc444410984d2096c15c86a700f2009439180150f8e11ac8eb847b0a221a8ca7d87310dc6309414b8fc3041e0422144c2891995042600a87750ffa0674151900107560422151c39f054618bc2a98f8a821304245159001086650ec4aa84b512a50a5e03c87c70baa174c3718c250e1e216c7b54269857200943028723002a1b8c03c8c250dc2095c35886b31ed61b041da885a84b7005415c80250e461b8c03c8c2504b609a414b86c10572005401287230e62096c302868505824fbc53542c1857200943918015184a1b8c12d86050d0a3d0c8bb8048852f0054a3686d7002a21942b542698c0a460c2208f6b0d9d096e00a82b90d4e53ec3518731004a1b8c03c8c250ae6161412d881104d211ec4448297041e07e214bc6050cde061481586d706ce15aca59882484d301e4a36801484b7005415c86a729f61a8c01286050d321c8c03c8c2504b61a1493b838904d212ec258833b016a16142c18573002a03c4414884d010e00d4a2f85232982128c12e87cf158d09a615c80250e460054302868524ee0cec03c80b50d461cc40788829105e00d40f194c11f8609743e78a2a84b70ae401287230d81064e03c933f0325009600a825b078207e412d83c1057201e4012801528da11f43ba86a30e620e841cf90010756289451583b503120d54936425b8572009403c801528da19bc33b847b08fa219435191b70e5e1cc43718c2529c6096c1b8836902ba204445583c90786083c0da81af03720e9c06a94cf00ce4e3c515425ba8da006c1d4834b074e43bc427419786e20d2c00d4025832e01e415c802508fa0b02012c01505721a8c8db872f07b6065c1b8839307a200941e0836f0e6201e43e386cf105220bc19c825d22ee381493683ef0cc6019c1348d9e832f01e401e83db032e0f0c1aa83b507860e4c92482b9002a1a64353872f0d4628948db86c100f220dc14b91af1c09065e03c803d07b60f443988491002a1b8c61282b9028604fc1e0813529f6538c0cb842d0d321cbc351912529820fd43e3882901e2096c05a87cf0ce600548bb8fc3100e2abc1c884330976312a1fac72f0d810f6e1e8801a858301e4936819380f2005403383ef240a384c160819287a3124403c801506760ea41e081f887530cec4588f6706950d4607b8a8882ab13ec0aa878e869f30e460d84ff18850cd63d5858680c714b429484fb00c50c4e7598cf705123a7a180c609056b010c12342578d9e49520d3c6530c121a12079c79d0f4e03cc15a401b869e1cc400d40d38ca6069a00dc31301a60d441a7801504ae1f5c00d83b522ee1bec19a830100250cd61a780250786029460a8334860351cc1e842578752034c1a7801506260d4419a83b504ae0c541808e048753034c1a782b90d3201e40528025244625244714313869e1cbc1ed40d387ea0d3c18980250752005420c87d7112210e439d80d288330fd41d480a5020202dc526834f002a0cd4089946d1a661c0c0c443f5869e0c4c01280a514420d3c1898025002a1d4c1e086a3066a0d3c00a811307ea0eac05b887287eb0d3c1f4c76b00290f9623a946c87c3215c2e68ec686270d3c00a83130fae0ea41a8833510d60c541ee83e10f2e092c2e485cb0c7e24e400780b704be0aa406981b51bc9034e00a867d01a6144a1f0c34f002a0c4c19a886b075202941a88113000a001c91b8097007e24e408a85d304be4c9a1eec1ad000e4f72189c3a906a20d3c00a833502260f0c00983d109ea15541ee810118b206b4351800f06262a7c4e8868b0f690f7678c946d0e0618a21edc58d069d0f460c4834e8753029419a8113041e0d3c00a8335062a37921a8c3af069f0f44009433587520d441a783db165a) (q (ReplayFast.packedGroup 6 0xca41734157821201ec00a80d50f0a1fa43c187d704d2045e1ee801481ab1d34359835b0e464f343eb82e880f7005403d80d500f204041668c590ca61c8c0848605030a42d408e85a51001035603d80d5022e0f0c39183572309045e32080d580f60f0406a8109002a20a4a36813f0e5e045c46982030e6200541c584f70061045e11182ab0c7e3c7c79c838b0566274206ac07b0d66088c00a80d50572320408c80b702ae0ecc1d88939088a045a0abc0d505c60ae208bc5cb0b0e03e42d286e081ab01ec00a872308fa11ec23a81171efe309437180d51ed606f493d40d59efe009410180150782538c05a81ef10e61a8c1038203002a113406a8289178a1a0208bc015022e065c0ee8024822f11ec23e807b0c0a1c8c1e0801527de06143518731216a1444118829718f20d7419081172056143c01294e3236e149c10181c905460a240018aae822f3dfc1d98f6a80f701ec0848015022e13d42d28157032616bc10181c700f211ec936803d10223f243aa85851c2d071e0c9807b0212045c2d28015032e071c7e485270735064e08b807b004a064c0e3c015032e04242d284f508f6119c62c858707660b9a0c9c025002a0ccc08b807b021216947e48521002a009432984f51001055e03d8109022e071c00a819302ae0f0a0c9c47b0ed5055e2d2851502ae0d547b2876a822f01ec084834b08f611ac23e82bb00ce071c00a8193004a3dfc1d98197186e045c2c3933f069d064e03d8109069611ac23e82bb038e00548a58193032e3dfc1d98d1286970fa415dc1c70e6201ec08483c105763c641a583711a7e01149e98392869705fc1a583af03122c4a1cdc7dd03f50aee1e081c7002a009403c820307521ff499f84e0838f01ec08481c708fa11dc9e9839307d1071e00a81c700f20aec199c3b30f4d0aee03d81c700f2194c00a8c59059a20020e3c07b1e32042423a847b038e005461280250dc606f49098f6b0e4222aa0e3c491002a15cc2c18159032e009403c81ff038e0e6c1d08332832f16142bc857f0ae60ec415d407b802a01ec15c838b07620ecc08080b7002a04646408197007a213c38d84911a7e169445f44f78b6a0a0c13e44e186e2006a1d3d0b9074e43ba26fc8b70d55132e01c8784865714a427c832a898f1bfc5c644bb8f1e201a25bc401084112ae04e8830809f013c3a0821885c3136c170449d8cf60422170c55305c20f6431b93ce8933000c504448384f21b4222dc03f0c06092a228c0e111a9110e8fe81ed1f6a4f5a220d3bd12a110ee17f8d96886b0304790442d9be237e46608df51bca184c6b7438589560e12215c0d10b362a1c89083cf0ac9109673683411ccd0f7e10e8221057107464a3808d930a023439688b8811b074441988b90006266c0e289691f2202348098a970f7e25e41c38817206a0c847e1908b206242fc5d08ff70fc9074600188b912f226140099081011a40d40ee85510b3e13d42d78fc30642173c05e81d10dbe230c900895107be3fca211c039185d10766cd8d9109fe359a20cc03f10f10f4607e836700350dce5d284b3174d0db65dc8bb286d3213c0cb436591a2254219ec36900350b7e0018ac084d750ac26093a683af02dc0784181a36a3b4207ec33d258502c66e28dc708a63452046c937011a1cc449e408d800624aa044c0510041018e0458020805b00b40318089011a02c4389829905364c944b140b1805a011c27a91010af613ec2b6888118e60b6463482f11822075c9dd408d805a011c03184f5220215ec2b687d70efe4cb414c8364811300b4023806309ea13ec1af818080c700b402384f5220202c407e802d011202c4389806305b231a410e860f18e64d649dd4089805a02c4389806309ea440410e84fb0c16039400a932525b60154046808911ed018e01680b10e26018a058c36d005a011c27a9101043a15ec27d856d01620b7c1358643055210940478485016e008216fc0b106da00b427a9101043a0b7c32182a885bf15ec27d856d084a023c305848481630db401684f5220215ec2b683ef110200b4294852b04d60b7c45480b086db13d401691010a52147c148828f26d9018e27a806286cb4c94440430186421df216fc02d0e2609ac31d80b084d713d4634812307de0dca044c0090429018e880857b0ada2202016cc73083200b41af8c7f00c60a14141826b191e317430f93cb17c5018e16f841900c608cc00a802d06ca13d404442df8afa1064016806306ca15b41588728811347c464d406380c600b40448301035306a45fc40898a56147c01680890a5210bc21a806306e631a402184fb24f20a3c0c183d103520b7c05841a989ee31ca044c02d0086180c321824680c700b4021836d043a14a428f81a902464bbc05b8089026e0504031843507eb0a443b141a9805a0db4294851f035210d421792cf02824bbc6e641a9805a190c180402d98e600b40d48c690846087496d83f4835306a420c42df8d3618aa016c419005a06a62158962805b1064216851f0a5210c421a802d043a2fe416f812312c206a447142df805a2fe4306821d05be1072216cc730846249c2168089028630d2044c21d09f614a428f8431085e1db4044442d843a13d4294851f106610b42188c8d25b6047c608442d89ea20cc215831518d2106410e85290a3e0b7c11f82f1083a304496d84348857) (ReplayFast.packedGroup 6 0x1694817811b1e62287c79b8177031602120e0c0d9032639ec07282810fb6138c004862d0d5607046cb82f7158a39020e0c051017a044408d909915b5064e73d80e51aba138c756811319ee3ffc01181c103263acc355841323de013c72041938d3a50dc0c941c184da0a1c72094371d6505560cf84e31d5a044c0aa882b04c2027467b81a71d66104c00087470811069e34e829103273adc0bec2f91c8105560cf84e3089e044c3eb84ab02b63a9c0b58cf704c240840fc411b9796033e00a8731030e1cbc73d8e9f02aa046c67b80cf032604043b68eb3050a05f414782f51c81064e73d80150ffe064a067c11b19ee05543328e7b0e6200540678d5d28da1ffc01a8d970c52047c75684730992136c23881c903fe07041a882b70311046e0aa8e7b002a069c0678127023635747568d9728da13243f941a782aa1cbc39881a7134a16749e08809102e42fc104c2fd1cf5069e0aa83aa82fb2564361895682ab199473d801502aa05f40d3820903c60bf475b420982fa39ec3328015027205143b68d970d560bdc720828f10dd069e09a819385f6365a0bece7b05de39720aac1870e5e005403d82b902020f4405b803d0d8203c202ec1931d71011600481a6804b165c20f8502803b18143a6801d059201e462c82cd0ca61c8c34280250666082402e86e506c60f0c85a86e10d4e1a8c34c809f079217443578c87008a05542628f6102fa373c797405d803a1c8c012820900ba405a104c74d003a1df403c409f8d4e08ac24040258e9a007403c86530c0a1c8c34282cd18b21a9c0128407190e238414486a70d4600942038c8704120d22012c74d003a01e432987230d4e181434282cd18b2009464388e1013e0a262848800813f009400e874d0d46468404f839104120aac1448ab884131d3400e80790d4e0cb43ee81ad029a06d48da40258666009404fc36304110096199809f065a00743a686a323420e44144802486671d3400e80790ca61c8c35386050d0a0b3462c850b0a12238440040258e9a007403c86530e461a8c30286850012027c012832d05560b7a196c74d003a01e432986050e461a1400488a10ed5027e3a6801d00f2194c196809f236a24e2196c74d003a01e432987230c0a1a143ee8ffe804b084c3b5401d8e461d3478c8c250dc60cb400e851106ba00941da927a804b1c8c302832d0d0a11f43a68811004a00243918732865b1c8c30285db0c9e19bc40985090dc1007678c86a30e9a0ccc00e886506c6009419643338e461814342847d0e9a3c643718c25077e1ac44088333004b112401243338e4618141978684865b087c7a58265110908a62d3945524e214c41148c24858314ac195427f8cf60ac401f80f1016a127422c853128da31b410e8675005a190c89f80a109d246f413f87d907f60f5a064c0c90581090e0be8ed083f3116c3eb8ea508b23acc01f824304c239e41968eab066607e409a813f1b2a0d2467a8029078a4774979433388b2116c7598e79058a363472d432d88b611647598e79058a396c6c6845b028637d20fcc03f0496172c19681f883d30ba4a3680091b1a07a410a834483d351b400481e905d200fc3aa8805016a430ca368009066a228405c85af043a1f5c389860f02ee0fb43218f2f005a0fec1994335831a51b4174803f066a1f5c38984790c1e4e2450f83ec866b51b400481e983d22a643994333887e1cca174c2e905710cbe004873285d30404a3680b70dea2a64004873305d20402192c8b106790c0619794f085d3382405b818706d10b9e38a86aa85c7088425191250802060a165c6212531022601a80b301110aee10880d9042909a60138e10845b14946a940ed88e20104076422399ae0efa0efc0170f3a03cc37a81df0b0d034e00a80d30cf9078e3ad92dc838f0a6443041bd8e0e0cd20cbc1971a0624820cbcd0d1b15064e73f82d11ac105e615c828110be1d8c3068173845a4e940b986d482cf0b2c6ad41599bee1b346f24157a202136439c411d80a20aa206ac0d50212047423a807b2a06055c34c939682af005401f8755026a0f0a06ac07b002a042408e803f18da540c06a80b30ffe1d5406c91e70d460aa206ac07b002a042406a811d1e3205e423e926d00ce11ec20e869905f626ca08ec72f00bb005403d81930e26055c1a9810904460474192805c823b01ec0ab8353078600540c98713021211bc23b844f0d461cc434c866f02b2003c00b811d11564e3419c85d50d6e0b9c5fd84bb03b602ec9cb825f0552373c048820e823b01ec0ab81930d461cc434c8159002a04241ac835301aa088c194856b023a1b04084411d821219bc23b846f07860054233811d1966059c7f782c31a9a1bcc6ad416782ce396a08ec1e1002a1c4c08e92711f9e1ce401683fb0f8a2ef421b4159821219bc1a983c3002a1c4c023822302b20ca4193856b0042100c129862b055214e404584f300a242f410741598212005445587e3271a2fec3c7815903c607bc471419380f604240ab81bd06b2005406a80670d12064c18080148327055c03d8359002a042406a81bd00ce1a240c981c7032e0d4c13481ac856706244d242698786005403386890d4e1cc43518109001e001c05e82690406469c85e85270a6e10bc05382a3822a01b2134c44f012208c66e58942838f0ce400b87e2837b169441f419382ae))))) (q (q (q (ReplayFast.packedGroup 6 0x46ea79805d084a0d041688d488093005408d833b030e035408f849d08b2012208fc0fd003a22c208dc49d023e1a6409d8049802a1df434c81090cde182410e80d5030e00541ed8bfb009216cc5ab819906f649f408d86bf11c504ee01f8f7f0212113c00a80910eaa238a08fc0d5030e005419e801d07a1046e0cc8fd306fe1bb41df410387c64aa2073c0031755023633d8e090119038e0d189bd0b2e1f0c0b190d881b7100c29d805f0c55023634182b881130b042c340858e62074203ec3d70e6501c6354894a80c7156c276404ba44e018a019c04b006501560678df70096000404682128097082475b86a10095013e01f80e70eb60ae2025c04b1cf63ab40928d5d023e365c0938cf700124762025c2091d6e39ec75681251aba047c6cb812719ee37dc1ef8089019e00046498c951142200c3fe821504263a7c278869d1d660a1416f80a31e8a09ac5a486910d261adc1df823714d20de43da4033819e00040e8402f8f3a309a014c0410ea9009e3b182d880471b142ca855c8003009c0148023000231441cc4027805e3a9c0138cf70d523acc3508e7b1d6e184c6cb813d1bed00a60178ea7004e33dc011805b1b2e00a43548eb30d42054c73d4029804e008c02d814b1cf63ab46cb8061005e33dc0008029002a00cc34e8eb70fea12340278abc806733dc7538ead081e3acc2198287157100a6013802300b6052c0148828805f01540118001005e01c41cc402f804e015473d8033004600a4089804b00b6018402f8d97005e33dc7598e7b050e3254756807d1c420ae4173826880fb1d64880822d1eb901c640a803280ab008c0008c511cf61a7475b802300b610ea027c28304f23a7c710882705b20c2c72e4033804e008c000804f00663acca1b814a809f00a42748759020100ce3168023000200cc6cb91ef0d5500ce9ca8027804e05146fb4027804e008c02a800121bd009e0118055000217da011ce41004633dc03e8e7a8047008c1368e7a804700a40118033080e009c7538759009e3acc2098ead102a0402027c0290eb251d4080402782260a9c2078eb30d523ab2011c027004638846ae91c11cba0bb473d4033822600cc0278eb28067036c73d40018052044c1308e7b0002388408080711d6618fc32186a921d23ab475385fb0066021467b840f1bee04d46cb804d25e608bc3a1879f07aa13f407182950205038e19d8e9f12463f8c334408580020212038c0010202360c31680711b2e000408082b9016e39ec0148cf701c60b9c38a84e91d6e184c75390e90b9624e2071c0711b2e01340008e211cf6098408982691d5a00be17f86a11d6d000673d802f050200040be8eb301c60a3472082f705f2365c3ad8eb681c7038c67b8001005e0a0473d80290c5a0aa408d8d97029613a43ac81e302b5046e3ad87370ea205543558fb509ae47a2071c001005e0a0473d828f053a390417b8d970eb604ec35540019cf6000467b828f1c8201f617b8d97027237da000c233003608dc228802f1aba39ec130802902260c6c3c4874500fa3a7c071811b071a000203ec26105360a347598e41023601f2017c02f0326360c67b41938326069c753419382fa00a43ac84e90325069e0be8eb31cf6069c09b8d970d42054a0d3c17d032739ec35587151cba0bc40388d9682fb069c73d41039c82036e34e82f91d6d00be014802f2382397473d80db05220bb472040db9cf6044c130831b0f121d1439a802f0466006c06d8237007e00a4759810319ee046c000838d02f9046e203841107d63a9a081c64b1bed00be73d83df04c200a40898e210572040405b81031d6617bc0c986d10066009c0178ea719ee37240a0809d014213cc099864b290239c4087811a8327040c75982b9020202dc73d802910ce03c40388cf70082365c38a815b9d4e054e3098eb6820739ec03881031b2d01c673d82610052044c0a9831b0f121ddc0388e210202085c8ec8ea719ee3b14759864328e901c60a98e7b0226098418d87890e8a056c0678029238208cc6ae801b00e204e409e8cf71d5a069c7598413000201f41c68e41051a3a7a038ce7b0226098418d87890fce114401487e100e23a9c0c986a90d4204ec7598eb719ee10443c041939aba3ab40a88453053a2e942068eb282b7056c140417d9d3e0a3410c8e4082a700a40a98281057200fc41b41539cf61d6c75b817d02a61d6c06787370ea21c740aa8fb502361cb4275810f24e61aac75c8295052241349174155826a04f4974810082a71d6c75b80bd1cf60be472087370ea2016c428811109ae37dc355813505220402014c4e300521e6c0a98e7b05720b9c34e815502b704d46fb415588763ada0a9c0290201040e34e82ff1d6d02166c181008053002406c8029010a39ec0aa811a805303642718ead0012113c089810319ee054c0ad87131d4e05ac014840f0ec6217c08d8eb30b92179c0cf861720423904189839704b1054e0818cf701b20024227811304c239ec0c980cf0236067c0aa80dd1d4e4084071c1a71d650376271821d01c603740b681530e7105b64298643241e3cbc9c4816d1ec1054e00481528327040c2718c93192a0a040b5870103c63ffc02386ab10a650cc2d281e6820703640048103013a046a081c03909c6360c081408581b20874271800901ca1f6c43a82330fd6064c0e08eb3239e) (ReplayFast.packedGroup 6 0x2eca015c1510eda137a012c4ad010a1cb40048281226622b4342829f0eb220349398cb30002025436280ee803b00041088d1a802b0874110808c8003016c000400b88ae0b4473a4001807a061c398800b008600740358001004a0ed480b872f002a00c4015824710c21cfc41c870524e609c4a2f92248057000401587310016010c01e8031030e00740358025076a405c3978491002a172c2e6860310d224e41388181168a154c1314001821200f40158731003a01ac5ca800b0a3a0e24397802b002a297c3338000807b007401e91c100b71cbc2278091005500f601e801500b6061c0bc405b807a00740158665026a050c02d86ab05220c0a02dc015003a1cc400583b50e5e3cdc0c3869d02e500f6398800b01aa0ed200ec7310cca00ac00e81010286005408c82b9007a02dc0058c790056124400a818700f6405c5d083670e3611fc8f281df267d007600a818700f60f4400e832480871124015403d8016006c332802b092200540c3807b202e2e8408f88b101fa04040bf850b20be1cf2015c0150056061c03d83d1064a0074080803d0c5100ae398800b002a00ac39780430c1a3cdc123800700b607743ca405b80560054021860d048e0014398800b0e5e3cdc80b88610e9a01840c386650e26083c14b8dab190642d4331825d04e2191435491f8808700ac3988061030e002c10e80150086016c2b8901701d2009202dc731005601840058665002a1c4c02d81eb292a3f241da917f041e149c46281fa80c3005421c806a80b7019c0c38731002a00ac3898043048e1824301806100c6016c33e40638cca07fc30181b500561cbc492866280c300ac00a8043048e18242e685cb0e5e01840128281030224e2030c6030c12005402dcd8d02e5010e01f8043004a0daa015c02b0e62002a015c015005636341da805b0a3a1bec01f823b043a03a41e48015076a03540c3863902e5016e015803f002a1f5c22c880b1b1a2014a3693a5074e1e6436c806680571cc40154055810e3ab2015c06b0476002c02a870b0b0a00941da851d06761cbc02d866504c20054030874d0dc213f4107819f00561a9c46282308057061c00a94f300c601c40368e69005636e2038cd390436343a036c15b1a7a00ac6da4063802a033c168815b04363452030c06b0476002c10e8055079218e401285770afa016c332818706d6083c0dc8d7f035e3e2a02dc665002a081c0ff800b004a45fc1da88c50cca081c00580550e161bf401283b500d6147411c823b03fe45fc0c3821d002a3b642ee90bd0a4e016c38b8489055237bc33282070016009480b872f00d607fc0c3801504860adc1ec83cd013e000c22f8b7280b71994103800b217a14e429b806b043a08ec02a83c90a3a016c35186a70c560a3c151405b80d608ec005821d00aa0f2401283b5002a1614462865b12721b24035823b0016087402a83c90c721aac2568015004a0ed432d89390dfa405c28e80610a6e14e4315828f00c62e54798805a80c701ac00a800b004a0ed402a8585118a147406987cd00d90186035823b0016087402a83c90c721aac1cf83c3004a0ed400a8585118a2e8480b8239217a0184038828f032d01860058025076a005402a8585118a42f4256806b073e08ec10e83c90dfa15dc2be83c30a3a016c10784ed00c64e247c58d7e80b71cbc00a838901ae297c99d86670abd0156035839f078600940058ba1202e0ed428e823904761cbc10e801522c60ee47a981d30afe15e40f08421022e1d5c40081ad0ba6176c02a82a900b6017c03082410d561bc429d807100c60e2406b89cd0235018e031820e80e33ffc2438853041e0f4c1f64055802a01ac1cf800b004a0ee40f083b5035a405c2bf85791002176c10e872f04760f0c8b18f530472108408b875703a62e8428e81030d52190c02a848507d601c414b917f0712225408dc88b170101c6005806b0a3a08e41cf872f004a090c03884911285045e279808b041d040e17184010d52504c0dd811c804b1cbc012409f80062e02012c06b0016035414083b3076200540d48321004a2dfc04f81030f3a161c2d28003019e199c5b94103804a027c081806b16fe002c06a828107660ec4332820f002a06a4140879d0b0e16941c48667019d040e0358353002a0354a79835b292a155438982250c86017409d80ce81a71f344a1409f80d6002c19081491701009600a806b06a60354140835900160c84194821d03260f3438980470c1e44041f688530c86196438b82a90206028c04f80250565027e035835b02a500968948067002a06240128163143901ae397809f00d6019c00a87d70dd24d6c34481170cf901ae00a872f0036027c03387d700d6005406781870dca046a035c7830f0a1d4c003806b0dca0054069824c813f0ebc04f80cf034200540c394f30df60f8400d805d069a05541688db48343027c00a818729e6033c0ad801b02360cfc3a68db505a2345204fc72f002a1f5c00581090f06169428a8f37013e0ed20c9c01500ce3c8c33e417d85a200ca0aac2c700b904f637980de80ab0154043c1a11ab1002e0058015010e04f40aa408782aa021c535413b8de601266ad82d11cf1002e0aa8087027601241ef8665050200fc53580150fee080c0cc800a82b735241688e6682ab1cbc3364153802a273c02e413d8332223209dc0490715)) (q (ReplayFast.packedGroup 6 0xb24269810f041a474401c85330aa2167c042902305d60144346938504664b7c9188d4d024a39b2022c03700720b2434c80250562134c0048045021e167c0df81b1036a41a47bb8f03194e3cdc2c1844b02c9011601b8699004a19e4011800915ae134c1648039008a024e1198fa8808b02a402880ca8077000401c8f5500a202a4119922f0dca01ba01bc2c90d32009433c82b10046021426980090b5601e401b810f1eaa2b5c0288f1b22563ed47d4803b0ab2063497f92270ada17c460f8097284a003201dc0571e9a198485d81a30f460e1c6fe80ac806f01e41648699004a19e433882b10046021433084d3001217042df8045006e00ec7c28c9d1f52007c02b87a304020e1c2fc8293072a068c04980ad079e1862056c00104922ed2049c00100ae12f45ae404589a6011402891ad1e36060c26885811ea63ea2022c4d3204612a425384010cba029c49d801e804b134c01286990e5a17042df82c9008a038c89940458592134c00485ab0c1200e426581c7008a1a141ed8651053e106c7a184a722ce10040f7825704b5009626986991eaa009430487dd00f100962698699004602143968009021e095c03786850ca601e40b381c7004a1bcc74d40238002002426a872d00461824049868510c2071c022829f23be203412b89051965024e01186090d321cb426a84d3001216c40968233001a024c0878c230272408a049c00114f229c42cc8ad703aa0b5448292e700ad008e00082c90e5a1a6426a866109a6002403c80e30cf2024c09c810f14f22b5c0ea82d500ae15040114093800201e4164872d09aa134c0568a35094e170410585bf0186197407980931f0a003464c81a304ca0e1c1248a7881e7134c25480e98802026a071c65312721f740038017224902c600080b11405023e00081d080570004015867b065d00ae000802b0b0a002404787010202136c3eb860f008e0fb4817873281bb1c5415c408f800201f404780dd001200ac07181fd018e074c4e68a7681c7000415c85790afe15cc10881dd01e5037603e8272811f00ac05a810680fb000438987d7005611c402085850b06002403e808f101e0d1409f80dd0575023e00080090d561ccc429902f168501f605a8d328057000400488a70055016ea808f688057000403e800901c61f5c0738531005611b423185870502000444787328057000407187d70a62039c023821d00b601f400487eb011e0364015828104220afc04e80bd02da1ce481785a5143e05dc1e981bd1e6e062c1a3408f800201f4004808f04260562047c00100fa1fac07187d70a62039c023821d00b600240748a99286203e429e902f06c21d341ad84470c721ce427885330042023c1298095045a0e02074c001065d038e03e810080b701f4389805b08de040202dc71300fa016c62c8101059a1e3a02dc71300fa01e43f5800900b61df203ec07d08f211ec79880e301d21bd415c40e9800201f4071800901b21ccc3848a6080fb038c00480e9043a183c03e80ef87ae010a03ec001001211c423d80e301d21c4c6c6807d0fae18e407786230c4245bc3fe877501fa0e541d1836103d2067207ec0010e661c7c0b940ef81d21c4c31c847108f61aaa03ec0e91b1a03a4389860f043a038c00480ef000218e403e40ef800203a429387130c1e1f5c10e80e308f611a423880090d5601f434391d70e661c2438f8173072a0e8c06a88f5171627cc07a81d10356034a074c47b008218a2071c47b01c60464073c4f5005a1ce2071c00108f611a423c85870a621f5c640406d800201b2062c021084212e415680c481af0d24219805681ab000452940d380022e1a051c0a300ad033e119800c819b07747e040ada4b6040204fc6a70691025600088ba812300cc09d94f2810f000467881f680db000c3c640618eb20d2202bc057000229ba02bc00100ae26440308b8328d62d6a02bc00114de029403080090002015c036868f01ee29bc5d28373229e2d6c3dd881f000221745d68af31705015e000805717520184048872d175a1bfc5ad88d90ff2206c87f872b070e021c5c1409189a6018202bc001012a024403085b1038a2c94089805716b63f0c5c14095800202445d6806100da00244ee8ba481231cb4030c00100c229ba046d15d084101ee3f2908a80db00045d3406b80020852006c001001a0b7c513400d800200340368abf00f62af426985b10e5a2b0c0e28aa100d60024220819f23e22a5c0718ab3070e3e4c043c687039901b6000807b157a134c035800d033e2214087820d010e01b4000806b001a067c442895100f62af4269810f041a021c05680cd19e5021e043819905d5021e0008aa880f700040048abb00d6254439689dd158501c60b1842a80db00040048364801b0004006872d158500360008a27000226f4100871100da2ae40048abb0b6222140e28aa1001a2afc90c83870a8d01b600089bd09ca01b497f8573213e289a036c001137a0804513406b8e5a01ac0008abf1586289c5598f9128d626f47c98a9680d713ac0878001040a289a006c59f001a4bfa033c4111ab5018e01a80390201018600080e680b70004384873280870004399403d80020db425f91368057040401582808017000400582d10d5239e408084e90eb239d45d2841119ca05140ac400b8202113c22a800b22ea0152018c0010006) (q (ReplayFast.packedGroup 6 0x1354087921b00c3015c0cf818d05ba0752029c0070012014c07d8071000e004400c84d30049014e00380110032134c0048419004b1aac3ad8280800f014c003831d000e021402980110032134c355821d0502045441180390a6e10041e3801e800f018402980110032134c35586910e5a001c10e800909aa0094140814b029a24e43ce809d014217040f084d10eb20adc11d80b0804b22cc012923500dd009609f80250b8901be3ac834900ad018602980110032134c3558007001216ac389806f1166032440780db0246015c0308581094a148c2e2813f06910326348801909a60a040a5814d104624e410583f9168901be02980110032134c3558691010a01bc1408115104624e41fc942680df0c74029c0110032134c35580070012014c26a893b206a0214049800d00de06ac60780df04e2036c47c4001800203220dac001045106c600084c6835f000424c41ab80023e4a0d3c001036d06860008b8a833f0004538419d800210120cbc00116c5064e0008bba831f00047a3418d800229e20c5c00105c9062600082d4830f00044824185800212520c1c0010d950606000922e82ff000429841798002084a0bac00111e505b6000886c82cb0004108415b80022d920aac001164d054e0008b5c829300045d9413b80022eda098c001140904960008a72823f00045af411d80022f0208dc001177d045e0008bb48213000450141078002282a07ec00113c903e60008b8481e7000453b40e380022982055c0011485020600089b080df00041d640538022006426986ab0d22001c10e80ab046e08d402984a5096e1342029c00101c6001c008801909a61aac349821d0156020427c8237079208d411986910e5a00242d585830896126c1dd880f01e61b949178cd70772026c19886b700a614ec2e092cb00de0212029c00100a6017c0c7817481e7520c0c28ba081c700040558011246a028490d8eeb041902ae008801909a61aac3498691000e087405583f90aae4384217860f01e61dfa055c0110032134c35580070156038c10592fe81c71cb407186930d2208740568a3d047e4b5c079c0f9077d038e26988b30d261a4410e814b029e203c10580ad047e0f241df83bb01e6160c96b40ab80ae004405580e30c660032071c08500ae01dc00640ab8032002401c942701d6023600f828080ef01dc20b4061843a091c2e588010776160c04640078022134c00c80090b561aac39686910d2601841408a11057a19743ae85230a5210041fc8007018217142c3927b2546520c05584d309aa080404280a7022902ae004875900320a04269801f0296082c055823301610186000800900c203f4a36406180020044004806101b6015c3ac80e311f203f626a8a6081c7134c1a440db807e48d490d8ee1027e03aa030c011001216ec0308557246a2b5c0508ee126190186008801909a61aac4f686930012015c3ac834927960c0a008c4d300120184008803b0896036c04280e3053a04c408a40e38c06191456c861d0951036e00080110076160c2c0800900c2180c26984d5146a191414e814b23820eec530403b89a64bd2008c69d000201842698011010a036c07180bd01fa1cb408785c525fe148c20d893927fa007c7d48fb5046600ec7c983ad112503f6071801100c2134c2d5801f1f5207bc08280fd0b021e7432e823d1ea60c2207ec60323ae128c322852903ce08ca071c0db00320a0206dc0110012032e01f889e80230004030862d09a6002426a872d002204d40878a71120a075416a859b15f501c601f80f080230064269872d01fe135410e806100121d6430185ab050201c4a0281510b82082c05686390162462ca41801103ca49dc0c2842907724ff2058c0010036134c0048a7903464e0c0bf8545016102b6000801b0012308c9af8a7903464e0c3c3407181fe180c0388645244a20e48eb93fd047a16042c18183064e0ee2038c877047206a43ce81df05c5018634e84d307f2128c00c8009053e087428c921b0952112c03082810cba3ea4194845c80c300fc09a80ea80331a8c00c4045843e08740814023897a01c200cc00909a6006491a805700c23ea400c810301c615bc2d5857b004601e42c0874f089600242699235008a24e4396869900ae198407e83ff0952189c0838be105560e1c1d180db0aa20f9c0d180cb079e02b206dc4d30b8a3d4c06d410786422e82081c7cf054a003206dc4d307fe12a42d5862b0a76036c94b81f1033a1d2400f40fd81c615bc2d5857b004601e42c0874f089600242698019246a011449c82c90a9203e61948ba081c7134c00c923500ae002403080e281e70ca41de40e38d32134c25384a30a5214dc29191d70e5a00642d585b101e6003415282ab183e0e5409640cba46a015c26980cb01c503ce1308f490f9d038e6958cfd1962339c67d8ccf0c6618c43bc40cba46a015c2698ffd0196038c319863108263a046b18e2702421b42071c4d3246a015c7fe80cb1d060bf476040cb881e10447428d651c5204842fd8482808b015c329806100f1008e2698019246a015c3d783488033134c0048023006a1a6401b804523b246e400c9124808b134c18e8037826604fc7aa402581e2148c8734023804a00dc16d80390d3219e401184d3001201140658ad7014e435420084a8819700242cf85510196459c80740cb8002) (ReplayFast.packedGroup 6 0x47046f28ddb05da378201dc0d7011e2f144a580410166040c10e803b0eb244048c38553282245aa01dc0d712962f14059816f0066113c01582d919a600ec73c8e2f1cee18d4724403b824e38f41768e58802f035c00480170eb2040a00bc00901ae024c081803b002e04d48e08302802f035c0498103007616fc105820500124404307800d008a155c21b83fd0a523da439680010b56052c04f82810222005c05d80bf100e161c7a18233079249ec8bc409f80022fd2049c0d7011e2f144a58009114501c666c8cf9062232e2013c071026a04fc0068093013e009c492409f812600fc038813f0286386405380d70e261dfc072835f013e1d62053c09300e204d4013c0270d3a238a04fd1011eee3d3c0214093801a01c409f80a717ca04d404f8267114a024c34e861f18ae00cc0a18c5f06ee02a417d8cb8815309e470e8d7b189a388c7c084c31c35029e0388135001a04fc04f8267114a024c34e861f18ae00cc0a18c7518e639dc6728d871cfa130c73a941f1f02109c3db409f98da1a8c45240938126027c13e8ce4813f0a0c13b8ccc812733ac70a82791cd901c60068de5012631b435180708127379400680931982050404f86ab1bea09bc5628dda813f024c660800d0d3a37e404f802718aa509204fc1331bbe35ba049cde5001a0194143826d1bea376c30f86a91e92053a042c1d70571020e2088e7480ef309437187211d9501c66e8827b1be901be74c8e9b081a3a72030c6a3013d017e67c8ea908223ad2029ccd91c76104471f40519ce21baa01dc10f02ad00de03c8c59059a218a00fce571cb2103c2068ce11cb61db435182b88033063c00340118012067a003c4eb021e1cb40ea818d0dfe17cc85f40018012134c00c8007000200440428101026600dc09f86870e5a007c252856f00dd007e08784d507f20182008c01100ae044c00080070032134c00481010aae0fe4a1086488023101c0898001000e00640048011003e00ec47c81008077025c0d2401f800e006418e81008023101c089945d0201000602980570076002402f855903461cb4000862d0022021426a8051031900460d180510045000600084d30022017c291869314221cb42938687000e002408185bd0b8201bc00f84432411014651c86c500a1017e000805f0942100429485350a6e014c02b86910d0e00ec00380190b560b4c396869d020615348b68791206a4ecc1558181070e45cc0c6405f8032001c00084d3002201c43498a110e5a1a4401d82210b561a74081805f00ee1b94308822280ef1a749d9832117420fda02fc1ed04be129402f857b17420b2c29d407180a600ec004810a80a700ec003801909a600241fc8557099a020c0208100800300ec0088221000e134c00480011f52007c029808d0e5a01c402b829f07f2155c2668fb1204618f428c93fd225a311c180845c80e30044029872d0076134c000801f011a068c04280190012008c51c86c521820142029c0110002007c269856f0ae6128c29b85bf03e9008e08b8023020d014657d8add079e058c0844001800215bc65385a30b12135401d80190012057c0c4818705ae2bea000c0070032134c02885810032134c8e4862d09aa00ec004872d0002486c97f818d034606240c38a3915f5000600c872d09a6004400380510f3a0404070865d007608841058135224a00047a986e4800300045d040518946129c29185c5026a040201dc0070032134c004810f0aa200ec2668fb10d3a408c0808135114500ee00380190202134c2cf8551021e00441108009016e15846ce80f103b23b0c51a80510d3a180401d84a901d21972028c05709a6167c004854d002202dc6ce8ec31f6613542a885610e5a088400380190d56040c34383b700a245741fb83cb0556006c0bd83870dfa1f2c363818c80a302dc1db800909a6043c6ce8ec31f66076451a85510b3e1584078858100a2480402986d70dbe051a029c5510b3e15840bd40518936160405b83b7001236747618fb30aa2167c2b08221000e0fac3c585cd02f6154427a85ab0a36017c78a924506ea4132008c00700320ae2003c0510022001c26985bf02a2001c2df805100a6015c00884d30ade475c00c80851f520564119823f001a1914319807680a3004400385730ade00642698051094a14dc2df81f30502053400f40518022134c00c805100e20a74012809280e3001c01c805300ae167c2d1858900120034054863309aa061c0c48afb02bd014e00480070b3e44042b784d307f2155c653869d085d004600480070b3e44042b7801121c2476426640118012134c003856f0b46015c00891d9094e1a1c02984d5033e063416e815e80a7134c003856f001200fc00891d9094a100429b85230b3e51b407588f9014e08cc14c90ef0b7e072a008c057000e002401f85a30b1216c400884d500a620dc0cf818d02be0f3c3628afb025a18cc06740538022134c00385bf029d0046004803f01d602cc2698007010a16fca2640078012001c03880cb0022006426980530d55023610092fe80a701c40038019011a04141408009000e127c349869100a616ac8fe80b11f51023600c808c80e3014c003801109a6087400c80090b56135407f91c90e5a1a1c3488693093e01bc09c8135041648d414091fd016202b411b823500e102c610e823f047a01c621084dc80df)))) (q (q (ReplayFast.packedGroup 6 0x156c21783f9007900ce26084bd0291007e39380288017007c39385a9008e031c0c1800b0065011e393801f018e015200fc5a9008e007ca3640478b4e16a439381012202355c2d185a7008e1c9c02a84e90b5201b40c44047811e1c9c02a87270e4a017435481011a7a0c6400680170532024200fc727003e219c00b401f8ac6007a020c055028a011a01fc5290a6a148c0c88397007e2d52011c18d008204740008193004601240838009022e081448b811b02c6518c02b84e71f7a056a024c4eb04164bfc026818c8047023c020811d0012045c0008193096603440c58023079a012c77740238082047400081930012045c0478023009e12cc645815d205a01243b3404f8082047400481170002064c21e808f0966016a011c08f031a010408e8009022e00040c984b3087a062c08d84ef0046015c272804f020e448c0b1801b00a6016e2b3883480a740b43b385690dfa06c4066815a809f0234026c5731841012e3d880498f7249aa011c041023a002408b8001032612cc06885930046493421540418b62010a01fc177030900ee14c8c6c8053040415c803b11a602dc01488728077019400b4029827e09ca013c0970095005e01d80170052010423d87af0c0e0fbc27a8553105a03c405a80b9004e14bc1fd805b0fb2515404940278076005c014847b28da1ebc1f785531bae009a014c029002e018402b84e9007d00a600b8029007f1a8c06b4029802e0f9401d4017809e005c01d804d007e0fd402f804900ad005e0148017007611c4a36404f802e0c54047403f8076013401f80171b1a1d54181404d802e023c18a82b90076013c38a8e7d0052005c0768e751c1a02dc4698c81023200cca368465109e11cc0978db51b0e0134029805f074a229403f85e880a71aa4014404f807600a400b82b901da383405b88d3011e00cc133804900ae01d402f946d1a66213c00684731b6a0a841748067009e014c9ae86ad0d661dcc7338765063d019e645888900d609ca029c5ff0dce2e641ca80fc809f17fc706833b06863f8c7334049807600a400b84db28d900a600b808f00762f14014946d0eaa013c26287f2805300ec00b808f178a02cc02b8029100a1052014c0170052023c01d8bc50166049c40288d28053023c5e2803b00524dc2022c1af0101007e0198e77082a0b148e08e58802f005c015803b004e44fc00f4017808e00ec02280170d56190c0134017807603740228047007600fc016804922021c4c3eb860f24ce154c130864302fe005c3558f69051a1c54029817f01e202d434a8043237a195a029c3df0e5a167c0788ecb02e619541e4927a8093035c89f8762808f138c27480458076007c02087590109007e02b803b004e00cc00f84e301ae4dc434e82cf008e00cc167805700ce103c757841505220be471e401f80ae00ec0138033008a1aa434e9371059e0b1400f804900a6019e7548e1b05220be471d40538076103c8e0841480930b3c023cccd052201c409a8cc0808b00ec06b813702861a84216403b8076011c01980450092014c02b808302d6002c35480671aad020e02980570092011c019804500aa4dc420782d11aad014e02381010092029c06b860300760a040a5802f0c860544122824705021d448f6820510f60252017c75b005d012601d804909d2012402381010e2600ec0a5864300490126023810100561d62023c04900f2011c0548ac90152015c024809b02ce017c0298411010502a602380a789d200ea04dc6a5008d020e65782c319c1014e6ab82c31cad011e351803b0296012403c860907b62fec16480d7008e1f5c0298759220208b42a98f69015e016c0418f4f08520f2c05f81b48107012403c860900a6035c88087590aa60f6c5fd803b029608b40578fb102a21a140418f430127167c0214083817607bc088405b8ae2193c1eb832280a700ac06b4049809200ec35380a6809300ec3ee86a5029500ee04780830502012404787cd129613243f2803a8093024c08082810066023c02987cd12961aa401d80490fca133c04d403b807600cc029894b0d52016c13a8048813f05e40ac409b80ae1d6402f84110242355a049c08f01071a9c4a54053929601143538032802f005c02d805309d2138c01382a50eb2050c041405380a6040a041c057198237d42088df080a7016c00b809308e2136c02b805300bf33940418e7880a7024c02d801708e2136c02b80530d420be402f409380b6005c35092ef012638bc72182f31c55024e04f82ed05f2397a02dc0170d4e1a84080805b011e00ec049809b061e39f204dc12105f2357a049cce505f233e202dc11309c613a43ac805700a6017c02d82f919c9016e17c8e79054e39d2022cce505a232ba01dccd91c5e0484697401d80d6056200bc0d7002e00ec02282c90296024c04d80250d32181c0538079008e1d6488087130fae016c2a982a9074604a41a980ef003a0ef40ce40a782961f74012409b81ae005c01d80450126052c164800d054a183c02387592202154c7b48129014e1aac14080bd013647f2053c0170562010a04fce49060a39f2049c00d0056093c33f8281029602f43cd80d902a20aa4049817102ca0a2c84c932e812700ac3cd80d901ce46242d2887d0aea3d140b281a7073a404437b81b2808b035c022802b01c9011601382a523820c0c01382a5026a) (q (ReplayFast.packedGroup 6 0x4e0078007002e000c81a81a0801f0024245810d0006003c00b8015019a004a00ac0070012122c0ce810c801f002404780f7000e122c00b8585001e195434a8b030c4a188c00a810d03323efc1c1916f038601aa00ac08702f235a417a8d6c801f161400480070916005c00a806b02f2000c67881a1001e029200ac5850012023c24580171f7e0434008c0f71af1003e1cb807b1f8500260088591001e015c00391cd0fa2205c3dc84b507e6122c34784932146002427180148023001c0798007002e00440a4801901b207143cd801b10f60682008c0070d1e003c02b801708c206843dd881f003e2174011400f800e005c0078023002203cc00e801f95e6029200ec00703410066005879b01b203ca008c00f004613a42c8801900223bf4a6940198b221a3c24584b12792005617d8307061a3a1c72591f51c610046001819f00160ac41ef84e905c21f6c07285a901320f3401b92c90e51003e0038014801300c40cf400780121cb4011800713ba023a003c009000e015c25783f30e5a008c21e801709d6003c07a8011040a245c00c814d0ab2031c64f81a28023122c0c7802521c9003e00484af0e5a141c011400780121cb401185b1038a006c00784e50aae10f400b868f004a217440d881d103e3ebc46c87b30f76450400e849707e2145c6eb800d003e001c008820b027202045c78436803f51ac48b891a803b00243968023004a217440d8faf228223642d881c50036003c2728557002e03d400880198332081430a40118aae16ac0af81d502da517c88680e3064200440cd81950b6e160406240119bc613d497881471f85003e00484e5089e122c04780f701a212cc6c98dd31ab10026004800f011e1cb4011885d10363ebc00c890d122e004200cc0250e5a3e24011400f803e003c02b87a90f76207c42e400f8022002400b800f1f6a03e2007c0110012005c100810910ba003c40d8efd2026068c88685cf01f1005e00b801d0916009c00c808f00121cb401189dd02a500662ac84eb041617142b994510031007600e8027812a0352012c6ff003d005e06a80170129007e3968022802f005c00ec001023d005e06a8003032e00240a9872d00461bfc4ee808f122e068c2f9885c802b1c44021400f82122f9c0aa400b801e00940808017003e071ca798063049605fc123876d009a06a414083df002a002c396801d01161bcc02e871f0e9a00f421a80270ebe13c404f401f801e0094080860d001e007c012c025016e005c00a8872804b005c0078063002a002c15c81230eda0094a368d3300fa111c7008ecb284e1c7c14c8172804b003c005857702fe00b2007c025001e1df2012c02b0d4e0dbc03c8609002e00e412380150cf61cb40478033014600d2007c02900560b2400b800b0e12009401c802f0076003c02083bd007a4d32020c1e1099605fc3048039048e0a3c16486530186161c295869b065500ee0128609002e00e412384cb00560b2401381ad005600543968034805f009430480170072091c265802b05920054017872d0076009c01a403b805e00ac00a87231966005c014816707b60094265860902fe071c384808f001607842c380bf027900be00b8025099605fc3048039048e0a3c384802900560b2400581ad018200ba014c02b002e002c01440378e421faa01ac06b1a3500b64058728804b19ec0058025006d00ae33d8025a8da005601286a3002900a63b68036802b0054014802b001600dc012402b804a182401580550e5a00ac01680250c120b2400a800b0e421c8c33d84e9084610cc116814b0f0a091c880817f006a3c5c2a98587017e45aa01ac17f03de05942ad83a3015e096a015c0250d4e015c01d80250e46182401a8cb3002e071c01586f300dd00ae012802b28e100d6012872105920054005872d006a22d201dc72d0016005401282c90e42059c01a86a7116900d630484cb00a6382c0bf8165035a076c017c6090ca6030c34c8088804b00d408080490c1a010401784e9004a108c0a580a1048d00be3968049006a0104080802f0f821f5c89f402f806a04043b680490016010438f874d00760a040d4801502fe0d8436e9101008e052c0178fd90b0e07bc0b2855b2589011e2748041806a040401d801500ae1d640278041008e0132024c035003f007c1404041881a010201dc035005605aa01ac015005304fc00b4015802a0d1400a804b00524704139402989c600d400a804b0052002c3ce807d08fd00d61a280158cf6012c024803501e2089c02d860918da02843b6803b23be11640bf8053016a02e4414882f0ffe005400587210e463b2c0da852d267e014449381d480b7002c03b4015802a20b2024c04b00921ebc35186a701ad01260258049009609fca7c404b82b21dac005804b1a3630d4431405581422182029c09d10c1012e0bf84cb002d012605b81ac807b0d6c3cb401f8016223c394400b8e4e169c2d4801f2202002c024804b007a015c026840d009f355c0be8e74809b39e40be8d5a807b002c00f87270092005c01e856f0096056409c84ad014221842e485cb20ba4472025c7270b52007c00b803d238204fc1a24049803e011e3b68016807b1c9c2d385a9003e440400584ad0b46023ca36803300ae0074392855b007a1db4301843107f2225c32182b50cf900f6047803300ae51b42569101003a) (ReplayFast.packedGroup 3 0x6440b68007024a038c9138321001e008c005848f0e121b6c42185b9077601642bf81cf20ae163a007c71128ca05742054009802e0e5c0c88003000e04942d6800101e615547f88af102ee008c0bc892d0272051401f8f9f06f90016039800b0e12369c0b081cf077d00060008003000e0492001c007002e000c052800902ea034ca359035210221ec1908fc3019a2bcc3858131202e515c05e87e5055e008c002908b070a22f41c383950dde2a5c00683bf02761eb4886805680130004001c0430006005c0528af30341001e004808f01ee001c2458017001e004c0bc80111ada0c5c17782f5001a35ac6b4825129d9))) (q (ReplayFast.packedGroup 2 0x2c00080f3001201147ee87d50f661f4c77e854b0b2220f400881d5071e04ac006401180161be415886bd20d640fa007c00100850026001800903aa005c1cb8191000203cc0b68007024a0044071922706424a1400780230016123c03486db1086073c0108255077d00460008003001207540798017072e) (q (ReplayFast.packedGroup 1 0xc00480ab02da00040798007024a005c00280451fba1f543d98337218d003600181d50006002405581690002528407940098006038c00b8003001e) (ReplayFast.packedGroup 0 0x3001202ac002802300022a4c07940058006038c00685a70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34851 : (runProg 6 (evenMask 217) (s34851,get4 s34851 0) p34851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h31 h60 h63 h64 h78 h87 h88 h94 h120 h124 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u95 := (R u31 Z1572 31)
  have u32 := (R u63 (R u31 (R u23 Z1581 23) 31) 63)
  have u29 := (R u63 (R u31 (R u23 Z1587 23) 31) 63)
  have u27 := (R u63 (R u31 (R u23 Z1590 23) 31) 63)
  have u15 := (R u63 (R u31 (R u23 Z1592 23) 31) 63)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s34851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,(R Z5012 u32 32),Z810,Z810⟩,⟨(R u107 Z1828 107),Z6102,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z7399 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z166,Z4254,Z166,Z166⟩,⟨Z1005,(R Z5286 u15 15),Z1005,Z1005⟩,⟨Z1991,(R (R Z6536 u30 30) u94 94),Z1991,Z1991⟩,⟨Z2778,(R Z7667 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z335,(R Z4572 u32 32),Z335,Z335⟩,⟨(R u31 (R u23 Z1159 23) 31),Z5486,(R u31 (R u23 Z1159 23) 31),(R u31 (R u23 Z1159 23) 31)⟩,⟨Z2176,(R Z6885 u16 16),Z2176,Z2176⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z510 u78 78),(R Z4844 u27 27),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1410,(R Z5700 u27 27),Z1410,Z1410⟩,⟨(R u109 Z2325 109),Z7092,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5195 u15 15),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,Z6194,Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z186,(R Z4422 u27 27),Z186,Z186⟩,⟨(R Z1036 u88 88),(R Z5342 u32 32),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2041,Z6680,Z2041,Z2041⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (R Z7739 u30 30) u94 94),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z365,Z4687,Z365,Z365⟩,⟨Z1281,(R Z5603 u29 29),Z1281,Z1281⟩,⟨(R u107 Z2227 107),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 Z3186 128)⟩,⟨⟨Z573,Z4881,Z573,Z573⟩,⟨Z1451,(R Z5741 u29 29),Z1451,Z1451⟩,⟨(R u109 Z2357 109),(R Z7178 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,(R (R Z5236 u15 15) u29 29),Z928,Z928⟩,⟨(R u45 Z1899 45),(R Z6284 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2670,(R (R Z7535 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4475 u27 27) u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R Z5377 u32 32),Z1096,Z1096⟩,⟨Z2067,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2067,Z2067⟩,⟨(R u60 Z2949 60),Z7824,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z392,(R Z4771 u15 15),Z392,Z392⟩,⟨Z1311,Z5630,Z1311,Z1311⟩,⟨(R u43 Z2244 43),(R Z6976 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3351⟩,⟨⟨Z609,Z4947,Z609,Z609⟩,⟨(R u128 Z1670 128),(R Z5781 u32 32),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u128 Z2480 128),Z7251,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4202 u15 15),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,(R (R (R Z5258 u15 15) u29 29) u32 32),Z989,Z989⟩,⟨Z1969,Z6382,Z1969,Z1969⟩,⟨Z2734,(R (R Z7603 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z285,(R Z4532 u29 29),Z285,Z285⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5447 u27 27),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2090,(R (R Z6809 u30 30) u94 94),Z2090,Z2090⟩,(R Z2993 u124 124)⟩,⟨⟨(R u14 Z471 14),(R Z4803 u32 32),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1348,(R (R Z5666 u27 27) u32 32),Z1348,Z1348⟩,⟨(R u45 Z2306 45),(R (R Z7007 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3436⟩,⟨⟨(R u109 Z664 109),Z4989,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,Z5992,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z820,(R Z5016 u32 32),Z820,Z820⟩,⟨Z1841,Z6116,Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z174,Z4288,Z174,Z174⟩,⟨Z1009,(R Z5293 u15 15),Z1009,Z1009⟩,⟨Z1995,(R (R Z6574 u30 30) u94 94),Z1995,Z1995⟩,⟨(R u63 Z2801 63),(R Z7682 u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z348,Z4616,Z348,Z348⟩,⟨(R u31 (R u23 Z1163 23) 31),(R (R Z5588 u27 27) u32 32),(R u31 (R u23 Z1163 23) 31),(R u31 (R u23 Z1163 23) 31)⟩,⟨Z2200,(R (R Z6892 u30 30) u94 94),Z2200,Z2200⟩,(R u109 Z3141 109)⟩,⟨⟨(R u43 Z521 43),(R Z4852 u29 29),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1427,(R (R Z5711 u29 29) u32 32),Z1427,Z1427⟩,⟨Z2329,(R Z7112 u88 88),Z2329,Z2329⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,(R Z5199 u15 15),Z904,Z904⟩,⟨Z1878,(R Z6236 u16 16),Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z7474,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,(R Z4432 u32 32),Z190,Z190⟩,⟨(R Z1040 u88 88),(R (R Z5353 u27 27) u32 32),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2047,Z6717,Z2047,Z2047⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R Z7779 u30 30) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R Z374 u16 16),Z4704,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1287,(R Z5610 u32 32),Z1287,Z1287⟩,⟨(R u107 Z2232 107),(R (R Z6937 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z588 u16 16),(R Z4922 u15 15),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1462 u124 124),(R Z5755 u32 32),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),Z7216,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3653⟩⟩,⟨⟨⟨Z87,(R Z4080 u29 29),Z87,Z87⟩,⟨Z933,(R Z5240 u15 15),Z933,Z933⟩,⟨(R u109 Z1930 109),(R Z6304 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4488 u27 27),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1102,Z5385,Z1102,Z1102⟩,⟨(R u120 Z2078 120),Z6779,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u60 Z2960 60)⟩,⟨⟨Z401,(R Z4778 u15 15),Z401,Z401⟩,⟨Z1321,Z5638,Z1321,Z1321⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6983 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3359⟩,⟨⟨Z613,(R Z4956 u32 32),Z613,Z613⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5826,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩⟩,⟨⟨⟨Z148,(R (R Z4210 u15 15) u29 29),Z148,Z148⟩,⟨Z993,(R (R Z5262 u15 15) u29 29),Z993,Z993⟩,⟨Z1976,(R (R Z6414 u30 30) u94 94),Z1976,Z1976⟩,⟨(R Z2756 u56 56),(R Z7639 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4548 u29 29),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),(R (R Z5454 u29 29) u32 32),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u120 Z2094 120),(R Z6824 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z2997⟩,⟨⟨(R u14 Z478 14),(R Z4828 u32 32),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1355 u94 94),(R Z5674 u27 27),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7054 u16 16),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3452⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z4994 u27 27),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1779,Z6012,Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z826 u78 78),Z5031,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1853,(R (R Z6134 u30 30) u94 94),Z1853,Z1853⟩,⟨Z2574,Z7434,Z2574,Z2574⟩⟩,⟨⟨Z178,(R Z4324 u27 27),Z178,Z178⟩,⟨Z1019,(R Z5305 u15 15),Z1019,Z1019⟩,⟨(R Z2018 u47 47),(R (R Z6584 u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u120 Z2816 120),Z7693,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4632,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1167 23),(R Z5592 u27 27),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2204,Z6906,Z2204,Z2204⟩,Z3158⟩,⟨⟨(R u107 Z548 107),(R Z4859 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1434 u27 27) u32 32),(R Z5720 u29 29),(R (R Z1434 u27 27) u32 32),(R (R Z1434 u27 27) u32 32)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7138 u30 30) u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z908,(R (R Z5210 u15 15) u27 27),Z908,Z908⟩,⟨Z1885,(R (R Z6248 u16 16) u88 88),Z1885,Z1885⟩,⟨(R u60 Z2642 60),(R Z7506 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4444,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1078,(R Z5361 u27 27),Z1078,Z1078⟩,⟨Z2051,Z6724,Z2051,Z2051⟩,⟨(R u113 Z2924 113),(R (R Z7785 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4738,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1299,Z5617,Z1299,Z1299⟩,⟨(R u107 Z2236 107),Z6953,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z596,(R (R Z4927 u15 15) u32 32),Z596,Z596⟩,⟨Z1509,(R Z5762 u32 32),Z1509,Z1509⟩,⟨Z2435,(R Z7227 u88 88),Z2435,Z2435⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4098,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z971,(R (R (R Z5247 u15 15) u27 27) u29 29),Z971,Z971⟩,⟨Z1955,Z6328,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z7586,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4513 u29 29) u32 32),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1111,Z5410,Z1111,Z1111⟩,⟨Z2082,Z6788,Z2082,Z2082⟩,Z2971⟩,⟨⟨(R Z405 u88 88),(R Z4789 u32 32),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1333 u30 30),(R (R Z5654 u27 27) u29 29),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2269 107),Z6995,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3394⟩,⟨⟨Z617,Z4964,Z617,Z617⟩,⟨Z1745,Z5855,Z1745,Z1745⟩,⟨(R u113 Z2510 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3758⟩⟩,⟨⟨⟨Z156,(R Z4220 u15 15),Z156,Z156⟩,⟨Z997,(R (R Z5269 u15 15) u32 32),Z997,Z997⟩,⟨Z1982,(R Z6456 u88 88),Z1982,Z1982⟩,⟨(R u120 Z2764 120),(R Z7647 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4560 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1151 23),(R Z5462 u29 29),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6849 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z495,Z4832,Z495,Z495⟩,⟨(R Z1359 u94 94),(R Z5681 u27 27),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2316 109),(R Z7061 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3458⟩,⟨⟨Z755,(R Z5000 u27 27),Z755,Z755⟩,⟨Z1784,Z6044,Z1784,Z1784⟩,⟨(R u49 Z2527 49),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5042,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1861,Z6160,Z1861,Z1861⟩,⟨(R u113 Z2602 113),Z7448,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,(R Z4332 u32 32),Z182,Z182⟩,⟨Z1029,(R Z5317 u32 32),Z1029,Z1029⟩,⟨Z2026,(R (R Z6592 u30 30) u94 94),Z2026,Z2026⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7734 u30 30) u94 94),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z357,Z4668,Z357,Z357⟩,⟨Z1213,(R Z5599 u29 29),Z1213,Z1213⟩,⟨(R u43 Z2214 43),(R Z6917 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z557 107),(R Z4863 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1444,(R Z5732 u29 29),Z1444,Z1444⟩,⟨(R u45 Z2337 45),(R (R Z7142 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z923,(R Z5216 u15 15),Z923,Z923⟩,⟨Z1889,(R Z6266 u16 16),Z1889,Z1889⟩,⟨(R u120 Z2661 120),Z7526,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4462,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1091 u87 87),(R Z5373 u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2058,(R (R Z6739 u30 30) u94 94),Z2058,Z2058⟩,⟨(R u113 Z2937 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z384,Z4742,Z384,Z384⟩,⟨Z1306,Z5623,Z1306,Z1306⟩,⟨(R u107 Z2240 107),(R Z6971 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3326⟩,⟨⟨Z604,(R Z4940 u27 27),Z604,Z604⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5769 u32 32),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7234 u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z984 u87 87),(R (R Z5251 u15 15) u27 27),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1964,(R Z6356 u88 88),Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R (R Z7599 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z270,(R Z4520 u29 29),Z270,Z270⟩,⟨Z1127,Z5438,Z1127,Z1127⟩,⟨Z2086,(R (R Z6797 u30 30) u94 94),Z2086,Z2086⟩,Z2989⟩,⟨⟨(R u65 Z449 65),Z4797,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5661 u27 27) u29 29),Z1341,Z1341⟩,⟨(R u107 Z2275 107),(R (R Z7003 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3418⟩,⟨⟨(R u109 Z657 109),Z4983,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,Z5972,Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762⟩⟩,⟨⟨⟨Z161,(R Z4232 u15 15),Z161,Z161⟩,⟨Z1001,(R (R Z5275 u15 15) u32 32),Z1001,Z1001⟩,⟨Z1987,(R Z6476 u88 88),Z1987,Z1987⟩,⟨(R u120 Z2773 120),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z328,(R Z4566 u32 32),Z328,Z328⟩,⟨(R u23 Z1155 23),(R Z5467 u32 32),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6853 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z505,(R (R Z4839 u27 27) u32 32),Z505,Z505⟩,⟨Z1401,(R Z5688 u27 27),Z1401,Z1401⟩,⟨(R u109 Z2321 109),(R Z7065 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3495⟩,⟨⟨(R Z775 u95 95),(R Z5005 u29 29),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u107 Z1815 107),(R (R Z6066 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z5013 u32 32),Z811,Z811⟩,⟨(R u107 Z1830 107),(R Z6106 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z7401,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z167,(R Z4268 u27 27),Z167,Z167⟩,⟨Z1006,(R Z5287 u15 15),Z1006,Z1006⟩,⟨Z1992,Z6545,Z1992,Z1992⟩,⟨Z2780,(R Z7668 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z341,(R Z4584 u32 32),Z341,Z341⟩,⟨(R u23 Z1160 23),Z5497,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2177,Z6887,Z2177,Z2177⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z511 u78 78),(R Z4847 u27 27),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1411 u95 95),(R (R Z5708 u29 29) u32 32),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2326 109),(R (R Z7098 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3984 u15 15),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5196 u15 15) u27 27),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1870,(R (R Z6198 u30 30) u94 94),Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z187,(R Z4423 u27 27),Z187,Z187⟩,⟨(R Z1037 u88 88),Z5344,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2043,Z6682,Z2043,Z2043⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z7776 u30 30) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z366,Z4688,Z366,Z366⟩,⟨Z1283,(R Z5606 u29 29),Z1283,Z1283⟩,⟨(R u107 Z2228 107),(R Z6926 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 Z3195 128)⟩,⟨⟨Z579,Z4887,Z579,Z579⟩,⟨Z1453,(R Z5745 u29 29),Z1453,Z1453⟩,⟨(R u109 Z2358 109),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4072,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,(R (R Z5237 u15 15) u32 32),Z930,Z930⟩,⟨(R u109 Z1918 109),(R Z6286 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2673 120),(R (R Z7536 u30 30) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4476 u27 27) u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,(R Z5380 u32 32),Z1098,Z1098⟩,⟨(R Z2072 u56 56),(R Z6773 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u60 Z2950 60)⟩,⟨⟨Z394,(R (R Z4772 u15 15) u27 27),Z394,Z394⟩,⟨Z1315,Z5632,Z1315,Z1315⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6977 u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3352⟩,⟨⟨Z610,Z4953,Z610,Z610⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),Z5805,(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,⟨(R u128 Z2481 128),Z7255,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3710⟩⟩,⟨⟨⟨Z139,(R Z4204 u15 15),Z139,Z139⟩,⟨Z990,(R (R Z5259 u15 15) u29 29),Z990,Z990⟩,⟨Z1970,Z6384,Z1970,Z1970⟩,⟨Z2742,Z7630,Z2742,Z2742⟩⟩,⟨⟨Z286,(R Z4534 u29 29),Z286,Z286⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5448 u27 27),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u120 Z2091 120),(R Z6819 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u14 Z472 14),Z4811,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1349,(R (R Z5667 u27 27) u32 32),Z1349,Z1349⟩,⟨(R u45 Z2309 45),Z7016,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3437⟩,⟨⟨(R Z665 u78 78),(R (R Z4991 u27 27) u29 29),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1774,(R (R Z5994 u30 30) u94 94),Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z821,(R Z5019 u32 32),Z821,Z821⟩,⟨Z1847,Z6120,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z7424 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z175,Z4292,Z175,Z175⟩,⟨Z1015,(R Z5296 u15 15),Z1015,Z1015⟩,⟨Z1996,(R (R Z6576 u30 30) u94 94),Z1996,Z1996⟩,⟨(R u63 (R u23 Z2802 23) 63),(R Z7685 u88 88),(R u63 (R u23 Z2802 23) 63),(R u63 (R u23 Z2802 23) 63)⟩⟩,⟨⟨(R Z349 u87 87),Z4624,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1164 23),(R Z5589 u27 27),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2201,Z6895,Z2201,Z2201⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z542 107),(R Z4853 u29 29),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1428 60),(R (R Z5712 u29 29) u32 32),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2330 45),(R Z7114 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4004 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z905,(R Z5203 u15 15),Z905,Z905⟩,⟨Z1879,(R Z6238 u16 16),Z1879,Z1879⟩,⟨Z2626,(R (R Z7492 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z191,Z4434,Z191,Z191⟩,⟨(R Z1041 u88 88),(R Z5355 u27 27),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2048,(R Z6719 u88 88),Z2048,Z2048⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7782 u30 30) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4734 u15 15),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1290,(R Z5611 u32 32),Z1290,Z1290⟩,⟨(R u107 Z2233 107),Z6939,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z590 u16 16),(R Z4924 u15 15),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1463 u124 124),(R Z5756 u32 32),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7217,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3654⟩⟩,⟨⟨⟨Z88,(R Z4082 u32 32),Z88,Z88⟩,⟨Z934,(R Z5241 u15 15),Z934,Z934⟩,⟨(R u109 Z1931 109),Z6312,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R Z7572 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4492 u27 27),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1105,Z5388,Z1105,Z1105⟩,⟨Z2079,(R Z6781 u88 88),Z2079,Z2079⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z402 u88 88),(R Z4779 u15 15),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1322,Z5641,Z1322,Z1322⟩,⟨(R u43 Z2249 43),Z6990,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3380⟩,⟨⟨Z614,Z4957,Z614,Z614⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5830,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩⟩,⟨⟨⟨Z150,(R (R Z4212 u15 15) u29 29),Z150,Z150⟩,⟨Z994,(R (R Z5263 u15 15) u29 29),Z994,Z994⟩,⟨Z1979,(R (R Z6416 u30 30) u94 94),Z1979,Z1979⟩,⟨(R Z2757 u56 56),(R Z7641 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4554 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5456 u29 29),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u120 Z2095 120),(R (R Z6839 u30 30) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z2998 u124 124)⟩,⟨⟨Z483,Z4829,Z483,Z483⟩,⟨(R Z1356 u94 94),(R Z5675 u27 27),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2313 109),(R Z7055 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3454⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z4995 u27 27),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1780,Z6020,Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R (R Z7341 u16 16) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z827 u78 78),Z5034,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1856,(R (R Z6136 u30 30) u94 94),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z179,(R Z4329 u32 32),Z179,Z179⟩,⟨Z1023,Z5314,Z1023,Z1023⟩,⟨(R Z2020 u47 47),(R (R Z6586 u30 30) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u120 Z2819 120),(R (R Z7699 u30 30) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z353,Z4644,Z353,Z353⟩,⟨(R u31 (R u23 Z1168 23) 31),(R Z5593 u27 27),(R u31 (R u23 Z1168 23) 31),(R u31 (R u23 Z1168 23) 31)⟩,⟨Z2205,Z6907,Z2205,Z2205⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z551 107),(R Z4860 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1440,(R Z5723 u29 29),Z1440,Z1440⟩,⟨(R u45 Z2334 45),(R (R Z7139 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,(R (R Z5211 u15 15) u29 29),Z920,Z920⟩,⟨Z1886,(R Z6256 u16 16),Z1886,Z1886⟩,⟨(R u60 Z2648 60),(R Z7507 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4448,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1088,(R (R Z5363 u29 29) u32 32),Z1088,Z1088⟩,⟨Z2053,Z6726,Z2053,Z2053⟩,⟨(R u113 Z2928 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R Z4739 u27 27),Z380,Z380⟩,⟨Z1301,Z5618,Z1301,Z1301⟩,⟨(R u107 Z2237 107),Z6954,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z597,(R Z4931 u15 15),Z597,Z597⟩,⟨Z1510,(R Z5763 u32 32),Z1510,Z1510⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7228 u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R (R (R Z5248 u15 15) u27 27) u32 32),Z972,Z972⟩,⟨Z1956,Z6332,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R (R Z7588 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z263,(R (R Z4514 u29 29) u32 32),Z263,Z263⟩,⟨Z1114,(R Z5433 u32 32),Z1114,Z1114⟩,⟨(R u120 Z2083 120),Z6793,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2978⟩,⟨⟨(R u1 Z414 1),Z4790,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,(R (R Z5655 u27 27) u29 29),Z1335,Z1335⟩,⟨(R u107 Z2270 107),Z6998,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3395⟩,⟨⟨Z618,(R Z4979 u27 27),Z618,Z618⟩,⟨Z1754,Z5956,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z7300 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩⟩,⟨⟨⟨Z158,(R Z4224 u15 15),Z158,Z158⟩,⟨Z998,(R (R Z5270 u15 15) u32 32),Z998,Z998⟩,⟨Z1984,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1984,Z1984⟩,⟨Z2769,(R Z7650 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z299 u78 78),(R Z4562 u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1152 23),(R Z5464 u32 32),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6850 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u60 Z3067 60)⟩,⟨⟨Z499,Z4833,Z499,Z499⟩,⟨Z1388,(R Z5682 u27 27),Z1388,Z1388⟩,⟨(R u109 Z2317 109),(R Z7062 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488⟩,⟨⟨Z772,(R (R Z5002 u29 29) u32 32),Z772,Z772⟩,⟨(R u43 Z1789 43),Z6046,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5045,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R Z6170 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z183,Z4361,Z183,Z183⟩,⟨Z1030,Z5322,Z1030,Z1030⟩,⟨Z2034,(R (R Z6594 u30 30) u94 94),Z2034,Z2034⟩,⟨(R u120 Z2869 120),(R (R Z7735 u30 30) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z359,Z4674,Z359,Z359⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5600 u29 29),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R u43 Z2223 43),(R Z6919 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u107 Z558 107),(R Z4866 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1445,(R Z5733 u29 29),Z1445,Z1445⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7143 u30 30) u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,(R Z5217 u15 15),Z924,Z924⟩,⟨Z1890,(R Z6268 u16 16),Z1890,Z1890⟩,⟨Z2664,(R (R Z7532 u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z231 65),Z4464,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1093,(R Z5374 u32 32),Z1093,Z1093⟩,⟨Z2060,(R Z6764 u16 16),Z2060,Z2060⟩,⟨Z2942,(R (R Z7794 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z386,Z4745,Z386,Z386⟩,⟨Z1307,Z5625,Z1307,Z1307⟩,⟨(R u107 Z2241 107),(R Z6972 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3327⟩,⟨⟨Z605,(R Z4941 u29 29),Z605,Z605⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5772 u32 32),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7236 u88 88),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4116,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z985 u87 87),(R (R Z5252 u15 15) u27 27),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1965,Z6364,Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z276,(R Z4524 u29 29),Z276,Z276⟩,⟨Z1128,Z5441,Z1128,Z1128⟩,⟨(R u120 Z2087 120),Z6801,(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z2990⟩,⟨⟨Z455,Z4800,Z455,Z455⟩,⟨Z1342,(R (R Z5663 u27 27) u32 32),Z1342,Z1342⟩,⟨(R u107 Z2277 107),(R (R Z7004 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3432⟩,⟨⟨(R u109 Z659 109),Z4984,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1769,Z5976,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩⟩,⟨⟨⟨Z163,(R Z4236 u15 15),Z163,Z163⟩,⟨Z1002,(R Z5278 u15 15),Z1002,Z1002⟩,⟨Z1988,(R Z6484 u88 88),Z1988,Z1988⟩,⟨(R u120 Z2774 120),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z330,(R Z4567 u32 32),Z330,Z330⟩,⟨(R u31 (R u23 Z1156 23) 31),(R Z5468 u32 32),(R u31 (R u23 Z1156 23) 31),(R u31 (R u23 Z1156 23) 31)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6863,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R Z506 u78 78),(R Z4841 u27 27),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1407 u95 95),(R Z5691 u27 27),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2322 109),(R (R Z7073 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨(R Z776 u95 95),(R Z5006 u29 29),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u107 Z1818 107),(R (R Z6068 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,(R Z5014 u32 32),Z812,Z812⟩,⟨Z1833,(R Z6108 u16 16),Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z172,(R Z4274 u32 32),Z172,Z172⟩,⟨Z1007,(R Z5290 u15 15),Z1007,Z1007⟩,⟨Z1993,Z6552,Z1993,Z1993⟩,⟨Z2785,(R Z7673 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z344,Z4592,Z344,Z344⟩,⟨(R u23 Z1161 23),Z5501,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2178,(R Z6889 u88 88),Z2178,Z2178⟩,(R u109 Z3137 109)⟩,⟨⟨Z512,(R (R Z4849 u29 29) u32 32),Z512,Z512⟩,⟨(R Z1412 u95 95),(R (R Z5709 u29 29) u32 32),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2327 109),(R Z7108 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R (R Z5197 u15 15) u29 29),Z883,Z883⟩,⟨Z1876,(R (R Z6200 u30 30) u94 94),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z188,(R Z4424 u27 27),Z188,Z188⟩,⟨(R Z1038 u88 88),Z5347,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2044,Z6713,Z2044,Z2044⟩,⟨(R u120 Z2878 120),(R (R Z7777 u30 30) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z369,Z4701,Z369,Z369⟩,⟨Z1284,(R Z5608 u32 32),Z1284,Z1284⟩,⟨(R u107 Z2229 107),(R Z6927 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z586 u16 16),Z4896,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1456,(R Z5753 u32 32),Z1456,Z1456⟩,⟨(R u109 Z2360 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4074 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,(R Z5238 u15 15),Z931,Z931⟩,⟨(R u109 Z1924 109),Z6296,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2678 u124 124),Z7546,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z244,(R Z4480 u27 27),Z244,Z244⟩,⟨Z1099,Z5382,Z1099,Z1099⟩,⟨Z2076,(R Z6774 u16 16),Z2076,Z2076⟩,(R u60 Z2958 60)⟩,⟨⟨Z397,(R (R Z4773 u15 15) u29 29),Z397,Z397⟩,⟨Z1316,Z5633,Z1316,Z1316⟩,⟨(R u43 Z2246 43),(R Z6980 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3353⟩,⟨⟨Z611,(R Z4954 u27 27),Z611,Z611⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5809,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,(R (R Z7258 u30 30) u94 94),Z2483,Z2483⟩,Z3712⟩⟩,⟨⟨⟨Z141,(R (R Z4206 u15 15) u27 27),Z141,Z141⟩,⟨Z991,(R (R Z5260 u15 15) u29 29),Z991,Z991⟩,⟨Z1973,Z6392,Z1973,Z1973⟩,⟨Z2743,(R Z7633 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z289,(R Z4536 u29 29),Z289,Z289⟩,⟨(R Z1144 u88 88),(R Z5449 u27 27),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2092 120),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z2995 u124 124)⟩,⟨⟨Z475,(R Z4826 u27 27),Z475,Z475⟩,⟨Z1353,(R (R Z5670 u27 27) u32 32),Z1353,Z1353⟩,⟨(R u45 Z2310 45),Z7022,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3439⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4992 u27 27) u32 32),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1775,(R (R Z5996 u30 30) u94 94),Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u78 78),Z5024,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1849,(R Z6124 u88 88),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,Z4294,Z176,Z176⟩,⟨Z1017,(R Z5298 u15 15),Z1017,Z1017⟩,⟨Z2006,(R (R Z6578 u30 30) u94 94),Z2006,Z2006⟩,⟨(R u63 (R u23 Z2805 23) 63),(R (R Z7688 u30 30) u94 94),(R u63 (R u23 Z2805 23) 63),(R u63 (R u23 Z2805 23) 63)⟩⟩,⟨⟨(R Z350 u87 87),Z4626,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u31 (R u23 Z1165 23) 31),(R Z5590 u27 27),(R u31 (R u23 Z1165 23) 31),(R u31 (R u23 Z1165 23) 31)⟩,⟨Z2202,Z6898,Z2202,Z2202⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z545 107),(R Z4854 u29 29),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1429 60),(R (R Z5715 u29 29) u32 32),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2331 45),(R (R Z7119 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4008 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,(R Z5206 u15 15),Z906,Z906⟩,⟨Z1883,(R Z6240 u16 16),Z1883,Z1883⟩,⟨Z2628,(R Z7502 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z192,Z4438,Z192,Z192⟩,⟨Z1076,(R Z5357 u27 27),Z1076,Z1076⟩,⟨Z2049,Z6721,Z2049,Z2049⟩,⟨Z2893,(R (R Z7783 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z377 u16 16),Z4735,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,(R Z5612 u32 32),Z1292,Z1292⟩,⟨(R u107 Z2234 107),(R Z6947 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R Z591 u16 16),(R (R Z4925 u15 15) u27 27),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5759 u32 32),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7218 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4084 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z960 u27 27),(R Z5242 u15 15),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1939,(R (R Z6314 u30 30) u94 94),Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z7576 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4496 u27 27),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1107,Z5391,Z1107,Z1107⟩,⟨Z2080,(R (R Z6784 u30 30) u94 94),Z2080,Z2080⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z403 u88 88),(R Z4782 u15 15),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1323,Z5645,Z1323,Z1323⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6992 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3392⟩,⟨⟨Z615,Z4960,Z615,Z615⟩,⟨Z1731,Z5838,Z1731,Z1731⟩,⟨(R u113 Z2508 113),(R Z7294 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩⟩,⟨⟨⟨Z152,(R (R Z4214 u15 15) u32 32),Z152,Z152⟩,⟨Z995,(R (R Z5266 u15 15) u29 29),Z995,Z995⟩,⟨Z1980,Z6440,Z1980,Z1980⟩,⟨(R u120 Z2762 120),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z296,(R Z4556 u32 32),Z296,Z296⟩,⟨(R u23 Z1149 23),(R Z5458 u29 29),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2097,Z6842,Z2097,Z2097⟩,(R u107 Z3041 107)⟩,⟨⟨Z488,Z4830,Z488,Z488⟩,⟨Z1357,(R Z5678 u27 27),Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3455⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4996 u27 27),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1781,Z6030,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z829 u78 78),Z5037,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1858,Z6148,Z1858,Z1858⟩,⟨(R u49 Z2578 49),(R (R Z7444 u30 30) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z180,(R Z4330 u32 32),Z180,Z180⟩,⟨Z1024,(R Z5315 u27 27),Z1024,Z1024⟩,⟨(R Z2021 u47 47),(R (R Z6588 u30 30) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7701 u30 30) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z354,Z4652,Z354,Z354⟩,⟨(R u23 Z1204 23),(R Z5596 u27 27),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2206,(R (R Z6908 u30 30) u94 94),Z2206,Z2206⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z554 107),(R Z4861 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1441,(R Z5726 u29 29),Z1441,Z1441⟩,⟨(R u45 Z2335 45),(R (R Z7140 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,(R (R Z5212 u15 15) u32 32),Z921,Z921⟩,⟨Z1887,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1887,Z1887⟩,⟨(R Z2651 u56 56),(R Z7508 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z4450,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1089 u87 87),(R Z5368 u29 29),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2054,(R Z6732 u16 16),Z2054,Z2054⟩,⟨(R u113 Z2930 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z381,(R Z4740 u29 29),Z381,Z381⟩,⟨Z1304,Z5619,Z1304,Z1304⟩,⟨(R u107 Z2238 107),Z6956,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3322⟩,⟨⟨Z602,(R Z4932 u15 15),Z602,Z602⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5766 u32 32),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R Z7229 u30 30) u88 88) u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,(R (R Z5249 u15 15) u27 27),Z982,Z982⟩,⟨Z1959,Z6340,Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z7595,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4515 u29 29) u32 32),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R Z1116 u30 30),Z5435,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2084,(R Z6794 u88 88),Z2084,Z2084⟩,Z2979⟩,⟨⟨(R u65 Z437 65),Z4792,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1336,(R (R Z5657 u27 27) u29 29),Z1336,Z1336⟩,⟨(R u107 Z2272 107),Z6999,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3397⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4980 u29 29),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1755,Z5960,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z7302 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩⟩,⟨⟨⟨Z159,(R Z4228 u15 15),Z159,Z159⟩,⟨Z999,(R (R Z5271 u15 15) u32 32),Z999,Z999⟩,⟨Z1985,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1985,Z1985⟩,⟨(R u120 Z2771 120),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z300,(R Z4564 u32 32),Z300,Z300⟩,⟨(R u31 (R u23 Z1153 23) 31),(R Z5465 u32 32),(R u31 (R u23 Z1153 23) 31),(R u31 (R u23 Z1153 23) 31)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6851 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z500,Z4836,Z500,Z500⟩,⟨Z1394,(R Z5685 u27 27),Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z7063 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3489⟩,⟨⟨(R Z773 u95 95),(R Z5003 u29 29),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u43 Z1792 43),Z6048,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5049,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1863,Z6174,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z184,Z4363,Z184,Z184⟩,⟨Z1031,Z5325,Z1031,Z1031⟩,⟨Z2035,(R (R Z6596 u30 30) u94 94),Z2035,Z2035⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z7736 u30 30) u94 94),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z360,Z4676,Z360,Z360⟩,⟨(R (R Z1275 u27 27) u29 29),(R Z5601 u29 29),(R (R Z1275 u27 27) u29 29),(R (R Z1275 u27 27) u29 29)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R Z6920 u16 16) u88 88),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z559,Z4874,Z559,Z559⟩,⟨Z1447,(R Z5736 u29 29),Z1447,Z1447⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7167,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u15 15),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z5220 u15 15),Z926,Z926⟩,⟨(R u45 Z1892 45),(R Z6272 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2666 120),(R (R Z7533 u30 30) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4472 u27 27) u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1094 u87 87),(R Z5375 u32 32),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2062,(R (R Z6767 u16 16) u88 88),Z2062,Z2062⟩,⟨Z2946,Z7818,Z2946,Z2946⟩⟩,⟨⟨Z388,Z4746,Z388,Z388⟩,⟨Z1309,Z5626,Z1309,Z1309⟩,⟨Z2242,(R (R (R Z6973 u30 30) u88 88) u94 94),Z2242,Z2242⟩,Z3328⟩,⟨⟨Z606,(R Z4942 u32 32),Z606,Z606⟩,⟨(R Z1517 u94 94),(R Z5774 u32 32),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u128 Z2473 128),(R (R Z7239 u30 30) u94 94),(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4192 u15 15),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z986,(R (R Z5253 u15 15) u27 27),Z986,Z986⟩,⟨Z1967,(R (R Z6366 u30 30) u94 94),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z277,(R Z4528 u29 29),Z277,Z277⟩,⟨Z1131,(R (R Z5444 u27 27) u32 32),Z1131,Z1131⟩,⟨Z2088,(R Z6806 u88 88),Z2088,Z2088⟩,Z2991⟩,⟨⟨Z459,(R Z4801 u27 27),Z459,Z459⟩,⟨Z1343,(R (R Z5664 u27 27) u32 32),Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R (R Z7005 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3433⟩,⟨⟨(R u109 Z660 109),Z4985,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1770,Z5980,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z7315 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3764⟩⟩,⟨⟨⟨Z164,(R Z4246 u15 15),Z164,Z164⟩,⟨Z1003,(R Z5280 u15 15),Z1003,Z1003⟩,⟨Z1989,(R Z6486 u88 88),Z1989,Z1989⟩,⟨(R u120 Z2775 120),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z331,(R Z4568 u32 32),Z331,Z331⟩,⟨(R u31 (R u23 Z1157 23) 31),(R Z5471 u32 32),(R u31 (R u23 Z1157 23) 31),(R u31 (R u23 Z1157 23) 31)⟩,⟨Z2155,Z6864,Z2155,Z2155⟩,Z3105⟩,⟨⟨(R Z507 u78 78),(R Z4842 u27 27),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1408 u95 95),(R Z5693 u27 27),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2323 109),(R (R Z7086 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨Z808,(R Z5007 u29 29),Z808,Z808⟩,⟨(R u107 Z1819 107),Z6078,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z7377 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z813,(R Z5015 u32 32),Z813,Z813⟩,⟨Z1837,Z6112,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z7406,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z173,Z4278,Z173,Z173⟩,⟨Z1008,(R Z5292 u15 15),Z1008,Z1008⟩,⟨Z1994,Z6560,Z1994,Z1994⟩,⟨Z2787,(R Z7675 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z347 u87 87),Z4596,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u31 (R u23 Z1162 23) 31),(R (R Z5587 u27 27) u29 29),(R u31 (R u23 Z1162 23) 31),(R u31 (R u23 Z1162 23) 31)⟩,⟨Z2196,Z6891,Z2196,Z2196⟩,(R u109 Z3139 109)⟩,⟨⟨(R u43 Z516 43),(R Z4851 u29 29),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1413,(R (R Z5710 u29 29) u32 32),Z1413,Z1413⟩,⟨(R u109 Z2328 109),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z894,(R (R Z5198 u15 15) u32 32),Z894,Z894⟩,⟨Z1877,Z6209,Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z7468,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z189,(R Z4430 u32 32),Z189,Z189⟩,⟨Z1039,Z5350,Z1039,Z1039⟩,⟨Z2046,(R Z6715 u16 16),Z2046,Z2046⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7778 u30 30) u94 94),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z372,Z4703,Z372,Z372⟩,⟨Z1286,(R Z5609 u32 32),Z1286,Z1286⟩,⟨(R u107 Z2230 107),(R Z6930 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z587 u16 16),(R Z4921 u15 15),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1461 u124 124),(R Z5754 u32 32),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2361 109),Z7196,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4076 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R Z5239 u15 15),Z932,Z932⟩,⟨(R u109 Z1925 109),Z6300,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z7561,Z2681,Z2681⟩⟩,⟨⟨Z247,(R Z4484 u27 27),Z247,Z247⟩,⟨Z1101,Z5383,Z1101,Z1101⟩,⟨Z2077,(R Z6777 u16 16),Z2077,Z2077⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z400 u88 88),(R (R Z4774 u15 15) u32 32),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1317,Z5636,Z1317,Z1317⟩,⟨(R u43 Z2247 43),Z6982,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3357⟩,⟨⟨Z612,(R Z4955 u29 29),Z612,Z612⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5823,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7259 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3713⟩⟩,⟨⟨⟨Z146,(R (R Z4208 u15 15) u27 27),Z146,Z146⟩,⟨Z992,(R (R Z5261 u15 15) u29 29),Z992,Z992⟩,⟨Z1975,Z6412,Z1975,Z1975⟩,⟨Z2754,(R (R (R Z7634 u30 30) u88 88) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z292,(R Z4546 u29 29),Z292,Z292⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5452 u27 27),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2093,(R Z6822 u88 88),Z2093,Z2093⟩,(R Z2996 u124 124)⟩,⟨⟨(R u14 Z477 14),(R Z4827 u29 29),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1354 u94 94),(R Z5672 u27 27),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z7044 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3451⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4993 u27 27),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1778,Z6005,Z1778,Z1778⟩,⟨Z2522,(R (R Z7337 u16 16) u88 88),Z2522,Z2522⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z825 u78 78),Z5027,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1850,Z6132,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z7429 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z177,Z4318,Z177,Z177⟩,⟨Z1018,(R Z5301 u15 15),Z1018,Z1018⟩,⟨(R Z2017 u47 47),(R (R Z6582 u30 30) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u63 (R u23 Z2807 23) 63),Z7691,(R u63 (R u23 Z2807 23) 63),(R u63 (R u23 Z2807 23) 63)⟩⟩,⟨⟨(R Z351 u87 87),Z4628,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u31 (R u23 Z1166 23) 31),(R Z5591 u27 27),(R u31 (R u23 Z1166 23) 31),(R u31 (R u23 Z1166 23) 31)⟩,⟨Z2203,(R Z6905 u88 88),Z2203,Z2203⟩,(R Z3153 u127 127)⟩,⟨⟨(R u107 Z547 107),(R Z4857 u29 29),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1433 60),(R Z5719 u29 29),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2332 45),Z7131,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R Z5209 u15 15),Z907,Z907⟩,⟨Z1884,(R (R Z6246 u16 16) u88 88),Z1884,Z1884⟩,⟨(R u60 Z2636 60),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z193,Z4440,Z193,Z193⟩,⟨Z1077,(R Z5358 u27 27),Z1077,Z1077⟩,⟨Z2050,(R (R Z6722 u30 30) u94 94),Z2050,Z2050⟩,⟨(R u113 Z2921 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4736,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,(R Z5615 u32 32),Z1293,Z1293⟩,⟨(R u107 Z2235 107),(R (R Z6950 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z592,(R (R Z4926 u15 15) u29 29),Z592,Z592⟩,⟨(R Z1465 u124 124),(R Z5761 u32 32),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7225,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4096,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,(R Z5245 u15 15),Z970,Z970⟩,⟨Z1943,(R (R Z6316 u30 30) u94 94),Z1943,Z1943⟩,⟨(R u113 Z2712 113),Z7578,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4508 u27 27),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1108,Z5401,Z1108,Z1108⟩,⟨(R u120 Z2081 120),Z6786,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2965⟩,⟨⟨(R Z404 u88 88),Z4786,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1327,(R (R (R Z5653 u27 27) u29 29) u32 32),Z1327,Z1327⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6994,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3393⟩,⟨⟨Z616,Z4961,Z616,Z616⟩,⟨Z1742,Z5845,Z1742,Z1742⟩,⟨(R u113 Z2509 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3756⟩⟩,⟨⟨⟨Z154,(R (R Z4216 u15 15) u32 32),Z154,Z154⟩,⟨Z996,(R (R Z5268 u15 15) u32 32),Z996,Z996⟩,⟨Z1981,(R Z6454 u88 88),Z1981,Z1981⟩,⟨(R u120 Z2763 120),(R Z7646 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4558 u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u31 (R u23 Z1150 23) 31),(R Z5459 u29 29),(R u31 (R u23 Z1150 23) 31),(R u31 (R u23 Z1150 23) 31)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6843,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z489,Z4831,Z489,Z489⟩,⟨(R Z1358 u94 94),(R Z5680 u27 27),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2315 109),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3456⟩,⟨⟨Z752,(R Z4997 u27 27),Z752,Z752⟩,⟨Z1782,Z6032,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z7355 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5040,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,Z6152,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7447,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z181,(R Z4331 u32 32),Z181,Z181⟩,⟨Z1025,(R Z5316 u29 29),Z1025,Z1025⟩,⟨(R Z2022 u47 47),(R (R Z6590 u30 30) u94 94),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 Z2867 120),(R (R Z7703 u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z356,Z4656,Z356,Z356⟩,⟨(R u23 Z1207 23),(R (R Z5598 u29 29) u32 32),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2212 43),Z6915,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z556 107),(R Z4862 u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1442,(R Z5730 u29 29),Z1442,Z1442⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7141 u30 30) u94 94),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,(R Z5214 u15 15),Z922,Z922⟩,⟨Z1888,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1888,Z1888⟩,⟨(R u120 Z2660 120),(R (R Z7522 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4452,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1090 u87 87),(R Z5371 u29 29),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2056,(R Z6736 u88 88),Z2056,Z2056⟩,⟨(R u113 Z2934 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z383,(R Z4741 u32 32),Z383,Z383⟩,⟨Z1305,Z5620,Z1305,Z1305⟩,⟨(R u107 Z2239 107),(R (R Z6962 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3325⟩,⟨⟨Z603,(R Z4935 u15 15),Z603,Z603⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5768 u32 32),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7232 u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z983 u87 87),(R (R Z5250 u15 15) u27 27),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1962,Z6352,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R Z7598 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4516 u29 29) u32 32),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1119 u30 30),Z5437,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u120 Z2085 120),Z6796,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2982⟩,⟨⟨(R u65 Z440 65),Z4794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1337,(R (R Z5658 u27 27) u29 29),Z1337,Z1337⟩,⟨(R u107 Z2273 107),(R (R Z7002 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3399⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4981 u32 32),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1756,(R Z5968 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z7305 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩⟩,⟨⟨⟨Z160,(R Z4230 u15 15),Z160,Z160⟩,⟨Z1000,(R (R Z5272 u15 15) u32 32),Z1000,Z1000⟩,⟨Z1986,(R Z6469 u88 88),Z1986,Z1986⟩,⟨(R u120 Z2772 120),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4565 u32 32),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1154 23),(R Z5466 u32 32),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6852 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z501,(R (R Z4838 u27 27) u29 29),Z501,Z501⟩,⟨Z1395,(R Z5687 u27 27),Z1395,Z1395⟩,⟨(R u109 Z2320 109),(R Z7064 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3491⟩,⟨⟨(R Z774 u95 95),(R Z5004 u29 29),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u43 Z1793 43),(R Z6054 u88 88),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2530 49),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5193 u15 15),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1866,Z6178,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,(R Z4421 u27 27),Z185,Z185⟩,⟨Z1035,(R Z5340 u27 27),Z1035,Z1035⟩,⟨Z2038,Z6665,Z2038,Z2038⟩,⟨(R u120 Z2872 120),(R (R Z7737 u30 30) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z363,Z4685,Z363,Z363⟩,⟨(R Z1279 u29 29),(R Z5602 u29 29),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2226 107),(R Z6922 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z3185 128)⟩,⟨⟨Z565,Z4878,Z565,Z565⟩,⟨Z1450,(R Z5738 u29 29),Z1450,Z1450⟩,⟨(R u109 Z2356 109),(R Z7173 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R (R Z5235 u15 15) u27 27),Z927,Z927⟩,⟨(R u45 Z1898 45),(R Z6276 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2667 120),(R (R Z7534 u30 30) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4473 u27 27) u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R Z5376 u32 32),Z1095,Z1095⟩,⟨Z2064,(R Z6769 u16 16),Z2064,Z2064⟩,⟨(R u60 Z2947 60),Z7820,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z390,Z4749,Z390,Z390⟩,⟨Z1310,Z5627,Z1310,Z1310⟩,⟨(R u43 Z2243 43),(R Z6975 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3339⟩,⟨⟨Z608,Z4944,Z608,Z608⟩,⟨(R Z1518 u95 95),(R Z5777 u32 32),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u128 Z2477 128),(R (R Z7248 u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4196 u15 15),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u87 87),(R (R Z5256 u15 15) u27 27),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1968,(R (R Z6368 u30 30) u94 94),Z1968,Z1968⟩,⟨Z2731,(R (R Z7602 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z283,(R Z4530 u29 29),Z283,Z283⟩,⟨Z1140,(R Z5446 u27 27),Z1140,Z1140⟩,⟨(R u120 Z2089 120),Z6808,(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z2992⟩,⟨⟨(R u14 Z466 14),(R Z4802 u29 29),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1347,(R (R Z5665 u27 27) u32 32),Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R (R Z7006 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3434⟩,⟨⟨(R u109 Z663 109),Z4986,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,(R Z5984 u88 88),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3765⟩⟩,⟨⟨⟨Z165,(R Z4248 u15 15),Z165,Z165⟩,⟨Z1004,(R Z5283 u15 15),Z1004,Z1004⟩,⟨Z1990,(R (R Z6534 u30 30) u94 94),Z1990,Z1990⟩,⟨(R u120 Z2776 120),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z333,(R Z4570 u32 32),Z333,Z333⟩,⟨(R u23 Z1158 23),Z5479,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2175,Z6872,Z2175,Z2175⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R Z508 u78 78),(R Z4843 u27 27),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1409 u95 95),(R Z5696 u27 27),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2324 109),Z7091,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩,⟨⟨Z809,(R Z5010 u29 29),Z809,Z809⟩,⟨(R u107 Z1827 107),Z6092,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z7386 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34851 ok34851)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 1135007169977434142) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 1062965521945559082) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 9003056044246666379320) (lf 16040943787) (lf 16040943787))) (node (node (lf 109960357789828) (lf 3309933) (lf 109960357789828) (lf 109960357789828)) (node (lf 16443187379) (lf 918839888643194944) (lf 16443187379) (lf 16443187379)) (node (lf 123709085573321) (lf 936838891842076684) (lf 123709085573321) (lf 123709085573321)) (lf 16175177961)) (node (node (lf 14295408787) (lf 100067101294627) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 9298113876334496874550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 991321) (lf 1071947981517602854) (lf 991321) (lf 991321)) (lf 13872496542763149099064)) (node (node (lf 1368227) (lf 918841539252813888) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 9150593972437638709312) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 8707709969688055742500) (lf 1876069) (lf 1876069)) (lf 3293443))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 3288686631) (lf 1116998268757737502) (lf 3288686631) (lf 3288686631)) (node (lf 13893214411) (lf 936825697433911304) (lf 13893214411) (lf 13893214411)) (node (lf 132507057873069) (lf 8781713131959281877052) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 3277173) (lf 1155085) (lf 1155085)) (node (lf 1098981675520901284) (lf 1117004869317623884) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1745107) (lf 801728704132038670) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 1543675913) (lf 131952938975267) (lf 1543675913) (lf 1543675913)) (node (lf 9224218816401005428890) (lf 7822320309438543102010) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007643) (lf 1071953479075741744) (lf 1007643) (lf 1007643)) (lf 2056435)) (node (node (lf 6912663591) (lf 1117002671837872200) (lf 6912663591) (lf 6912663591)) (node (lf 1630403) (lf 9298276015816687157320) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8707655929791062081578) (lf 16443547845) (lf 16443547845)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 4228177935) (lf 1117005965339246622) (lf 4228177935) (lf 4228177935)) (node (lf 130305886871749) (lf 882793497022201864) (lf 130305886871749) (lf 130305886871749)) (lf 1957999)) (node (node (lf 253967) (lf 3441021) (lf 253967) (lf 253967)) (node (lf 105015642841255) (lf 7527109351664846848054) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098995421161226388) (lf 6936768483318561112078) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443662549)) (node (node (lf 3959644171) (lf 1080963977066709046) (lf 3959644171) (lf 3959644171)) (node (lf 12953559213) (lf 8855392020763685584954) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 1062952876890751036) (lf 778319) (lf 778319)) (lf 2056431)) (node (node (lf 12416589989) (lf 1080980471888609364) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172896167502018) (lf 9298239993616737894484) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 936849889374437424) (lf 16040911015) (lf 16040911015)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3473761) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 927841590339813430) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339913230) (lf 936853185225015304) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 62129856913457)) (node (node (lf 149534520999944) (lf 105557613084702) (lf 149534520999944) (lf 149534520999944)) (node (lf 1405189058732695606) (lf 7822320307239519846454) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 2023635) (lf 855771900063236116) (lf 2023635) (lf 2023635)) (lf 16712130791)) (node (node (lf 103364831690900) (lf 927848738104918074) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953575611) (lf 7600977398250670227520) (lf 12953575611) (lf 12953575611)) (node (lf 106994141370981130044981282) (lf 1062977066146562152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1974465)) (node (node (lf 3959775243) (lf 112161729380382) (lf 3959775243) (lf 3959775243)) (node (lf 1646665) (lf 116010289201200) (lf 1646665) (lf 1646665)) (node (lf 16712081641) (lf 8707691962986127622194) (lf 16712081641) (lf 16712081641)) (lf 3227955)))) (node (node (node (node (lf 155659) (lf 3506497) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 927843783054671902) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 1098994319367241776) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 8560145037491505184828) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 16443138213) (lf 1080969475228827712) (lf 16443138213) (lf 16443138213)) (node (lf 132505178579145) (lf 936852085981806604) (lf 132505178579145) (lf 132505178579145)) (lf 16175177905)) (node (node (lf 14295408773) (lf 102266124656698) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 9150666024534118629430) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272265) (lf 846770199171924010) (lf 15101272265) (lf 15101272265)) (lf 16712016089)) (node (node (lf 160531180961796) (lf 1008911880586788928) (lf 160531180961796) (lf 160531180961796)) (node (lf 106115557105825) (lf 9298276011418640646208) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852630117) (lf 1044949473765949476) (lf 7852630117) (lf 7852630117)) (lf 3482023))) (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 4228259879) (lf 954873077803057182) (lf 4228259879) (lf 4228259879)) (node (lf 13893197963) (lf 7231763262812585050120) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823917) (lf 1044949475510779966) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988683) (lf 3375481) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 1008922876307046484) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 114359947870222) (lf 1744981) (lf 1744981)) (lf 66528306159701)) (node (node (lf 5973155861) (lf 136350985551939) (lf 5973155861) (lf 5973155861)) (node (lf 1423205656265465914) (lf 9298059835337991585850) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728667) (lf 114361155977266) (lf 1728667) (lf 1728667)) (lf 16846250171)) (node (node (lf 127005875298439) (lf 1008918479804039244) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734143692805) (lf 9298113888429124780108) (lf 46734143692805) (lf 46734143692805)) (node (lf 7986815079) (lf 936852087995072554) (lf 7986815079) (lf 7986815079)) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 11142328842870677880846) (lf 1117009263874179102) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 114912724033677) (lf 1071944681372106760) (lf 114912724033677) (lf 114912724033677)) (lf 7584211023)) (node (node (lf 5301854223) (lf 3383707) (lf 5301854223) (lf 5301854223)) (node (lf 135801968418983) (lf 8855274924974350483510) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 936846588557803534) (lf 680007) (lf 680007)) (lf 16712114389)) (node (node (lf 12550627475) (lf 1135014320695902262) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9150593969139103825978) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 114361961283646) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1958079)) (node (node (lf 15637717129) (lf 1080987068958376032) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 9298276029010826690656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 936852088397725744) (lf 66528037642343) (lf 66528037642343)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 11289920815357025861650) (lf 1116992774689718326) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405666967695) (lf 1071971069651173384) (lf 131405666967695) (lf 131405666967695)) (lf 1657386792662171696)) (node (node (lf 1204243) (lf 113262784528414) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 9298059833138968330294) (lf 12953526455) (lf 12953526455)) (node (lf 2023575) (lf 8707709960891962720276) (lf 2023575) (lf 2023575)) (lf 2023655)) (node (node (lf 10551960965571011592206) (lf 1080966172666970147) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 9150503900445091135552) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1099008062188847212) (lf 1876163) (lf 1876163)) (lf 16712081633)) (node (node (lf 129205167038635) (lf 131952938975262) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098123534404) (lf 14161674400) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1925227) (lf 8707718984583891894322) (lf 1925227) (lf 1925227)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 1116994970222805022) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 116012436930622) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930661) (lf 8781532987974186729532) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 16443220153) (lf 1008916279237279816) (lf 16443220153) (lf 16443220153)) (node (lf 1008921229322191048) (lf 1044949472155336716) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8892402629997261095088)) (node (node (lf 188423) (lf 105564659540032) (lf 188423) (lf 188423)) (node (lf 138001528610995) (lf 7527136375461634375738) (lf 138001528610995) (lf 138001528610995)) (node (lf 761931) (lf 801737501433020464) (lf 761931) (lf 761931)) (lf 2056315)) (node (node (lf 1315106069256880132) (lf 1080971125838446656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953526433) (lf 8855365006862502707272) (lf 12953526433) (lf 12953526433)) (node (lf 7852564517) (lf 936842192121839654) (lf 7852564517) (lf 7852564517)) (lf 3244301))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1409359877) (lf 1409359877)) (node (lf 7449600049) (lf 1135017065582231582) (lf 7449600049) (lf 7449600049)) (node (lf 42336231399437) (lf 738678308946083848) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 8781695118660283990078) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758472325) (lf 3473785) (lf 13758472325) (lf 13758472325)) (node (lf 34638307680295) (lf 1080987067414872160) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762089264516544363790356) (lf 1098966279539032078) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306045013)) (node (node (lf 1261056277933637652) (lf 837769590141796387) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115557187757) (lf 8855355991966666555450) (lf 106115557187757) (lf 106115557187757)) (node (lf 137453047988378) (lf 1044936279357980728) (lf 137453047988378) (lf 137453047988378)) (lf 14020088513050675347516)) (node (node (lf 11208532105) (lf 954876381639639118) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115941660810297348) (lf 9298239989218691383372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 8560145027595900534826) (lf 7449927719) (lf 7449927719)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 532529) (lf 1135030259721961502) (lf 532529) (lf 532529)) (node (lf 936861435992506508) (lf 936839991085285384) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192058063)) (node (node (lf 13825597578) (lf 11543273502) (lf 13825597578) (lf 13825597578)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 581655) (lf 936853185627668494) (lf 581655) (lf 581655)) (lf 16443547861)) (node (node (lf 12684894363) (lf 878307492936286266) (lf 12684894363) (lf 12684894363)) (node (lf 4362592311) (lf 9298276008120105762874) (lf 4362592311) (lf 4362592311)) (node (lf 15101272225) (lf 1098982773421408318) (lf 15101272225) (lf 15101272225)) (lf 2072825)) (node (node (lf 15637880969) (lf 1135030264486920288) (lf 15637880969) (lf 15637880969)) (node (lf 6912860231) (lf 116012436488200) (lf 6912860231) (lf 6912860231)) (node (lf 13282196226605860044900) (lf 8781505959779352690736) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 12550824083) (lf 918836590108311610) (lf 12550824083) (lf 12550824083)) (node (lf 1071971074416656582) (lf 6493893502061884063756) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16175194349)) (node (node (lf 12013723795) (lf 131952334995486) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 9150503894947532996662) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 846766900637040676) (lf 5973385289) (lf 5973385289)) (lf 66528440393833)) (node (node (lf 86441664369572064459407374) (lf 1116994970222805027) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222010417) (lf 8855365002464456196160) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892547) (lf 936842191987621924) (lf 1892547) (lf 1892547)) (lf 3162371)) (node (node (lf 1053944578930204834) (lf 864791188308672542) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12101532535098123517960) (lf 950356289807319082) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960491) (lf 8707709980683172020280) (lf 7449960491) (lf 7449960491)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 8707655931444491223180) (lf 927847081589604382) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 1062977069569114216) (lf 5302231115) (lf 5302231115)) (node (lf 13429788193594314408036) (lf 1071971073140834364) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3359091) (lf 13624270987) (lf 13624270987)) (node (lf 12684927125) (lf 927853684967718988) (lf 12684927125) (lf 12684927125)) (node (lf 1080987069898653896) (lf 738678309348737038) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577896691)) (node (node (lf 3691241495) (lf 123156845821987) (lf 3691241495) (lf 3691241495)) (node (lf 7010609527555859234970) (lf 8855301948771138011194) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 680011) (lf 882802294725836848) (lf 680011) (lf 680011)) (lf 2072827)) (node (node (lf 1876133) (lf 918844288233209928) (lf 1876133) (lf 1876133)) (node (lf 565315) (lf 9150593976835685220424) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8707709970787567370278) (lf 15638241477) (lf 15638241477)) (lf 3440913))) (node (node (node (lf 4630618117) (lf 3440975) (lf 4630618117) (lf 4630618117)) (node (lf 7449436199) (lf 1080976068271767582) (lf 7449436199) (lf 7449436199)) (node (lf 12249052438445024641036) (lf 801728703729385480) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298240007368016167084) (lf 1062977069367787624) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 1135039059036438640) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098997070630109380) (lf 6936714440123032567822) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13724936101522781798484)) (node (node (lf 1269787) (lf 864791194952532022) (lf 1269787) (lf 1269787)) (node (lf 12685107373) (lf 8855364999165921312826) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 855787294031331388) (lf 6241820749) (lf 6241820749)) (lf 16980599021)) (node (node (lf 15637815463) (lf 1117005970372755534) (lf 15637815463) (lf 15637815463)) (node (lf 112713432342661) (lf 9298276019115222040654) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 1044949474168602666) (lf 16577798375) (lf 16577798375)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 12953460909) (lf 837769597792239670) (lf 12953460909) (lf 12953460909)) (node (lf 1695823) (lf 936849886690082824) (lf 1695823) (lf 1695823)) (lf 1080995317913796814)) (node (node (lf 3288457229) (lf 102265520603166) (lf 3288457229) (lf 3288457229)) (node (lf 4362543159) (lf 8855301946572114755638) (lf 4362543159) (lf 4362543159)) (node (lf 1777863) (lf 1062963870799069198) (lf 1777863) (lf 1777863)) (lf 8121147495)) (node (node (lf 12684894357) (lf 918836589504331834) (lf 12684894357) (lf 12684894357)) (node (lf 34638576148511) (lf 8265042170506912530496) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 127557308776552) (lf 876647) (lf 876647)) (lf 2040049)) (node (node (lf 1044936279761125512) (lf 100067101294622) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15503794375) (lf 114358739427342) (lf 15503794375) (lf 15503794375)) (node (lf 16712016103) (lf 1062963873080770608) (lf 16712016103) (lf 16712016103)) (lf 3457327))) (node (node (node (lf 73733) (lf 3342697) (lf 73733) (lf 73733)) (node (lf 8929061901273685835922) (lf 1080966176693944378) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071970524325265550) (lf 846764700271607820) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507192074417)) (node (node (lf 5704425491) (lf 136347495456798) (lf 5704425491) (lf 5704425491)) (node (lf 33539064487963) (lf 9150512902146787754038) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120967257) (lf 792724804620124198) (lf 8120967257) (lf 8120967257)) (lf 13872496543863466164312)) (node (node (lf 319523) (lf 1135009371618508858) (lf 319523) (lf 319523)) (node (lf 1441187618913452080) (lf 8855392024062220468288) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 8781451909986754379812) (lf 1925283) (lf 1925283)) (lf 3227907)) (node (node (lf 97318390292645) (lf 954863182198259742) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 950363986388828202) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 8707718987882426777656) (lf 15906726091) (lf 15906726091)) (lf 3195197))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 90119) (lf 90119)) (node (lf 130303739125925) (lf 864793387331960862) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 1071972721200316458) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 9003074058645175894072) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 12685041829) (lf 927847087897952320) (lf 12685041829) (lf 12685041829)) (node (lf 132505178595529) (lf 936839991353720844) (lf 132505178595529) (lf 132505178595529)) (lf 132507057856721)) (node (node (lf 1220741) (lf 100067101401142) (lf 1220741) (lf 1220741)) (node (lf 94905178124558541550600218) (lf 8855446061760190873654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272277) (lf 792727003643379754) (lf 15101272277) (lf 15101272277)) (lf 16712114409)) (node (node (lf 1400995) (lf 927848738507571264) (lf 1400995) (lf 1400995)) (node (lf 12953575601) (lf 9298167925027583557696) (lf 12953575601) (lf 12953575601)) (node (lf 7315726437) (lf 8781496945983028166692) (lf 7315726437) (lf 7315726437)) (lf 3318163))) (node (node (node (lf 1335435) (lf 3490121) (lf 1335435) (lf 1335435)) (node (lf 4228259883) (lf 1135012667535654942) (lf 4228259883) (lf 4228259883)) (node (lf 15772262603) (lf 720654014831771656) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 9003074060844199149628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167489035) (lf 3309941) (lf 5167489035) (lf 5167489035)) (node (lf 1098981675520901268) (lf 954876382243618894) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1728707) (lf 828750301896310798) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138)) (node (node (lf 3825393685) (lf 131952938975299) (lf 3825393685) (lf 3825393685)) (node (lf 1548349) (lf 8265042167208377647162) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 1098975076840013872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2056427)) (node (node (lf 10847144912192639614982) (lf 1135017070347386952) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663171) (lf 8265096220299510841420) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 8707664936990316838954) (lf 15369543845) (lf 15369543845)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 7449600039) (lf 1135020364117164062) (lf 7449600039) (lf 7449600039)) (node (lf 112713566560397) (lf 114359947821064) (lf 112713566560397) (lf 112713566560397)) (lf 62129856929871)) (node (node (lf 5301854223) (lf 3473789) (lf 5301854223) (lf 5301854223)) (node (lf 105015642841239) (lf 7600896327959819272246) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 7010555459613533536270) (lf 729159) (lf 729159)) (lf 139104933028053)) (node (node (lf 1269907) (lf 1080971125167358006) (lf 1269907) (lf 1269907)) (node (lf 1548461) (lf 9150539925943575281722) (lf 1548461) (lf 1548461)) (node (lf 778271) (lf 1071960076145508412) (lf 778271) (lf 778271)) (lf 2056383)) (node (node (lf 11879620745) (lf 1117009268907638868) (lf 11879620745) (lf 11879620745)) (node (lf 7822338331541218279556) (lf 9298276022413756923988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 8707691961886615994416) (lf 16577781927) (lf 16577781927)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 11289668611578869858322) (lf 954863188104085558) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967755) (lf 936856483759947784) (lf 131405666967755) (lf 131405666967755)) (lf 62129722695729)) (node (node (lf 149536802717708) (lf 107215269134366) (lf 149536802717708) (lf 149536802717708)) (node (lf 12953526455) (lf 8265042165009354391606) (lf 12953526455) (lf 12953526455)) (node (lf 1728663) (lf 1062937482922655764) (lf 1728663) (lf 1728663)) (lf 16712130743)) (node (node (lf 103364831690892) (lf 954865386523361338) (lf 103364831690892) (lf 103364831690892)) (node (lf 12953575607) (lf 7822338327135587500096) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1071984265401319528) (lf 1892581) (lf 1892581)) (lf 1843393)) (node (node (lf 7181131819) (lf 113261241024542) (lf 7181131819) (lf 7181131819)) (node (lf 40136939708425) (lf 116011228725310) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145161) (lf 8707709977384637136946) (lf 16175145161) (lf 16175145161)) (lf 3277107)))) (node (node (node (node (lf 548875) (lf 3522881) (lf 548875) (lf 548875)) (node (lf 130304007577765) (lf 954865381221548062) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262142083443769540) (lf 1062965522885083192) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727060930667) (lf 8707718990081450033212) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033287691) (lf 3375473) (lf 5033287691) (lf 5033287691)) (node (lf 16443138197) (lf 1116998272247857216) (lf 16443138197) (lf 16443138197)) (node (lf 132506252353741) (lf 8707709956493916209164) (lf 132506252353741) (lf 132506252353741)) (lf 16175145169)) (node (node (lf 1237015) (lf 107214867365946) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 9298239977124063477814) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711950553) (lf 855777398426681386) (lf 16711950553) (lf 16711950553)) (lf 16712016057)) (node (node (lf 160535408844834) (lf 1008911876090257472) (lf 160535408844834) (lf 160535408844834)) (node (lf 12953559217) (lf 8855355999663247949896) (lf 12953559217) (lf 12953559217)) (node (lf 7315693637) (lf 1062963872275464228) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653839) (lf 1008916274136809502) (lf 3288653839) (lf 3288653839)) (node (lf 8634004080183119200394) (lf 936826796945555464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091597) (lf 1062963874020294718) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472331) (lf 3408249) (lf 13758472331) (lf 13758472331)) (node (lf 34638441930803) (lf 1080980470345105492) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327672045637) (lf 1044923084010487822) (lf 64327672045637) (lf 64327672045637)) (lf 68727329415253)) (node (node (lf 5973155849) (lf 136352529481848) (lf 5973155849) (lf 5973155849)) (node (lf 173731159187514) (lf 7600977394952135344186) (lf 173731159187514) (lf 173731159187514)) (node (lf 2056395) (lf 846777895753318456) (lf 2056395) (lf 2056395)) (lf 2072701)) (node (node (lf 1035927981061849222) (lf 1080976073842098252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 8855446073854818779212) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 8560136020396645777450) (lf 7047274567) (lf 7047274567)) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567661961230) (lf 1135023662652096542) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130306155323533) (lf 1098966279136378888) (lf 130306155323533) (lf 130306155323533)) (lf 13503521126143666995278)) (node (node (lf 9597698182) (lf 107215269134371) (lf 9597698182) (lf 9597698182)) (node (lf 105015642742935) (lf 9150422830154240180278) (lf 105015642742935) (lf 105015642742935)) (node (lf 974931) (lf 936849887092736014) (lf 974931) (lf 974931)) (lf 139104664461525)) (node (node (lf 12550627467) (lf 864793387331960867) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244535) (lf 9298167921729048674362) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348696) (lf 1044939577892864062) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 16846282943)) (node (node (lf 12416589961) (lf 1117015863829921888) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 62129454243913) (lf 8707709976285125509168) (lf 62129454243913) (lf 62129454243913)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 12550856883) (lf 1135007173199233078) (lf 12550856883) (lf 12550856883)) (node (lf 113813078204559) (lf 1098992667415445512) (lf 113813078204559) (lf 113813078204559)) (lf 1657386792662138928)) (node (node (lf 3422724115) (lf 116561319460894) (lf 3422724115) (lf 3422724115)) (node (lf 16711622839) (lf 7822338321638029361206) (lf 16711622839) (lf 16711622839)) (node (lf 1108004269683425430) (lf 936853186030321684) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2023607)) (node (node (lf 10551960982613777399830) (lf 1080966176089964602) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356260921) (lf 9298077853035035983936) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876131) (lf 1099009161700474990) (lf 1876131) (lf 1876131)) (lf 16711950529)) (node (node (lf 129204227498123) (lf 136350985551902) (lf 129204227498123) (lf 129204227498123)) (node (lf 12101460469257547055112) (lf 129756533358700) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449976939) (lf 8781532982476628590642) (lf 7449976939) (lf 7449976939)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 1135009369000722462) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769480) (lf 129756533751916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930637) (lf 9002893916859104002108) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 12416491669) (lf 1080973873275338824) (lf 12416491669) (lf 12416491669)) (node (lf 1080978823360118984) (lf 1062963870664851468) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1990771)) (node (node (lf 450583) (lf 107215270019136) (lf 450583) (lf 450583)) (node (lf 105015911211163) (lf 7600923351756606799930) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 828759099197292592) (lf 1007709) (lf 1007709)) (lf 8389615723)) (node (node (lf 1417381) (lf 1116999922857476160) (lf 1417381) (lf 1417381)) (node (lf 12953460897) (lf 9150512912042392404040) (lf 12953460897) (lf 12953460897)) (node (lf 6778560549) (lf 9002776811174164250662) (lf 6778560549) (lf 6778560549)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3539277) (lf 2483101701) (lf 2483101701)) (node (lf 7449485327) (lf 927853678659469342) (lf 7449485327) (lf 7449485327)) (node (lf 51132458639373) (lf 747685508200841224) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307497500845) (lf 8781713133058793504830) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 1117015864433901664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 6125057700878335901710) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329300565)) (node (node (lf 10330573028832359645192) (lf 837769597188259894) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953559227) (lf 9150503897146556252218) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 1062950677867495480) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675216444)) (node (node (lf 15637733541) (lf 954876383787122766) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115943859833552900) (lf 9298276018015710412876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 8707718980185845383210) (lf 7986798631) (lf 7986798631)) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 7583834161) (lf 1117024657037197342) (lf 7583834161) (lf 7583834161)) (node (lf 1062963875027697804) (lf 936842190108573704) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16175194319)) (node (node (lf 13825597574) (lf 13087637534) (lf 13825597574) (lf 13825597574)) (node (lf 9076626847213796245654) (lf 7600923349557583544374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974871) (lf 9002866869972572291086) (lf 974871) (lf 974871)) (lf 9298276040563618513108)) (node (node (lf 10403094669) (lf 900822190994817082) (lf 10403094669) (lf 10403094669)) (node (lf 35738356211743) (lf 7527172407557188288576) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101206689) (lf 114362363936836) (lf 15101206689) (lf 15101206689)) (lf 2072817)) (node (node (lf 828759099600830600) (lf 1117024662070427760) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5302181895) (lf 950352989259120652) (lf 5302181895) (lf 5302181895)) (node (lf 13282160193960349040712) (lf 9002866888664269963312) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308986035) (lf 927843789363068986) (lf 16308986035) (lf 16308986035)) (node (lf 936862535504150670) (lf 936826797213990924) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507192107217)) (node (node (lf 12013756563) (lf 131954482479134) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399027) (lf 9298077847537477845046) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 855774099891798052) (lf 8120901717) (lf 8120901717)) (lf 66528440393785)) (node (node (lf 15101075617) (lf 1116994973108994106) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047702584) (lf 9150512907644345892928) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 8781415881189735350308) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 1053936882281627786) (lf 900819985864507422) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455614661) (lf 950357389318963242) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176133265261412394) (lf 8781496956978144444472) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488486540) (lf 954868679756480542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181279307) (lf 1099008065611399276) (lf 7181279307) (lf 7181279307)) (node (lf 13429734148749317144652) (lf 1098992670905106492) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476885643) (lf 3178869) (lf 11476885643) (lf 11476885643)) (node (lf 16443220133) (lf 954875282731991116) (lf 16443220133) (lf 16443220133)) (node (lf 1728595) (lf 747685508603494414) (lf 1728595) (lf 1728595)) (lf 16846332147)) (node (node (lf 12282159251) (lf 123156846370912) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 9150449853951027707962) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 679963) (lf 114361021759536) (lf 679963) (lf 679963)) (lf 16980599027)) (node (node (lf 11611185285) (lf 954873085252239432) (lf 11611185285) (lf 11611185285)) (node (lf 581699) (lf 9298167929425630068808) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 936853187238281254) (lf 16443613413) (lf 16443613413)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 4228210703) (lf 1117004865827602462) (lf 4228210703) (lf 4228210703)) (node (lf 12249124496039062568972) (lf 828750301493657608) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8855504637150434525356) (lf 1071984268622545000) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080497675) (lf 3375485) (lf 2080497675) (lf 2080497675)) (node (lf 101717107957927) (lf 1135043457082949752) (lf 101717107957927) (lf 101717107957927)) (node (lf 972894631594852500) (lf 936838891976294414) (lf 972894631594852500) (lf 972894631594852500)) (lf 13724936103172250566740)) (node (node (lf 2080595987) (lf 918841538581725238) (lf 2080595987) (lf 2080595987)) (node (lf 16980091067) (lf 9150512904345811009594) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 882808891795603516) (lf 8389369941) (lf 8389369941)) (lf 16980549869)) (node (node (lf 12416508041) (lf 1135020368882270286) (lf 12416508041) (lf 12416508041)) (node (lf 125908377215173) (lf 8855446078252865290324) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 1062963872678117418) (lf 15638257863) (lf 15638257863)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 16174686381) (lf 864791195556511798) (lf 16174686381) (lf 16174686381)) (node (lf 12322920488879339946054) (lf 936852085713371144) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1974385)) (node (node (lf 3288457225) (lf 107214866432030) (lf 3288457225) (lf 3288457225)) (node (lf 66524816023607) (lf 9150449851752004452406) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023641) (lf 1071971070053826574) (lf 2023641) (lf 2023641)) (lf 8121147447)) (node (node (lf 12684894349) (lf 918841538850160698) (lf 12684894349) (lf 12684894349)) (node (lf 4228341791) (lf 8855337980866691924032) (lf 4228341791) (lf 4228341791)) (node (lf 942183) (lf 129756332032108) (lf 942183) (lf 942183)) (lf 2040033)) (node (node (lf 1044936280432230536) (lf 102266124582942) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13490512007) (lf 116012436537358) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 1071971072335527984) (lf 15638257865) (lf 15638257865)) (lf 3522863))) (node (node (node (lf 598025) (lf 3359083) (lf 598025) (lf 598025)) (node (lf 12685090995) (lf 1116994973712973882) (lf 12685090995) (lf 12685090995)) (node (lf 114912858317001) (lf 855771899526365196) (lf 114912858317001) (lf 114912858317001)) (lf 16175194321)) (node (node (lf 5704425477) (lf 136352529055774) (lf 5704425477) (lf 5704425477)) (node (lf 67624059232307) (lf 9298086854736732602422) (lf 67624059232307) (lf 67624059232307)) (node (lf 794713) (lf 855775199403425830) (lf 794713) (lf 794713)) (lf 13872496543863466164280)) (node (node (lf 352291) (lf 1135014320964337722) (lf 352291) (lf 352291)) (node (lf 106115691421873) (lf 9150539929242110165056) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990851) (lf 6936804524210208047140) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 103915728511147) (lf 1008906378532012062) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311039013061) (lf 950367284923760682) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726059) (lf 9002866893062316474424) (lf 15906726059) (lf 15906726059)) (lf 3244349))))) (node (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 130303739125901) (lf 900822184887795742) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 1098994318964588586) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 9003083065844430651448) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 16443220147) (lf 954868685662224448) (lf 16443220147) (lf 16443220147)) (node (lf 132506252353743) (lf 936842190377009164) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856689)) (node (node (lf 14295408773) (lf 107214598930486) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124557991190806554) (lf 9150593966940080570422) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368585) (lf 801734202898137130) (lf 14564368585) (lf 14564368585)) (lf 16712114393)) (node (node (lf 1466531) (lf 954870336271843392) (lf 1466531) (lf 1466531)) (node (lf 12953575585) (lf 9150666030031676768320) (lf 12953575585) (lf 12953575585)) (node (lf 7852597349) (lf 936853187104063524) (lf 7852597349) (lf 7852597349)) (lf 3326211))) (node (node (node (lf 1597579) (lf 3244363) (lf 1597579) (lf 1597579)) (node (lf 3288686607) (lf 918844280247222302) (lf 3288686607) (lf 3288686607)) (node (lf 13758980235) (lf 6051171642093026263048) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 936856487383826494) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167489029) (lf 3342709) (lf 5167489029) (lf 5167489029)) (node (lf 1098981675118133396) (lf 1008919577772163150) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1990867) (lf 846764700405825550) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 3825393673) (lf 136350985551907) (lf 3825393673) (lf 3825393673)) (node (lf 68723839311931) (lf 8855337977568157040698) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728715) (lf 846774597218435122) (lf 1728715) (lf 1728715)) (lf 2056379)) (node (node (lf 12282290311) (lf 954875284275494988) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 8855392030659290234956) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 936849888971784234) (lf 1892455) (lf 1892455)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 7449403407) (lf 1008922871206674462) (lf 7449403407) (lf 7449403407)) (node (lf 130305886871693) (lf 1044923083607834632) (lf 130305886871693) (lf 130305886871693)) (lf 7584211051)) (node (node (lf 647183) (lf 3506557) (lf 647183) (lf 647183)) (node (lf 135802505322675) (lf 7822257256844736544822) (lf 135802505322675) (lf 135802505322675)) (node (lf 974937) (lf 936845489046159374) (lf 974937) (lf 974937)) (lf 16980582645)) (node (node (lf 1269899) (lf 1135007169977434147) (lf 1269899) (lf 1269899)) (node (lf 2072765) (lf 9298113878533520130106) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 1098981673909780540) (lf 1843297) (lf 1843297)) (lf 2023663)) (node (node (lf 15637815461) (lf 1135023667417153620) (lf 15637815461) (lf 15637815461)) (node (lf 8412634141899923931268) (lf 9150666047623862812768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 9002839867066505691184) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 11289920815357227327522) (lf 1008906383632629814) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405666967751) (lf 1044949471886901256) (lf 131405666967751) (lf 131405666967751)) (lf 1657386792662171752)) (node (node (lf 149536802717704) (lf 109964249595934) (lf 149536802717704) (lf 149536802717704)) (node (lf 1515703) (lf 8855337975369133785142) (lf 1515703) (lf 1515703)) (node (lf 2023623) (lf 936845489448812564) (lf 2023623) (lf 2023623)) (lf 2023667)) (node (node (lf 103364428988556) (lf 954870335869190202) (lf 103364428988556) (lf 103364428988556)) (node (lf 12819325111) (lf 8265060184905422045248) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 1099005863165591656) (lf 1925349) (lf 1925349)) (lf 16980582641)) (node (node (lf 10994736881380117200906) (lf 116559775957022) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259986953) (lf 107762877620292) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016073) (lf 936853188043587634) (lf 16712016073) (lf 16712016073)) (lf 3309875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 1008908577555300382) (lf 103915728511117) (lf 103915728511117)) (node (lf 7969930299079227113608) (lf 116012436914236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722712141) (lf 936856487249608764) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 12685090981) (lf 1135012670757371968) (lf 12685090981) (lf 12685090981)) (node (lf 132506252353737) (lf 936853185493450764) (lf 132506252353737) (lf 132506252353737)) (lf 16175145137)) (node (node (lf 188435) (lf 105564659515427) (lf 188435) (lf 188435)) (node (lf 105015911276715) (lf 9298276005921082507318) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 114360619106346) (lf 16711885001) (lf 16711885001)) (lf 16711884985)) (node (node (lf 1315106069256880132) (lf 1008913531800387648) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12953559201) (lf 7822347338732888768584) (lf 12953559201) (lf 12953559201)) (node (lf 7315693605) (lf 1071971071530221604) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3440973) (lf 1089541) (lf 1089541)) (node (lf 7449485351) (lf 1080973869248479262) (lf 7449485351) (lf 7449485351)) (node (lf 1679437) (lf 9002650693891923230728) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 1071971073275052094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 1117009267364134996) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1062937482520002574) (lf 64327135043605) (lf 64327135043605)) (lf 68727597867109)) (node (node (lf 1261038683465875464) (lf 138550008840227) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 173731159212093) (lf 7822338323837052616762) (lf 173731159212093) (lf 173731159212093)) (node (lf 1663131) (lf 855785095008075832) (lf 1663131) (lf 1663131)) (lf 68727329366077)) (node (node (lf 11879637157) (lf 1117004870861127756) (lf 11879637157) (lf 11879637157)) (node (lf 46734412128261) (lf 9150593979034708475980) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 8707709972986590625834) (lf 7047274535) (lf 7047274535)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567661928462) (lf 1080987063388209182) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130305886822541) (lf 936838891573641224) (lf 130305886822541) (lf 130305886822541)) (lf 16175194347)) (node (node (lf 113259295359110) (lf 11543011358) (lf 113259295359110) (lf 113259295359110)) (node (lf 7010591510958326464662) (lf 9297996782744185028662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679959) (lf 936852086116024334) (lf 679959) (lf 679959)) (lf 16980549861)) (node (node (lf 10805797013) (lf 864793393975787578) (lf 10805797013) (lf 10805797013)) (node (lf 4362592315) (lf 9150666026733141884986) (lf 4362592315) (lf 4362592315)) (node (lf 193520556818520) (lf 1062953976402378814) (lf 193520556818520) (lf 193520556818520)) (lf 16577847487)) (node (node (lf 15637881009) (lf 1117015865977405536) (lf 15637881009) (lf 15637881009)) (node (lf 5302198343) (lf 116009886015530) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642341) (lf 8560145030894435418160) (lf 66528037642341) (lf 66528037642341)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3260771) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 864793394579767354) (lf 12282388627) (lf 12282388627)) (node (lf 131405532717199) (lf 9003056017858387312648) (lf 131405532717199) (lf 131405532717199)) (lf 1657386792527921200)) (node (node (lf 10134659219) (lf 123156241842206) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 8265060179407863906358) (lf 1581241) (lf 1581241)) (node (lf 1777753) (lf 1062963871201722388) (lf 1777753) (lf 1777753)) (lf 16577781943)) (node (node (lf 10551960982613777399822) (lf 1080966172667043898) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356260913) (lf 7822347334334842257472) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 6272640672762163413028) (lf 1925351) (lf 1925351)) (lf 16175079617)) (node (node (lf 129205167022219) (lf 138550008840222) (lf 129205167022219) (lf 129205167022219)) (node (lf 12101532526851584983048) (lf 950352990869733412) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7315742795) (lf 7231970454783723536440) (lf 7315742795) (lf 7315742795)) (lf 3178809)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 900825483422728222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443753096) (lf 129756331606111) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792429645) (lf 1044949475376562236) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 16443187365) (lf 1117002670294368328) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898670284) (lf 1071971069919608844) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7852679219)) (node (node (lf 2080563219) (lf 112161729380387) (lf 2080563219) (lf 2080563219)) (node (lf 138001528610987) (lf 7822284280641524072506) (lf 138001528610987) (lf 138001528610987)) (node (lf 761883) (lf 846773497706807344) (lf 761883) (lf 761883)) (lf 8389615675)) (node (node (lf 15369347237) (lf 1135012670153392192) (lf 15369347237) (lf 15369347237)) (node (lf 7121298999747529801888) (lf 8265096218100487585864) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906709733) (lf 936845490656772134) (lf 15906709733) (lf 15906709733)) (lf 3375377))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 4228210727) (lf 954875276826345502) (lf 4228210727) (lf 4228210727)) (node (lf 59928551661581) (lf 765699906710355976) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1044949475913433156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758734477) (lf 3539321) (lf 13758734477) (lf 13758734477)) (node (lf 93696104703966975552176150) (lf 1135030262943416416) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771141) (lf 6272631653468280750094) (lf 134704738771141) (lf 134704738771141)) (lf 13724936103172250681444)) (node (node (lf 1261056277933637640) (lf 837769590745808950) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12685107373) (lf 9298077849736501100602) (lf 12685107373) (lf 12685107373)) (node (lf 6510321741) (lf 1071957877122252856) (lf 6510321741) (lf 6510321741)) (lf 14020088513050138345532)) (node (node (lf 12416589991) (lf 1008919577168183374) (lf 12416589991) (lf 12416589991)) (node (lf 117111747322053) (lf 9150539936938691559502) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 936856486041649194) (lf 6912794663) (lf 6912794663)) (lf 3359007))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 925745) (lf 1135039055815114782) (lf 925745) (lf 925745)) (node (lf 1062962225558880396) (lf 936845488643506184) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16040943823)) (node (node (lf 113259295359110) (lf 100066497314846) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038938879508502) (lf 936856484162600974) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023543)) (node (node (lf 12684845197) (lf 900827140340645946) (lf 12684845197) (lf 12684845197)) (node (lf 4362592287) (lf 7600959383852160712768) (lf 4362592287) (lf 4362592287)) (node (lf 123709555343520) (lf 1044942876427747396) (lf 123709555343520) (lf 123709555343520)) (lf 2072801)) (node (node (lf 1044936280432230564) (lf 1135039060579942512) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217785703672605851654) (lf 116012436520972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 936856486444302384) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309867))) (node (node (node (lf 1122313) (lf 3260777) (lf 1122313) (lf 1122313)) (node (lf 102816619585683) (lf 954865387127341114) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071971074416656526) (lf 738678309214519308) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 136347495194654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399019) (lf 7822347328837284118582) (lf 34638710399019) (lf 34638710399019)) (node (lf 729173) (lf 114360216453156) (lf 729173) (lf 729173)) (lf 66528440295481)) (node (node (lf 15033958561) (lf 1116994970222878778) (lf 15033958561) (lf 15033958561)) (node (lf 1441187619047702576) (lf 9298086860234290741312) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 936845490522554404) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 8633913990596238000266) (lf 918834384642424862) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 950360687853895722) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 9002857885863061717048) (lf 16040960235) (lf 16040960235)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 8707709974640019669132) (lf 1008911876090232862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181295691) (lf 5239505895649074839560) (lf 7181295691) (lf 7181295691)) (node (lf 13429788191944845590604) (lf 8707908141265799938108) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624500363) (lf 3195253) (lf 13624500363) (lf 13624500363)) (node (lf 16443023509) (lf 1008918478260535372) (lf 16443023509) (lf 16443023509)) (node (lf 696403) (lf 765699907113009166) (lf 696403) (lf 696403)) (lf 16443662515)) (node (node (lf 12282159239) (lf 123156845822019) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 9298023806540972556346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007691) (lf 1044931881311469616) (lf 1007691) (lf 1007691)) (lf 16980599019)) (node (node (lf 15369347237) (lf 1008916280780783688) (lf 15369347237) (lf 15369347237)) (node (lf 614467) (lf 9150666034429723279432) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 8707745999584586399782) (lf 15906676933) (lf 15906676933)) (lf 3490065))) (node (node (node (lf 4630683653) (lf 3490127) (lf 4630683653) (lf 4630683653)) (node (lf 7449600043) (lf 1135019264605519902) (lf 7449600043) (lf 7449600043)) (node (lf 12249124504285601153036) (lf 846764700003172360) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368015970476) (lf 1071986467645800556) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 122891) (lf 3391869) (lf 122891) (lf 122891)) (node (lf 105015777091735) (lf 7084387493895012302902) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098997070630109332) (lf 936839991487938574) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16712114419)) (node (node (lf 2080595979) (lf 954870335600754742) (lf 2080595979) (lf 2080595979)) (node (lf 12953559213) (lf 9298086856935755857978) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 114361827065916) (lf 8389369933) (lf 8389369933)) (lf 1139548161054703804)) (node (node (lf 15637880999) (lf 1008922875703066708) (lf 15637880999) (lf 15637880999)) (node (lf 117111478853765) (lf 9150593983432754987092) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1098992669697146922) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607917) (lf 900819992575541302) (lf 132504104607917) (lf 132504104607917)) (node (lf 12322848423038629232654) (lf 8707709954294892953608) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 62129856946281)) (node (node (lf 3288440841) (lf 105557411520542) (lf 3288440841) (lf 3288440841)) (node (lf 8120639543) (lf 9298023804341949300790) (lf 8120639543) (lf 8120639543)) (node (lf 1777815) (lf 1098992667818098702) (lf 1777815) (lf 1777815)) (lf 16712130803)) (node (node (lf 12684796045) (lf 927843783054671907) (lf 12684796045) (lf 12684796045)) (node (lf 4228309023) (lf 9150485886046581620800) (lf 4228309023) (lf 4228309023)) (node (lf 942187) (lf 130855843659886) (lf 942187) (lf 942187)) (lf 2040001)) (node (node (lf 1044936280432214152) (lf 105564659515422) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503843527) (lf 950352989795991572) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 1098992670099800112) (lf 16712016101) (lf 16712016101)) (lf 3162419))) (node (node (node (lf 13490004103) (lf 3195245) (lf 13490004103) (lf 13490004103)) (node (lf 12416606373) (lf 1135009372222488634) (lf 12416606373) (lf 12416606373)) (node (lf 123709085573325) (lf 114359947853836) (lf 123709085573325) (lf 123709085573325)) (lf 16175194289)) (node (node (lf 1243039678052057092) (lf 138549404860446) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 67624059232299) (lf 8265096208204882935862) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 114360350670886) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466033208)) (node (node (lf 417827) (lf 900825489529700416) (lf 417827) (lf 417827)) (node (lf 106115691421857) (lf 9298113881832055013440) (lf 106115691421857) (lf 106115691421857)) (node (lf 1990819) (lf 8707691955289546227748) (lf 1990819) (lf 1990819)) (lf 3260675)) (node (node (lf 97318390292621) (lf 1080963973643681822) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 116012436766762) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 1062963873617641528) (lf 16846282987) (lf 16846282987)) (lf 3277117))))) (node (node (node (node (node (lf 548871) (lf 3473729) (lf 548871) (lf 548871)) (node (lf 103915728511141) (lf 918836583665713182) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013001) (lf 116012436815920) (lf 119311039013001) (lf 119311039013001)) (node (lf 9224444023324234301610) (lf 936853188714676284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3211631) (lf 2885787659) (lf 2885787659)) (node (lf 12013838485) (lf 1008911881190768704) (lf 12013838485) (lf 12013838485)) (node (lf 123709085556937) (lf 936845488911941644) (lf 123709085556937) (lf 123709085556937)) (lf 16175177937)) (node (node (lf 1745045) (lf 102266124582947) (lf 1745045) (lf 1745045)) (node (lf 105016045559987) (lf 9298167919530025418806) (lf 105016045559987) (lf 105016045559987)) (node (lf 16711885013) (lf 828755800662409258) (lf 16711885013) (lf 16711885013)) (lf 16712114361)) (node (node (lf 1351717) (lf 1008911876090232867) (lf 1351717) (lf 1351717)) (node (lf 12953559225) (lf 9298239982621621616704) (lf 12953559225) (lf 12953559225)) (node (lf 7047258149) (lf 936856485638996004) (lf 7047258149) (lf 7047258149)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (node (lf 7449485355) (lf 927851479636181022) (lf 7449485355) (lf 7449485355)) (node (lf 15772278987) (lf 6272532570977943535624) (lf 15772278987) (lf 15772278987)) (node (lf 130307900154029) (lf 8707746012778725933118) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1207006482449645572) (lf 3252619) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1098981675520786580) (lf 1117005968829251662) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1728659) (lf 855771899660582926) (lf 1728659) (lf 1728659)) (lf 68727597867123)) (node (node (lf 3825377289) (lf 136350985904248) (lf 3825377289) (lf 3825377289)) (node (lf 173727132655674) (lf 9150485882748046737466) (lf 173727132655674) (lf 173727132655674)) (node (lf 2056403) (lf 855781796473192498) (lf 2056403) (lf 2056403)) (lf 16846315707)) (node (node (lf 15503646887) (lf 1008918477656555596) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 9150539935839179931724) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 8707691958588081111082) (lf 7449944167) (lf 7449944167)) (lf 3293461))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 7449600015) (lf 1080980466318344222) (lf 7449600015) (lf 7449600015)) (node (lf 130306155323589) (lf 1062937482117349384) (lf 130306155323589) (lf 130306155323589)) (lf 7584211047)) (node (node (lf 2080497675) (lf 3539325) (lf 2080497675) (lf 2080497675)) (node (lf 100617327796375) (lf 8264979114614571089974) (lf 100617327796375) (lf 100617327796375)) (node (lf 729111) (lf 8560081961807954444302) (lf 729111) (lf 729111)) (lf 16712114405)) (node (node (lf 1532059) (lf 1135007169977540662) (lf 1532059) (lf 1532059)) (node (lf 16980091053) (lf 8855446063959214129210) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 882809991307231294) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2023615)) (node (node (lf 15637880997) (lf 1080987066810892384) (lf 15637880997) (lf 15637880997)) (node (lf 8412670170696942895236) (lf 9298240000213807661152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 7010609521500759752752) (lf 1908841) (lf 1908841)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 11289920813158002606098) (lf 1080963977670688822) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858267791) (lf 1062963870396416008) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488510992432)) (node (node (lf 149536802701320) (lf 112163272884254) (lf 149536802701320) (lf 149536802701320)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 1630359) (lf 8707691946493453205524) (lf 1630359) (lf 1630359)) (lf 16577880247)) (node (node (lf 103364831641740) (lf 1008913531397734458) (lf 103364831641740) (lf 103364831641740)) (node (lf 105565935583414) (lf 8855355995265201438784) (lf 105565935583414) (lf 105565935583414)) (node (lf 1990885) (lf 1071986464424575084) (lf 1990885) (lf 1990885)) (lf 16980582625)) (node (node (lf 102815948431499) (lf 123156845821982) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259970569) (lf 116011631378500) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579048063176) (lf 8560145031993947045938) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326259)))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 130304812916909) (lf 1080966172666970142) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560226109437932765320) (lf 1062965523153518652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478797) (lf 8707746011679214305340) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 12685090965) (lf 954873083708735560) (lf 12685090965) (lf 12685090965)) (node (lf 8855446076609906966728) (lf 936856484028383244) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16174948529)) (node (node (lf 253975) (lf 105564660326464) (lf 253975) (lf 253975)) (node (lf 105015911276699) (lf 7379562422871689527354) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454554312) (lf 1062942981286101034) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 9187586568371679461560)) (node (node (lf 1315106069256880132) (lf 1080969474624847936) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115288670369) (lf 8265069196502723313736) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564549) (lf 1098992669294493732) (lf 7852564549) (lf 7852564549)) (lf 3178765))) (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 4228259855) (lf 1117002666804314142) (lf 4228259855) (lf 4228259855)) (node (lf 59928551710789) (lf 936830095480487944) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 8707908142365311565886) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11610988677) (lf 3449251) (lf 11610988677) (lf 11610988677)) (node (lf 34638441930791) (lf 1135023665873649748) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 1071944681774759950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727597867093)) (node (node (lf 1261056275651919880) (lf 138550008840259) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953559227) (lf 8265060181606887161914) (lf 12953559227) (lf 12953559227)) (node (lf 2056347) (lf 114361558630456) (lf 2056347) (lf 2056347)) (lf 14020088513050675347548)) (node (node (lf 12416508069) (lf 1135019269370642508) (lf 12416508069) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 9298167931624653324364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 936853187506716714) (lf 7449927751) (lf 7449927751)) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 1117015860944044062) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697860) (lf 7231871349203642138632) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16175194343)) (node (node (lf 113259295359110) (lf 11544059934) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974919) (lf 8707709957593427836942) (lf 974919) (lf 974919)) (lf 16980549845)) (node (node (lf 10805797005) (lf 864793387533336634) (lf 10805797005) (lf 10805797005)) (node (lf 35738356244511) (lf 9298239979323086733370) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272273) (lf 1071961175657136190) (lf 15101272273) (lf 15101272273)) (lf 137455464202430)) (node (node (lf 15637815433) (lf 1135030262339436640) (lf 15637815433) (lf 15637815433)) (node (lf 4899528711) (lf 950352988990685192) (lf 4899528711) (lf 4899528711)) (node (lf 66528037642313) (lf 8707718983484380266544) (lf 66528037642313) (lf 66528037642313)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 900822191598796858) (lf 16308953267) (lf 16308953267)) (node (lf 131405532684431) (lf 720654015100207116) (lf 131405532684431) (lf 131405532684431)) (lf 132507192107241)) (node (node (lf 12013707411) (lf 123158389325854) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 8855355989767643299894) (lf 2039993) (lf 2039993)) (node (lf 6510288981) (lf 792723705108496420) (lf 6510288981) (lf 6510288981)) (lf 2039929)) (node (node (lf 10551960982613777367054) (lf 1080971125435793466) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 8265069192104676802624) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 6936741473815424745508) (lf 1990887) (lf 1990887)) (lf 1135043461647171776)) (node (node (lf 837764100167843978) (lf 837769590141796382) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12101532535098123534344) (lf 950352991003951142) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742763) (lf 936852088934596664) (lf 7315742763) (lf 7315742763)) (lf 3211577)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486564) (lf 918839882200645662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 134154378182751) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 1062963873886076988) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3539313) (lf 11476787339) (lf 11476787339)) (node (lf 16443187349) (lf 1135017068803883080) (lf 16443187349) (lf 16443187349)) (node (lf 1080987069898670280) (lf 936830095883141134) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 111830139851395719213236274)) (node (node (lf 2080563207) (lf 112161730093132) (lf 2080563207) (lf 2080563207)) (node (lf 138001260109995) (lf 8265006138411358617658) (lf 138001260109995) (lf 138001260109995)) (node (lf 778315) (lf 855780696961564720) (lf 778315) (lf 778315)) (lf 8255266875)) (node (node (lf 1351813) (lf 1135014321366990912) (lf 1351813) (lf 1351813)) (node (lf 1597507) (lf 8855392028460266979400) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 936852087726637094) (lf 16443580645) (lf 16443580645)) (lf 3408145))) (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 2886000655) (lf 1008918473160097822) (lf 2886000655) (lf 2886000655)) (node (lf 12249124504285601153092) (lf 792721504474628104) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298240007368016167116) (lf 1062963874422947908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 1117024660526923888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 6493992582353198022670) (lf 134704470204565) (lf 134704470204565)) (lf 13724918087124272316500)) (node (node (lf 1261056277933621256) (lf 878304194132918326) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1548475) (lf 7822347331036307374138) (lf 1548475) (lf 1548475)) (node (lf 8389402717) (lf 1098979474886524984) (lf 8389402717) (lf 8389402717)) (lf 14020088509751603462204)) (node (node (lf 11879637129) (lf 1008919579315667022) (lf 11879637129) (lf 11879637129)) (node (lf 125907840344261) (lf 9298113889528636407886) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040927463) (lf 8781532978078582079530) (lf 16040927463) (lf 16040927463)) (lf 3408159))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 7583834161) (lf 1135043453861691422) (lf 7583834161) (lf 7583834161)) (node (lf 1062963875027648652) (lf 936846588155150344) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16040911055)) (node (node (lf 1006739465) (lf 107214597963806) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 8265006136212335362102) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 1044949472289554446) (lf 1777875) (lf 1777875)) (lf 8121147507)) (node (node (lf 10805747853) (lf 918836583665713187) (lf 10805747853) (lf 10805747853)) (node (lf 4228341815) (lf 7822320312737077985344) (lf 4228341815) (lf 4228341815)) (node (lf 843877) (lf 1062957274937262148) (lf 843877) (lf 843877)) (lf 2072769)) (node (node (lf 1044931881714614408) (lf 1135043458626453624) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893181639) (lf 950352989393338382) (lf 13893181639) (lf 13893181639)) (node (lf 16175145191) (lf 1044949474571255856) (lf 16175145191) (lf 16175145191)) (lf 3359023))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 133603213631667) (lf 1008908582655885370) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071971074416623758) (lf 792721504743063564) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507192074449)) (node (node (lf 1220629) (lf 136350381572126) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 8855364996966898057270) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 1098968479770247204) (lf 6510288969) (lf 6510288969)) (lf 66528306077753)) (node (node (lf 303139) (lf 1116999922454822970) (lf 303139) (lf 303139)) (node (lf 1441187619047669808) (lf 8265096213702441074752) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 9002803831672416895012) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 1053944578863022218) (lf 927841584031383582) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 950362886877184042) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 936853188446240824) (lf 16846266603) (lf 16846266603)) (lf 3178813)))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 1080969471201902622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291179273090748661770) (lf 720652915320127496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314358860) (lf 9003056046445689634876) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 7453250302387237781643) (lf 3228021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846777896962130068) (lf 1080976072298594380) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 942163) (lf 792721504877281294) (lf 942163) (lf 942163)) (lf 16577880243)) (node (node (lf 100065692762246) (lf 123158389948512) (lf 100065692762246) (lf 100065692762246)) (node (lf 9224227824150619963546) (lf 7600959380553625829434) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 614427) (lf 1062946279820984368) (lf 614427) (lf 614427)) (lf 16980598971)) (node (node (lf 1368103) (lf 1080973874818842696) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9298239987019668127816) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 936845490925207594) (lf 15906676901) (lf 15906676901)) (lf 3522833))) (node (node (node (lf 4630814725) (lf 3539279) (lf 4630814725) (lf 4630814725)) (node (lf 7449436175) (lf 954876376337989662) (lf 7449436175) (lf 7449436175)) (node (lf 12249124504285601103884) (lf 855771899257929736) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298240007367613317292) (lf 1099008065410072684) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080497671) (lf 3416479) (lf 2080497671) (lf 2080497671)) (node (lf 135802505339063) (lf 7379535399074901999670) (lf 135802505339063) (lf 135802505339063)) (node (lf 9002984002601856041108) (lf 936842190511226894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980549875)) (node (node (lf 3959676955) (lf 1008913531129298998) (lf 3959676955) (lf 3959676955)) (node (lf 1581245) (lf 8265096210403906191418) (lf 1581245) (lf 1581245)) (node (lf 794719) (lf 1044938478381236284) (lf 794719) (lf 794719)) (lf 2056439)) (node (node (lf 15637733513) (lf 1008922877850550356) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289221) (lf 9298167936022699835476) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 7010591507102250238000) (lf 16040911047) (lf 16040911047)) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 131954281685164) (lf 918834391085056054) (lf 131954281685164) (lf 131954281685164)) (node (lf 12322920488879339945998) (lf 7231979435594699227144) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 62129856946225)) (node (node (lf 1225005487863463944) (lf 105564055535646) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 8120705081) (lf 7600959378354602573878) (lf 8120705081) (lf 8120705081)) (node (lf 1728711) (lf 9003056021156922195982) (lf 1728711) (lf 1728711)) (lf 2040055)) (node (node (lf 87971266199692) (lf 927843783054745658) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115691405495) (lf 9298059838636526469184) (lf 106115691405495) (lf 106115691405495)) (node (lf 942147) (lf 134154378543220) (lf 942147) (lf 942147)) (lf 1974497)) (node (node (lf 1400875) (lf 109962706092062) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 116009886548010) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 9003074054247129382960) (lf 15638241481) (lf 15638241481)) (lf 3195187))) (node (node (node (lf 13490004101) (lf 3244397) (lf 13490004101) (lf 13490004101)) (node (lf 12416606357) (lf 900825490133680192) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595533) (lf 1071944681640542220) (lf 132505178595533) (lf 132505178595533)) (lf 132507191877809)) (node (node (lf 1220755) (lf 138551552344094) (lf 1220755) (lf 1220755)) (node (lf 34638576115755) (lf 8855392018564662329398) (lf 34638576115755) (lf 34638576115755)) (node (lf 729161) (lf 1062940782262845478) (lf 729161) (lf 729161)) (lf 13872496543862660726840)) (node (node (lf 1351843) (lf 900827140743299136) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 8855446067257749012544) (lf 106115691389105) (lf 106115691389105)) (node (lf 8929278100447367282850) (lf 936852087592419364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 130304007577771) (lf 1116992771199516702) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 1044951123436044330) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1098992670636671032) (lf 16040943819) (lf 16040943819)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p33760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ec0f94035850631ac01a86b483db03ac13140d5846a157c6294035806a31841418c6b01aa0bcc30b40d5840e00d40f68c53050631ac3ba8c510382316401a8c61055e0a0c63581790b1230bc04b8c2b038a0a2402f8c6518ae105407580d48eef1dfc3f1477582fe0c8c0f78e730512188e0a3831c8abf090c1208e9683db00d4630823518a1035644d8262806b0a0c63586230536316c633803518a617bc62881790b1230bc0e08c590512315c07582ad05ee098c3f0877b0fa6245c0f24035850631ac3118c5102f216246178207038231640bf81ed038a0a246328c5701d60ab406a8083012e02446158c2100be00d420a87cf0eee1dd43ef800d0abe099a06acc2f18ae03ac0bc8bd103e607bc2bb86050c020bc41898c6904c61f7c3bb87cf082a091402b8c2b005603d4273847101a907b6633817f0022012c02981f31842318c22b8601086a07b463446b58536316a311c2070c45185e1448c568507314430b8283038a3192141c2071102315c0e08c59055e31841418c5b0d6a1cb463386238706188a35ac88118ae0a0c0e08c590dee16142c48c2f0b5a1ad42ea83e110ea1aec44f877b0ff61e8c2e84af9873e014c2d183c48f47081c0e08c59055e318457c87a318cd2be632e889d8e9231a243ac4a9095a318c3fcc39f00a6168c1e346b5840e070462c86f70b0a220462b8589185e21cc3bb87f910fa227435d86b5095212b42ae8c63073e014c2d183c9085a0a0c3d1861d18cd1e9e1868e5a8f47316c19683690c471a2412f461798a2220462b8589185e081c0e08c59038a31942c286f70b5a188c25484ad18c60e7c02985a307920f1c21683e10506175462d887310ea1ddc3bf887d0fe23a9c32d86890cfa319c634872d0bd6185a311cc51038a31942d681c118b21bdc2c2888118ae1a942c48c2f02fe2f443d38c63073e014c2d182830f4617442ea865b07c20f1c1e284bd09b2136c28385030c460b843f78777113a1aec3958c4307261dba311c65b18b60e7c6328c590dee1a941b4836b0ede31843a187490e7a31a42e284410c4611c4137864915f11e8e0bc887110e61dcc3bb87cd0f4610540008ea88f4f071463285ad0382316437b858502f21624617803d0f4e196c2e8887110e61dcc3bb87cd0f461054754c00501f91e9e0e28c65040e070462c86f70b0a3a9c3f78777113a1e9c35d4ea798b20b8473fc36904bd1e9e103888118ae1cac3d38c670e5a0a0c62d47a78b3e39fa3c1c7830f4d3a8e45b87d09103081c0e08c59055a05e434a8589185e03ac13387dd0ee621c43f681c518ca161437b85ad05c217441b4865b04bd1626103858918ce167c0d681c5050e0a746288c6518ae31ac2c288810e561a2473fc6390bea17ec73f489b8f9e22e43ef48818d2a05f40e0888118b116260e08c5905320a1c14e8c5b18ae31ac396817d0d2a1624440c1ad038a314463282ad0dee1ad444d87730f9a1f7420a800504cd1e3e00c81f28b1739b40b242078b16318c2d1820b18ce081c62d8209184207e4629819b010e17bc7518c2f0f1e315c1448c6b0b1231ac3968c2f006a021c2f78bd11d4e187405388810f2721643c94ea7873e10b41e283c90f43141425e478f806a0e7c043817b05ee03ac0f287d10ee61e3c3d080a701fa10b425483c89d4717bc0bd8293050e0a7462c8c5718d60bdc2c4872d0d2a07943e887d30ee61dec3fb889b0fc20ca435a82db04c9162e1048c2103f2314c043820b18ce17bc0bd820718b6162c21a80391d4e315c17b81e51d461f42753c03907320a1c1448c2f18d612b405383b31d4b1e44408c8a710213a8e3b98e9a9d33021c0534917847231a433e823518c2021c6108209122b097c1c08c4283db245c11c824518a630ac0f6809703dd07b63008c690bf6319c2f481ed18a23a641218c5518c20c3462b891506ca297a48ac915055a31640e081cd189a31942c6865d0c36062c750c87f1533229c3e241ed8c02181454c81ed1d3f01ac0654a99985611d454c80c913c13a76302809d03e93a6e3c780a69d33314448b824f044208ac1168e97985631a404b8e958c0207ca31fc5030aa918f631e85650c7d3a4e1d38c629d231e54069c8c90f690346068801901a53a3e1a1819b02060a9a746c4d71d170514744c09d0a613a1e34e85970da53a1604c85309d07025c2fd81f68f170ddc3c4c8ad115e2012099c8b111661e243c588210f620fbc26881329d03224c410422198a231541108c529cff314c11c8c689cfb09545444e7b8942140c2754e7988fa1084239440188020fd42754e778c02196273ac30d04f215d40fb4e738c0607ca738c7290e4e15fa20ac5ad0345103e20a84d9081d39be1cf84b70b420f222fec5ff0bfa14c2736c143028a00aa735c85d1cd322fc4214e67917e2172732c4190871398e0bf818103b11cfe275873f0a6120f63c5883c9cc30f5c210847b08e5397e1eb848108e5397638f873c9cb718040fb4e59868e059a72bc1351cab1ed446487a8863707bc0f981470c0618142984319863614bc18c4e538bde18620cac1950bbe0752728c655019d18be2cb85e68c47188c317857e9c9f1894318857e9c9b140416e86fc9c9714fc27785330a95392608c816a9c8f14d421c4e458a7e13ec2a64e438a6a151e29f809389f6151a047c08f012614c2720c1770319) (ReplayFast.packedGroup 6 0x2c2d285590b5a15fc30e8c65086a1664631481581de06145e882791cea1a84745409b813614c230fc185058209e473a856f003206aa196c72d006a31340bb858d006e001c62c81910f8a229c3fd836b0659183601a8c4d0b1a00440288c63086a18742f481f686ff00d462681770b1a00dc0038c5903221f1445387fb05e20c34630822186d60c9a003cec3006a31341108c21006e1834633828118d6164400382f102ee1cb444f42218c1a319c01a8c4d050231ac2c8800705e208840bb837f041a316c396889f006a39cc626437f806a3134739860d18ce00d4626828118d6164400382f102ee06443e288a70ff60dfc629830b1d2e316a1bfc7c5114e21fc3068c67006a31341408c6b0b22001c110861f18c20dfc1838c5b04be1cb432d8e528c1b001c40a81470c193aee00780ca902b1c9400347e190b22052306c00705e2088401a8c4d02ee183410781ff04220c7c6298c21010e3aec3f081e49d7700d4626803702ee1f4c45387c505023aea306c18517a218342fd8e8903e53af635a87c08c1b314c003822104f60c7c1bf860d04bd3aee63585910321183633a8c6904721832739c03b04fe30ba44fc19111071f1445387fb06551a2622285308c3f08d4306c1b518a10aee11a824318a6396c63442b9888614c2079c5ad0ba9001e1408c6b04fe30bc13d8c5b04420614306800701e609e415c82bb18c2314411a8c5303fa105604881ee81e700d462681770b2200ec0c887c711121e940c280e901e603f40108bd1082a187c629441583fa105474e89168c3f12b46318035189a05dc2c8803b03221f1445387fb10fe187c2cc859d18ca319c396832b0f4e0bd43b8461f895a318c2548029002600d462685910792227c2168c670e5a17bc30e4007800e3082005c185006a31340bb81f70042025c13c8c2b0552017c0d1400784fe30bc13d8c5b0c1a00d46268177050231ac2c8803b03221f1c44487a50f8a229c3c887c3117221cc3e088b710d208840c281cd036a0b946328c5104f216b4009802901d203f425484ad18c6001c2b285e907920f1c21683e1014e175400586a90ac1001e2568c63095216b401a8c4d02ee164401d81910f8a229c3c887c3117221cc73980a7085a0f241e1859d07c2319c2ea85d30e5a1aa4003460d806a31340bb828118d6164413f8c2f007606443e288a70f2221fc13d8c5b044206142b385750af61a4c35081cd036a319462886890c1a319c30f872b0c6e18e421681ff0422220a30fc185044209fc617827b18b60a0463585670aea15ec34986a1039a31940da8c510c1a319c01a8c4d02ee164401d81910f8a229c43f86890f8e222445087fb0f221ae430f8c21065639cc053842d0c7607fc62982f518c23ad611c889c9ce7020c0438eb48c3f12b475f460d806a31340bb8591007606443e288a710fe16b43e3888911421f0c45c887317a21cb435c84a9095a318c30f8007184201341e4842d0c3a023c2f78c53082b07f40fa4007806a31340bb803b03221f14453887f0f4e31a42d687fb0f221f0445b88690f9a0cac1968415000e000c2b0860d014d105601a8c4d02ee10541a58e728c3f174c30f83e1085a0f023d3c65d1d791a2601a8c4d0b22196c33e86890f4d220e6108e9918a51e9e6348c670e5a3af2112c399095a0ec2110cc5504421e9c15d8185044a06ac2e08c69044e314c186823118c108960358c2b04f6316c44187c5114e1fec75d822518a51e9e11082bb0f4e3152763c1850ada15d40d5801b04f13b160c28ec48f4f06143d38ec5803200840d5856f04f11e9e0c287a70356006c0358279185615d41128eb48f4f15b42e081f718d2089c629422198aa0614628822b044208b41148c2b18d2318404b87a69d8709ec62d415d807600dc617815d1841220e01a8c4d1d820a04635402d8b3600d4626802d007e00ec01b8c63185e30841cf84b711053b060bb859103153afe631804d113d3af62f586189d770bc41868c611d730db41934eb78f8a229c3fd83269d6b07dc6294eb38cb618da758c50509d53abe01a8e6f18993ab601b8e6f82ee0622452c1770b0e06423c3c0511cdd06be3c388a4806b00d462a81af18a6088c63081af18a600d462a8eab844e22720a4c14b029200aa753c06b035539ce3a48c608ee3227463043098ee200320d7c1af18b200d462a8e7306de31841b88c5b0612064c0bf8eab03dd39ce01a8c551d5639cc6308ea718a206cc0c9803518aa05fc75781ef03e617ec3008c690d222a241af82331d5a30aa757c1b318ca064c01a8c5502fe198c1038c669d5b01ac0f9856d035539ce739803518aa3aae04880971d5539ce01a8c551ce618041188c689ce7064c7394eab985603646104ea98b3e18e20d7c1af18a23a9e01a8c5502fe08ac1168c2b18d2025c300819303e53a5e396832a9ce705fc0f949178c0614c2451c15b1885227e25484ad18c6226e1cf8883889a0f22440c4410a611f7645b87dc8f6704d43c6c78d0f6521d629584528f071ae407e87831145204e21684a9095a1fde1e48c628fc701b427547e18be222723efc39f07911e8e409877f911222823bdcc691856025c72d477586e20c9a3b9c78711051ad645b87cc8c2f18dc2c4c5f70bf214c20d4c57f005606a42bf802b0dda157e08e82d4806b06b401a42838fba1dcc3fb8326840f)) (q (ReplayFast.packedGroup 6 0x1af4363857e9027094c1bb47fd8f6a232442d8e448fef09ac18c47ef8e2a0c9439947d184d60c723e6c64d0c9e15fa3e2c8c910b51ec63da816a8b4b13d424e85a48f57218c3c7c86510111dee1eb84128ee322fc45e46758a860d3c09f816a8c770fc430fc843117e207230ec8af1089183624e84ef0966170e7358e4a8b4b12cc09884b5908622fc3d544458e66152c20ace6711790e2e13582d0865b030c072431190ca1ef2187c07501c90c2e431886511650b263da88c91001063601f818c8447141425d420f876a12ea0c7c2df0a0204d20c4c4291cbd02260488e94805b22cc005c8650f61001e01a800b000e074c016800b000e061401a808918c20b047638ec5031207dc61582c918a506260ae81dc8113002c62a80890446314a06ac26f0afd0226016800b18aa0614118822f0ef500b60038c5900163154178808918c20dbc06a8c530616316c75b802c82bb16f475340d580163154044822318c102260058c55061a3aac629400b806a31340448c21006e0354005817702ba0bc41868c530312021c3e088b70fa207942f785f118ce0c44634415d831e0574629418f81aa002c0c281ef03e2008404b86010c3e30ac634824518a1057606a838302ba19f4634823918a20b041b3415d81aa0e0c0c74089830a002c0ae841518a602244518c5a81130c3c63380d5030a02241968c6904723144160806b041d0cb606a800b062319d448a4089861e319c0ae802d0f8222dc3e880d5001606146158089046e3144160832d047e31a42e086750356196400d807104f211cc2b384450c750c3e06a8185096a002c1878311061e03540058185046e314411f82c118d217040d5800f016d0c3e2f78035189a163401687c5114e21fc06a800b0715057606a800b006a31340bb82f1061a314c01687c10f8a22dc45387d110fe0c3c633858d0bde07940418089185605741c5c42d0c36196c48a431182ba30aa187cbd101aa0c441878689061a314c0058185071612d600c808d185608fc11b8c6918a2170416081aa871705741648c2a82bb3aec05b40d58b4a3184005818502ba0354628415d8716314c0ae826b18c2061425a81ab0b8208f463444b598c201ac11d8c2a87170574630800b000e31640c2830b062e316c1b5826b14b60abc628838b18d21d3c12385c309690e2e2e086010f1e06aa0aecc610016001c62c815d18b60dac2d28a6d06b627720aecc610c1a0e2c0038c5918ca0a1463586f7006a31342c3815d0f8622e4439818f006a31342c3865b0cfa17442d38c68831f002c12f415d806a31340bb815d031d18360dc8c51030a002c06a45a58726310a25acea7185511be36f870e86530bc419342c9847e227215dc2f106cd083e2d281aa8017061425a8c510c1a01ac15d800b18a6001c62c8bd1041e316c01687c30f8a22e445387ef0ff6096412d85a503560aa416082c7059231841b582f5047a0b841948c690dde1cac32c876f08de13ac2a88c428b4b01ac01687c1116e1f442b781a70b8231a42f885a50042032a2d2c185006a31340bb827905e2079404180ca841f002c629820d1842021c01a8c4d006e083c63385ef0b1a12d46288177031a1f043e188b711721f443f781e50b4a31841ab834d037231940038c59050a0b8437b8c6a8b4b002c629820f18ce17bc01a8c4d02ee083461080870fa207941788885096a3144306806b030a0b040d581b90ade16942e08c6504f231a432e80210c961164067460d8016314c615823b047e1dc2016c035189a05dc01644b58016314c25a823518c100b60c58ec103121634635802d18cd12d60058eb518a50f2603484ea86ff22243fe42bb8016314c15d8c51047231a411b8c2b0caa034215dc035189a0aec610821118ce16340058c5302ee062c1068c5b0bd200d462681770f8222dc3e8837f03ca0bc4196437f8ada06140418089185601ac0d582c118c208f47288c68865b17a401a8c4d02ee079417a832d18c10aee2f4800b18a600d46268177006e021c15d8c670bea31a475787c1116e1f440f2823d05e208e46308c51065b0b0476342bb806a02840058609068608720fdc6e3032314342f2870e8017001c0c28035189a05dc0fd81ff03fa316c6338c210b1a00dc0c887c50f8e229c444887f0f4a0dfc0058c2f065a0aec13c8021002600a407482a703ee396c07e85650bd231a425483c90c3a186c395865d0da61c0c63243c9885a10d43fb432d806a31340bb858d006e06443e3888911421f144538791030a159c2ba857b0d261a740fb8c6b0022020c39686b91026029a15dc1fd184207ec01a8c4d02ee07fc633858d006e001c0c887c5114e1e440c28bd105760044012808303d6029c153842d086a318c2d083c9078a15fc25a86ed07b2104c27585bd0b6e0b0c6288c690486318215dc1fd184200d4626817703fe319c2c6803703221f0445b87cd030a07dc72d860318d20cb463082bb18a20b243a742bb830a0aea196c2a9006a31340bb82c118a216c40d1824500ae032c615400b806a31340bb81ff18ce16340fe8c21006e07ec62d81910f8222dc3e6837f0f8a229c43f818501de0a2c635872d0c1a0cb4630861f18a22054154826f001607dc72d857718d200ac2d880570345002e01a8c4d02ee07fc633858d03fa308401b81910f8a229c43f87c1116e1f340c2802503d6) (ReplayFast.packedGroup 6 0x1e044284035800e00d41504f6387aa21427b0c3e510993d7e2cc83c49ebb171c2e7840f14fd3d6e25a812e8abf06942af4f519ea21be27acca89151a2a0431e861319d93d5e35284c09eab1abc7264f53826a394479c4f51899e0fa27a7c5cf0e013ce642f854c9cfb034c42d854c88b7106422d4e758b8e1c02635c4e50e1d23265468a81151218f43098dfc917f182422948b986121fb245bc5e5081d22be0cc81970fbd22b6212802a914f1b8c38748998086011c25d4893823a222603384ea897f1a9407b84be90fb1a9443dc6090e5d21e608d802a90df0ed425c845708a2166c211863890db150479c486b8a7e31aa3dac53f0f6904ce27f81328637060c18d486989f61ec2306c5330c1921960c28e74831b164c0c647a78b061e9a42cc2511cf907b60be81ec82db150c0b6454d8a7e1532133c17d04cd09960be826484d305f4134426382fa098a0f2c17b03c90ebe1cc83ae87630e641d843b387320eca0c5c177031511762a0845c8967127425944af893a12ba0b8c54302e105a62a1816882df150c0b744618a82118222dc54108b5117e2a0845e904b2194412479d90ca1e72411c86510451de64538778909f22e442747c391721f0a42bc8b910f920be449882e8f37224c3cd4827915e209a415c8af115920a645f8828903322fc415469791921a5a2f9c8c90be5148e46485228fe723243f947d791921f5a3ffc7ff10311e163ff878490ab1ffc43c48178ffe205a20fc859083d0f5642c83d48fe322243f847a591121e92429c8b710a50c2645b83088d2f226434b45f390f617ca2b0c86d0ac1214e434856090a321bc2b0484f90d61582291c8550a4520a642b852289ab214426a4827909e1352412c85309a9107e413841e9037209420f48199052107a1eac81907a91e1640d83d4801b1e14006477d8efa00323bcc77900193d362d681a382f2068a2a4c53f0a913d2e08c816b8a8605aa25cc5050971393636d8e4c84471284111415d830205720fdc2eb03f502260c180889d07060c7414f498b8239da72dc1831cb50f061cf83c0878f0e7c1e346a3894a1a8a07ac4a701e906ae0c081aa83df060c0f744c18942130225dc4a1097512fe25084be88570e8c21543c3873e0f0a1e2c39f078907de0c181f683e3060c0f841f5830607d20f9c18303e5313601a8c4c98af001c62b4279830a09e278dc5091e353a760c18e9c9e8f1c04797875515193d1602384509e8713ec3d889dc9e8303044ee4f3f821e277279eca85097b141c250810709793cee31e86131a653ce60b4851f08b91b2620c8436897b1b2425e4f3794b6044c79ac4fb012714fc04981349e6713ec3d98e4a9e63108422947ad8a7e04b4049c7ad115e217c04947b38f66219a797c6af150a12847954f2d82c23c0619183371e021cca795c6a5020e12f2794c113056d3b9e25081071dcd3c9e1eb84ea9e4b1a943874f23874a1032790c4170142114a78dc4870aa93c0638a8a6c9aaf10b430983a70c7a358478d8d56903f3c0440f4f1f918a20c643288309e3b203446248219126133c41083ee9e3716641e0454b8a7e152a78cc135005a1bfa78bc47d089d3c5645586f89e27150c087816a9e2303dc451471d8e3a1c6c2bf4f0f8a5e1cf2786c8af103d3c2e25384ea9e131bac1b34f078db61bfa258c49d09613c1620c8a829dc7150c7714f03903e22bc3cc4f01915e223a45ec50711793bfe7308a828f03003442c878098d3150c6344efd8632052c74ac1831d293bee08781309c93127407b84b29093150c1ae8e48906b3a043d7480d90ca21223cfc80d0f3d081e4648834826f060c103412d826e131c0964ef98fd2200277bce51100922f625088bc8973128425c420f8942083a77ac3cd07dd22464498890917b1b0c25e47db901a1f6a3ecc8930fb10b3e16788bc85930d3c0878373059219d2188c54304a2030418883749dd71dc44014ed98a023baa084ced90df9040608481009de7139c27282d09de310842984eef8e4a1f460a387d09ddb1c7c3e84eeb826200b437e42cf917e22aa166c2cd09d20b3a74bc5cf1d2e1be2774c49d0d5e12ca773c6cf09793b9619283729dc705ac770c2c906ed3b7e23480d09dbb19743974edb9cda057a76cce691155111629f84f90a6e11123d0c4a10f411fd645f87f49daf12741d384ae8fd323243f44ed591561bf2769c53f115a22bc42f854c9da3051c763484d9192213426a46e58dca1ba42bf4ecf84c20aca766ce451d971eac1bb48638d4a1bf2405c80d10151e3e43183250f1d3b2612883769d8f0d140b0483b912620ea762c07b02693b0e21084709d7f173c3098e1c9d7713f475ac5cf0dfd3abe05080e29d570d7c19983949d4f12942984e97899e0fba421c07b025d152627b85488f6b200440488c910ca1ed4431884302d51efe40687be9ce71ee415987eb915e1faa733c1311ca7217c728c8af0f591b8637086dd0afd0406080802a8f1f1e3c1b94c6b9002202446488650f6a218c0b585150a9531a6087816b0f8a024a632c65308e11ec629f813f0a92216c464810f06b61ec23e2c7c50f6930be39187210afd1ef63de878f06e9245619b81649147128425e44b9876a12e2188c809062205b2450cd2d06e2345a44fc4a1097122764328862910b3954098487f821e19d2422c2d906ed210e263854a902b))) (q (q (ReplayFast.packedGroup 6 0x21741038e69095e22dc1d28483091210445418a8101863e92456c5e30d4a1abc545850d10b30bbc237408b951a14ec42c808b15161abc4ee810f122203dc54484a90236244c486815f192e29fc2e78d57150222b423e8a831e0b0f3406188b91071325e08785430a76127408d85091e363d042aa8a811f9a120478249119eb612ca0afc11b02c2057c78080a1118a1e7464b490d81161dba464c8c902d122e678683ee81171d6c543808b13b9172e07b816081172a3429d854b10ba219c3cf885f1ca23c343b8885b01a6216479b8a890a7e1bbc0878f33025e03dc07c80fb1fd629fc45c80d30a761274488890d06463c0419b86ab0d6612b453683f107d61c5409f85cb079e148c39a8169011617b47b248b9821e046c488890d02ce05840508f7d01c20b8405d80bf11713fae42e87710a7614342f286df0e1e1a947808fea9fe3184c7f7c43d1fdb14743974feb90ce1e7c08d81670142325e06080e090b32164543811b00f629fc78d85090aaa1204541875b1516325c4ee4fa3852e0a440b04c97951a1abc5448a810c2618f429d811b021e030c6568fa31c9a296c1728c971fd23cea42cca8d0a8a1dbc29d854b10ba39a403d8a7f023614342f282ef0dbe097c38788591a261a947f4c12709653f9e193877d86fe1df27e0c4ff0d4a13041d283f11f820faa7f2c4d102693f8e2a281749fc314ac22a46ed834e1bb42e24fdf808e02027eec0c102d1218e43188a29fb7106406181690f7620ec7ecc64908bd3f5e2f285dd0789046e08d8fd58aa605d27e9c06101013f460878fcf818621b27e6c139028e05a453687b70e2a20a27e5c83b0f7539263528e489f8b11a43a74f9b8c12028421f4f5984aa19aa7a3c2ef0e1d3cf62828107041d3cbe26986fc9dff171c20846e78dce09bc3514ee7811e02da08dc1750eaa046a742c5031dcd232605c80c31dfd215e42b8872823705d43af811a91273ea40168f0690df010c040411b951a05d47428a850942140c79e8a8b0a023cbc08d8a7f00f63e6c7e38a5b0dd63d1a08dca8d1d0a2a140ba850310de2a0429e8a890c2618f479e8a8b1e5e12844ee810f121e244c7e580b91f46393452d86eb1192224c03f8e6d1eb201fc28184a10dd6224c1dd840307ee39ec08d802b013214c46178741034e1712464ca8b0a062a347978e4d14b618f45448a810c2638fc7cd88c91eb3041c11148c98f0e3d6409382e511913e8e45488ab01a61dc47cfc1690a421cba437c86f02ae083a79ece851e793d1e4498f9e9d0b2a3429d84f502ea27740878a89121e244c7e28a8b0d5e22b4540863d0c263e8c60985091f963d1c030807500fe3f1c7368a5b0dd6325c25783a501a20f5c793840b0236177c2ed802b185e3a127e5c0c119b122b65468a8b0d5e14ec27a84a913ba2a244568a7f00f6173c7cd861f074a3d747e58061019a0204210804108a13f2e5448a8b14fe173c0608cdd19ae165c3178fc98ade1b4a30fc3f10c3e12ba456ca8d15161abc29d84f5021e243c4898509115a3d1c03a807f00fa3f1c7368a5b192e12bc25983a501ee3d747d5c02b01eb046c07a4f5d81563eaa7a3c0b90a121abc544853b09ea043c7cd8f2314b6325c25784b3074a049c2068f5d07960f5c7a38a83115219241038460992f1bac05c88410c3a034c460816f02d20d2409c8521027e1ccc53683230e4a0c7c3a780971d2922b65468a8b0d5e2a2429d84f509521274087890f1226398454180c317b6337464b807500fe01f47368fc714b61bac1728ccb115a3f240df8e87059a19243a48cda9f93150c66b840b0dea0f2c41388398f7220e443648ad876e0fdc36984eb0d36046c45685309f8f3ea40168e4c992f337427a810f122224347cd807700f23c8c52d82e51996049c2598c9710820a740698cbb02d239bc09d813d06121f02791c4f5093a043c2a186db1c9a22a4455884d1cd20f2c79184ae9f8b1d6c0ba4fc38c221cba7e0c4d10dee04d27abc5cf1ead22f628388bd0d8603dc44f812f074a3efe26883ea9f7b010405b801901013d5e1f883ef074a1344267812f0df203dc7ab4fbb89f6173c1f883ef09a2133c09784ad0df13ee630486689e231a94788446d8bfa11b42154f0785ba3c1a7dbc2d705a93ed62828ee69f6719043a74fb1868a1cf27d7c3a71f1d3eb637584ea9f4b0f2c1eb8fa49f5710942284fa982260b7409a4f3785ae0bac79b4fa7879a1172792c84f10e522de28688b708260e942728f25095d3e967bb8a829f4712a45408a7f00f60e9c7cd8e371f43011c1e14f9f913202027cec6af1d2d3e6e12f885918a93e661d284ae9ee7034c7b94879823a21e27cbcf8d10813e563ef859d0b421cf27c9c0d310b6152a7c8c33b0e793e3e29986af1cd7392c73584ae9f1b034c0b44f8b905e211a7c4c19f03ad3e1e2588e6910ba152a41ec83d11293e1608386d29f07184c3344f8195022a34544863d0c26311a7bfc1471e8629b27bec139028e29b44ee835902d53cee5408a891e762a327bdc075025d03d613680f49ef316841e24ed589ea1abc29d84b30b4a39a42698ed487c71b6c27a849d0d5e14ec72688a91156213473483e3095d3dde20c845c9eeb147c22e4f73817205a27b8c5330d5e152c73584b29edf17040d54f6d8bfa19627b5c4c115f20a9a7b4c2fb0a453d9e54c8e6e9ecb) (ReplayFast.packedGroup 6 0x39a42598123024e03e407b84af007a0e643b8881901160e346ce89251202249c52f8a611bf703840b480a102720592530c0b90186398453049258a7639a4259812301f212bc01e83990ee220641f082dd124a249c5508ffd1bdb37b40b749278c261cdc39785210a3a1c540b4843d064e021405f877c8c87392c42f882b01160e141c98d9d0c8627647aa89ea8c8714ec725885d1cd212bc1d2885f1ca220ac42d820701a6043c09a80750c8629a438086fd0b8e133c2088fd107ae2982321ce4b10be3944087813500ea14ec42e8e69096612bc01e83a510c22244415885b040e034c1f08f551256249c713840d0822171c2ed85df185e37ec36986930d321d3c32086650c2618443218aa09bf737146fd80db1bdb0d640b485211fe536763ae808a989f022c7f682ed0d5e37b46278c5f8eba29a2627c6b30d561abc3528e4b10ce1e7c42f8e5110ba39a442d820701a60e141c68fed05da044c3ae89eb1c4e36742e38aa7025e03dc25682a7039206cc01a83fd18be0abc6274aa79c96216c06982071c4e2184448885d1cd2206429d807500f2049c25883a5081a190c55086131fd619b2494c51f0879190e494892507c210b423d83af154e1f840618fd107a205a4428851f0c86117a6cec1130d5e1a9429d865b150604bc07b84ad054e065c0cc8ff90822102c03e81b11ff618f46ce8aa09ff7249c495847b0b163fec5534ff9924e24ac3ef8ff9082601f42c580a101c23ff605c80c31cc22a9a7fcc44908f605947fc8aa6950701d40938a829c4f0f2c1eb8fd1154d36763098e27055e36727fdc0a1018603827fcc1391fef030c0b44ded8d5e1a9472588611122217c7288393071a1d74534811313d604c42568ff70b8e37b43968a7e9bdb37b41fe8dee9fef217c7288113026203dc1538199032e04d403a885b040e034c7fa84cf1fa22a9c1eb8411082611ec3ef4ff590be394442d87e9022604c409a80f700ea0a8c0ed8261033e0ad2779c1dd08220a247794ff38ee239a429d84af09661ccc397803d064e184c30887fb10220eba701c5c71cc60e4c1c281dd05a20664144826f0afe30bc6e2874f0cc617d47014fed89ea13ec5544feb81ba036c52d843c9fc3390440bc8170f953f3632b86550afd3eee2ce83c49f4b030c7d34f8b895e3e2c21f4fa38142059a7cec7bf11693e4644e854a9f031e7c4634f7f8e4a1d3a7bec8ad02c93d6e2dd862e9eaf0f5c2384f438a3a10f27a0c82b1e1a3d4279fc6131fda10da79dc04d07853cde29684529e5b16841e34f2b8a6613bc1d38f869d8f3b1c1a28f0e9e3b39b40b04f01879a3f3a76dcfe10e79355e38f8f90921f0d144874a8d81b619aa3ffc7ff00192a2e2ee857e95133c344158f9c950f108423c4a85853e3a1c1534a8389620e942084a8186b204fc7a54a7f84aa19b2536c46108be134452dc51f02d127761eb8494922701940ea48c9874a1a9444f411b80f63eea045c08b11921d4c08d48c989f6140454387671515046e464811a921b16dc32c463b874e14e431d84b091931d540454689821212ca08dca89150e046c25e8a8b0a9a217c4158f0d1ca21a2453f807b1ead1a2608d8fb50115046e5428a87151214cc2a5885f1ca23c34415808b023629fc03d8fbb0ea22a2a08dca870a66152c42d80d3023604e44ee810f1fb9046e5448a870a66152c42e8e69121a1a24464849507ae022c545834510c2224442f8e5102363b1c0b180f7009212cc05b8429011a3cfc23c81310c821bdc7ac48c98d12022c54383450a66152c42e8e6910b6034c08d88c91d8e058c07b844b09661a94487c7190e791a2654385330a962174734885b01a6022c08d8be90e321a244ee810f15060d14763816300923b9a344c08b068a046c4648ec70d1203dc39e86a50965232609c89dd021e2322344c68902c524363a8808a915b01341e2448b895e057e78e872e8117022c27d8501150e1d6c545408b951a046c0458a850942057c48688ad121e2a1c281863f0ed2122c3478a8b0d163cac7e38a5b020e0b9445184bb0da20f1457c889903b9243e4568a7f0a6e152c42e885f0ee23c3472884bd1516243c08d81071f823cb2487c5371efd22b608d88ac921b057c0458a85151a046c03d8a7f115b22dc54385370a9621743b885370a0a046c083820f0446228c1de86a51e0222b40b0481d9ca220e20afca8901162a14546811b121e244c08384bd151624346ab8fc714b60b940af85370a7a2a1c54085030c7e228c25d8449077e1bac76d8167023a069414282d282bf27740458a85097a2a2c4868a89151a041c6ab811b02be05140a38a6d1e6e140c31f84bb074a3cec53f85cf07e220743b88f0102ce112402680b69e77083c1ff8f809e6f3d0c5434d5789421a9479584c10a0614141d28a8714fe14dc2a585cf10be325e78683f0921b041c5448a8d023601ec53f8505041e088c4518a810c7a0ef43098ce3024e3cec1488fa3115b059c0a280b681172a3404589dd115a1d7c54348ad8a7622b4087890d122203dc2a5885b01a6057c541c1391fb924363578759151522b608d807b14fe22dc54388ad13b922de24685090aa922b629d807b14fe22b445b8a8b0bc601d42a58f8f1ee2216c42f83a5024e034c103882b081e1bf424184cf1fa22a0a45bc07b14fe178c03a87690a1a0bbc543854b10b6)) (q (ReplayFast.packedGroup 6 0x1ffa308c1190c22392a530ca6115131d84558400d90aa0032530ca6115071d845554a618ec22ae45338ab714bb3d541858e4a924f219c3cf80e4923b14dc43445a98f8a392a08dc08b02e63bb408d41db823216a208dc11b0116076c54889e7156a043c03d8aa90a763fb43ae8ab30d5e2a2448887b90f3203dc19f8ef292071abc7e349018f761e6c467c255018203923ebc3270e69046e3eb808b03b63fb4467811b155e279454785371c8a043c03d85cf10be20ac7868e5105d20fbc09784cf01ee0cfc37c86a51fb9046e7f681db1c96217c4158f0d1ca2046c54b89df1c96217c4158f0d1ca2046c42e885b0d5e034c54148cf919e2a3c53188d180f6173c44948cf9c96217c4158f0d1ca2233c08d8a96919f20ac7aa8a5d00f62a22466c2a3054e09b40cb8ffd00551f5e04587d706c61d7455d8aad13d614ec19f8eef1bd9203e29988688faf022c3ae89eb14d21f467228643821e184642d85a981a60e2e1ae8a9a83b7022c3ab81da849314c418f81e18c0a02740f941db83b6143426e84db07c23fb404582ed049224745548ab515661abc4f385a914ca0d8c16a82d1033e098412a80c103c20e2c53b41e1821e150c29d849d0e2a04fc1ad81690f6e1eec3fa8e690ee220a43ec8305096612bc397824d03c217bc07d86130c22192432183ae8b531abc1f08e4d115222ac55380d3109109260458fed05da09240ed438b89ba136c1af838a8493022c28684dd09b624041b182d505a2067c2d48aaf13ca14dc722885b0fae21a4060825514ea0ccc0a38725063e1d3c0ef8641049116a6045836307c214cc725885d10be219c3b8882b0f3e240c49389ed119a234419f87d10d5e3e3c7b8872f007a03dc30986110c16233c1d78127101e1bf438085a90dae214a493ce4b10ba216c069853307c2043c1358e010d5e3fca481c5331c4e27aa480c08b0a1a24045318aad1c8a0b7436d885f10563c1c72685c70d4a0cfc1c98ff4920314344818e4b10be20ac42d80d3124e24044f68f5513b12406725885f1056216c06989011eaa2a0453e492793d629a45408a7a92073a340454901821e392c42e87711032216c069853307c229ac48089030d5e3e3c7b88aa7007a03e40b4892714c2297a746c72509b60d843a78333028e0c7c3008e8d03e5076e0ed8eed8eae022a552c1471dd92a8e2ed85df0afd1e163c2800c953703040b749e38b3620be2fa857e83b7022c17681db13ca043c5548e4510be20ac42e877110b6034c55785371fda20bc4f18a9b14ea0cfc1c28eee95371c5409f872f02d2184c05c80c31536398455149e394c639344f1482f8d4a0cfc4f28aa91c8a2abc29b8393070a20bc5318fdd029a2a345524fdd854609ac552c86914e920be41789e38eba2ab20edc08b1fda0bb40ed8ab51c96217c415853313c627b41c28fdd14d60cfc5524fdd9c9a313e3ae8aba93c70cfc55a8e4b0d4a278c6278a6a9ceb0b340d682a09c0321a453e4c4f93da2ad41c2833f0a662a964348eef14f9278e1c9875d157620be42f882b05ba1b6c783881b8b8e3fd2321c8111035076e0458fed05da190c4f1808b1ff6279c087853b070a076c48880f701f603e4417492580223ff2417c53b105e12bc12a8924905f1bac2af808b067e246c48f882f0f761e6c1d280c11ff12a3613589198e4a0c72417c08b067e0f8477980c1189e1e5a0edc08b13ce043c7fd8393070a3674559853b093a20bc76a84b31082211c73480d3112222ac0ed813b1fb9076e10380d300f201dc03a810f0dd6246c48f83e103b6171c2ed85df0df230bc48c84cf0e9e0b347e8826f1f9a2a920edc1dd03b6066448cc20701a61bac2a1891b123a246448f81a7185e1d3c06082550c8205a4335851f027a1bd42e4845f001a1e14426482f80ea022c4f3810f1ff60e146ce8ab30dd6246c48f853b07c203e4093882f095e0e947008e750b8e176c2ef88a9115622c461780d3154e22443a781690c822a32417c0f700f21bac045838513ce043c559855f067e246c48e8919123e21044238e690c3a034c41788ab1182249c73a8a9d077239b47fe8faa9fff002c09a4ffd8156162a492c91d12322104423861d01a61e6c41788c1124a03927fdc6af0eba2aca467c08b067e0d8c375855f119d2a0e0878ff293c7392c433879f10be20ac42e87710c8614ec0458fed05da0e341c28a831b3a27ac37586af1f1e3dc41d280f70abe39d4467c7d10e5e184c46747d18e221c543e889da919f234c46783a513c63fe607080a10b1601fc0cb805493c7278405c8e61018a278a73ac075024e39d47004a8381160e34725885d10b6034c3218fed05da0f840878d9d15063fce5538fdc9de703046fd4e9b81420592701c3091d35296e0618a5b08bd3806375838507263bcc700841109ce0e841ec8e029507043c725885f1ca214ec35286af0d561acc7fc8a831fe604ba7fcc6a5021e392c42f8e5102623fce07b82a31c4f09ac6f6c86914f5313e0b48aa78a4204fc7f94a839c96216c06982071c4e043c42e8e690a762a0c2e38aa68c8714ec1f08fed0116190c48c891d14ca044c4f3875d15661abc16e8fc70b4a393403c80f9115222ac06988190ee237b4492c9270172030c54e8e611549190e0458fed05da392c42d885d10ce034c3cf8c4f0c8624944ec82dd1fd71d744f549258a76) (q (ReplayFast.packedGroup 6 0x341a873d0e713d943e637c8e01859e1cba6f0c1d31c0207626d3cdf11b4e0bdc6f04de9815e0d0c6f1c10302cd36ce0a280a902c5368e6d18db31bd20bdc7054da39bc636b41798da29bc70bfc17a8de2a1ef0e8425184eaa1eb06140c082d2a1e7104c20690f18b321f7a877c143030a09e42bd8e6ca1db127429c88288eef40ac41e866a8ac31ddc2b046fb8df61314380463b8b9e18ea860c4f3218105560aa80b703263e6e153829f0d3a09e246ac8d511ae00aa763c3451d8e3e6c0b350eb828e0cdc874c10702c1439e30989e8a1cb14f41d38108a1c7140c870c1071145402629c9008a04f14f48134fc78a023f1a7d7c4f71f5d224e28088928c7713c431d4f4f89ee3d3a188c355062142ce17690b29f53161c0c54f8f89de3e3a546c36515193c1e2808f06954b14047d44697868a2a9224fc49f0d2d107e1ce841e87ab0e6c1ea44b78b4212da777c06301d906361b28eee82ef05dc0c650df8d3e15d42b786590d421d3a7c3c4ef0a663e1a86ec5030975436e3de816ca08311dc23a83df208143662a48861112219b2758c4a11d61435e06985430e2a19d409f84cd0a453bbe19b8eeea1ab14c4236c09908d9434e153829f0d3a1b4a6f6c07b1bd943461cf90cf820e12ea7d3c4191f4d433636f84eaa1970c9481348a191420dac1b68d12a193141c44f49198666051c1b08918a18f1dc43974f17873e0e8c78b50c58a06227a861c4f109fa270a860c6af02bd42fe08386cf1d8d42f671c8dd70cbe38ea704ce0913910c4e1898530a17741ac10b50b98746128c85bc1470e3e14c2807c5350832403c72550b58a0e12ea859c19304b20772858c981074e261277ac2df20892a2e19a81930541207e77a881f0cd9057e29d815f096512de25b83c68e6f176454547318e62144c39b4f7189f23dc2431c35905ba218a857c0c302dd226e026859d113542b603a80e6a157031452150a9830a060c1904137812204da3c1c6950f05429e4358376a14b01cc01550a38d2a09a20d7c1af0f95428609f8f12a13f0a1c84ec15704293c660878f18a13703a43ee82628c331f2c3b98618a1330a7c10081649ed30be47b450979d6e3ab284ac05b034540de2c386610b4e40dc0c550938cc242462d385d2a11f0194015508d8cb641e2845c6270afd422604b8e5aa10f0d6c09f907ca10b0a8425b829e80e301c40358472a107169c2c39037210300dc720507f8aae156430d507d818639f40b6507b86763c4283cc5f50c6d41de24c84708d87141c361889ea0eb100c2cc8047078d3e2e2788f8aa0e708cc1228d94a0e313dc2a6506f80d631ba836c0b502c93d0627e85cf1e8141ae0f881f70122087a2eec5dd0e1d41a6023859908060f126b1cd671a42198c6b1506783ee0852824c4f920921532832c89110c141268248860a0c70f842f35061854e417e0778278a00f13e4803505d812a032a704c9cd0b9e26726d8c01d003e1b926d5cdb105fe0bcc6d54db19c120bdc6d8505b8f3e219a7c9c0d91f2605a282cc60103e1415e20581d10819415627c854aa0a714442a550518a6a152a827c4fb00f615347298fa8a09b217c721487790ee174a792cf250ba5412e0c0817f03ad013e02784c09da715c42bb86589d6b159432c4c6f83561ba42e0874e910b20ac7288c6e856b13e47698eb4841f141425c820f0d4a03dc442417d82f205f415a5049912219a2807d00f10b9411e29b854a8a331eec41d87b90a86146241ac5010b9e01ec09a883507e1146606183cd104e146422e50458a0204c2821c50111a13c460a3816298df14047268f110261221636d8c6e90c71b6c2808a81027e1ee4442882b01ee218a820c429005540fe282820ea07b17e42154d0184563402024c049009a12ea81dc7150e65214628c841908362134428805d07a940e672090378ba63d2e42a87ca801b00342e945a98b523d2a7c4c5c71f1140d6057802aa067067c15b50318dfa0b3c39b502f8c6a1152816c469092940ae20c845ea0531c7c18e500582264012084c6af0211409e30987150e69042608484ae95072a0c0b85025828e0ccc0b04f8b8a720e9c7c5502381b632c2442c119110a3d2a810c7230e9d407e54c8790a03b0854741821e81db03b408f501b821e2214789501980a21f7a80bc07b1e690fe620283f909d540562dd85b909d5404e29984b2a02313d428084fb1779403e40c843ca01b11ec2284e679cce390a805c113026140261d384b0a00f1bf4185854a8d131abc3445005821e27fa09bc205026d400e12c821ea00307a42bf4ffd89e61abc29d868898df044c76c4c2398de308c06e8c9e9ff70d4c08c886b06e53fe60a389189fe70b3414381d29fdb0ef408282228bdb17b4205438b82320e2a7eec6af0df93bb62de81aa9d5339545404e8d812e00aa713c07d005538062e3824f0cd937b612a80e4954f184c21e4a9788d2125a547c5fb1d512a2616e8ed48177022c0b980ba95073f2c23040bb81161d5c05d4a618d4a20ac7264923812207ca490c53510d11ffe0878a9a8bdb011c3ef411b874614c205dcd9d01163fb408d8a6101162a2454180bb017f1d844f440bb81761d8455c40bb8ec2043c299849d0a7e0d8c4908923156e1abc7c78e4b10b621740698e690ee212cc07d80f9067e3bbc53c813f0e2a05a4291872f0176030c05f85ed085e) (ReplayFast.packedGroup 6 0x84431e40e985da452419f8369226a1284216914d070a0e4c4a186d10d8245540f78da706d244d419f9149229a0e141c9842d0942250c368915501d207bc6d08ce7085a250c25086a50da245540f781f504020f54130829e9b43259c16e8ac712831bac89643d583be184c29e813f0e2a1cbc45d87f306b60c120fac193042d07be25089410c260f540fa8165028a07ba0fac4a1029e07d21eac2551b9e372c1ea8da083eb3a7404885310e4607d2074c42d12861b0436884a11bf203a46d3c1470e4a3fe42dd831f0a6206140f483a31afb10ac3728fae81d337e40748ce78326087a074c42d12861b043098df90952369c0c98ce7053e35f413c803b01d203f43d287c71cdd369e05780a9085a250c375915702fe0a2410082d11b4e259c43c5157815e02a421684a1053e06146fe8499092a088c2828f27073e21e26fcc4a11282184c6fc835b14ed4556395863d0c6e1c8c2fc85fb0a62053c8a9c193042945462cd859d0981159e2b385750c6d25060a387250b76250418f514d867e0da489a861322921cac216902502c245340aac155229f0d8c7b541559bd205140a1815502cd45360b0814502ce18f405b8fed0932356a8a5c2dd1a6545261b4865b0eda44d25cac4f309fa2e528a3c2dd023241143d480d30eae2a045a551459caa4112700ce010df9450e0f3831ea283157c015513f81a62a6a89ec715027e150c57e835b085e1edc850512b8f4244aa0edc1db115115862cd86d284d30acc15b82690b6a158289dc2dd0db620ac3f58e4d05661a9413082a2a2730f7c23c48778b8e16ae03a90b287ab0bd453b405d8b5601741ea88769d9f1fac76750e7a1ce077289bc07b15d144d63b0815ea25b0cfc0c9826d0306085a310c6210afd4496859819321cf244c0405099828603d218bc29f062e085a025c2e3067e0d7c84c82e3067e0d7c0255099828e09ac84c8318925324a4789404b828e09ac18c829f02ca024402580b6a06b0bb41ca4e6b868a44924eec41113ba103a723c5350c86152a0afc15f16fe287c7358ad91c86216c0698e469cd7057c7358b87143e2dfc721885f1ca2216c06984f905ba2a0477d8b1901ee05d47684e6b82be1bbc395876e9c8f06348978b18938f167480c442f8ee239a429e84f30d5e12bc21790ec832b0e9c735415f82be06544fe8a4d225a140429e854b10ba1dc40c68a0f0e2a1bac1b182e3067e23cc478853d0e5610b47238a47020e250c35289c70e5d391e3b88e690a7a1cac3578ee90e5e03dc4e3c60904da439a0caca4d225a14f4216833f0a02152c52e885f148e20ac0838e4d0d4a0bb44a1415f832a44b472382e3067e14044e389c906c61bac0c68b470e2a40d407b810301fe041c5dd86af02be18242af8ab10056064c0549002a26714ac83bc47508f20f5c24c50358dd60d8c171833f138e2724395842d156209b40c982a71de7166c739d079204218da723d12d16060b7436d833f021e14047398e47168e2a041ac87b910561fac37e82b30d4a098417682a29ce703dc0838ed51775391e19f8b03028e0d84392831d04c20b7436d810f07160d74739494189420c6a2ddc7251d120c7a0cac195225a13e429e854b10b621740698e690b7603dc7748107031a44bc5a0426d85c60cfc12c81930abe0a7c10b900304da024481a45bb928214f427c854b10b6034c897842d067e0b8c4a186a50a7a13e42a588670f3e217c415885b040e034c2dd49439286228a2ddc18d12d625bc3758363021e0b8c19f842d14f2064c15386d10d82391c2e386f9099e3f4459c8fcd0e9e14ac3918c2f154616ec83b4e47867e42cc03a8ef2928314f44a0818d10d22d024a0c53d09f2152c24e8f8f0d5e391c171833f0dde0d8c0c6894114f23dae12c83949c8f21743b8885b0a8614f409f87150a4610be217872e92830b8c39580bb04b2064c86982a70aca166c85d4195a25a14f427c854b10be39440ca80f7020e3dc457f82dd1df50656176853d032a0cfc27c854b10be20ac216810f12820b7472688850d4a250e2828f6a928313e42a5885d1032250c4a08e4710d22b22723c4a1067e10b40a3872506c23fe40b2831f0a6209cc0508091082e18142158e47074a130425d86d109b63ebe7e68f7e832b14f427c854b10b6034c0ca838b15fd065619f8faf0e561bbc52e8ae514ce09640c990d3150a158c0ca90b3226301940d5512d8eae29545e38e4310b6034c3f4912d161606345a7912f86b64282896c10f0db60b745408b4f06660d847fc826106ba0aca895caf9098144a60bf829ea24f043c07b81271bf5449608386cf1ed5448e77d91219ca6151a78ecde906863c7288fc2cf0df5378e79d8de30785447609f83250621446e19282c8907b192488a883d0cd1446609b81fd2211445e3249115107a3e0a88ac6492055444e7758374a223003c00880caa21f1424240877a9dc303041aa8ee102dd443620c80c302d23f2c22e4dc19b82344a77cc3771df20aca87dd0fb1a55442e09f834f1dc5442668f85531bb133b671f8ced095a38da883d1031a653d0e8838d408a27144c7a14e278a1212041eb840b0826011c71347318c261cc2883c5531c2d37062a98dc0a20b0d3c08790a11caa063a881c5531bf9440628190cea1ff140416f86fea1fb10d46ea4f198a023c6287dc5531bdd341e6968d2b05ea))))) (q (q (q (ReplayFast.packedGroup 6 0x57c07b808b02ea396406082551d5d185629681648997012c5c184cb15ae185458b86d716ee1f3635781db83b6393236bc17521d5192e36888a28c2b012c04583590db6043c025842d06862a044a087b91d9e1852265c18d0995185635286af16ee041c89582a48997012c5c1804b162e14048a3808b068642843db87b9085e20ac5bb810705ca10bc5bb87710e2a04fc29e898d1316261c4c48543085a250c35286c10da21bf439784cb0db21b5c309860f0c2a20a44278b7f0832221c3e6864b02ea34d28b6c2511dc11b2e36586310e7945ae2e7866aa2d30e941115167819244528b2ce5b087e458e0a28530a2c3012c8a3514b8a5e05928a3c35506b62c5a21dc8790875427e16f911a9d57158c75550618ad215c42f34dbf83a605740ee4bbf88f219ec23949cf811a18ba217c543027e1c54217491383fe18f2317c0610195012e3b182ed0eae012a0aac14304f103a60938c4a809703a48b080e906d244d40aa833f00961a942168ab5139e244c5df90030c5e055c604462f93a2196c377862e939f453c0c68b0705ba0e1412a835d1b7d244e2168369226a196c2b380e900960cfc3528ab51226273c5dfcb07228e03dc74e49cf8cb60d8c3758e73033a0a84153909f22b22d2a489d00303260c5e83082a0809703a48b080e902aa0da489a8bbf067e273c4e8865b085a1bbc8a78ab50326244c604821702ae02bc0258a85053e0c5c87381d5061a31ba489c56112260a9a5dfc0e906d244d40aa8501067e2efc08789d10dde2d2c4a08b072296458612c8ab4a2b70234065514b8dd60d8c29c865b06d210b480180bb032618bc07b81571222302403a8e730b2a0772317c19306c618bc2b082a682ab0bb40aa4f7d89821e848a88f7ca29313043d0816722a222b2873d0e700fa07727cec1070f41055621681550d4a381619f8107128505563b181549b8b140c4518f7921b926f608381668bef054c2984155820e055221fc09d03ed10ee1ed8eb0870705fc0c1821482ab0da489a865b094203a421686ef02aa0ccc0a3902500960e0c4e889cf160e14044688fc706c21c947fc85bb173601d4298831f04e60bb470287a10c0a0a2421d438387220e0a21dc1dd15460c1213ac18504ea06a20aac2ed02a909b621d8511087d05561b4913501d210b419f838313a2273c5a581550bee25041368b06928339347ce8a808c5f09644a045f7885a0cfc1c18ab482ab0cfc1c189430da2196c250863d0c6e17e42fd85f70a6205540a7825922a50e0e3678942860b07740e985bd0c5d03a63b180e883eb04fc38a830481d307d41c1915b067e1abc4df89bd0d4a03a48a486130cb61cac1b4842d05da244c6e282ed067e0d7c8a58afc9227040c07f833f0c7a09645458193229e427c0f385fb005618dc2ca8912a29f0d841ca41f5a2b60e0c357833f0d4a03a48a48369085a45840fa8dc582ae37120fac42d01d245241c186a50d5e456c8b082ed067e184c07b8d3303ea453c554516185da2cfc19f865b0e5618f42b3825903260a8482f9003213e0d8c8acce83211f0d6c06082551985400e1b183948e5345742ce85310e5218da7afc3fd1ebd3816250825906350e0e3b183828e2313cc774438381d20e0c0ac815722b60da43888dc5817630260c990028e2303a48a4915b07063814176814d02b2196c395842d0c7a09641c287110e4a3fe418f818501de080c2fd81e70c6e15a42ca81d503ba010c84747118cb610b4395863d029a05640ab861301ee14f46e281f50dd639cc2b2859f0b2a08540ee807503ee02748ac87110a62095460451598a021cbc462810f001604ba6e2c2551b8938160ac81570cb61cac1b4842d0dde158414e900301750f560a38725063d0e0e8ad80e92292184c32d80f70a7a1cac216838322b20bb4280834104b20e541b183610e9207d46e28e050cc21bec4558e690ee23ba43978715167d0e0e8ad82ed01d24524309865b0e5610b4377856119c60cfc145916106c20e0c1ea5161872a3fe412c81f11b4629da0fac1f505ba1c548608afca2bf030412a80e2a2bb16742fc8636a2b7041c07442498e4a09228acc63d1ad1455e27e8e96a2ab00fc2c98fe1076145362fd86369d5715b431b4e758bf607da1afc35f1d5609ac73a514986d21d8c89a42d189b61374168513d87b601f4208512d81861172743c6131ad1338e2b285750da503a63b182ed1d0e338c074833f06d23d9e1538f1f832602ea74ec193054d3a1e17686ef01d21cac19f842d229215846718369070a0e4c05d8e9d028e1c947fc831f030a0a24743827103ce434c10f8569015e00ac489c91321653a761b4914901d2338c377872b067e0e4c05d842d0ac2064c8698cff99fe085a6fcc1d52262077267fc56520d5338e176842d229203a41b491350c26338c67f8d690d5e26f44df8d3305ba2bf4554826d86c61bac1364cff8e5618f41a0816704260a9a671d14906d244d4074833f204a1bbc216872b0ac21a941ea8383085a1bbc39585610c2634cc16e8ce3024e311c0db8cff227a07d267fccff1a9a0b3414490d304b215940f882351a1d0f56309853d072a0f546994da78b4201343ef45618ace1582074c76301d136860878ff6858b14f421f8f1f0e5d0b0e16282c309d5339e7b387fa87ab0d241b181f50e2a1cbc45d80d3214107d616e8ac683df) (ReplayFast.packedGroup 6 0x451c3a785bb063e1804215461f84aa20f2217c83701ea051c2168995031a18ec21782d705ba2b5430f8ace885f18ec07a8837031a10b40a389950a0210bc5ab8acf0db61a243aa8b5e8d1314e430986af0d121bf470080f71156059440c85138142144a217c10f085e14044688ad48c7703d40c687550c760b74754463b885a03d40a38837132a063474e863b0a023aa436d90e50ebe2e1a754c75f15b13a763af8b78932b041c4ca4e2785ca157a4cac1651193140c0248dc4906f0cdc07a470184be442231dc75f16b517b624083d70a1217b4887461f8a7214041d385cf00f618ec30f808b01ee1a9474e40f58eaa03d2217c3a710690fa64158f0d0e0223241f440f5930e03d2182c80506ed0b1605488788313171c0ec40f5821e0b1458e813f0ebe2e1c2178501163a0c145be883716be1d7c2848539085a1bbc24083d7011603d43528e2706860f5c2408509027e26544cb810f03263aa47478f23054e01f407b80ff025e00ac3d48f7303113aa608782d705ca04d47548adc9c4f0d0c03a90f30826004c057819b02063a3c15282e5039a09e42b3821e81eb0d0c1eb8481021e14245be8995132e1404377894115ba0b940c98f2300ea01f403f89111cda03dc0b280f5150a02a47134f23a1e6104c0818a849bff37fc2b08dfc96db3a4407148378a72043c280807b074e1d7c5c385cf0c7620d430f80f705ae022c352882186863a72182c10f027e26544cb84a121c6440428186a512822b741828fed0ebe451c5c3842f9fb62dd2182c6a512822b741d2842d0dde2d7c57c8f79008e0b9403d875f170e0c147a0824f0f721e64447916b01ca091c85042c5821e1bbc29e82c5104214243af842f12a2253458a8b190d5e184c79182d716da2c4c06188370796022c1a181931eb603dc8698a85054e168489e840b0aa63c727add0c10e2214847cb4b6d858a20842178f2305ba2af416b8501021e2c54357875f1632184c4a689510a1214f421686ef0902022c1a1819316da01d403f8911228e03dc4c58c1296db0f5c240850921e6040c5b64f23858a20842178b150d5e1d7c58c8613129a254429e8ed51f1a03dc589808b0686064c5b6807500fa01fc7e3858b1cda2af40548faa96db120458a85090dde3c8c8878abd05ca2a12217c42f021e14f438a813f09921d7c2848501085a2db45bc848107ae184c89787b70f721dc44158e51204e1cbc04583230d4a064c7ad82d71d1e0a9c87980f71ef53d6e2808135208a01d407b910f054e171c1728f0715a9208629e850110422c5458786af00f60e9c30f85cf22c12086045882105ae1d7c21783430e2a14f4087850116ae2de403d86130b9e064c87c86a5054e03dc09787a91e33034c8974821821e14043af8f5b0d5e2d5c5bc87af80f6173c09a8f1910421eba7adc10f1eb610be21787b7225d3d6e5ab802d16f124e603d9156858b043c25090e32202140c08386a5073e431c16b82dd01160d0c162894d157a064c375908512723fb43af914716322c4c3098837079639ec08e88790152162a49cd10121c6140c2168f79161e37a444c807b0aa6001a162d0e322021b4436090c705ba1bbc045834305ae0e941cf86a5020e140c250853d021e04fc38a8f5b1fda1d7c2648fb312722b6456986131f9a12041628f57014218527d9c10f0a7a04fc38a84c91f66184c88644c98a8613227d9c6eb0e2a04fc29e810f0e5e22ec46180d3112242840b483490186443416280a101b205947c1852f1f6544363af898f228e2dc27adc3432202438c36086d1020e140c250842d15f23de445690850022004c44c816504f214bc375875f221a0b0c1608f5b03b14436739874f1cb60872863d101074a0e7c87186a50a7a1404886916f0ebe2c643098f8d1626431c70086fd0a3a22ac40c8436a2df043c587802d22c31d7c58c510da1c6440404583a5073e1a9428184a10a7a043c2808543027e1c544a091610c2645bc7f6875f131e2b648a38b7109931064061910d02d2132441487b6a2df44048718503085a3de46f488990ebe2d6c56c807b05ca154c62c51618a7a043c39788bb118a034c0058169026a035c16251478dd63c9c1eb8481023a21e473684290a621d0423850f98e5e43e446284cf10460fba863c48107ae3fb44a684a10daa1b6c73d8abd023a21e473684291eae1d042984f8d8a7a043c28080c3106e133c70086fd0a423e3445448378186106429e910d08ba14848638836805b140403d85cf026a00b437d514581ee4302744c2db023245b218dce890635446e36d82db0df93b3e2ca85e69d5f0b7c8b64e59a03e39ba56bc2531561192e083864a93170a9c2cd90d293131abc39944cb8996261e16f8887821e45b236bd11b14ed132e02584cb05ba2b5c0c6804b0dae0d1426582dd15ae0b5c4c689890a022c5c8a3875302be42843db87bb1cd21e6c4488175018209540718ded01ca02845ac8075024e059c0b1808b1f6a040c736819316ee069429c84b1086a378236bc04b09960b7456b818d00962e0c265804b162e1c5429e82d7085a451c0458343032642843db87f50ee210bc5bb810712860a7c35282610e5e07d4304861303be2dfc12d821689971b5c265810f0096063456b81751da20e2c07b9144909f064c04546d7809614042659161162e043c85087b90f7639443cd87530262)) (q (ReplayFast.packedGroup 6 0x206442d80d30a6e150c0b781690692146c290813d02760e6c3eb872f088a18243098323158225644ad8a710dd60ba42af88119812055c05480af213200aa3ebc3690d4a1abc35682551bda039403c8b2b0f0b147c30987d7086e1fec40883b08737217c728882b10b61fa427c904f0db63c1c16e8aa5109a17240be807700f20e6c3c24b2b965a38141748ac08faf148430987d68c7700348e0863a92bf0b8c702463b86d2151431d88bfa26a2cc231dc4f90a9a216c0698207021e18ec3ab895e8fff0d243ff463b8a6e13e42a6885d0ee2216c10380d3021e18ec5a08b2b0c2603047cf463b89f2153442d820701a61a94357863b168222fa31dc6a50d5e18ec55fc2ed1c0922fe7ce8b36801b13e43ab800d0a9a216c069912f117d257603d8e9692a70d0460448cd884211ec1e884530c823ee245fc4f90a9a219c3cf895d117e23346638b28919b030429b84f90a9a217c728810f10ce1e7c415885d0ee2216c069816902de14841a48abf0dd62334222872f064618244a9810f09f201ec7a78edda24e04ba4a9d1bd14dd233635286af05da157c6f682ed12a60cfc4664abf89f21534433879f10b6034c6f6838b157d23365908955020e233245fc42109f21534430889110ce1e7c23d8e6107a202e4320825501c619a405088be998f03046f6495f96722cf24aec10f09f21534433879f10b6081c069842d1682257c4ae82550182038c0728169005e01dc09e813b1c052d060878b398c92296a2d1c0b50c66087c2d1845492db3d140b2496b820e13024b4cedd0df100363ab84f90a9a216c42e885f10ce034c7348e510f3e00348e08b4f021e14dc8dc86eb06c60ba4060855f12d22c9403d8f35025e0cfc8934969884211ec73091b501962d047ae86af1f310f4e31980b5033a087a1e8c42108f63d5a006c4f90a9a219c3cf885b040e034c3ab91bb0dd60d8c8e0896f12da25a44b58b39021e030c7e88f0114b605a40b783cb07a60f445928641027a04ec3a783930e461c8455186ed185e1604068823101c60394663802f0019470627c91bf8a9a3c6678c885aa37b02d460451bb90be20ac42d80d323762d3c5648f55209e0b745a0820f164946ee09f8a811b422bda8dcd12f07162b228dbc85b01a61ffa829c07b01c911763dd80d31076216c829845c9d4f15fc7388ea6a36b0ed481f815708a146ce08384caa36312bc25983a501ee185630a845097630da489a8bb0a35f173c86c51ad81ee12c28d5c59d0fbd46a60a390a8a34f16340c544b780a212da8d2c1a500e53bf63758efca3471ed41ba51a1a0363bec28a9120a33f0f34838845b90b6081c22d4f919f2220228ced0650cd5466e35285a4a3330dac1b78d14a32f1d246a45195914234e28c9c18503060c628c8c18d15d5463e1a38db2a31b1b3c39e518b86aa204a8a4c1070d9e0d148a490bea31316742cd889ea30f20fc3df81689dfb0d94546826b1dfa3dfa8c2c59d0c71460e1ac8c68a30314dc27c91350c26152c3e6885c9e8b14b47a28e6ca2ff14b40b14e57821e395c0b443c980da0f228bec6c10dcd31a629b8c68a2f71a343b7500385c6400a891c537224545e6030802a9fbb13cc7ee51778d5e211a79fc53d1e7d3cee2248f3a9dc70d4c08c8ee29cfb39f4540517590ce202c76451739d2203925b6cb6d02d945c61a784f91cfa4282188c13f062145be29d916b8d5e1fba8b0c25101c9455e05a834302cd18ee5968b370c762c828a3c80b06e944f60f3862ea2330c8c0b343799dee0de2886c6411c7d440e19b814702c143e6047842a8f7b1ef40b550f386aa3eca872c25106e9431e27c90468e2314ec38850af86723e9283ec4df0a6110ee1da903f1eba10ea7f7c53b0fdd3fb616f82c89fb70c9438a91130e653ece12b80c321b53eae23e855488773fb421d81009f4b02d40b14f978a6e401a74dce9b0edd3cbe2638f2e9f1b15140254f7b8182329a7b9c10f02d1147629e87350a3a10da1f4c5cf09fa20ac1f484cf1d753d6e09f834f20f93b9e1a98ee69ea3194c71f4f23874e3c8a423c539074e173c4234f2389e614e42574dff9bfe14c2773c119215d3aa61a1808a9d3b0ce40b24e9b8cf638fe37583651efd384e2ce83c0908f13f44234e0181120c7a48ac3a71c25132e0a389148097012c07a84ca908f12bc4238e691d0222ac7a8478b8f161bf26ffc7250b760c7c4cac6050855234612b8378907b09ac54544cd8186106429e8543027e0d3c38a816d09921edc2668828906f19047bf468981720c3a31dc4191f4903d64c380f48b4b140c451442f8a120f5c240840c81eb1d5431d80f5106e10bc3af8147031a1a242d282dd15ba2b5435786130a7a043c06082551eb603dc093816501ca02843cb87cd90321dc47f745a58ebe063434481470a021694087838b018209543dc87bb1ca21e6c09880e301ee3a6a2d2c10f0a1210b43778add15aa14f430986af0b4a3e3407b8ad302ca0f5c2408dff20ae369c44d8e3e8d132de45c387cd15b118ee74280f5106e10bc284875f1fda10b431d883d028e1c942508531082e438c88090eb020e0e94394816501423b9c34482dd15ba14f406082550872038c3cf88328d13043c3448add0c260954881911905020c8241ec10f15b20b74344c8850f720e2a31dc1470e4a128429883a31fda42a428486eb06ca) (ReplayFast.packedGroup 6 0x30c436854d0a2a1444261816d1f9644b27dcc0971d3d3e762638f9c9f3f14542a34f9d8186461c22f4f9986aa0944060824c9f2b14dc3e24a6d818621b42a3834910b61d3c06982070c8229b223fc65308fd3e4e8a388669eeb18b422a486d90da151a19cc147067241b2436ce9d10b5117606184f70a920f3442d845d040e21b27b3c2eb0e1d1f161c587c50a8d3d8e729812e9673081c0698b3884ef0e8c1cf845484eb09dc13a4f5998e603746624f458e4a046c22984510b3a3a9a78ccf451e313d4e44e90469e9f13ec16c8ffa9e8b15141b481749e1f1ea472880d310be3c3a78fc42122713c662a2817506660d847fc8273028e1c94854811b021e13ec1c98f1902ca46cc07b82870a9a217c728812f00ea02ec10f86270c661b942bf8f7f0b6e42ca78cc361066602d40444bc38a6e14cc5e14f0f8a8e14547894edd821e219c3cf885f1ca2216c0698edd02693ba600f80250742032c2394e9d840e034c061816f02da13447ba4e97821e05ba747c4fb208d11fe210847f20fa3b0a702c7ab0a9938060268f949253034c40c89289afb0b940ee431b86b62af2044c725028e0c7c18d808909c23dfa3d8c5350f6135de1aa82510182330a546c3371519302607180e5005e380a2d5c6a50b552f0616d835306ed2ec6212809e968318d410e4b3781422cae12880c101c5046e251811a95ef043c16f910a95eb095c8d74ae9814242b2315c62b0912113a570c3d302c92afe0a3815b016a380252dc185225125a6210847492b3051c74e44e986861b3c2744947821e3bd24a2c193053d24f629984ae917f129c25282789037219c3cf915e902312b4580478584ae299a39fc545001a05d2321c5e3081518ee78c9046801b1d8400645bb80f63d4a15cc71f0d9e0ae22d5c3a51e7d13a631a8f0f20d90f4e296814f08a90e4607b8f86801b13e431d904710be20ac00683690a8a0f4c2748e4d072244d40c68aee87230034392836107220f4c0a38333063e3fe485482730b56128470285310b761b441d186051af916ae006833306c23fe40c684f909d218ec823885f10563c344ae83911c9a0f4c087885d0ee2206429b875706d21bbc2a286430b562b84575861323023cfc78f88bf0e5e0a2c29091551f2635da321c369128916ae31d853709f2411c42e8e691dd203dc27484f90c76411c42f882b001a0f4c726833306c23fe4138818d028e1c9418f90a90eae0da437780bb03ce16ac0c9898b043d16ae1b486ef0a8a0284057820123022a1449d90e7005513a61e9863b06d2151435286af09d244d455f8ba489d30034199863b0b561a941e982f1031a2afc27445ab89f2190c82344e98d5a1abc35284f9208e217c728810f10c2224442e87711032216c069853706d22bac3098f1f05da0a9c07b8e67025e1bdc03d80790cda1e1406d816887a7043c27c863b208e217c415885b040e034c006814706661c941b08ff90b5620441e98e4d09d22bfc250853108422bdc7808ae509720a2c81f44e9828e0ccc3928361063e3fe4854827309d212848d985bb0a6202d421181f289d313e4823885f10563c344ae8e4d021e21743b8885b040e034c29b836115c213a47bf83d10daa2bd40618a5b02d214844b444e9927a0da4320860114b62a8c57a80bb216644f473043d3801a1c941c988110b5613e431d90470d4a0f4c42f882b06660ae457f86db05ba3c1c176881a87a71c9435282b906660d847fc8273028e42a44a386411efe136c27484e109ca1ba41b4873f0746108c2bf83d30175251e27c904710c222441b480bb016a41b407b82872246087c37b86090cc9204627c863b208e21747348537001a051c19983690952204477446f3818629b231dc00d06661d5c2a2863b1762391442f886710561e7c2d586f31c9a251c58082550182038c05091b2928f13e4722885f10563c344ae8e4d15d20d841b486ef0952183417680f7117e251612c80ba917f1c9478f8a8503ba075403e8c6e8de71a942d587570c761ff437982ed1c0a22fa379c2ed0d521ac424e800d06660d847fc82710d4a16ac08785450eae18ec5d88e4510be3944430889110ce1e7c42d8207028e1c9418f90a909f2150c4ac82dd0dee1bcc5798945128e252442691671eb216bc53581e71d1e00ac060864500ae37b47b1495989521a9419983691df603dc7b347d79c962f0231dc00d0eae0ccc0a38e4510be20ac31d8e4d031a1f5c07b860d020e2c0231dc18d0d4a391442d80d3028e0ccc3928361063e3fe4854875704e60ae431d88bf87162c0231dce4510be39441b484f90c760b7477d881181ee41b405d463b821e391442f8e5109f20bb43eb83930c751f5e8368a6a8c77252407b8157050e04bc7c38075226e0e940ee8aa3084617ec22a42b9828e12848d98107057213022d5c18d001b13e48df800c88b31ff4897444586b631a21cdc0ff213100362a2800d0fae18ec27c8e45088a216c42f80d3105639441cd80c11c9a043c0b783490eae25ec4bc8acd14fa0d0417486eb0abe1d5c4088ef30b550e6e060800d0c7615143eb84450d4a1d5c722885f1ca2043c4bc897b10b6034c22c84f90a8605bc0b483490a3604f409d839b14fa2b342d5c2e90dd6157c1a08757032620441538e7301ee16542d5812e8faf0da445f444588b2030408784f9208e219c3cf885d0ee2))) (q (q (ReplayFast.packedGroup 6 0x1d44ee48b793da22dc549808b065e27b455a873f21d62abc725885b01a63bf41c58a6a9527261c4f648b7930e1dae3b1808a80b301643be47698ed61da455c476b93da043c3b5808b01820d540b787bb0f3637b43edc10f227e200442d87db1c8a2ad23edc827116e1f6c16f8f24916f05cc04547db86ee095c3af8ab88f7f1f6c40587bf0116094437583651c7e19044f680c106aa3e640b78377033e042c7db4827904e22dc3af8a92916f209c4ef810f0ec6022c12b875b152a0b7c7704827904e1d8c3aa865b1e3618f40458257154222dc4f680f51e4b1d6c55d4aa181161d6c54fcaa1130e278245bc6130e01209e45b8f1b153e15143ad8ab7009627a228dc6b10d523c921afc2e3065e0d7a28cc519104e146c7fb484389fe210a748c4e508e1207606183cd021e20747624171821e03047488170a32b13fc03d8f04a30f27a44f585cf13bd46160c0817f03a93a467488deca1ef007c014811f21ed46061b182d4a2bb04fc80d51579ca6402a337c5950cde18e204ac095202603427afc4491ebd4546347876ea14721542e94225807a089284cc3ff01013f0607590a29f77166477ac04d078a1e843ef4ebd808e3eea595c3e101012c2e256803d0f0703ac3c147af821e140416f87ae961301ec16f85cf06ee20147868e511607131c762478989e61abc7728789223522160898884902f205c0bb405380d6033a027c053009d2bfe16d8ee48e371c6c3734aef80de047a572c2df1e5e3bd256cc72d04d92b2623e845094cf3f0407b812d025e1bdc84c49fd86920dd24acc5ff1d222caa4a3c1931d7917fe1aa8f12857301ec073419193fa17fc5818aef15b20644585875116121cfc15c895915fe251c7688a6692b31cfc0c8914916150ae658481911616256457f82b915de2b64533d1711591256639f894722ae299a4a3caef15b2392c42f8e5101ee251a2ffc1910eaa2c2a0c8caef15b2064416b888713f906465778ad913fa043c53380c122da0d540b782df0f6e1ee43dd8b091cd239443cd84bd15fe13d436f8aef15b209448a88ac905be2c2425e8aff0a76064407b812712b2028406f4191825e12cc03d86a503222b92215c5ff08550c167288304a2a34544584915d0eb62c0a8aed151161212f457f853b15de2b6419284ef0a96219c405834d15de439456c515195de2b644c389fca28f04fc6344aef95de0d244fe8361159204fc3b18b030eae31a45854aef95de1d8c5814aefa2a2451c5778757161627f427d838d208e216c0698259225e2b2419981470112058a8a8c763160627f48a38aef071a0bb419f8394a28f27f48a383690a8a057c3ae8b089e4f1434793514796061dac0258b089db718d476d5143a2fe1152133c18503020b32004c00900060ab4133855b8ab6068a89eccd718560f9c66a51399b6a0f9c62951378e7e012a89ac5950c6d37161928dc48973125425c8496a2331d0c29850318686097a7fecffd014214e43098fdd0d5e1f344554ffd8a7213cc30986af1ffa40c407b9118a15f051c857492b9256261c4694dd196ce287c0258b849b9f09440454c7798ee035c61b45fd86aa0d441a689ee811f1d0404785fd0a6137366e68dd10cba373a752cea5014d3f8604a80cc8bfb17f4231842a9f231a3c12f4f538b9e375a771cfe1075d3af612c90b303aa01946374a83805605248a14825879a030c54148098066425475e8e408d5b163484046a79ea62312305cf9106e917ce192834d06e509a6087850105be150c1a986db17823b8c3c588011012146c28f852102761ab435380d30fd22094134816f056e191430582370be544a623e89689b8b094c1a683749a5719b444a889d0a99226608982dd026102ce44c8dc4815b02b4059802a9143465445091991a5522b68a884c11146113428288ac8f47163c3d14d098b320f1a3d1c4ad044a1e8c35d42ff9d4234e417982ff1a113a8617982f71a1517be2f781e49a033a847204c9b993634846808cae9937326c119824519f1326e64f822d19351a7e34c869f05491a5634a82669c5b38b42a98d4ea0170b648054ec589fe3b126f1c42d09520e9c6f18c40a24f040c0578164a247142c4ee8498816f008c00a80b68a1714342858498a1df390c82dd05b01c5432e3e18e40a15b025c0fb4dff8e4a37fa263c4c709a20fba84cc4ff09a204941f7507d89f2153237ec50105be1bf2809c47108ea0f7c06550098c0607c27fdc35110253e7e375874e9d3b1bcc42d8f9f1d3900be0178583086a0f9c1d74ff3861a396a772c34b1dc905b609f834f02d93e7631a83470e791bce10380d30de53a762a3854d0a223e7228ace9d10b614521c6c54502ea1d741c685450eae05d276ec14721dd11b6296846c9cc313bc809493d89de24f25cac4f917292146220915c8c0b13c4804443f8c0a10fa28bc51710a1221616e888487c7044c1f1420f85ba083a481c4f3120537ee1728ff2922313d44884c098a7a432a59cd18508a10e3622c8f190e7e2d4429b8dfb12ea25c427d810f0a8a05d42168761071a39145a6885b10ce034c3cf8b391676398405c81691dba04f409d807704aa302259cc85b021e2ce26fdc10f0a8a05d478c873f164e3fec2a4885b10be219c0698e510f3e41f407b80c11bf60d0453d507d9ff6043c27d812e9ff701ec593486d9c5a38ac32e8e288a2b) (ReplayFast.packedGroup 6 0x235436d82dd05da1d5c47f8f970d4a1abc15180c9820e23aa018c2f90062113c064880d02da13340be839f0742142427b910500ea154c20644f79e36012c4d289aa899b00c422780c9101e133427b8f1b0eaa239c47985770af615a469388ff0da618dc47586af1d0d13de06484cd0a1200c4227880d073e0e84479825705be154c205840d03a2073c6e044cd85f223ba0b6c2f90062113c406833309ee030c0b680d3100213340c889c915fe1d544ea44cd818605b40698801027e0d3c7d9804b04ae0c945b68bc10142133227bc0170052009400f88d5006223cc40680c9089e0be41a582db102620144158e51073e0e8447785091e0e13dc552441d84ae0bee16d837685f3113c27c880d0a9a216c06982df10fe00c4479844f09f220342a6886710160d344094031901a113c018917100622034227880f019213e42a6885d0ee20bec47385350ea60be217dcab912550be647f916b157623aa018c0c90c8600c40bec80d089e0b7c1998025003e23bc0ba80cd01860b946514031889e032440680310c8624fc16f8501073e0e8c0be89d10c56123a0bec6db073e2bfc402882b22363f7435286f1137d00c622780c9101a0ccc00b8029004a007c27c80310a9a216c069887f11a900c632d83e106960b6c36d84f90a820e5c2a6885b10be219c3f4882b1ca2202c88d86ff15fe0dcc2c28113154a402c0be82b7056600c42d682fb05f21e0c28d849d0a66107429146f18a0a227a27bc0751dfd13361cf83a3129224ec8178904889f203c406844f139a032455d89c31c96133442d444f8eaa203440780c906662aec4e189d70a76113c45d84cd81a621fc47d444f93ae0c9438a839f07461cd430484cd090e113a064cc6d032a0322247c8ef009626a20cac107073e1b3c26040c9904a13dc399848f101a03245ca880f20c20ccc2a0839f15ea267c4e489c113560f3424e8e4b0a663cac1d3819510b6217c71a86f11e1a213409083ea95eb209427b8733101a03241998649101e123c8308af50b9e3b4c71d4af5933a266c4cc8e4b10b6081c199916711c91cce199880d104a03245ca8733137e3d6c4754733901a209406483330e66394c299880d09ee209406483331ca62e541cf83a3092e113c3048f5b15ea23ca729cc6d104a203c27b90611c121c64477811b0666007c7f084970186335a064c80f066627344e18e4b10b6034c47d80c902d931b6412880f09ee1dba2f9c2df0be5313e16c8ec4904b13dc406880f104a26844cf88e5134b095c57b482589ee203400b801f0102203c83083330af615a43aa8d2721861b4c41288fb11fe23cc475807b0b9e1abc636482590fe1eec3cd810f027e0d3c03d80c3104a441478280e50cc2274a27bc75f09ed13364d689d7099a23ea27bc80d101e0ccc27b89a10e67267447284f91eb513de6278733066613dc828885b040e03147d34733989e20344078e5320e221743b887330ea626ba399c715064a14dc4d287329ca7313c55c833309ee421c46949a58d4a0e7c4d686af12d62692627cc4f1c0b26a455c891e989f203c4e6804b11dd2aee28290d0956b1abc4c2480d901e0ccc55a899115761d542a28993073e0e8440685c70b9e25fc284840b090e260402588e2901b264c4cb8d27130a1abc29d8715189e264c4cb89850d5e14ec38a85690646022c0c9880d0e5e182430988e91301203635788c51182203441587110df603dc16b90d2989f14043998c4f1176133c06982071fa2238a693c50321a1313e39987711e292aee55a899106661924199898d1d3a238a55cc39f074602d47ba4643873e0e843214ab5956a1d7c4c646438a1212343214ab5957214dc3a98996901f203c3a88ab50eba265c29b8ab990d2238a55ac75b101e1d744c64aaf89de0652550cd391d42349a53ec4bd137d26ee09f8da08993043c26449b98dbe43da4dbc4bd1381203e407911d101e26cc3ad88ee936713ec4c1d04710ce202c4b0c34d064a4392407c75111fe043c33a80d310b612f44e28e4b0eb62742199c80f06661d6c4dc48e9816a09da407c80f13720cce1998983130e23a2407c9b7101e2584455c725028e046a407c80f11d1172e7ee86af11561dc47f7433386661d5c4dd43338ec626dc3ae89b914fa2a848758aa1028e1d8c4db875d137229f419985cb0eba26e44d987631ee226da550c763136e2584474813f0eae11144dd480f897a203c4d94a7d801a23a2535c10f23291886314862093db1424442492f81b2307a496c11305ba41147299054916f074c77681dc91670b647fd430582260c12458c0b922511f6e77b8ec48f7f0b64443430580f613fc16c830502691da63aa80588e3701ec2e78ebb116222cc740800b16051afe35f871a80b3016455a89ed0ed6016455a8769130e2aea2d4c52d089d01664f685a900b229ac0c684bd14fa203c55745a98b5213ec02c8a6b0fb629f43df88670a991f6e55d85a901160d3416f84fb04a238141bb45a98b5229f445b8c4e8b5311644f6405993da044c497892d0fb62ad427d8aa115762ae478784bd155e392c2d4885b027e04ec09e80d302de1d7404582d91e9e402c09a832b01f6016255ccaa1157627b41a98d9c95431f6c55a84fb13da22dc73e8a7c8fb727b4089876915760b7445b8a7d15020d643dc87db1ca23b1254ac1130db63c1c7b08aa49527)) (q (ReplayFast.packedGroup 6 0x1f0c00047cf8e7a1cb402c455b8ab62f4c3e787cb10aa00042508bfd12922f3c83a83ff1f422ffc79684470b5a301460086f70ba219744aec7491805252633c8000921705645ef47cf8002011c3e1cbcf0cf3035c06e8bd717be02645f8455b8f9621542ad8bfc8aaf049c2ab455b809a12847af844917fe369c1e185ad180a0f8437b85d48aaf098c5ee4389871212842ad4001894200043e787c30aae156e2c9858d17f6300444d8ead17a5155e00087cf0f860e26720803b006e2f745e9826382ae2f7a000cbf9055e128413187dd0f8200047a681a317fe155c720803f00662fec83a8bce80031284000805b1c8222945e7859317fe41d45fd426397f208a45f8826317bd099633c825e84c7098c5fb838917f2090c601867d2061098e5fc82af09c20b5c271819f05aa14a429384a5094e0c8c18f827917e60bcc1318265000a156a482c0410946129c04691788ef71d245fc446b85ae296a1c0c4d70a6102660688099120a0e040ba84810aa21d243bd409588e202542354099870202641b3814702ea03443a1846b0e92154c2388525121502661c0817507021d0c3a48905222203443af855304be02647e982e50326076204cc06b1d3e417404c846b08e124ee0468e9e926f1284298492b82ea120404044f189e23b5a492cb5916ba1cfc50a477b9eae1dec214862e88d7137c2358530920b24143af8936921724ac21480ca920b0e0412f83430702071412f80d11216055c0a68749124a24ec10e8595120a149421089490c2d24160a681752232137c482493b812e10fc7ea9012924b1d2448581570702071412f80d1124a087449d8421084e44d44a4c75502e924ee392814d0a62137c7ea8470924b1d2448581570702097c88880d103fe025c065806d1276176c4a484a10a4a3424492847092930e044a4493b812e032c036838104be07a40ff872523520344485814d0e92055c49d8525129305d4495c06900da1544495493b8e4a046c2388ea70b32177c492c4550aa61262485c381124a05d429284df1216034249bc38102e924961c081750aa2444449280cb00d201b4495c74709d5249600c8023004a02342c5490b8e9224162a9847091ab16c4404474b806639ba18ac74b0a610c4e18a831291a7009400f80cb177d22f63578f228a3711f428d48bb873e0e8c0128e5f0c5e10ba44cc3e718cd215e012801f0195213612882551321014e046846900a521162c185a70f4e215c2e947a3807a1e8a2ddc4ff0b75190e12a8642821314ec08444bf807e12fa41bc5011131163e2c78b0a8167140c05948259f6a39aa407c535155d148e01285228767164c1d9480d84062a3a337c5f50cdd08962c782248a370e8c28d446d8a4a11b204ec09d1329145e78b800c873b0e7428b4783822644ea3b6c25922491cce27f88bc8353099c0d446ff8c02459237cc4fb1ccd1bc600790e68c87031488b410989e60422315c4fb2341187e062861e8a47008c492451b9dd20032274c10709d1145627d8efa876700fc1d94511827e14dc19291a2898b161c01d9038897f164c771445d9ab610d46a943339ac60ccc32f86611ac10cce68f865d1a390ba65228a510d5e293a074ca2314361abc51040c983262a12018c55319b10036455851105d2032401883330a821d8c3ab896712f613e429b854b10b6217c4158e51001a03a449b8f55097e2592074c03101920ba428887630eae00344b3897b0dde15ec2b4845d12ca1b4c7b886af01ee0cfc17190d3200634dc0e180e888bb00c419982e90a221d8c3ab8967021e25ec29b90d10a0a11744aa44bf873e12fc262850512a900363b1800d12cd144601882e90192261c4a844f7a1ba0a5c86244cd8db6044c42644c5954a3c1c54a83e717c905b60b6899a897f393425f889885d300c445588da81930ba43ad80c885d30ba401888ab12cd116e27d88b30f564142227c535098a133c22d854a85d30ba40648759089d12e6433879f01c1113e3a88545092a007c01280cd066600c42bb85690c6e113c36f8725018a336425c88f3135614d453644b98972145474e8349106d12e6473861311fd113e2b485770c6e256c4bd88db12de030c3098cd8888b1434208440984a20be61a8884485d322ac018833305d225bc46d86491d390ba60188ab91215032601888ab12ed00c6064875700610326064880f05d227344eb891d11f5032601882f90eda113c06482f90096381217cc0c9027e00c417482f913921d5c22289d485f30ccc17c82e9019200c44078333004a007c3ab89d10812171c70480c3137603343dd879b097224fc4a086a5099912e64e8839f0af60e842b48363119e01d420885050da60d6c2668cd28813032489782e900621d5c4e885010192203c1cf857b0ad21ee44158f0d08121a943698f85044625744ce44098f7620ec3dc8f0d10561edc73485010666009400f84cd0df21bec26780cd0186257466e8cdf225a267420484b90a2230b47f489be899b0e7c357896b137d113e19982f9819241f442d80d313750ba63b1803082fb270435789d482db1abc4d140c981921d8401840c980621d8c01880c90682234a064c8ef11e613e4018816d0eae0ba447f87150a6e152c42e877111a609640c9817d0e5e1a9435780c9054d05f63048613043e02d4473416d91de00c417880170af600a4012801f04f2) (q (ReplayFast.packedGroup 6 0x45fa81cb024508660008bf50432048a148c1bb17dd09ee1488214844b011c8d540eb824600045fa80eb17f608661128bef0396048c0238005030e12845f8822b17ae086405b83c6843315ac2ce890504310896091800103762fd207ec5870b5a174a075c005007604a45ff85871c821f243f087c70f4a048c0008bf5030e12b411283e1039606ec5f88bef04562f5c7e9804101fa03ac5f9827b042904a6091800103a22fd2091c123060e2fc400081cd17e9048e1838bf102522f3c5ff82b107c2048c5fe8bd301ae19e45eb852709c21a3c7e2849685632ffc5e780331cde1f2c42a8587060e2fc4002852709c22ff41588c030b4e174c32e8c0104222f4c33c874e85632f3c1838bf1025200140008bf50946128425384df09c6135c33f82b117ae035c5e9836f093202bc05484110fbe06d42b590a485630c1c5f8867f17fe2f3c0198e6f0f821ad4094800500022fd40c384df09ae11a4816849706de10445e984470cf208745fc81b517de016c7a682b105910c1e5fe8bcf060e036c5eb4307979e093c1be830717fe0db433b83e102522a5a1b6cbcf049e0df4183836c86fb2f3c1be80dd17a50df65e780db17ae04a41be8bff06de0db433b902c86db2ffc0008bf5180608b41b6437d806639bc06d8bd70f9621542c390931806014c5f785ad04aa174a183c005030e048c183821886df10b422484bf17f50db60de8bee825304a45fe430789420f841f38bfb088e384a118c5b7046104a62a98bde82471284094400597fa048c7c88004824700140008bf5071e2f7a04ac52902c900160008bf517e2001404a8291180902565f88095000a0d1402c4095800a02542c8800117ea062c3e087c70fba1e941478bdd0076048c164c27b17e5048e5fa828f17ba0e1c045832301d63f0407e82c90d5e27aa04ac00105de2fd2002cbf700022fd4176808b06da2fe44ae800517fe161c5fb800117ea0bb4045818b0f9621543b987c70f4a1f043ee8bcd0cc2169c81b85d105ca048c352829705022f745f9803b012a03ac02c832501fa07b41f18fc682472fdc2508c05060e016439686af1802048c555430789fa2f34293849b09421cac39e876902462aac0c88ab10226392c799885b07ca1332091c68717f90256395873b0f4e3002002cbf700022fd40028bef05da022c1b68bf90e9208b46014005800206f45fa400180022fbc0918095000908c625284a30b2a20ba04acbdf17e206fc5e780dd024e0dbc5e9400582462fc404a8bf706e2061c002821701160c1c5eb8bdf17fa0e145fc8edf0462300a183c22f04cb2f7c1c28bf8800b2f7c1838bcf02462fc45ff858703161f2c42a877304ca0c1c5e7812317e202545fb8bff06e2061c2508bfb000a085405d400580022fbc0c0890502ae2f741be83e117fa112c002437d82462fc42c3818b0f921f840008bef030212942519037044a300c60285c113c50c1e09182d7030e01d40ee4123860e048c601809517ee0df41b5877a86fb00045f78123180606dc5e785c103020b5c25284a309be138426b837d0bea15fc2ca859b0b3a2ffc602870f17f6104437b83e716b90df60008bef036e2f3c04a81870116155c10e437b8bea19621b7c15717b9048e320800117de149426f81b703722ffc2d3836f0cb619745fe8c01024611e41bd41238a4e1384091874e86f72f7c26f84d70aa6125424b844708210dbe5e78033114a1f2c42a85870ba2174c37b83e107ce30145fd84b705750c1e1c98bde812b02545e7890b0577049c5ee4095812a00040db8bee812b2f7c0ad809482530f841f38bfb1e762ff204acbf100022fbc5e98095037e04a2132c0b7008e12847968fa1078e3014216859d0dee3004331907f0ba108365f88bd3025303745e7409597e20b5c0c3809503b902de1ff8bfc812b2f4c0008bef01b22f5c03285270a4a128419f834301760dbc5fc80d122221d244958094800b149426f855309222efc24c40018002128400285930b1a161c5fd8c0117fe226c83a87c317a5001600080b7000a048e04c8bde800b0e2400282ad17e6000425282a9094e09e41838bf705e21f1c1bf877517e102de5eb824518061d240004005800a2f4c1c487c10d6a000416b818702462fdc05b8129179e42542d88c0305762f5c1158bf106f6083413242bb9dbe2ff2094c1cf17e208ac4e78bd6816f067c294852717fe16b47a6909500ae017c5e78bd7011a241406781d506f6083405b847f04bd048e5ef8323000a2f4c1c487c10d6a055c5ee846b024e2f3c4828bd700be3d345ff822b039e2fc2002c3890ab62fec01f87c90f8e1fc43d287c10fba1ad400081870142252400282bb180a048c1548bdf02520c8c25082e10dee2ffc05d81cf0429048e5ef894900020e243e487c10d6a1f743e387a50ab62fec01f8005030e129c252812317e609e4178837f02520c9a15dc18700020e243e086b50fba1f242ad8bfb007e25243e387a5000a048c5f9832301420a16294828b02c904a61b88bf101322f5c122895c82470ab405083230a5212840b18123042a2fc41b880ba824702645eb805f039e3d345ff400597ee2f7c03a87e1179a129424d84a706fa05645ee82bb060e0a1413c8c05055212b407e8123025200140d18f4d0b6a16cc26a8e8107de089215dc19f05ae138427182d317e60ab415d81ec9293) (ReplayFast.packedGroup 6 0xbb43b644cd8a021332417c2571611205e6118c7701b624ba406c0f703ba01d409647f9818a28ca3f8c0c1018a29023f3c2d9161913c61d083a309e11f4e7788f6c8f7b0d3c3de47cf823a069416947c38e06398a3d3c251069a3f6a3d2c6e31ecd1e8e25091890c2d1dee239800c8ee7189c833473d85ca20f2337c66f054119ce0f48216866b0cd433946bb8d4a3e2a351c4ad1bb919e640189fc8ce7064c545866f9c920a7a31cc1a703a9186e319908a8c0f11f479843078e4642b2147c3a3051d09362b78306833f01d445b4189818a0934072866b033e01d40c44585818a3f62183c5750cb109ee129861304f50686128850105be0d4408986db060a0ddc183878b100220143f4882b1ca20adc87f900b034216143038fc089af135c7784607a1461f9a2fec2db1ff5117e32480c50cd2117c07186091e4117be8cb8d5c8ba70cd44a245d1884e181a2dac4cf1171048e09182168b67227472145a78cc635622c7c5730af219622abc22f048e19a21c2c3850aad126e27c849a88d711ac2a3455b8a5611422abc3931b8d0c2e185911a89e311e400644db8ef21f4c2f744d58b8e42ca25cc6df0e9d1176224821e882b10545d18a3508ba2d8c3ae8ba70e7e28d422e8b6309722cb405b8a3509722cb40c6835d15d512e651a8415174612e448e8ba8897328d422e875716c5126e2a687ab1025105651a84150ec62d8a235c2571f251176235845c88ff2cdc83d446b882a2e8c2358ba506aa094c2888b2d0f7e464222ec45d175111ae4c38759174d11764c38751174d10563ad8987174d0c4e04e8312867b0cf485d43b3902e0eca200c4d909b617121f2c0f1023d0e3e1d083a308e200321c4c53909e10cbe1d3826c835f06bc35d41a3849e036c7ac414b8ac63f2205bc361065e0d840a58cf3016e35343ab83891aa21cb40d1438986460d840a58cf305da34b41ca81c3053a30fc0938ce082970d841978361016e35342c6814a816f02dc1b8c36106620d7e12c903482970da41788370816f0d845f18725016e17ec0a540b786c20e2467987570ec218f42168d0b071e17d433780b70c72158c2ce86591a8e0d7c67d8d49046e11a4653435f86c2352c392835f18de019425f83e7187d0e3e1b087251c7e353c11c823f19f641bc653438986c21d843ab859f101a18e468585f51a9e08e41138cfb035a345a197c32f1a710e1e0a3831e86fb249c7224379a0b639121b8ceb703150bfe14f8f9b02c2006c76e429195420bfc14882f51a090dbe36d90fe86db09cc351431b8972392a183c25103e70d4477c41f19ca21e0c0f0c0f7106d052e0f981e103e2052c29842c98bfa0b241ab835d14050b2618d89f0857b0b7c16c8a68826b0de409a42bb89fe3c347288fe507d50ac668d8c4301ba31f2155c7911532229214dc599080213ac2f38507078d0a6615e84ea8527117463e429185fe3492147c3a111a60032146c13f23050a0e20a872e84fb0954660427ba2261cd2132c34d1421098e1aa834d1425086610a8058841b2ce431e41ed84ae27a20e0c58d1a02186a094c2ef0bb9048e153873b131503f61788e8281d7306460d86f7181502de2fa859b0e7618e202dc2c11edd00ee3399078800b1644720400180022fb401d81c9000a2f7c0ac8bdd00b62fec5ff800117da128427084d705360a346028bf50e1e12b437b81931559016e0008bed0076128405b403b800a00045f6803b051a2fd201dc00117da2f3c002829905750016002826300b5001602d8bf7000a2fc40008bed0a52149c2508bdd007603ac1b8832517ea09f414a8321180a1cb46008213113629d42568bfa81d703f4000884f17d900ee07e8bf7000a2fc40008bed00762f74091800117da09f45f98527052a301439e805900b600040758bec82472f7402d800117da128444d8bfb024609f414a8bf30b1e3012091c00117da03f45fb800517e213842718bf506e2048c1448bf3025206c45f782d3055a1cec56e412997ba2fd40938bce824704a45ee40fd97ba00045f682ed01fa0a24091812997ea00045f684a1024e2f3c0948bfb016f02dc3fc4129980a00045f6852702521cf40d1c19300b104a60008bed00b6049c5e78bfd0426112c0e48fbd17fe0f8437b87a2824730141b4805b17ee00045f684a10e5a300410980bb17bd03f65fb8bdd06d20bb45fa8bf304ca0aac179828303d903ae250858f17f602d4457405b81d6016c0008bed0a52064c17681b1039205945ff8bef17ea00045f684e109c6135c14e8287180a1c3c5f982d30dee0ab453440eb800a083202dc00517e22fdc0008bed012a0a4c01dcbf506e2213a002c00117da064c0028bcf00022fb401d829d17ba07040938bf4807700140008bed0a4e128426f84d7180a00ec0d681c1038a2fbc5fa8bff0b0a1bdc02d88af0ff2104c14c844717ee1f3c600405b97fe16b45e7805b00022fb45fd83e70baa21c435a81a3055a0a1c5f9403b80022fb401d81c117e900ee00282bb179d001600081c317d900060008bf50246072c01d8bdd00022fd41478005030e098c10a403b824600045fa81cb00022fd4091803b17ae2fc41158290807703ac602803b02522ffc2c38123000a00045fa818709be135c10c8bdf05622fc473787cb10aa09ec02089051fa606041f0905717de424c1b780fd1806196c2a9902c8563)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ea6396860c90fb078c153887d042d048e0f18122974b010c153433d99c60cf2358c3ab0d6224f2359c6b31f852ce636382a6966f095406280e495ff06140bf82a084971974331824a95d319746ed4a9f830a15ac0bf857d0da60a8218bc56f02960c5a537c07506f929ae2508ef094b7064c152499585de20824c5c23301c1250e0f1889d8aca067431490ba907330bc7cf86010bea085a40ec6a50fef03dc153441f90be20ac16e8f070b8e107a3f9c04721310c5e0f183168fcb078c7cd47bd83c6250a3c1c1351e851bd609a90fa806b078c01a46e785ba29ba35ec58313291a7e08e91a48d2b078c842466f83c64632305c1e30fed14660f1869e854b078c15242a383c60a8a153c1e3054d0a860f182a0853f078c14f445f83c6296a20fc1e31fe909ee29e827a85ff440c17f41f183c607c2064c1e301910e760f18782868b078c337434383c6380219fc1e31315031e06390d2866f0db439b870e81bf049c06f43238a0a2212180c25506010c3e05c830f1b7d0c0633586690b8e18240ee8ae9043d078e1a280c6822b0e7421b40c796720cdc06381350a31031e19f8759067e0cdc57f813506862ac425e8343026a0c8c12b81150552117c063853b1551045609a8a6506460d2c1ba880101a62a0422f40c7827e0d3c38a87bd21b63f6c1ba827b21e6045406388010fe6435c18081e3083e1f9434a433f866e0cfc09a834315650cde35e87590686016435e8aff0dce14dc25e833706860c8c4ed8a7914ea13bc12983550c151b9e57f83430a6e0c8c27d86e7069a182a373c53709f6152c42d80d310fe07b235ecaff067e0d0c19b805914f627ac288c2510a211a9e0688ca88a8314dc2a045b58d7a1b9a2a0c6a720750cfe57f833f026a0d0c02c833714ee447422f433f867e0d0c02c83430116261c19b90c710ce202c2f989da8a330d0c19b8a7688bf04d41a189e6879b127429d8828859f01ec4158f0d1ca2227449c420d8d5e14ec7ee82cf2075056603d84ff05be05620adc3cd0a82140408780c3103a29ac41c86f50a310566468871b0b9e16d4402406780ce39e20a8c53b166d04d657f8ba502a22ea412b875b02b201d41918343066e2a7c12b82df026a234440188050ee220ac728818f09a63cbc7ee86a521c610546048a0a82a32ea412b875b06460d0c19b8151153e0b7c46888051e1a39445d1882682a30cdc1a18ba904ae1d6c3aa875f02b201d4191855302b605441068bdd153e095c16f813511a220044028807040e20ac728879b1122063c2698f2f1fba1a94871845f147d2f7612b8bdd16a22e5452b4bdd84ae0b7c09a88d11486200440382070f36224422f443b890e10ea5ebd1011fbe018e03180671cf52f4e28082df22de172c46284d31ffd2f3e0608c9e8167437405983f71d61132629e813f09912f3606189f097830b740c84aff867e3aa20acc33f02b23aa24a3c947131104ce2e7807b02663aea539c07b145d29c6442880515fd29be36d8f28924f3bac46842bf8d5e10520accba50ebe1d6c5d482bf0aa615440ac815102b60cdc1a1872b06d20c8c12b8bc1153e0b7c46888011006201406982070ee220ac4938b95204e45bc4ef89e1207e2792493c9db14de44dc087892714e208347e78a72953f29ec5ca89ea857f2ea45d2875f0eb60cdc1a1832304ae2a7c78d8827179a2e544f5918705be0afa5e6c9db130e29ea54fc3430e5618f454f8c4700f6209a54fc613153d2ea63af875b066e0d0c19189e9156e3fb453c420d8842181c10685f5175216225e0c07b04be315228ec8190ee214725d4c4df1d850afe12b807b187631140e68c3685330afc14c4ba7911e19b25d1c2df17452e961a187689747173c03d8b02924f0f2c267892708252e5608787bc96db19c41c74b63986e34641f38d1c96730d0c02c4b378a7a10524c4c53b131104d628082df021e04d2596ccdb01ae3252585cc8501ae32fa584cd83197208fc6b74af59c2a316c1f38e0c8ef70e841d1877a957305d40b34aaf955e30f233bc67715712a165428d1495d70f8424c4abb9c1602646a04ab98b6e2572557cc7901ae3292444c06311112aae7888db31cb52a866cb8da904723862486c60112192a5e291833903ed2a5687c8a66951f07542e08df8950b2a146524a8b82ae2322169c87905a51f8e06687e300d20332542c0db1879124e1f0849294db0f841e24a699e96424a533c14f0a6128d64fe901f02ed248e3008922946727f480f908085570aac05349fd806e3a62491c1fd1245278e8329050932b197484843af80723a941d742af855e3d324bdc3e1092125762348e769013163440447db8182031450c437382260b643ed837292932bb40258b048f7b04fc3de409b8bf610fc04d81f6928f1abc88f4945942e184c5114917887e245a495c07b09fe3c34728892a925f2c5458d86af163900b638d84d3005924ae7df8842924f171c87f47178326096c0eb455795323ea219ac26b06690c0e304855683c71c5c0f1830285b70b6c24d490b86a2241636d82db0f15062632481888cb3052c67186588a230d3c28848458cba2112469c38f208104a6363812891730d0c89348b78dd64602452c03311490db6393836c8a470064291464f809a3d7a326c64f0c9a194c006857e913b13f45334269a13e09a2427c2ed128d20f61f08de28edb) (ReplayFast.packedGroup 6 0x4143e9856304e90dc61c2834102361d8427c830f208e217c7288f0d10561cfc05a82ed031a0cf438a8371148e28a42e7893900f6131c35281930fee210a1c2cf3d023606343b08341061e02d427c904710c22244433879f0e7e0bb419e871506e2291c12a88cd032628fc324825906010dc627c904710ba1dc473485370d5e0cc61988710867b13e4187904710ba39a439f85370dde0bb450586af0966064c4a980f7067d0cc6257872f01ee0e943048ae0862f057c5d5430f8682046c1b1835e85ff24041c542879caa210a08dc7630235097607d80f90ef108160a187e483e30e2440e8f2a833f14cc3098735086e0c9c1d6877c82371d7408d415d816a0cc4836411b833e05741a082ed03e22c145e48a4f02362d2454087150f6e1dc40838205175a1ef429e86a50e5e184c3b08bc4840b041c14341f1833e057408d84fb03e22c3452b8e7d16a107c60cf84fb02ba046c823885b01a607c408d81070942081427d904710ba1dc429b82ed08be0d0412e88fb14221c5412c81930fca21f400d8021002610fc0fb830f1e39097627d91b7208d081608d835d06ae284208dc10705da117c2508341028e2464392836107aa0ce445c827304e2046c0f487bd1bfe2a0c3688db11f5d07c660c89fe833f05740f8819f13f60d04176804b05fe2bb20cfc1f102ba0bb416e831714a2041c102833d149a09740c982a70fca1a9400d819f1f8d0cf608382dd0db61c6c5158505044640fc3d08885074a28dc352882d11823cfa102c10706820bb43b0836123660f5419c8a4d040a07f451b825518050c5e176838485ff02d408391b3050f41b40a181930fc907c60ae828703e2280408382ff11ad0c3e2c5872314cd0bfe27c904710ba1dc440c885f059e27cc111903f0f420e945fc89f4850f05740f8828709f2411c42f882b1ca20dc2143c4f9209e28c428281f5910a3ce20f8c15d06820bb439f81071bd2064c17f415d861e07c48088a4f17922ef429d8b0505da2a7c1a0835d01820e2c3db87bb0fea39a43cd825903260d14130815d050e2d2418b81f51bf2077c84e80c8850f27341a087250ec20d841ea8273109e2f140f48ded15462e620aec19304b22c141c587b70fea03041ae8bc905da1d8405b8395178a2d2418b874904aa07d46fc8d21193e08e40ae8cf883e30c3c1768a9f03e22c1c57e828713f50ba60c989530c12451419f428780962bb405a810f0a761abc1438ac70e2a44bc19e87b6850f24fc1a089190e4a0d8419c8273050e03dc488807b04b2213c3398ae283e30c3c174811305da0fe45fa81f10f72107a174c2dd0db6044c17682e91db23f1c07b80751835107e8508c0102dd0fe61768a9f068224643b0836107aa09cc0f4838511de0ba45268fc7208601d45158aa321650e161ae8a6107150cf63b8887b12a50cc63168f36861f404419e8bc30a96216c069830f161a0e2c52b430f867a40445e1854b10ce1e7c42f8e5110ba39a4176841f1492401412c8193068a0c3c1fc8317070a294c4a18df9018e178c198438585da2f0c2a58193062e284443088910682064c12c89ff14920bb46fc825506ae171c06483850cda03dc5d443f9a00a23ec1768a9f06821c941b083d504e6213c0f480c915460cc607b8a73025d0c3e0c9825906820bb43b083950662294c3a48747062e22fc12a8c051bf2346c18780c907f2326c07f8aee883f0cf48088bc30a96218444888670f3e216c06983410ace107c1c687610de130668978aca8de32bc40c88613119e21dc53f441f85da44bc20f8aca8acf0cf48088bc30a9621743b88e6910320a34378838d0ec22f0c1768c1916862d3459981930c260d14289815720be159c4a9451383260bb4153833f0d4a254c289872e983703248594c1986820bb4392836107aa07a442780c9226a055c4a946f186820bb460c841f84b2453a19ed01105da0cf439f86f11402292c7258259083d1bc619e873f2022411c42e885f10321dc44158f0d1ca20dc437888d78ec20642378c37113f23dc407b86af11ae14dc1768a9f068224e44f9825903260324859807f067e1bc4736895320da02847f889f486e33c1c43b8aa4867b40441768761067a0dc452a8a0105ba095412c8d1286e3306c580853310d20dc45664c1b9cfa0dc43088b44867b1d84808834105da411c42d885f01a630b461189f903223dc4357825504b203dc69183310326059c60d833c985b0d0417682590ffe0e52611c2ed03e20d247b54c1b84260cfa141c6130506414260cc7c51421302e5d98a570f622d4248bc91703ed19ce2ed8aa30c3619ca602cdf90bce3b3c67f4a6183e21ee213ecb47180209f220fc6db10be298420f44b5896a210a601c6131b852fd65fa8a0d17ea0d74563433185da0cc48a74c01818228320a4c72502920c7a012c33106c21c940124bff8a6a14cc20a4bfd82be28e2597cb49165e28325fdca5100962eba597c04b165d2cc60af8b3097f31a9479f4bf7941e3cfc5034bf586ae0d6c4fd46a39baa1a8c672445d888e11725f9ceef09d512ce27a84b297e329445d7804b17912fbe89085149313148409e813b1fce2622012c025003200440108a8297db3c648574be5987a312c3968c469507464c541409389f6043c0494be389f6043c7b18546907315942b6883897bf24ac42f42a385c60a8a5eed19d0a95)) (q (ReplayFast.packedGroup 6 0xcf648d891f1daa0cf40b1855f1cd90cfe0f1816102ce148c297833f1f3e3a5468342ed827e140416e83591502406c3dc80f705da0e721c2c18d21d61d5c8818a65016e016407b8a8886e30dc40c68a77070a01643a8875315662b5c57b438586e2063453b909f06be2acc3ac8ad686e3299416c838500b20dc436b438594ca1d447448ab286e30634532836913ce022c1b8898715650dc604582d905de1d641b88e7f02ea344a1b8c75915ae022a1afc32517290d067d180e6867f0e6c04586eb06c63674559804b067a02c454e433d85ae246c48f804b153a02ac8a0433785de0cda198c6af12150c3e3b4850102e61abc4824173816e1d7c0b9808b066227a412b833d104e277c3b4872b0aa60c3c19f863d0e010cfe4ef83b522010c3e304861313c20ed4187903e82e70cf40b98826867b1d8c04585030ed20b7c19e85cf02b2095c01683e90e5a2e9a19ec3310ebe27a2198c987011605cc41383e10c7e04d4083910102ce1124464430f82ae115a05bc0b715521dac4f2810f22da02dc55482df0eb62ab205bc9e5016e2ab46ce80b7155a0c3c53187511f2a0162187c0b7155a0c3c18bc75100b10c3e0c6911d14e902de8e08a75016e06341ae8a62816f0c0439f875700b202dc8a38a748603261c0454275849e09d485e42e9816a2d02169cb1706b62872162c18320010a8e1518d6d047e32ca151c245047232d213ecdd715d2376213ac6611c79096650b873f16d1086e2118452843341648048f9e80530a2c3e74013802600a407782d283531dcc10f419f8e4245f208dcccb19920ab465e40d590ae13c2012c7570049013e8b98e96804b1d8c06a8025009e1d7452b40258ec21d74027811b01aa294c5278e4510ba2184448818d14221c543b88537004a28ec309872f0d4a257c52486ab0d660d8c433879f11f223d412a819f14fe3e0c52086410c8e19147cf88530a5621c483b80b91bda1752012c04f01aa294c05a811b06c6013c06a8a4f1c8a2184448834104aa067c52088cd06be009413e419f84aa3914430889110ce1e7c59b864900ea1354335412390d225ba06ac12301aa013c3ae8bc8833b02bc16240d58eba048c027821b169244bc3dd88910f361edc1ad813f0e2a03042a18761178a09546638b9901aa2eb430988cf10ee19b206ac11b06c639a402789cd13960d0405a819d1e7a2ef4808853b079a105c0cf80d108f60f4422891b10caa195c1d286a5235a03520cfc393198506761a0811b06c60bb46f48ca71b6621e474f88b682471d7427d804f0246046c1b181a90436302a06ac2ed054e0a8c0ce80d482471d7408d83630ec21bac0d4812312be3bcc1b1818d05da099c1a08259032642ec2bb88388247046c02783630a6e151c0d4818d10b6034c3b08369024614dc2a388670f3e21743b8881910b6034c08780c1225e457c467816916662d0c4ba8971014601dc28f85210276067a0d4c341071a0d7a091d12f1699013e02781230682046c3b08bc706c62fec05a8a51031a2d2c12c819312a6456410c412382360c3c027873f11fe23f427c83410dd60d8c3b0812304b206340c988390352292c4af8ef3217506a61a0811b11fa09641b188ff032620e451e85350ec229542a688611122219c3cf885d1cd20bb40f88345146209bc55190b304aa0c0403a80e50c82192405c8f9f2266290a091c4f902361cfc1a0854d10ba39a41b188ff11fa1bbc17680b5004a292c2998259032609f44a98839068a18cc137857f154618e2027c04f0dde046c1a082ed06d21bac1b1876104ce09d418b81a911de28dc309818d165e1c54091895f1de60cc2091c8ef05da0d8c13386ef148a430407b8259032620e4091833f20d506a608d830f009e09d41a0876105da0d8c13386eb226e26a41cd82e912be3bcc36086d104b2064c4a98839015e02a40d442e985da0d0408d830f009e0d8c13a83690ec20c5c3779137031a2cbc4d48267082a1abc12c8193107242ec12a835b0ac2374a13ac11b06821d84027830f06d213e429b873f208e21743b8821b17fa0ba4083895f0d4a09d438a833d0e5d09d639f84f9208e21743b8881910be09d48b48bf685d30da408d804f06821d84187873f17fa086c174871509f2411c430889110be394442e8771103214dc37782ed067a1cbc357841514fe09640c985130b8e1bdc406433d85da0d8c13386090c26239c198c259032620e485d42e9809e0c3c39f83690a6e13e4823885d0ee220643778a0716620cf430981570a25086e0c6811a809f0c3c08d804f004b009425083630dd602d41a0810722961d3c1c986ff22a5013e08d804f016a1bbc176818d04362834522871505d109f608d876106c61bac05a82ed12a6157c0c98633067e040c437876d0bce09642de8dfa8437046c187804f031a0d043b0836306d209643779011016a086c38a912f0f6e01c40c98bbb203a423a10dcb47180209540c9901d196e09f484b8c7080e31abc29d8e690ee20cc2027c4f9061e411c42f885d0ee21cfc29b811b0ec20e141b8802504ea1c54083802506821d84176836304ce1bac05a852302ca452c29681430e9e0e4c72d85a3042a086c30486270e5e1a94451804f09821374168839f088e22dc2c581a900e2437a13aca05059e283a012c4a106821d841b182ed028e2464392802507aa0ce471f88ab03d2) (ReplayFast.packedGroup 6 0x265215ec223043a13d429982770c822f742e382690a9a219c3cf811100b200941cf807500f6277489189990ef6184c05c89a301c60d1c050843507222ae213bc22302220e7c1c784f1093202e41be80750bca2772134c223043a13d42a6886111220e7c33686690b8e19041c784f1224602e4537422380b200941cf898d04ae09a411188e904ee2314461879d112219b433485c70c820e3c27886892245088e012898d04ae01640ba88ef057a259c1af8222857b0e8c2bb84a30ad242dc857863684ef00944c6811100b223a44d4875113a230244b3818d137109a602c860911d226a430982238ea2274210eca7d00b200941118219097a261412b821c8447009427d854d10b609a411184bd082909a6069839f0d8642e44c2896510fe23aa111c223097a2712111c4fb0a9a218444888670f3e0444012839f0c2612f44c282570cda19a42e3864109e202e40728a9304390866006839f074602d480641118a1a141c2768059004a1bbc1cb8219119626444c6898512fe14cc2a4807b10be219c728879f044602d40f18ab901ee24ac3d6812f07520434089811105c21fb418480bd1bd9088e286802512fe005c00f80810a0e0e7c28590b118c5086600b801f0a1a0204283839f043227044cf807b0446142c74989aa8447143410c899f0a0e27044e4853300f6016401280b503c62ae407b8be311e5086601281750431087600683a30742266c4df807b1c8a0df4433886101721e7c44884790ef60ae43208499014219a430482768433095c00b801f0a1a02042838059073e08644cd807b186e31046218499085a02d413b83b3041630c210cc70500b208640f180f704ae005c00f850d01020e7c384870d043a30dc6208c4b0956088c41e8035093202d413b8c1f041607fc6188c351d5a407c4fe4223933a2f8c472421d802e007c040857100f6064c4ce81d90a66151c42d81ab01a61cf44aa887f11c908663868820841f04d40b141ed868e01620b9c00d073e0e8c56440bf909a009601280588177087402cc1e300b102de05090ee811713e418590c681130d2c20e405980b20634044405983da022c3ab805904d20af405b875d13d602fc0b9810709f6411c42e87711032216c069885f059e083c81f87a1044616ac4f040b7857a09a40b984fb011207b4045875700b2411c433879f10ba39a41b180b701760b8c6ce839513d6093c10c87111a0e03dc0938340857b09a40b984fb03da022c3ab863b00b109a60b984fb011207b4045875700b2411c433879f10ba1dc442d80d30a6e0d8c4ed810f018205a409c8521027a0af405b80bb05c636741ca876114f6093c53c86af1f1e414c3598269075e0de215ec1ed0116276c0b9875d14f61cfc180420fa25e277a0f6c1ed02e6083c12fc10f0ffa19d2107c1ed041e0da415e88671016373c12f42bd82e613ec725904720e202dc02c8fb513bd097e1bb837505be0c9418b89ea84931e3c82341ed93b6083c8db81ec841f0d541a689da83db39140b94089841e092404481730a8a05d4045835106ce0af402c875304be373c68b40898492083c0458351011201640b984fb208e083c124808b05b245d2044c1730a8a083c0ba808b04920b6427d875320f63b4404480f70692402c3158e5103da0c3e40282f8857b022c0b984fb208e219c6e7880b05f109260b9824914b20af402c8e4510ce1e7c107808b0a8a27640ba847e857b083c045817309f6411c42d80d313b20a36087835515350926107808b02e613ec124898300b10926107808b02e61d4c3c28e4510ce202c1a683770ea20af2107c249041e29641878359123a05ca107c30f051a083c0b984fb064602dc3ab8059208e216c069830102722122191c32302e50c3e146817313b20c3c05b832394ba0d62187c28d02e627641878505209e277a187c28d02e62764442885f218e0d62146cfeb0492317c18780b702e612f453d828d06b10c3e3088172841f09240b984fb041e0c3c52c838d0f62297a187c7d102e5083e1b480bb1fd605cc39f89d9209e277c282820f110a41344f0424986d205cc27d8249061e02ec4ec87570eba01644f59047209e217c19189de861f0cfc3ab830f00b10cfe7f5824986d20cfc05d84a1028e0d84124433f8eae016418781730a6e317c3e28172861f05cc81280f71ee243ac05b430183c643a2176cbdf20e10a0e0f189bc8333066459c426989de14cc14140df8142037a0b9c2ed0ed20dc40b9833f011604d416f8ed501ee09a4180814706ca02240b2430186e20bb419f808b0ebe1da418089e9213e29e2180c2ed0ed20dc40b9833f0116261c16f89db064a249c8b7426985da1da41b88173067e022c16f875f061e0c0413489d90f12276a134d09f120e242452c825704d10c3e3b481730d5e27a40c883531206393418788a901b6034c74b430185da1da41b88173067e022c16f8ed501ee04d40a3816509e61abc18089d90db6095c3c5834901110c0619f830106e30bb419f808b0ebe1d6c3b489eb156e095c087835f14f645b4045818d05790cfe3b182ec867b078c0b342ed867a0bb44f38369017612f40838ab300962a7481f8a910ec201ec55882cf0f32233a176c75d05da2aca19ec08b06e2279a176c9e706d2078c0258a9d070a29dc1768a6507360d8c17186eb067e03dc0838103016e0cf41acc75700b1))) (q (q (ReplayFast.packedGroup 6 0x197c718461b8c3638ba283c5071ecd18960fb8e5b2041135626f84a509a918866558caf0cba32b230dc6611c651846167874e8bdb064c06481dc8bcf1c1c3b7427985ca09e22ebc3491f3e0b2204dc2150136087a2e9c17f030604420b1c0ab02c5171600781050091058635f82228093059c0b08049051d170e5b080c3142d096612c8b648b47039c3cd88611c85162e5e68ad2850f043c1438e968b07135c30085f5022115fe05a84548af714a4444828e8aef14a409144e3815200aa04ac1e30129027e04f802a82cb078c0b2407389c6137c25380728ae3059c0b18043051d15a603d804e8acf0c2c785802a8ac713ec8ab8e8e813b027481e811086e70d2c1b9452185b23b2a28fc79512521e5a251d0c70f560bea0cec1e309450086133819c80270084009443b84b610ea26bd06b02210ba62ec84d683db07b4174408d8302023216ac18305a906661778198831309540c4433585ca0cd2276c65109d9146e055809e8a2f0304855407380e600aa1c4c3a715b20e22289cd1b1952036c621450b815e066c10f44f184a22f3a277c10301fe00aa00bc0ff0206005a276c3dd0bae1bb2046c08d00d600aa16ac5b705a9118e13583628857118c215406780c2019a196c32d0f2a034c1038f0089d3010c18544d785d618e213ecd1b18fa03646544217842e10520d1c1a31eb2035c643427584fa09d433190bc89ab171410c44c18b8624f2255c1e31819128e08386cf073a3df4337448f83c63502242c4d71f5511fe0f186c51cb9057e5b3815f170901668c7805886c70d8c02c445d8d960162006c00d00b10b161628058835306a402c443b913a01620aec15d00b110be80e8058815b02b402c441f88ba01621b0c36100b1107652d805887f32aac02c43e9952e01621e8c71700b10cd619a8058879b174c02c4341868201621d9c73d00b10ebe45c8058875b3e9402c40c981920162191c32300b10e8e76d8058874342bc02c439f9f3a016219cc33900b10e762748058872f37a402c4395a0da0162111c22300b10e4e31380588723189402c421384260162105c20b00b1066e0cd80588403080402c420984120162108c21100b102be05780588407080c02c41f983f201620ffc1ff00b107f60fe805883d307a402c41eb83d60162054c0a900b1064e0c9805884b7096c02c421f843e01621c7c63300b10e363188058870b18a402c4215842a01620f3c1e700b10e0e31a805886eb009452683750706261c5bf43838ea22f121bacbc716fe29344438b7f05b206440c68b47064a29341888b7e861f402c728830e85d30ba402c437183c6058217dc35105f50da60c681908677051c768833b0e3e41ec18f9029026e0a2c6ab436383260b9414f42d58c0208620cec6e306160b52006c00d03390b1600682c4815b00340564361801a2a0a19bc00d066d0d66006843a868f00344b64341801a186a19fc00d0dc10c8e0068620862f0034753430b801a21e2184c00d0e6d0be60068fcc85c7003438e42e1801a2052080c00d02010b3e00686e4859b003461742bd801a162a147c00d1cd909a60068e70844700347274219801a15fa015c00d005505260068148842f29140258bbc834f069c166419583c635ea0becbed00b105ce46c898712e505b639291a8826b0e0c02c4111842e016206acdb300b102fe2b18eb4802f00340c18e8c801b005c147800d1a4e09a205ac0b500b1005e0ca800d81aa003400b80bf090a2db205fc01700b203542b480bf0aee18dc05a8172802f035400b800d057a044445d90608223044405f8017057a035428b81350af615a4369800d0bda088c0be899f1342268c309816d1156388c192895482fb035428b82bd017e005c111839f115605f44eb89c513aa173c1d382191c6905f608880d5026a005c1cf82cf064a05f43098ebf1c1e0e9c4e1417d81aa04d42bd80170ad202fc369839f138205f448a42cf802e25bc4bb917712c9088e2b480d5001a17b408881350af6005c05f86d3135e088c4d689ab1332173c70f83251156256a088c0bf022200944cb4111804a044400b8ab513250afe31680588223035408882bf01aa1d8c4c042bf8ad202fc2168577057a18dc06a857b002e1b4c006839f004a264415f8613085e17b442681cf1bbd0afe00b8993130a25fc8bb8990857b1d7c06a4269804a005c3b74223802e0afc4d640d581aa09a4111427793c63e0a134c6530019088e00b80bf043b00943b7417d817e005c0be89d28433154c6aa41ab83c62ae2091c1e302c502fe3a9871909460e8c298813921721d543ab8059035602fc09141ab8356086442d80d3225e17fc4a84219802e41f472589c28357238c47988eb11b6392c433880b002e23ec1a682df1025048e00b848f1399044628d800c802f0a3c00b40bf8c6a23a200bc75b002d007e03d80c106aa013a00bc025109a005c4db80171392392c433880b002e27242998017139200944c882f90322063409188f2802f044402c8025002e15c400f821d09ea088c2a6853310ba2184734889104ee182405f82690cda02d410c85c70102078c1778193157207641a2828b0f4a06aa13bc059004a23a442682698446087427a854d10ce1e7c42e8e690a66016413482770c822f742c182bd01ce039405c80850ef612641f082e1075e0b3a170c435059f24f47c386a501ee) (ReplayFast.packedGroup 6 0x9407a831116b6067c50a81df16a6390c433879f22be028483d87511249077e01280f50622067c0be8a14833f009450a8b0f01ea0c440cf891d16bd067e0128b0f142a03d4188912f01a6216c3a8907d16b903d63ad8025033e2d4c50a80f516b9067e01281df084211f450a810f12fa03040cf912f071605a474b8b0f159e04e41a487251c7e121432a8657157e3d120cfc0250eaa2d7c3ad8b5d0a02077c23e897d0f6e1ee473480b50c0e0e3c1258b570a0622145678421020e067c29182f92025092e29d86af0ead077e012875516be009450a87ed0d862c3c4dd87bb11221f6406180b50ebe2d6c0c9864904aa0d6c334866b049618240ef80ba8d8700943ad8b5d0fda28543af8b5b067203dc32486f310821c440838b568c5b178417781930c59172e3778753130e0c44518808b0b9627cc251c2510945172e0128f510edd0c46515802516b20c44591818d0f7e2b8a188c3111736172c3a88b988b9700941888b9b16b228ac3a989a506e90c460128b59064a0c4451544e3815e138a221c0251fc5022e22185cb14521abc51590c7011621744f9877122de19660c68a048b970094221810702ea06ac05a91030922281419286268887110c16f8a290d5e196432d86c313e61b6c2e581a08d8714ec0c687a71409196622187ed05be28a435785010dde1cac51687f30fea27cc0c68a05064a0b9436186590dc11fd6357911b116a202c2fe47f38c9228b2221c7f3028e1c9449b8107028e132c86e837108862a2a3f9ca050a060c9416f8a7113e60b9437a47ed8fda2e3c3f9875b17251fce0128a27130e2d523f6ca27004a2d543f98b1f130e1fb45c947f3804a2d544c387f317251fb63f6875b171d1fb60128b5510fe034c42d8e4b0fd91fce0128b5506aa043c27d8759172221ac0128b55031a22cc56f47ed897a2e323f2c11909f60b6485340458226313a020c041008a087a0aac14702a91ef657286a50f631c641cf446b864a11aa3d5c10f1d891e960bf818303d91e86296816486cf00941b3478f813211ca3c4c52f0245161620c85848f0b39dc05d47838516188a0f1c1e315e918560f186148ba7078c2e9404983c601220b1c1e302c517160f185c48137078c04d458383c6160a311c1e30c4515c60f185708a17078c285409d83c602721cac1e307290e1e0f1838681ab078c06a43a383c60e8a0b6c1e302d905260f18148826b078c09a445d83c611723bec1e322fd06a60f181a887ab078c1ea407183c601c221dc1e3087505760f1815c885f078c217441f83c6107a3bdc1e317c91de60f18aa086c3078c1b0477383c62c221fcc1e307f11db60f18aae868f078c1a3476b83c637fa1f4c1e307d10eb60f183ac8ed3078c788428583c60a12148c1e305211d8e0f191428ec3078c8d4421f83c6087a3aec1e322951d5e0f191b08e7b078c450473783c6464a39ac1e321511c760f18da28e2f078c683470d83c636aa26bc1e309ad08560f182148a47078c29142bd83c60af2382c1e31c351c060f18d3a8de3078c66646e583c63842370c1e31be51b5e0f18d428177078c05d46d183c633c2088c1e302211b2e0f18e06863f078c18f431d83c60c72361c1e31be91ace0f18d448d57078c6e4468983c6322233fc1e31afd19ce0f18d148cc7078c61e465f83c637ba190c1e306410c660f183188ca3078c6d4464d83c63292323d1391b71191621291628897078c10a844b022118ee0a28bb0854b061415243d383c60d2418c82c881e7161c079416783c6059c1e983948c7302d454a449983c63852247c1e31b2d0c1e0f18c5a855f1c9418341ad83c62a12040c1e304b6087a029c1e3010238840298dcb035a333c06c8c8b0c76350460782af029e023a157c1e300a6372c0d68ccf01b202d464541ad83c602040d68e2080a7078c0408e2100a6333c0d6cedf1c2d017e0f181930175014e0f181ad1916014c6cc805f01ae31740e181e3010238846458d81006e073c0e58e1d1be218e43e086b5055e1d2470541ad83c6123c0408e21124636b40298d99046a382c04c8237199d014e0f180811c4206dc62e863b0cfe06b40298ccf01ae322c6a081e3036e31740da8df102ae049c674405383c61704029895d017502060c981e3010219146cc408183c6020424c893b043d19160f18499045a372a24cc1e30c8a02ec0408fb909323662322c1e3010207f46d682391276366231cc1e31cde360224cc243157502060f18ccf0c8a372c04080db18b902060f186451b960204032864c8103078c31d84990c7201043228dcb1b021a2c70e808103c6191a24cc1e31c2e078c31c86451b96360432881bf00ca38742c380b50fe6383c0bb87cb10aa424c1f084988ca3078c3228dcb0c9b08b46cc44998f061262323c3e107fe161c8498e0f10e600fc865464583c6333c31c81fd047e36b231cc1e3199e078c645864503c6087c0db81e30c71191606b8c5c8c7b0f8425b463b83c6385a31cc2451b3107ce089825303e5135627084d48c6b078c69f4279854a0a9c35082788c67078c7fc45d18caa1742318cc63086a319a316c25b03b9113e22790068543193417c8f4884df0b9c170826f0541174e2b585790c6e174a315cd950aa633e2024c0d5020201221b6c36d043118a66308e2507ce38a2313c1e31a79058e147816309dd186e6e6861b0cc6)) (q (ReplayFast.packedGroup 6 0x1d4c1ba8751016a057c27d812511ba2ffc2a5885f1ca2402c1b441258ea60dd427d80b511ba1d4c1ba875117fe057c2a5885b10be219c0698e51101611740928515141e1ba61a68ec8824b0b7c0928b4d0cea294a22ec12d17c60b7c52943c599a2323406b8c6081bb03746904279908a34d2112c6e909d5037662480dd18fd006e4808047044a0f147bc8fa108ba1c7c0838fdf003609e2112c225008e3ed43ef86cd121d08961128fb51d7923a60c882d905ba1b0a207c40f0112242462a470791d630fa305c7030e0d112622487de866f323c6108c9105a3103c47441a785ce0d9413386eb1c7e09ac305821d0c020b9c0d382d1066d12062408088896b12d4258491d8aa630aa183c553060d0db662590231a450cfe43487a685c30b8419f836c923709c414f4919828e0c8244cc8991c6d2456207913d011118a63148510888b1114044490b89de0af2484cdd507ce375a482c905060d241e25e821c8e0f1c1c0ec49058de2035c344441188220222480caf91f6a22ba244c489011123fe10f859b11c923ee17c8478853b1c3c363829d11c923e6487821c91eb1ce430b48f38b3a0b3a477c52f06e1078e20781e3011123ae65380d718f5220e44181768e73044404e87390a6123a61f38088840b0e540c9820491cf000460882f50955239610f914d0429238e887808880fb01f4044402982460cf40a2802909dd1f0e3e18afe91c3064c6be48df85ce43d21ebc3d7011107ae31281eb2159237636790bf050625ac226914891b73c9c04445098a12022246bc7e71f0e2132466c60701a10cde170833687a70bc426b4025804a0f4a2ebc0250bad170e01285c28b1700942c54259804a0962465c0251ba1179e01285e6919300948a8415f804a057a169c02505a506ae01281aa9187009449748bb804a25123edc0250fb503a601280e88593009416448b9804a3c2245bc02522f522ce0128e9a915b009447048ab804a2372450c025131d227601288de90fb009456e487b804a2d8243cc025142d21de0128b6890e700945684871804a2d92437c02516e521ae0128b7090af00945894853804a2862427c02516dd21360128b149093009456a483d804a2dda41cc02516f5209e0128b74904300945c3481f804a2e0a40ac02516f9204e0128b88901b00945b547fd804a2c6a3fbc025129d1fd6012894a8fe7009455e47ed804a2c423f3c025162d1ed6012894c8f4f0094510478f804a28723c5c025143d1dbe01289f08eaf009450d470d804a280a379c02514451b860128ada8d8700945c2466f804a2e0232fc02516f119660128b1c8bfb009458c45f3857e1d7c05a85cb9e6e167e0918175804a05d22a3c0250fce2e220fdc1fb011114863bd868718850a9e0c982e5054d14462078088854b15ac0bf857d0da60a9227ec02505be280a278c55309e111ae6978df70132332a22dcf1b01110d3e81f80888623108417dcf57011107ce1838c6105e6315a0bec70d1bcd056612882fa8187173c12b84fd00f60b7c0ac802d0e5a207a045c59f0c6d0226044817d01161d4c518408b82fa02243ac8a2f02fa030c044875f06223a3c433880b011617cc502408982fa0224516417d82fa02240458b250186116c0f98b9f069e0c4409f85370f6a258222dc17d011207cc5cf80c301162c943ad909f173907ce3aa80c3062202240be871901162c9443f80d310b61d447258b9d172e1cfc08382830d9e22b4337417d8ebe05f4061825f062105f604580c3130e1d64593408b8186022c0be85cb03e61d6451741f381160c44061817d0ea607cc124c5111d1d07ce06185cb0eb22e820bec0c301160c440448a2d02fa2e2c0f0c5111c85022e04480c30ebe28b43ad89871739022601281e1062202240458249018605d422d83a11449078604580c305b21bcc124875b08d60d2451786db0a0217f43c581f3100a1a941308e5103c21072235c75b0116030c16c8089049218cc1308a2f0db607ca044c2490112281216dc5211c890226061808b06960924044831105b628bc3a88a310a6e11aa044c0c30492095c045834b0eb628bc2808089120a200c35287710eaa438c518916f1451022e04589f30493030c12483111c8a144642d849181a60a32124c0c3130e1d6c061808b0f7e2b9a045c08b0dc21442045c6590922030c28882df0a02022c188834d0491022e28880c305be12442a3808b11a2200c3b88c09144a11f4172865e8d4f184c029454781860c9432c45118a221a9c24883110a6e030c2a38867101606346e28a048d4f1d6c517451181861244288875b031a2c9c129835e8a23124406183110d4e14440c686c28de7095c06146c381860d5418884bd164246dc72546a7804a1244395865b0edd124606186c30eaa0c442488751145e097c35344918d861d5418880c3031a0b7c370849114091b864c380c28d8728c406186c30eb6261c5d046c381860c44518810f1c8a216c0698675031a2ca2353c18d164d12461a6849a890b137c2928be918221e3c60341df832610ba0cfc2bf01eb064c10f40c3804a03d40ba802501ea0c440cf84850ea62d7c747885b01a628540618f5107162b3a061c02501ea077c50a87ed0922030c3534485804a067c50a80f5062205f401280f5062212145af8e8f10c2224429b8b5b033e28545a982550f8a3e0c8868ace890b) (q (ReplayFast.packedGroup 6 0x1cac291861d054a02d40b280950c2a050c1dc802b061615f2058c72b0f6a1ff438685010bfa037c02587ed00f2148c331815b0a120da431d861d0f6e21344618e690a76092c25780b1074a0e6c32f802a82b7140403d85cf02b6215c23e80b50c2a0e941f88f03198d198e09c83948cbf0f6c03e840c8c3b0ed425d407981ee041c08787fd0fea1fdc395884d118614ec38889111082187403d807900ee034c46089890c77043c6d0816910ae02e41eb8e788bfb196c39585450439178e07b8711020e2132245c421018d002e005882316050f8e29d848a82131abc24e86db1c9a3f1c08488a900ea0f8c1d284cd079610321d1c0b50745177e0ba83708ba30afc038457d87b613aa259c75300e10ce606f83070966037c19c865b0eb206845a844b38ea60ce406f43a38c1a3e1c35283a507450c8e05a8a6c85d31d6403840df81be2b1c3f387bf1419037e17484bd167e13d43f38751169614ec1758251141a05d43ac8887051a030403887b70f76064c734879b068a331c0fd86a5051612cc06f833c85d32d2450689870fcd09be1eb840a83ab064c174839b05de17840ea81a509c6085410f85fb04de0c8a23bc25b00e110261ec840a877f0f5c23b439d8326066447243758506282a1acc4c511090d4e42d885f0fd220ac3738f8906dd0ce6038825705b70d4416d420d891a12dc0cbc3d7011106461618405080e07620afc3d708f104c635282a6824b0224878840c8233064c0f880ad896e1234387407180e20494056821c818f0f5c23940ad80e202b40af811910b6034c897838b018e17f208cc071120102b609880ad024a04645a7807106ea057c106912e8263057c056812502322d3c038837522e22f2a08cc071024a087403880c700e20dd40af82510af9031e0d38190815b01c41ba824902bd01c60af80ad00e206441a9875b024a031c1ac88e917962d3c280915d01ee0d4c08c86db10fe1ee43f582b304c220ac72686a50839031e20480ad818e01c40c8875b0d860494410815f06ba2f04056838b0bfa1ee4728883701ee0ce2056c6db21421ee44158e510f5614244318fdd0cbd01c6092839d10421d6c361815f015a21ac063850102b6063428483690bfa155438a89bb0f6e39a405a824b00e2041c32f40c78eb6151446540ad8eb60e742a288cb08fa1d6c1ce813105ae049441086eb073606342fe8715015a0f7c71387491d8502b6210847d1142208436180ad0c0e1144304859d018e148c07b81072182197a063c90b09de065c1df80c682630e74098818d0bf904c60af875b073a1b0c0878501024a20842a287151196174443589bb02b61edc3dc850906d239442aa813101ee02d4038c0710c2a0ed432f45d18eb61514465812510421c540af813f0d86140423e8421018244bc1ad8e570f6e02d48ae807b08a203dc1da833d00e2197a264c71509910e763ad812506b22f2c16f839c89e714f43e6420586720812125c4f30495113e29a844e834f1d440d3457d86a61f92137c57d04dd058e081816287f3248c1fc426584ca1e9a150c1830541141e37185068a3714d43644149828a146a013c7370291004e01380128893013422445c58e461742055c0ab0c75143e00a85c4892f1b8c46f43e187c2125a209c3e10a1d0f061f083c0878f0f841e343c387c20f0a044c4130111102e2058088881b103404443bd877a022223dc47b0111120e241808887fb0ff404443ff87fe02221dac3b501110ee61dc808887ef0fdc04443f587ea02221f9c3f30111176e2f1808880ff01fc044450d8bb602221ddc3bb01110ede1db80888a0b177c0444405880a0222201c40301110fee1fd8088880f101c04444c58a0a02221edc3db01110f661ec8088896f1434044435986b210260c6875b11d20e76443815e86b3057c3ad839d223a057a106c0d310b612f43eb415f82be12dc507415f88120d641ba878b02be06443ad8a530db6049452a88e906e63b941068089100a27b452344b78f160d641ba875b14a6057c3c281908813049452a878b06b20dd43ad8a5302be064419281a086b31e2c0928a5502be0644183ce8f033b219c4058408832b3a3c27d811305b21eca0afc12514aa0674478815f01121bac0ca8a4706b228e429e878b0eb6294c16f818d21c6283c35287ef0dd2231a0cac78b033a1d6c52982df024a29540af84b71daa06345078715041a251c36c84c505ca064c0ca419d8f16049452a83751d1e219c405818d12c2283a0afc4b70dd6057c52384bd060e067225bc12514aa1e2c192818d141d0c1e1f08bd700f60c1c331419d824a08720afc07b0f16049452a818d141e2f4c529875b13660dd2092c755033a23ac3a881751202216c069815f024a02d41c187b1075a1d8c2fe81ab1e6e26ec25b847b10d524067228374824b1d5409248eb8eaa1d440ce817511d60e74092c7691da203dc09248eb84be0dd21cec10f1d5e2d320cec75506ea0e7451c85351202291c3a88a5309f21c6425088eb141e1e2c2a582df10ce202c484891f06ee093c0ce88dd020e053c895809a923f0d343c5490992021b3c523439d92020e7452349018ea2294c3c588eb0eaa0dd45078e4b05be219c374c80b0dd123ae3a88a53031a06443c5878585e2068238fc65b0439179644b866a891b17940444487891a022222ec37b0f090da62438088824b) (ReplayFast.packedGroup 6 0x56e03d84ff016e056c12b815d00f2037c82885a310be10d464b415b8016056c29a811482bb095c27f800b1a5604520adc00b022a01c412d800b0bc201ec27f80b120a2217c78683f1098e0e941d38f35025e0b5c07b9185216a04660ea8ac4816f002c08a800b016e178403885c7091a046432c86130a7a095486c411980f613fc005876701be390c42f8f0d1ca21ccc1f883a7109902de05b807901be390c42e8e6902321a940ad4119801602c43f982eb0dc6141c08c884c82b7002c40784bd109902de0058115001602c43f987b5016e096c0ea40b79c86219c3cf80b700ea01c4467870c816f002c25b80b10fe60bac216807901be18b405b84110a220f5c24a40b1801602c43ad8338816302c438641158eb6037a062c00b096e21342a28e4510be394427d88d7025e18341d280750d4a31ac20840b7801612f44268545074a22bc46b881d098102c603c87d101bd01e63ad800b80f202c44c3800b13de01e419c80b70eaa284a05bc079016e03143af8338818b002c4f740b7801627bc058828700e202c403c833904ae410c28480b7141622141a788a3097620b446085ab140d02de28083308163284403c800b0f7e2b2a005c0b70016037c3af807101621d545a8400b816e284403c800b03c22cca05bc079130e01e40ad811500e21d4c50980df06ea05a40058a0702ba05cc504817504a2031405b833c82e70f5c2418c6482d314b42ef415d822a01c43a98a1300f20b7c0ad80df0a02411c433880b10b6081c0058a0702e610ec0ae8a0909da194c16685d71d9105768cf8fa70466091c766415b822a05263af8070822b04543aa80790a02037c0058149140e414442f8e511056236408a871905be1bac1298ecd0692175c32090490c123ec43528e2715ca113c07b8a090bbe19540a28143051e07dc271819b017505264c38078822b01e405882df0a02002c59a8a1300964144433880b2315002e08a80df0ebe1d5403880b116a2045406f875f00e21d5403c82df0016221c509411580f213ec08a80b1208e01c442d80d302920a34508414980f2056c244898706ea057208ac1151c8a217c4158e51016a02e40ad854502ea01e419e80f7029201d406b881718fa23243d8838307461a943b18ae5076a2d0a0a4c07909f605220adc54502ea01e427d807b20e2217c72880b5067a03dc0a4c12d025e0b7c0878a10822b15140ba8e45016a217c728882b10b6034c03c833d024603dc09c8f7314221ef450940798ffa01e432c875300e2045405080b50fda1c34025881b1c89045603c86590ffa1c3408a875501bd045639f8123067a04e407b811511ba213208ac10f0ea601c438c8e4b0c1a216c43086a501a622447d88f13060605a203cc70d0ffa01e405880710ebe037c863885d1cd21cfc2f181150c82194c74e8856822b0dc409c852f18d20d247cf40798ffa1fcc16e86db0a02056c0388079056a052432c8719022a213426281f4822b0b7436d82b50292196408985010fea392c2998f3310b6217442f892d103220ac7838e4d0b9a172435286a9095a0e7c7d887ed0c12045203cc7f302b61ff412480df0a121ff416e870d0a86012c3f6875506d219640848079069e2132124c07120861fca0adc15b0ebe037a0adc7fd02b61d4c32c82dd022614dc80b415b8ea619643af80df029314048238a5d10be0d6442640c38816006c04440b18162030c0a4824901bd0526061800b016205244c38b328293056c0a485090186151402586130aaa120430f8b3a82b702c412b81490a12030c2a2804b0016056c08381030c860d540608b3b009e0f5c24080750249052606180b10a8a012c29e8613021e05240ad80f7108612443d441498a7613a410740c38016281c50888d90dd60cb414386431412030c284848107ae052405780a9001a0a9473d807d0249052604a81650a5a05142758473023a032a061c4fd22ee00b48cd8a0a801702c40a488d9142213f40618257065a02d4143852302ca14b40a1824b0b9e01ec336800b1129092e284836908a2092c1dc802a850f13f4143432d8cb6159a0a4c0b10cb605244c3856704ae0cb22b3c72b04390cb6087897308b601ec1968b3b08fa310c05a80670ae1030e30980b10186261c503437585be0a1e07b8ed5020e282a061c0b501620b7c0618987067a03dc76a8374818702c405a82df0c1205240ba86071412030c1b48f3708ae0e541da80f71daa282a0adc0b104ae05d40a48b330c26159c336815b0b8e190c1aa80c116760a1c027848107ae154403a80888acf02c4248888a82b70524599853d0c2602c412b8f830c82056c3ae853b8142147e1aa851f22bd056e2eb88870182049c027414982ea043c0588257029201ec3d7832d167611f421080b51e6211442ce815b072a13a609c835502e1056e1d2807b01ee0534028892b078e1e6453580e50e8222c20a4c50906d2056c07b8157029a052427481070a7513a622885251eba159c375840d09d213aa2b3cf5d07b613ba0a4c15b01ee0ed402883b7049614ec0a484df07b20b3432284ee8a771cac4b18a9f12e60b5c76a41498162095c152842508a614ec29887210e8612bc21280d1029207fc6bb453b884a114c25284af01a205240ff8c06895f0be423842a58dd6159a125c6eb003a04741ed84eb094a1494229834100fa1434044415b8dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc73787c904721e4c4fe80e30f3e179200dc1930006006c08880171a1a06e467e8235047217ba00dc0170b32064c001801b0d0a08540268a6d0bb5006e00b906918861664001819319ea3434313801b042231f404381b90e9633f43e087c704723a8c1bf8d5d004e0bd48cb401b802e41a462185990006064c67a8627042a1d2c026889b0f8e3f5c53684a90c7e0dfc3bf850d043a1cac39d832b1abe037c2c886b9030a1a4c11140178006064c67a8d590b0e005c68d8111042a226c2ce844d009a29b481b818b1aba1f1c33890790efe006c8258090802f064c001806b0176167400b828320320cf2048c4c50952064c67a8d590b0e1cac1c8873b0186357c1ec86b90d260862013c1e5065617a43958636802f01ac0c980030176356412d8071002e2fa40f683b908b6087425b86df0122009c3a188810742000c313800b01be06141474027800634343138d49004e0bd4005409187b62224044406b84b608446ad80711ab219746ae919700063434313805b86920bd4017c3d50015005e0c98cf50b0e189c2e78017009a08446ad80b514da0f0c2d084a91abe1cb40d78ec0802f000c0c98cf51a1a02ec63e859d002e10b4519401794da011c03d8c428013356462182d11aa5000e02d8c7d000a024467a800303fe346c13e82b1085e0bc475687c706fe00246ac86611aba0bc43138eb9232d002631381d10eea34ba001c005012233d402d8c7d1ab61ab4002809119ea016c10f810d188631f406b8ca91ab61634001907b001642246ae865d1ab206e467e88d505520d5c09740038f8e0dfc02d8c7d021a310c06b8ca9000a024410f8d5b0c4e0cf43be845300060a4c309805106560bc484490ad1aba159432e901914da356431f848d116d000e02d833d0f921e4c3e3837f0f821f7435a8005012233d410f810d188631f406b8ca9012e356c2c68037014e005c67e80031ab2073469780091a5203bc0178d5d11aa090c15488651a9100be3138e5b1fe60bc41108d4880071f243f0801719fa1e4c02d8005012231f467a8037014e000c3be8453067a1f0435a810d1886356c313865d005e3d346ae8d530f0e1d246af8d490e5a0d7451e401780b60cf463e810d1886035c654806b002d0436086805b027104360028d5b0122016c10f81cf1ab219746ae8cf518fa1ab43e3837f0c4e4224178832b0e5a357c19e87890e921e0a048c05b03f2080c68d82b11ab607242d3400580b6024413e81f900b6024413e81ff1ab601c463e8cf5006e189c33e8d5d0bd600146af81c1085a0a4c3c3833c800b1634396861900090246038809104b6346a048c09100b6064c12780710ce2087a048c071049e016c158811901223574030810c8233080c0e480b0821b016c12782b1043e2cac08c810c8123093c15880430679016e048805b03fa346c0ae8d491a36032c0358cfd045a1d246ae415d819601ac1148cfc80b702446548183026e356c0fe8d1b0a2608ac119822f0082080467e8d5d1a9233d40dd8065037e016c2c18a8f234e00ac69482f10552426c3e04139995209f40fc8c7d010a33d401b81ff1ab6163406b8e4118861f243c980a7085a0a4c8348d5904b606dc0388cfd0cba09042f7412f86ce352208cc27d0562018467a8c7d0b3a011c08c8071057e41a453690831ab1046602386611ab22cac20141158bb601c2086ccf51aa61a0433881770b2635645348d5c820314242aa40df9a1a0bdc69440c59c7e002a05bd08908e102c613a869100e102b61488319001501e66508d1101b630e2014c6e307921a7a005c0b700521fb405a87b500f2037c722885f1ca2216c069800b015a0bac37181750e1a0354091833d021e04e407b884302d6123406283490abe0402014c07901be391442d80d300520a3446c40298016043405a807902ea1e2405685b5067a03dc0ae807104ae02c406f8e4510be0bac37181630052389c0d281fb0e1e1d244958401074a0d043b1410d80f2037c722885b01a602dc1468a0681630574038807901be3914430889110ce1e7c42f8e511e1a13ec05b800b0b8e1234336807b20a60fc415c8609098e0fbc0428399074a00e4050812f079e029c07b8791216a059c20a895704b902b6005875b016202dc56080b502ba01c43f98257126a24cc498800b01be13ec722885d10be219c7348e510f3e12f41778193040a2b1407b81030a660d147c3905f117e0a2c36e86a10c8a242c02b80ad20a60ae442183a9010a043470140b780f202dc08a80df02320574005848d096e0bac45386c5032601c435284fb20a22174734885b01a614d41468173068a0a2c0ba8a13067a184c05084f282e7002c25e8a0a82bb1d640054119816202dc03c80df09f6414442d80d3051a27ba08ac00b0232394442f90710229046605b84ff00f2037c0ae811900e2095c13b807b06fa10b4575817302ea310c0db824519f905ce0ba8d1a82b71a941f141198016045412d815b0b8e13fc058800b20a2217473484bd05de064c8c281f102310576058800b02ba01c412d8765159a25e40ea415d80f202dc12b865b00f610b400580df15d60df405c815d02e60e9c0cd84bd1689066e3a8800a82e713fc828885f1e1a217440c853500f602c400582ed0a3610dc1f580f7082e0f2c2398ac3167a1b14153415d81be095c03d85a3014210d417680f70355) (ReplayFast.packedGroup 6 0x54e04381f500161cdc1348386825305d4001411d965a2c2c11c809d997a035c641407389420b3c1e44063859e018a037c59d0942226c13b404980de0b1c1f2400d8102154c006403b828e1daa006c0810eaa00ec039825d07f6020406a8481090e0da41fe83f30326012404e80bf07f202ec22484a10019027603881550a2e030411d4049813a01c201dc25d07f6020406a848709020da41f983ff032640f41078e750252085414384a1044614bc0a988a30e7600ec2e98049023a175c121411d823a3eb2121c0d106ce0a4211dc8790c86214a111c4a10e721e8a094c25d01020da4111407384ba0fec04080d50902121c1b483ff032601cc81e820f0252088e1088222841f051c3b4889b094242dc3d141298b3a01c412b800b1cea085414384a111ea054c06888a3035a1cec1928517193d01ce12e808101aa121c038848106d20ff40c98073013b0274199821f0b0602fc0a38741126e1122039c25d07f60204243848106d20ff41ff823b09c212842938529041e11246d383430ad602fc094807281d70c943534073872e035403880d1048601cc0aa81b50a2e1fc430980ea84770974040848707f601c4240836907fa0fcc0c98243001a055411d82470eaa145c19286130016359c3b4823d03fa343a123c7550a2e0c94309800b1ace3534189823f1a1d05560688620801b03542c7824d08561d241fc87450e8202ec2758531001a0554056424381a201c412186210c9a1d241fc8ca700b63272121c0c10ff108ee31a824900a50206121823b032609741fd83ff07fa02040ba82e5020e4384875828111de0d9c16480ad03fa075c83782908487097404083b507fe064c1fe81dd04b6125473181d904760ef41dd84a107e60fec121852d0286054c147808d1dea01bc275869911f5090e1588080847702040f3c175050502060f382a5121e0202079c61300e2120c34780d1035a1cb41b6408182ea020422480b503ce0a9412e83fd07fe0fec0c982470ef6090c6b28d6919ee22943e588550d7a35ac33d902d0e921d1447c8cb106da3544377870f047607f40da80f31b25090e12e83fb07fe0ff415281e7010211240ba824704fa01c4241868f01a206b439682431a3d09f612e83fb054a079c04082990891091e0ba827d090619ec06882468533196c13ec8f90dbe04a2040c0810526064c152856504fa02ea040c25d054a079c04083fd07f60aa20f3c5a108920a6415a81e68533168422481ab03260a942d08449017607a414c86030c02175c12e83ff0f0e11ec2cf80d1029a1c1a0f3c193054a168422480bb01020a842b7869b0d32079c14c81f7002205143ef87d30e9d079e34e86990b4202040c982a5089209741f983ff07f6079c27542a183260a942d084490176060c12e83fd07fe086415c8183059e0a840fb81450b3d0a863198f7f05020a840ec42b98b4202040c982a5089202ec12e83f307fe0fec14c8225061a079e0f3817520f50a662d0844903261d1c12e83fd07e60ffc1fd8367056a0a6427582cb03b10ad6294859e83cf02ec0f38183043a179c305806f09de0f32154c85911f10206152819308920202152c59d0552112408382a50b3a112412e8483088e3bd439d89068553111c0ba822384460cf2152c4470d0e125206dccaf1892036c69042919a2e30fc06d8ca6850f044444d82148077167401d42778942406404a425d84ba09dc143829105520a940a382b1820e177a154c19304960f041c2821e854b0a4413b8193054a09d42b2838509ad0a96148827703261a1c10f4293828e167a148c25b04ed0a1e13b819304b6107a13bc25d15d6111c13b8175074109de0c980b5017609dc02881f90aca09f60fb817501a909de05a81aa84bb09742ce844714da0f0428185530a1d097612e863d0b4209d42a9833c84eb0134191425d8326438c12580bb0aa603543b4839703ee15941e3424b809a02d41e140878a1a021a124c65d0dad091e28b8cab195e211465642438a421cb406d8cac813f0a3c04f4241890601c2119c3ed09860fc2117c365001508a685b800a844f191c2884223820e271a110c0430af508160f3800a83f3041c1e341f583e624141e282f5161507c6177848d03b1078625c821c816f10fc05b41d5861214342099014838301a406541bf8a12140c1e341af99b6335c32e8cd883370d9c1648e5b0c35062e1ec850d082105ce33d846907c105ae0fe820903d9059e240800282bb1cd417041398a120f5c092412f80862caa08ccdb111110436005890518ae2f4417b8531087e314a06fc52906ce0404284814d03260b941b1845f05860b041ed81d9051e0fd402a40dd99a236bc11b8d9a812f0b7c2c54091878e021e1ec808880d70bc4217401b8326085200bc193102e085404b8e9f102e085400181d70cee037400b8cf90b6233bc339821f0d0601c40e982d70b8e182400d866d112e202c3a587c10f8e1ad41bf90951ff60ca4217401b8326006c40b81931f72085200dcc37002f000c10f81d70d0601aa004c4dd09ce102a001c0031a1a189c02d801b1a3617bc00b80031a1a08e467e81b9036e002200dc01b00d70954038401b8326000c686825b1a36044433882271ab9005e0c98003002e006c043868d00d5021e088844d042901ae03880030326006c21680170b8e33d4686824f039e06e46218cfd0066)) (q (ReplayFast.packedGroup 6 0x3752196c247033e0e4c2ca816b088200dc1da8a9f028e1434134419f802a115c0c980bb1e62067c00c829282d71d5400a8383065a05ac2e543338a12102a196c383065302d407a4015816a0052191c48d07b610420cfc65b121901c60cf807080bf196c22e403b8cb6017a00cc65b0031002e01d800a85270a4c00542f18cb640b20cdc2f103350436178810c8643196c575431f8cb6124a18ec91b001502de17880b68633196c24a43178cb60e72013c65b004d0c4e32d906285c30b84005430d9232002a0d3c00b0cb6069a181c65b11fd0a7632d829c83d70bc40f542f58cb62392176c5f300e1022e32d808a85ab0bc448b42d385e21892168c2f10bad026e178809a817f196c05f42cb8c46002a164c65b0b1d0b1e231800a858b0f4403842bf870e002a15ec65b06f50ae623f800a856b0cec005416d82da002a158c2f105a50ab6162800a83530bc40d442ab80e20bc421d42a98cb61f4a152c33500150a8e32d87a284cb0bc413242a18626002a14dc76900150a6632d829a850f0bc4164428385e222e2131c2f104c509f632d861684ef196c89a42738742002a138c761001509ae7a2800a84d30c5c0054267a206002a12ec8b30015096e5df8070849b196c48942498cb63aaa123c4cb0015090e17886fe8447196c739421d8cb6214210dc2f1087d0866005865b0e51083e32d856083df196c0f741f9a1d6002a0fbd07b001507c6319800a831b063400541ed951a002a0f4ced10015078634b800a83bf1c9c00541d58e4a002a0d7c68b00e1062e3438070830f19ec03841818d0a01c20b9c31f0015058e18e800a82ab0c840054147828e002a067c27300150336186800a813f09ac005407f84e2002a010c2f106cd0056006802106d201fc00a809f019a0e4c211857e813f0084006838f013d005600e80151655033603f80210aa6153c16783ad04420cf203fc07f004200341c1809f8aa61d8a03fc02108fa00342a9854f075a1d8c06a8529071e0e4c03f80cd1b621f8a03fc0210aa61da4005800d0ec6064c23e8369085a205c3b681ff005201ec6148c27184a28d460e40298a2e0c943ed4021832605d404f80bb07260e3c0d5802900420eb403f840700860b3c2bd407f804211ec03f80d11862326406b8c74813f05d4006809e80ff00340ba87630ed2035473a8187089601fc0ba800d0ec60e4c1c78789075a033c0d58029004211ec24488c9059e078425b845d0442062a03fc17501aa1da40c3802108f603441b3807f07b601f434f40cf801a0e0c0aa409f8ec61da406a8e7480ff00a4010800d00ab13bc485807f00a900a6010848900e211ec006842d003a06142b98181004605fc0c181350176079c01481cb15fe117c1bd80cf0d4a03dc0b6800b013e12fc0b18649136218344da41639b6e37ac17b86e4813f1dcc1518d7905ee35ca014c7a5026a00840bf818103e22322010c175005201d400681af07c2108422a8393071e0e0c3048071075a1da419e80d500862cac00e83df00c2019423c8641043a0b3c3a4865705de00842bd862505921c240c98df9049e19a444a879d01ca342c11b8cfa805305d41d6852901aa1e243b4800d035e0f8421084550706087404f817308ce07840ef820b06ce032c0d282eb00521c240ec409f835e00341f0842108aa0e0c10e81750ed20cf43c4809f0e0e078423282c90d3e0bac3e18162813f00340d783e1084211540ba881703fe0e0c10e8769075a050c3a48f1f150e0e5c04f84e7092e0d9a0d7c00d057e05560ba8762826718d433986610dad029e0a3809a813b07a4005405f817e09342db82d506f6017a04bc52508a10216284840c80c7075410c403780a207e200cc09d016a10b4006815500f600646268c21006e021472c80a6803302740238b2b0032003405a8155017225a4038815d0326018c2ce85a10176114c1f481f70a4a1df407b85510766222436a80970eb61fc204bc07b0b9e224c04b813280c700740238063078d055603880b5001a06bc0aa801d0302008c0c180cb197e336c11c8cbc835f16742cc88cd035d0556006815d00da05542a88397037d01b64b48ec309be01b41ee80cb04321c84322415d816a0e4c10d415581a2003404e8155008e054a0aac0d117b60b3c06f815380f630aa08dd1b30015037e4448b2a813b02d4038842d001a116c18880d1013a068c06f8cc519b62474330840319ad037e00680d10346064c12a8c55190e35d42018085006e0aac6eb40ab980e2f6c06c8bd4813b003418880d1076a064c055809d03da037c3ad8a9f05ca05b41b340df832602d404e80bb07261104006831101a202ac1db85090772046c0438341094a44640a380de823714240e581b7039e01f41fb84d5041d02761dc80b5001a060c0ff8453084a027403e890a813b02d4006831101a202ac0ff8453087e0c3421184251e6e21d40c183b70a120ee4485800d010e03441ed80890d3e05740dc81cd013a30ac62b8c5918a21fc416f82ad0b150276068800d03262cb404e85b1048a32ec08d880919b102ae1db8509077202d400680ab030607fc22988751e6e10fc21187a1063a03bc1b0807d04e6021c10c40ab876e14241dc80b5001a064c05d80ab08820e4c0a981cb036e01f41fb81550016239c107818504ce009406e420f813e0b3c15e801317e50556265873709dd) (q (ReplayFast.packedGroup 6 0x133c37e405d85be026c053885f1056216c0698e4d095a3b9c5254045808a05240ba800304820172022c0070a022ffc2a5885f1056026c16f80451e5e16ea02ec0070a022ffc2a5885f1ca220ac42e8e6910b614fc04d8bb715f61274358904f06de133402e8aa48157001c377814917e1026e04b80930dde11dc17285ec812f024c04b80ab013601ec08a847711c102ae00380f705be14040a4817517f62ffc3d6854b17de01ec42d8a3d040e1be400184d10482290c28b8f76812f03dc16f8097014f001c0a48bfb17fe24b45f78a00812f001c07b82df0dde052476a8217130e158c4fc4093800e01d416f809301ee025c377814917e2026e16f80f70135024e003807505be14043778149014e2fc45ff854b0126217c525882b1ca23ccc5528f2f02622802053c07505be261c0538e8f032a217c4158e51031e134c7978fdd0d4a0a9c4fc40a7800e05244c380750dde085c5e98903031a27ea04dc0070dde052404b8ed5042d025e0038bff0f59011603d8e5105760114408812c812312dc03e83db064602040444071a23622d4405815880db032c0634069831a0d444ff4067800e05244a44063829212cc12e405f800e14dc29a880c809b0c940c6404785160c3201dc007009a0f0c53685a10b4900de1f38187189100d60d78c448053012c379402380261e3a00dc8530e7e21ba00cc4ef0639004e003801310e1005625e883c8027012c337400992421bca003c19f002a02d401b80350032115c00481ff032611443be8615004603440038043071e025c0ae8255066a154408c8b2a801302d400980090035004e05a8015006e00d400c84510efa185401180d1000e010c22b838f1eba025c2ad815d061a09c4077802b0aa20462004c0370046034400a80b5006a006400381b7039611443be86150086115c1c78f5d012e156c0ae802905a200ec02382830aa2046406f80090025011e00a80dc8077005401080dc8027004c87a802a804700540ae8037016a25a47618f3107be0e3c065802300d900de01a8037017e018c023806900e2001c0df803b00be18f4870405f806e005403480bf00c6011c00381bf0e821d2405a819300be17042b6803b0052228c048824f00ce076405d8f3708a60a0410d8162812302d41f4821480e301a40238029002a14441da803a80d3011c0318037016a001c0c9805100be011c0c980290ada17040348067049e075a033c04700c602d400a806703463152034c0b507d202ea033c0b500c6005402381ff00d2091a003c0b50052005422b855b08a2245419b852d01b2035c086840f000e07fc0aa4047816a005403380470135019e01b80b50052005403384a10c7e140c3a28071076a115c20482bc80cf00540148067006e02d422b82bd0b7e0ccc16480bf07260b3c228852d012e0eb4038c55101bd019e01b80bf059202d400a8193037e0f1c02f83f70ada1d040338071044a04641858eef068d01c6253807d0055019e03180b5002a109422986450a522ec40ff80aa80c700dc068403b806e02fc05a819300be00a400a81bf012100de01b803b002a02d42108451008e019c595848a8077005405a842108a200dc303838f00ce032c01181450e820be42528880806f195c05a8607006e07fc3a4802f0076005403d81f2807700a400a8509032d00de05a81930c0e0e3c09a8341059a12940538ef0806b00540944029806a00a405a81cd01e900d601a802902d6174438581cd03a21c7c2ca8015016a057400c8135059e3d742288615012e1df427781810792068c12a8c54806b00a42e881c7039a1d0405a8135042a08c474581a902e500a601a81cf016a0054014890501a200dc286848d01f900a605a803500c6005401d80291e6207fc01b896900d31d240fa4037802a02d4798859508421144038815d006e14a40a280cb001e007403483df059e01b42db8298806f005405a8f310b2a10842288037072900a6031803b02d6005401480d102a500ee246803a81fb05ac038871f0a1202d400a84210622122c79884510e8a1d041da83b9153e08c40e9403b82d601c438f8509002a02d4031803b08420c4424583d7016e11443a287490e820ed41dc88e71de22a7c07e403b82d601c438f8509016a00d400a803b00323d7408e8615081a44041d780ff07b62a7c01541d3855203f61e4828e8137010c30a4035816a006c05a8135065201c403180150406074c2288035003208c43a0809a806b077c194807100c605ac38f8703016a005407e81a3002a00d20efc015016a074c22883a50652182403885c702d601d4201907504663c3444786650c82006425e871e83a7086c03141818aa21c2438f407180c601c400a8181032602d405d821b08a501c605a807080c7018c0cfc01505d905ce2db8015016a05740a3803b084205b4135411d802a14b42d4821108a1018e05a819f03a607fc0c9806304e6051c00a81df04e205cc0aa8099037209a42288421023909a62ca839308820b842b7826885c30e4c18441df8726077c184870315fd074e0cf819300c604d41c985950bb20b82031c273028e067c00a832d08a2156c210806303fe06e40b981550132047600a81cf007604740034063802a0cb42ad8271012e091c139819f0726165419c83130ade16e42de81d30086037c26e811b0aa2018a19cc255066b00542168d75097e) (ReplayFast.packedGroup 6 0x97c01b406f8eb600d2002c1330009001e003806e8017001c005423b800a001c11d40eb81d60012139c00705e200120cdc19b000909c6553800484d73d4c0024269800e0c84002425d800a001c18f425b800a001c18c4259800e0c5c0024027800e009c00242578b0a001212ac51f0009094e00383c284a321b400240c3800e030a126c3130009049600381248273001c09c41a7834e0012124c00721e109060028007060508ce0028007053908c6002800705e9022e0028007011508b600385c28457001c12c4217800e085a112c2bd0009088e17f800482a3001c0a8421d91a2001210ccba3000902ce00380b2841f001c45d800483f3001400382a283eb09ec0024189831200120f9c007054107be398800483d30014003827c83cf1c6c00241e1a2ee00120efcffd0009075e0038fba83a720bc002417182e200120e3c00704ee0012047c007011d06fe46780048377457c00241b1800a001c12641af800a001c12441a9908e00120d1c61f000900b60168004834300140038222833f001c412419d843a00120cbc007043200120cac007041e00120c7c00703de00120c5c6430009061e6f0800483031ddc0024173a22a00120b5c00721a9058e7c1800482bb3d040024159800e41a20aac005000e42320a9c8350009052682180048287001c80c4141800e11b2098c00715e5048632e8004823b184c0024115800e3acc002410d800e1f7a07ec007175903ee003887a81f3001c5d940f5800e2eba079c00713e903be003841481c3001c43c40d9800e28ea05fc007146d02d60038af0815b001c43b40ab800e21ca053c00715d9026e0038870812f001c4d340938cce0012046c669000902062e7800480ef1c7c0024067800e2032031c64900090186335800480bf094c002404584aa0012020c66d000900de0038a3c806b001c01b8041000a001c01b8257008a1d5401a8a3c808b001c4c389f4806f001c01b804515e62bb457884fb0a9a05d44fa885f1ca20182022c005000e011416f805f175e126c1a6825c80bf001402282df00be126c1a4834d03c1018616f91710a2a03dc0f4405f800e261c51b4045800e2eb427d854d10b6034c1468a3a806f000c0ba8037008a001c4c387551479011600380418eaa2eca01bc0030eb605d200bc007001e0f240308016806b2bdc0c6401789420492002c045000e00d40a48175002e1a94002805f10f21d5c40780030482018c003800500be21e43ab806700820d2401a814902ea005c352860d01ee0cf4050880f0006090442984fb006e411c42e8e6910b6081c3f48537063643bc8158f770242049c11684cf054a0adc3b74067800e00dc002805f10f200d40a48175002e1a943ab860d01ee0cf4050880f00060904429900f0c1e106426083ab01f603e424e88ad115613ec823885b040e217429b853f0e2a15047b490ed0282019c18d902b1eee01dc2d784cf093e3d92033c007006a005c352800500be1d5c43c880f029205d4001824100c5017e01a84fb006e411c42d80d3225e00d427d8037208e216c06987ff03aa001c01a84fb00be105400282cb1c8e027c424405f800e00d427d8037208e217c415814902ea005c35280050c1a03dc47782cb013e01044398f5505d221da020c035002e1a940a481750c1a03dc47782cb05020cf4050880f0006090406880630636049c6514037829205d401a80170d4a00140208e43006e216c00180d309662054306880f01ee090404682668083001c00284b3101900de25e8041006a05240ba8003000a00dc004825c808300d4721885f1056005c25e86cf002e1a9400288131c9a21f201ac005029200d201bc6cf002f00140a48017006b0ba4011401780ce01040498149000a019c0ba8003010211dc03d84fb0966017c2a588670f3e005c01a8c37188202844c5803680830524002806702ea11dc03d84fb0966017c2a588670f3e010400b8c33186e028411580e08083019c23b814902ea000c0c3818b00822cac0308c9a812701940d881bb174a2caa033c14902ea000c12081af0316061c033408d800a1bcc4dd882680cf05240ba80d100c632b4658864d195632bc396884480c71f6c002c4b30009013669982791a6100160028045820e01140fc804d030a060c1b1805d804202b2026c0070602050c29681f9055605240f380af032611dc001800d219e25ac26c84c50d8225ec02689cf11f501360d7825b011a075a022c14902e90016002804d008a01741748b0c80bb001c02e8045000a0ba427d8bff0a96216c069814902ea295c001810f0cea018a02ec045000a05241748bc8809b0ba40038045000a05245e4901117fe06742a54045800a0114174804d05b205244438a4e809b0c1c022c2e9008a00140a48b051d1e216c069828d13fd01160268251029205d423b8672800b001c04980450136025c02e84a308ee3a3c433880b10ba39a44c382df029209444b08377069205d44fa89f90e7a07c4017833d117a1abc1408005014203cc279405d8126011402e81a10db6044c16f83251dca0d2c1b98801022a1fa481982c480bb026c377814900ce27ea022c0070126026c28080ab17fe152c0228af303420d2c0c9847706a50116003850101562ffc2a5885f1056217440c885b040e034c04d809705be05240ba80a7067a02840228e6500ba2c0450084ad1fa2)))) (q (q (ReplayFast.packedGroup 6 0x7dc05081ba8047004c2a28076802700b400d804b00510026004801b005247043aa8022801300b400d80291f1a00b401480db0012004a00dc01b0052004c055818d0069006e01a80290036019c0a7848080cf00a401a801b0006019c3aa8097031a0304022912f06b61eec058804e80cf019c3aa881280cf00b403d8003006a1bac395811d00ce20e42508503014e053408281f901be319a053c503005212ec01d814b048d019e016811d005213fc0878035074e029c0c682a70e2a056a01ac02d0dc200a400d80351026019c08e80ad008a0e2c11187bb016301d444888e30b8e0102056c0290dc201ec11140a7805a0e9c27f853d01ee12d201ac02d00521d540098535016100a63d3802d0052008c29a905510ba39a406d86f30e32006c01a80f7020e1d5c7308f2b0d4a3ec4053892d0edd029e1c683d7113a1afc0b082f90a1a1bb201ac02d0052036c3798719113a006c2ef85290a5a00d435f82a70d4a1b3436782f90eae3e7c0d4819306c60b9416083d703220bea01ac02d005200d4011853520aa217c415885b0fd21dbc36d8e4d02260b74352841d04c20a1c15940358052008c01681470a6a177c07b892d014d00a60148035014f06343b740358036029c240850900521e9c3aa86f3028e0b74056818f03f200d40748c17021102b63d382dd0036029c24085090eaa083c3798c151bfa042401090e30ead029e01487a7031a05243b74029805a1e9c01485030a1200d40f087550de500a63aa802d0f4e140444e801b0de6083c38a8029006a03a40f090c107c612041eb80f7074a102c04281d1019100a6016853d219e192c87186c1074a1a9417c872f118a2304418815d014e10da00dc029047600b4014811d0036151402581a310dd00a601680ad003615140148812815b1d5400dc023005a006c721885b040e095a00dc25b0036000a055c02d0a6a0cfa053c41704ed027e13480f4813709a446d825a811302240068410812f00b4107811d226e204a033c0db102500d601688391f1a1d5a016c035005a026c04b8e44805b00d4016875500cd025e42d886701a61e7c01a80e1005a019c89781bb028e02843a8822b024500d601a802d812e00b40ba4071843e08c40d785951bf100b63ad809f005a01c406c818d015a221a038c09f0242029c038818d01e501c628080710059029e4c3802c813f00b43958325013e02ac05380d905be087437a880300421dc4871916f01dd02ae3ad80a782ea025a04fd11d0059025e01680ab012e03dc19e8267064a017c33980030412003413486d1097e1c0204bc02d013e025c7478867101625840c6409f805a025c747885b01a6158c14680f2812f00b405580bf130e03f425e80ef09ea029c055802d017e261c07e8397012e03541cd802b0dc60b9c01687cf223a027a053c02d014e017c18740ab8eb600b405a8325015603bc395805f06be036416f86af0dea008435940b58eb602ac13380f701de00b40c680ad1daa40148b680d8815b0b7c16c80b48157140c31f800d219d00b606e875b015a048407d80e1005a06340ed80aa805b03740568121128202ac172802d008a03041ad846b1b8100b606e80ad024200b408840fb81ba1d6c05682d705ba02ac0c680e102a21424022912f01820d6c3db87bb0326013c734879b0fb2224409381890e2203ec077848107ae121488081070d2a0b0c67541518eb602b416e80ab01c2053e0c6814b827e0d6c0b8411189020442090c6a50d5e438c077411181c204fc38a80dd015a08b407d8f730f6e1ee43dd800d0ee220ac41d910101de05443578fdd0e5e1bec267812108c1037604d853701ba02ac0c6886901c1037604d8e8f10b6034c1c580e0811b0474721886111220234320885d1cd2206429e90ef087a0e2405c841702bd036e395807681631f143704095823a1472043c05104a501e644f90c504d2131202ec14d03d100961eb84810665008601081cd05de01dc14a824105020a5c01085970b8e0bbc35282d7004a338c0ca814b0da609340e881bd05ca129428c869b0a1602a428481310c721f8c13381ad00f20bcc148874901b6017402f862b048a327a02ec05d0de61e9c3ab876f03be038202ed0a10f7220ac37d886f015a13244094025852a090414b80210b2e0bbc25086c109ee140c3278159007618fc0a7818f022202a416a80870559008614a80b100ba00842a982970679008602e8241039602542cd81150bf207fc1408155052e0b94123802500420f140d08e9101a1025602e80bb012a0a5c172824700420a1c12840958e820a5c1238095048502c602e82970355017614b82ef00ee0a04177805d04ce02c40fe81d5061902c60a3818f0aa607c43a480b080bb02a41728281052a0bbc02e814f01ba05f40c7c59b032a12840f4417d8336044206ec18f03fa06d4012802102fa1c740908e2d0aa61d0406e8c1102d501761728281052a0bbc13c8ce3032a0f4c0fe805c84f313dc006863e84ef120417d40f984d203e212fc59b0229077e36d81de82730ec435785d48267167408a4131890204e2061c5090902030a07cc25b001a0f5c22240c387ae030a07ac3d704b500de320808c806b00dc01a806f80be0b6a01bc037006a03d4037875101f901be74480be806f01bc3aa803680df00d43ad87551d1203e201ac03500de1d4409880f5031a) (ReplayFast.packedGroup 6 0xc6002802d00020474050853d04a9008e002802d00020474050853d04aa00b40028001042204740fe8d0f00a603ac013805b03a5006e01680050012047406083550062026406884811c55000600d80010326008a013c00500121d6c02f8069031a0c144ff401b808e0a6a000c20b03fe001c023801b00ce017401a81770002166c0134035808e082c0ff8d71005e363411e823f1b0a026465d402783fe082c003801b00ce011c02e87c11d4600042c08595006a00fc6b88d8f190236240f2803900e1000601687c706fe1f0475181470e5607a40008bd50146009a01ac005000e07fc105801b0b261f2c42a8067008e0024123805d0b2a00fc01a82271b7a36e402181cb036e15446d28d9106d61bdc2d68daf0baa1d1c00080de806b1f04751803503c900fe0168083014602f419b862f18e500d6002802d007e164c02f853d023a15642ae87130be2058c44687710e5e00d471d802f8e9200ba02ec02d008e091c395867f0d1212ac32881770b2600fc051805d0f8216542cd8ea309321c140f280718ab2157401a40678aa6002201ac02d0f9621543e487e10f8e1dfc09c83a701021ada00dc0470012154c002802d00be14f408e8c8f1b6a361c0518ead0f823a8c0f2841b0be2006c21b40078e56064c01a8047028e019c011859d000e07a2033c005005a00d41d2805f023a028410881fd04da005441988190f3e012644680e3047e058a023c005005a0c9438a834d03e900d6004800d0c7e040412580870679008e002802d0012154c2a88047023a304c01a805301d6087c05d8183040a008c883836b1c5607cc04c80cd00620a7c06b8631020613bc07f88890e9a234a011c02d023a07340e580231c71011e002802d01d6064c05d8183040a091c08d810309de021c124807d07b6022201ac02d001204742a98c92803720644468162803300b4004811d0aa6362a00ac02d001204742a98dba80270014016800901d60474133855319d90026016811d0012014c3958013038e17ec2ca8155008a005435581b90ef1004e0168045002a047400480530d5607fc00981e3036e19443bc848f0e9208d43654013805a0014004811d00a6011406d83a50b3a025433c8012802b0014016811d0012014c3958015022a17e40aa809f04b611e405c80db04d212dc02f801901f201d4177846f0d4a03947c081ee803309a424680da802b00b408e800900a616542cd80db04d212dc42c400981b60bbc00280db02ea000c134805f064a002400a8be10dbe026c0ea800500be0c943958019015204dc0e0830d1a06327c024823719f1006625b833d091a08ca00ac2110535002600280db064a07540ba8009005a036c36f811d000635345f5809f04d2096c3a4822f0136123404880ed02d20cf48ad8478801300b40028325023a0d241b582bf00120bbc6994009800a1cac0d882ef0e790016004875b0252011c00d8035005a002400a8269091a019c0e584b708de1a940238535000a047438a80190e5d011e00a824f000a00240ba878f0562000c060806700ea013a01ac02d0a6a001443486f2803316cc462401580121d440c9800500121d6c00c86df002a12dc0a5878e802b00241778047002a17741188275219200d441e4015805a207c08e80090d4a09040508f8b0029011e0168005103e047400482ef0e2a14f4246846f0d4a1cbc462879d032609040ee80a100ea011a033c269091a03e200cc02d00121d6c0ba8e430006219c134879f091a03e403a80190142011e02280e6803300b4721885b01a60014897802d00121bcc1778e8f10ba39a425e819304b21d5c038824101ee18140fd40138dbe1d440d0400580260014004875b097a20f40d3816d00360bbc0c98071015200d424680910032138a01ac02d074e092c02282691ba9004e00280090eb6006c1278035036200bc3c78349018215a400482ef03aa006c01a81b1061a01fc10880050eb6004c42781a7096e0f5c246809108de047c14290cc806b00b400d800500121d6c40f811d00a60c9c3fd8a9902da064c01a80bb040a011c134848d012213bc0d5404799263ab46c54035805a0014004875b0026213c00d881f023a12f441e816d03aa02bc05481fd061a1714067807f061200ac04883a704d2094c71b4013805a006c00280090eb6062c40f40058a8a05d400980050036011c0e38009006a07542a2829b026e0c34001827f04d212dc2374047800a075404e830d04fe004c00281d5028e17e400d80090dbe00d42a283810e1e011c0ab800304d21232023c545052500d60ea825f013a011a00dc751001100160048751002607540a3801b0bf224dc00281648037004c0048199022900160168535000a152442e881900261824050832f003500160098005038e002425b86df04be3d1a002c02d006a0754009809d061a00242fa80c5096e06bc721885b01a6019c002824f05de37e4144846e80cf21f41c586f2800b151400985f5006a07540a385f9126e05d401680130a8a0cf400180a10422096c00d808d000900d624680088027110c14d814708860dc401681d50142110c00985351c86217443388190f3e06ec01680a10de6083c1388beb082e17da011c5c7004500a601690fd1bb1008e44c8510803700b472188670f3e06ec3ab40138572002601680290036002400984f90e7e4144433879f0046)) (q (ReplayFast.packedGroup 6 0xe400540198006003c00c803f1f9600a2023c00304b604a2002c06f00090006000804c80873b34002403f851a001201ec0010a2d00ee10c8004807300140008262806f3b24002403583a60012019c959000900c68058004805b012c016402f830200b2014c1730059009e8858004804b3b1c0164023886a00b2010c5390059007e29a802c803b0b7c002401b85b2001200cc0011771005e1a68004802b0d54002401386a20012008c3770009003e0008a5680130004521400780022802001c00f000612040ba85770006001c240801301f2003c1eb8175067a12dc8668eef05d6229c004817f030615e412f80ba801300140168001000e004c36f8003090203e400783d702ea0cf425b90cd1dde0bac453810b0f121df4008805f044207b42da86c711f602e407287950f36034c43086750011004e001848100ed003e00180a1000e1204007801180ea03e403b400f800a017c00980e709221e52004ce4314a1001e0018481091a01da001c001000a001c02f800907ae000c09481010a12055c057801111fa005400b800f1146075c5258125039e1a8a00bc015001204a400189cf11c50056002802d0002001c00888fd00060024094810102ae142405083d700be0efc06386410a4a105c213801511c60ccc03a83a50326039c3cb8819087214e452588a30776008416781190166138c078829e802b00040028007002204a400480030202055c05083d700be171c0308895111e1e7441580e700ea021410681d714ae1a9416f86fa80231d54094400f800a165c004812900be171c00180a10172038c3cf889700c2190417d8427015202bc28489cf026201cc06540038012000c3d08165018e0514065800900061e84063812904ee14241eb8745002d000e00481290a120f5c001800f0032002403e4003800a0024094850907ae017c00180c3002210340e7850d0a0a07246038135042a0b8c74580548023000c094800901863a14008400380120f5c0018175002a010c0288084802b002400181750a120f5c00a8019820e049200ac02d000a0004001800902ea142400380f700ea006413783a500360eec525853909ea12c4425878d025a0b7c00a401b800600240ba8509003209bc083810c8033073c0e485050461004e0028001005a017c2d18a50802300242cc82490286003c00887a100d900260948755005a000400381290012292c1d38013002b1d6c52b4013800a0b7c0f384d302a500260008005220212f4083803b14ae091c1a681d2800f0014000800300be0d5424280070012004c00a80190132361471288830d950066002800100be1aac6ea88831ae9005600283550006005404c81c5038618a200ac0050026000c02f8dd50732005464389590152055c109893b040204f409d80cb19ca37646ca8d9f00ae00f40bc84da802b00b4002805f1baa0e6400980c106aa028c05280290406367c0bd80150f7617fc0b7813b022e1e043ea81e50bd217c40458ddb028208a200ac02d000a017c01482031b3e375421a879b1122458403a840f0b8e06cc04982391b29004e002802d01820d54001805f027e44bc4ac87bb01421e6c448916100ea004c207806b1baa00a42e381b3040610d40498d950472367a009c02d000a017c04c86291c4a171c21a804080130014016800700be0d5424280c10006150c3788cd517b2334400c8009027e44bc00989590f6e05342198431002a20a410d82fd197d0066002805f198a07140e18914800f00140c983550006001c09f912f12b21eec0508891003201ac04c801b003a007c05d80b709ca07aa00fc6cb0c1207fc2ce8daf05ee37940c2801f0aea0e4425784e50341007e002805f006e184200ec7190e460abc09980ba803714ac21484270436050406580bb0e9e00744794019800a0304003813f12b202840c9805f06aa12140018cd10026053400a821b017606743aa859e802b0c5423a4013800a0d54060813f12b2028402f87a10ad2031a004c0050002017c6628cbb0de2002419581cf0ff6155c66b4007805a0004002800306aa030402f8485000e05d42a2875b00961d542a38886801300043788cbb18560cac0198ce6800f07540a380c5045e05ac6684001800a00b4395811d00be00040238147000e00346ec8c07032d001e0168005008e051c004800100be047439580071bb2301c2c481c7002a00941358012802b00b40028001000e017c395811d1bb2011c0a38c070b12071c20781af01a208946628ddb20e606348984007805a001402380090316017c00380d1002a00643ad818d09ea290419889f68033001400084f100110056002802d0012001c12e8509008e051c0c5800100be151408e872b221207e451f804b0eb62ed2003c0090902154c0034013803e011c0134007805a001402381470002017c08e872b0536347c5f081370b12071c5b1802f008e099c14d8001139e04bc0328c9a800300b4011811d0002084410480070012062c00a801b0032055c00990dd22aa28fc2408e36802b00140168001042203ac0a38009004607f408e81670006343c5f580d1195a08fc0478d6680270014016800103fa0844050800700be047400a815700261a9427987970091008e016800104220284003811d0046055c01886bb002500c6002802d00020844075802302ae0b1c004800721ba00c44fc8149004d) (q (ReplayFast.packedGroup 4 0xb4c00e82e50e2d001600180011c8a219c40581750ea2001400e803706920a1c15a8002800b0014722885b01a600fc4ff40018002002400e8007031a005c0ba82e51a59001e004802d000e27ea004c003000e1d440048b04800f004c0034009800600043a887191f3e04a40ba8a4f04e600547bd40018006002c11781750ea20024001800b0252027c1a48045003a00dc016880711da22443a480010c1201042e386ed02c10006001800b003a0d2401b874902522014415826902ea1c647d886a50df6171c17280008013000c02c80451396293c087912f004e04fc00487b70f760b5c01980750256049c7348891073623741cb802b042e064c0d280210962008c0c3400b80060d24003800b0ea22c12005c349000e00b44fd4007808a006c0088801100620140698819105639440058e4d007e001c527400b80061a943a8812902ea003403c9011042e00c401084ad01ee0092003c7510007000c00382690251001e001807b000d002602280c10011001e00581bf00061d6c0078149006a001c01c818c8017000c3ca879901a63c34728803f00761d6c0074009802a013a001c003008a002c03a803d01ca1e540698207007e00a4004400b808e1d6c02285090a8a000c01e8019003a00b40048063005200bc41f85c71016022400884df0692) (ReplayFast.packedGroup 2 0x21d54001400180060004002800902ea04a404f82690ea2001a004c18d0009001e0018059001a1bac72288611122217473484fb003e011422c800700860b5c00e819f11ee0e6c0c98397149200ac1a28e2700fa069434f81d9030e02e420283790586008c5f3400780060164375834904ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33760 : (runProg 6 (evenMask 217) (s33760,get4 s33760 0) p33760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h23 h40 h64 h76 h78 h79 h84 h87 h90 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1127,(R Z5256 u79 79),Z1127,Z1127⟩,⟨Z1877,Z6434,Z1877,Z1877⟩,⟨(R u113 Z2720 113),Z7761,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3816,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u90 Z1337 90),(R Z5465 u22 22),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2080,(R Z6940 u40 40),Z2080,Z2080⟩,(R u128 Z2877 128)⟩,⟨⟨(R u78 Z492 78),(R Z4321 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1489,Z5696,Z1489,Z1489⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7317 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4560,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,Z5780,Z1659,Z1659⟩,⟨Z2522,Z7457,Z2522,Z2522⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1149 23),(R Z5274 u79 79),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1918 109),(R Z6725 u40 40),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2764,Z7791,Z2764,Z2764⟩⟩,⟨⟨Z247,Z3847,Z247,Z247⟩,⟨(R u90 Z1355 90),(R Z5485 u22 22),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7057 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u12 Z567 12),(R Z4353 u22 22),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1517,Z5719,Z1517,Z1517⟩,⟨(R u45 Z2311 45),(R Z7340 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u23 Z954 23),Z4612,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5814,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z7574,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1165 23),(R Z5295 u79 79),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1975,(R Z6772 u16 16),Z1975,Z1975⟩,Z2787⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3876,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1397,Z5655,Z1397,Z1397⟩,⟨(R Z2206 u110 110),Z7109,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u45 Z638 45),Z4498,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u78 Z1559 78),Z5739,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7366 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 (R u127 Z3239 127) 128)⟩,⟨⟨(R u84 Z1026 84),Z4680,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1778,Z5858,Z1778,Z1778⟩,⟨(R u113 Z2614 113),(R Z7646 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R Z5447 u22 22),Z1254,Z1254⟩,⟨(R Z2021 u40 40),(R Z6857 u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2847⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4215 u79 79),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R (R Z1435 u20 20) u26 26),Z5674,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2233 107),(R Z7180 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z4528,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R u127 Z1602 127),Z5761,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2505 49),(R Z7388 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u23 Z1056 23),(R (R Z5214 u22 22) u79 79),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1837,(R Z6246 u16 16),Z1837,Z1837⟩,⟨(R u84 Z2672 84),Z7693,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1133,(R Z5261 u79 79),Z1133,Z1133⟩,⟨Z1882,Z6486,Z1882,Z1882⟩,⟨Z2734,Z7771,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1342 90),(R Z5469 u22 22),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2087,(R Z7003 u40 40),Z2087,Z2087⟩,(R u128 Z2881 128)⟩,⟨⟨(R u90 Z505 90),(R Z4327 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1494,Z5702,Z1494,Z1494⟩,⟨(R u107 Z2273 107),(R Z7323 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3095 128)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4570,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1665,Z5786,Z1665,Z1665⟩,⟨(R u49 Z2527 49),(R Z7474 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1153 23),(R Z5279 u79 79),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u109 Z1931 109),Z6741,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2773,(R Z7803 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z281 78),Z3858,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1360,(R Z5494 u22 22),Z1360,Z1360⟩,⟨Z2155,(R (R Z7062 u16 16) u40 40),Z2155,Z2155⟩,Z2949⟩,⟨⟨(R u12 Z581 12),(R Z4359 u22 22),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5723,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2324 109),(R (R Z7347 u16 16) u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z982,Z4632,Z982,Z982⟩,⟨Z1746,Z5826,Z1746,Z1746⟩,⟨(R u49 Z2577 49),(R Z7599 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1171 23),(R Z5300 u79 79),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1982,(R Z6776 u16 16),Z1982,Z1982⟩,(R u23 Z2797 23)⟩,⟨⟨(R u23 Z320 23),Z3881,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1401,Z5659,Z1401,Z1401⟩,⟨(R u43 Z2216 43),(R Z7122 u40 40),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u109 Z663 109),Z4508,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1572,Z5744,Z1572,Z1572⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7371 u16 16) u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u84 Z1031 84),Z4696,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1782,Z5866,Z1782,Z1782⟩,⟨Z2633,(R Z7654 u40 40),Z2633,Z2633⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1279 u26 26),(R Z5451 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2032,(R Z6871 u40 40),Z2032,Z2032⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨Z406,(R Z4228 u79 79),Z406,Z406⟩,⟨(R u84 Z1444 84),Z5678,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2240 107),Z7261,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R Z746 u16 16),Z4537,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,Z5765,Z1625,Z1625⟩,⟨(R u113 Z2509 113),(R Z7393 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 Z3307 128)⟩,⟨⟨Z1077,(R (R Z5218 u22 22) u79 79),Z1077,Z1077⟩,⟨(R Z1858 u40 40),(R (R Z6270 u16 16) u40 40),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2681,Z7708,Z2681,Z2681⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,(R Z5265 u79 79),Z1137,Z1137⟩,⟨Z1887,(R Z6606 u40 40),Z1887,Z1887⟩,⟨Z2745,Z7779,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1346 90),(R Z5476 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R Z2097 u72 72),(R Z7022 u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2889⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4331 u22 22),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1505,Z5709,Z1505,Z1505⟩,⟨(R u45 Z2299 45),(R Z7332 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3105⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4576,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u128 Z1670 128),Z5798,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u49 Z2531 49),(R Z7495 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1157 23),(R Z5283 u79 79),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1950,(R Z6764 u16 16),Z1950,Z1950⟩,⟨Z2778,Z7809,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z291 78),Z3862,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1371,(R Z5499 u22 22),Z1371,Z1371⟩,⟨Z2177,(R Z7066 u16 16),Z2177,Z2177⟩,Z2960⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4469,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1547,Z5728,Z1547,Z1547⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z7357 u16 16),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1018 84),Z4650,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1755,Z5833,Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z7607,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u8 Z1209 8) 23),(R Z5305 u79 79),(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R Z1991 u110 110),(R Z6800 u40 40),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2819⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (R Z4195 u22 22) u79 79),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1409,Z5664,Z1409,Z1409⟩,⟨(R u43 Z2223 43),(R Z7146 u40 40),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u78 Z700 78),Z4516,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u23 Z1577 23),Z5750,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u128 Z2480 128),(R Z7375 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u84 Z1035 84),Z4704,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u43 Z1801 43),(R Z6006 u40 40),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R Z2650 u20 20),Z7664,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1286 90),(R Z5456 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2043 u111 111),Z6889,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u65 Z446 65),(R Z4238 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1466,Z5684,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R Z7298 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3054⟩,⟨⟨Z750,Z4541,Z750,Z750⟩,⟨Z1636,Z5770,Z1636,Z1636⟩,⟨(R u113 Z2513 113),(R Z7417 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3317⟩,⟨⟨(R Z1090 u87 87),(R Z5248 u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1863 u40 40),Z6402,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2694 49),Z7737,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1144,(R Z5270 u79 79),Z1144,Z1144⟩,⟨(R u45 Z1892 45),Z6674,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2756 u22 22),(R Z7784 u40 40),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3833,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1350 90),(R Z5481 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2101 u72 72),(R Z7053 u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u43 Z531 43),(R Z4349 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1513,Z5713,Z1513,Z1513⟩,⟨(R u45 Z2306 45),(R Z7336 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4592,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5808,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z7535,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1161 23),(R Z5288 u79 79),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z1965 u40 40),(R Z6768 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2782,(R Z7833 u40 40),Z2782,Z2782⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1387,(R Z5504 u22 22),Z1387,Z1387⟩,⟨(R Z2202 u110 110),Z7073,(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z2971 u26 26)⟩,⟨⟨Z618,Z4474,Z618,Z618⟩,⟨(R u78 Z1553 78),Z5734,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2334 45),(R Z7362 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u84 Z1022 84),Z4664,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1770,Z5850,Z1770,Z1770⟩,⟨(R u113 Z2603 113),(R Z7618 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1238 84),(R Z5443 u22 22),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1996,(R Z6842 u40 40),Z1996,Z1996⟩,(R Z2836 u87 87)⟩,⟨⟨(R u8 Z356 8),(R Z4210 u79 79),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u12 Z1419 12),Z5668,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2228 107),(R Z7159 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u78 Z709 78),Z4522,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1584,Z5756,Z1584,Z1584⟩,⟨(R u49 Z2495 49),(R (R Z7383 u16 16) u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u84 Z1039 84),(R (R Z5210 u22 22) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u107 Z1818 107),(R Z6145 u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2663 84),(R Z7674 u40 40),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3540⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3800,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1306,(R Z5460 u22 22),Z1306,Z1306⟩,⟨(R Z2048 u111 111),(R Z6923 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2873⟩,⟨⟨(R u12 Z463 12),(R Z4243 u79 79),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1472,Z5690,Z1472,Z1472⟩,⟨(R u43 Z2248 43),(R Z7308 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4546,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5775,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z7441,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3321⟩,⟨⟨Z1122,(R Z5252 u79 79),Z1122,Z1122⟩,⟨Z1869,Z6418,Z1869,Z1869⟩,⟨(R u113 Z2713 113),Z7744,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,(R Z5258 u79 79),Z1128,Z1128⟩,⟨Z1879,Z6438,Z1879,Z1879⟩,⟨(R u113 Z2725 113),Z7764,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨(R u90 Z1338 90),(R Z5466 u22 22),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2081,(R Z6953 u40 40),Z2081,Z2081⟩,Z2878⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4323 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1490,Z5698,Z1490,Z1490⟩,⟨(R u107 Z2269 107),(R Z7320 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4564,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1660 128),Z5781,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2523 49),Z7458,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1150 23),(R Z5275 u79 79),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1924 109),(R Z6732 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2768,Z7792,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z251 8),Z3848,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1356 90),(R Z5488 u22 22),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7058 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2942⟩,⟨⟨(R u12 Z568 12),(R Z4355 u22 22),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1519,Z5720,Z1519,Z1519⟩,⟨(R u45 Z2312 45),(R Z7341 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R Z960 u20 20),Z4616,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5823,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),Z7584,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1166 23),(R Z5296 u79 79),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1976,(R (R Z6773 u16 16) u40 40),Z1976,Z1976⟩,Z2790⟩,⟨⟨(R u8 Z309 8),Z3877,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1398,Z5656,Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z7110,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2984⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4500,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5740,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7367 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u128 (R u127 Z3241 127) 128)⟩,⟨⟨(R u84 Z1027 84),Z4684,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1779,Z5860,Z1779,Z1779⟩,⟨(R u113 Z2616 113),Z7648,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1275 u26 26),(R Z5448 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2025,(R Z6863 u40 40),Z2025,Z2025⟩,Z2853⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z4216 u79 79),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u90 Z1440 90),Z5675,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2234 107),(R Z7184 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R u78 Z721 78) u110 110),Z4530,(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨(R u127 Z1605 127),Z5762,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2506 113),(R Z7389 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u23 Z1057 23),(R (R Z5215 u22 22) u79 79),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1841,(R Z6262 u16 16),Z1841,Z1841⟩,⟨(R u84 Z2673 84),Z7701,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1134,(R Z5262 u79 79),Z1134,Z1134⟩,⟨Z1884,Z6554,Z1884,Z1884⟩,⟨Z2736,Z7772,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z207 1),Z3826,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1343 90),(R Z5470 u22 22),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2089,Z7005,Z2089,Z2089⟩,(R u128 Z2883 128)⟩,⟨⟨Z512,(R Z4328 u22 22),Z512,Z512⟩,⟨Z1497,Z5703,Z1497,Z1497⟩,⟨(R u107 Z2274 107),(R Z7324 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u128 Z3096 128)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4571,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u128 Z1666 128),Z5792,(R u128 Z1666 128),(R u128 Z1666 128)⟩,⟨(R u49 Z2528 49),(R Z7475 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1154 23),(R Z5280 u79 79),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1939,(R Z6742 u40 40),Z1939,Z1939⟩,⟨Z2774,(R Z7804 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z282 78),Z3859,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1361,(R Z5495 u22 22),Z1361,Z1361⟩,⟨Z2172,(R Z7063 u16 16),Z2172,Z2172⟩,Z2952⟩,⟨⟨(R u12 Z585 12),(R Z4360 u22 22),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5725,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2325 109),(R Z7353 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3158⟩,⟨⟨(R Z988 u87 87),Z4636,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1748,Z5828,Z1748,Z1748⟩,⟨(R u49 Z2578 49),Z7600,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1172 23),(R Z5301 u79 79),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1985,(R Z6777 u16 16),Z1985,Z1985⟩,(R Z2808 u63 63)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3934,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1403,Z5660,Z1403,Z1403⟩,⟨(R u43 Z2217 43),(R Z7131 u40 40),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2989⟩,⟨⟨(R u109 Z664 109),Z4513,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1573,Z5745,Z1573,Z1573⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7372 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u84 Z1032 84),Z4698,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1784,Z5869,Z1784,Z1784⟩,⟨Z2634,Z7656,Z2634,Z2634⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1281 90),(R Z5452 u22 22),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2035,(R Z6872 u40 40),Z2035,Z2035⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u1 Z414 1),(R Z4232 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1448 84),Z5681,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7266 u40 40),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R Z747 u16 16),Z4538,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1626,Z5766,Z1626,Z1626⟩,⟨(R u113 Z2510 113),(R Z7395 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u128 Z3309 128)⟩,⟨⟨Z1078,(R (R Z5219 u22 22) u79 79),Z1078,Z1078⟩,⟨(R Z1859 u40 40),(R Z6278 u16 16),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2682 49),Z7715,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R Z5266 u79 79),Z1140,Z1140⟩,⟨Z1888,(R Z6658 u40 40),Z1888,Z1888⟩,⟨Z2748,Z7780,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1347 90),(R Z5477 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2098 u72 72),(R Z7023 u40 40),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2893⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z4332 u22 22),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1506,Z5710,Z1506,Z1506⟩,⟨(R u45 Z2300 45),(R Z7333 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4580,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u128 Z1671 128),Z5799,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u49 Z2532 49),Z7499,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1158 23),(R Z5285 u79 79),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1961,(R Z6765 u16 16),Z1961,Z1961⟩,⟨Z2779,Z7812,Z2779,Z2779⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨Z1383,(R Z5500 u22 22),Z1383,Z1383⟩,⟨Z2178,Z7068,Z2178,Z2178⟩,Z2963⟩,⟨⟨(R u12 Z589 12),Z4470,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u78 Z1548 78),Z5729,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2330 45),(R Z7358 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1019 84),Z4652,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1756,Z5835,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z7608,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1210 23),(R Z5307 u79 79),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R Z1993 u110 110),(R Z6812 u40 40),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R u127 Z2821 127)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z4196 u22 22) u79 79),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1410,Z5665,Z1410,Z1410⟩,⟨(R u43 Z2224 43),Z7150,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2993⟩,⟨⟨(R u78 Z702 78),Z4518,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1578,Z5753,Z1578,Z1578⟩,⟨(R u128 Z2481 128),(R (R Z7377 u16 16) u40 40),(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u84 Z1036 84),Z4712,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u43 Z1802 43),Z6050,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2651 u20 20),Z7665,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3521⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨(R u90 Z1287 90),(R Z5457 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2044 u111 111),(R Z6895 u40 40),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2869⟩,⟨⟨(R u65 Z449 65),(R Z4240 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1467,Z5685,Z1467,Z1467⟩,⟨(R u43 Z2245 43),(R Z7299 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3056⟩,⟨⟨(R u78 Z819 78),Z4542,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5771,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z7420,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3318⟩,⟨⟨(R Z1091 u87 87),(R Z5249 u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1864,Z6406,Z1864,Z1864⟩,⟨Z2705,Z7738,Z2705,Z2705⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1145,(R Z5271 u79 79),Z1145,Z1145⟩,⟨(R u45 Z1898 45),Z6694,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2757 u22 22),(R Z7785 u40 40),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1351 90),(R Z5482 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2102,(R Z7054 u16 16),Z2102,Z2102⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z554 107),(R Z4350 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1514,Z5714,Z1514,Z1514⟩,⟨(R u45 Z2308 45),(R (R Z7337 u16 16) u40 40),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u90 Z926 90),Z4600,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5809,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7540 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1162 23),(R Z5289 u79 79),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R Z1966 u40 40),(R Z6769 u16 16),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2783,(R Z7834 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z302 8),Z3873,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1388,(R Z5506 u22 22),Z1388,Z1388⟩,⟨(R Z2203 u110 110),(R Z7076 u40 40),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u45 Z631 45),Z4484,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u78 Z1555 78),Z5735,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u45 Z2335 45),(R Z7363 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u84 Z1023 84),Z4668,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1771,Z5853,Z1771,Z1771⟩,⟨(R u113 Z2604 113),(R Z7619 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1240 84),(R Z5444 u22 22),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2017 u40 40),(R Z6850 u40 40),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2840⟩,⟨⟨(R u8 Z359 8),(R Z4212 u79 79),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1420,Z5669,Z1420,Z1420⟩,⟨(R u107 Z2229 107),(R Z7160 u40 40),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z711 78),Z4524,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u23 Z1586 23),Z5757,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u49 Z2496 49),(R (R Z7384 u16 16) u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u84 Z1040 84),(R (R Z5211 u22 22) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z1819 107),(R Z6146 u40 40),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u84 Z2664 84),(R Z7675 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3543⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3801,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u90 Z1334 90),(R Z5461 u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2076,(R Z6924 u16 16),Z2076,Z2076⟩,(R u128 Z2874 128)⟩,⟨⟨(R u12 Z474 12),(R Z4244 u79 79),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1473,Z5691,Z1473,Z1473⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z7312 u16 16),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4548,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1653,Z5776,Z1653,Z1653⟩,⟨(R u113 Z2518 113),Z7444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3322⟩,⟨⟨Z1123,(R Z5253 u79 79),Z1123,Z1123⟩,⟨Z1874,Z6422,Z1874,Z1874⟩,⟨(R u113 Z2714 113),Z7746,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1131,(R Z5259 u79 79),Z1131,Z1131⟩,⟨Z1880,Z6442,Z1880,Z1880⟩,⟨(R u113 Z2726 113),Z7766,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1340 90),(R Z5467 u22 22),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2083,(R Z6965 u40 40),Z2083,Z2083⟩,Z2879⟩,⟨⟨(R u78 Z503 78),(R Z4324 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1492,Z5699,Z1492,Z1492⟩,⟨(R u107 Z2270 107),(R Z7321 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 Z1661 128),Z5783,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2524 49),(R Z7462 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1151 23),(R Z5277 u79 79),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1925 109),Z6733,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2769,(R Z7797 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z260 8),Z3849,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1358 90),(R Z5489 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7059 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2946⟩,⟨⟨(R u12 Z573 12),(R Z4357 u22 22),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1523,Z5721,Z1523,Z1523⟩,⟨(R u109 Z2322 109),(R Z7344 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u84 Z970 84),Z4628,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1731,Z5824,Z1731,Z1731⟩,⟨Z2575,(R Z7591 u40 40),Z2575,Z2575⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1167 23),(R Z5298 u79 79),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1979,(R Z6774 u16 16),Z1979,Z1979⟩,(R u23 Z2791 23)⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3878,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1399,Z5657,Z1399,Z1399⟩,⟨(R u43 Z2213 43),(R Z7112 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4505,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5741,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨Z2435,(R Z7368 u16 16),Z2435,Z2435⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u84 Z1028 84),Z4688,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1780,Z5863,Z1780,Z1780⟩,⟨Z2626,Z7650,Z2626,Z2626⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1276 u26 26),(R Z5449 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2028,(R Z6869 u40 40),Z2028,Z2028⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4220 u79 79),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5676,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2238 107),(R Z7232 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4532,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u127 Z1611 127),Z5763,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2507 113),(R Z7390 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 Z3301 128)⟩,⟨⟨(R Z1067 u22 22),(R (R Z5216 u22 22) u79 79),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1847,(R Z6265 u16 16),Z1847,Z1847⟩,⟨(R u84 Z2674 84),(R Z7706 u40 40),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,(R Z5263 u79 79),Z1135,Z1135⟩,⟨Z1885,(R Z6578 u40 40),Z1885,Z1885⟩,⟨Z2737,(R Z7776 u40 40),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1344 90),(R Z5471 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2092,(R Z7010 u40 40),Z2092,Z2092⟩,(R u128 Z2884 128)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4329 u22 22),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1503,Z5705,Z1503,Z1503⟩,⟨(R u107 Z2276 107),(R (R Z7326 u16 16) u40 40),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u128 Z3097 128)⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4572,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u128 Z1667 128),Z5796,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u49 Z2529 49),(R Z7476 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩,⟨⟨⟨Z35,Z3674,Z35,Z35⟩,⟨(R u23 Z1155 23),(R Z5281 u79 79),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1943,Z6746,Z1943,Z1943⟩,⟨Z2776,(R Z7805 u40 40),Z2776,Z2776⟩⟩,⟨⟨Z283,Z3860,Z283,Z283⟩,⟨Z1362,(R Z5496 u22 22),Z1362,Z1362⟩,⟨Z2175,(R Z7064 u16 16),Z2175,Z2175⟩,Z2957⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4361 u22 22),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5726,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2326 109),(R Z7354 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3176⟩,⟨⟨(R u84 Z1016 84),Z4640,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1749,Z5829,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z7601,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1173 23),(R Z5303 u79 79),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1988,(R Z6787 u40 40),Z1988,Z1988⟩,(R u127 Z2815 127)⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4193 u22 22) u79 79),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1407,Z5661,Z1407,Z1407⟩,⟨(R u43 Z2218 43),(R Z7139 u40 40),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u78 Z698 78),Z4514,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u23 Z1574 23),Z5747,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7373 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u84 Z1033 84),Z4700,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u43 Z1789 43),Z5903,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2639,Z7662,Z2639,Z2639⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1283 90),(R Z5454 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2038,Z6876,Z2038,Z2038⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4234 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5682,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨Z2242,(R Z7279 u40 40),Z2242,Z2242⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z748 u16 16),Z4539,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1627,Z5768,Z1627,Z1627⟩,⟨(R u113 Z2511 113),Z7398,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 Z3310 128)⟩,⟨⟨Z1088,(R (R Z5220 u22 22) u79 79),Z1088,Z1088⟩,⟨(R Z1860 u40 40),Z6298,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u49 Z2687 49),Z7734,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,(R Z5268 u79 79),Z1142,Z1142⟩,⟨Z1889,(R Z6659 u40 40),Z1889,Z1889⟩,⟨Z2751,(R Z7782 u40 40),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1348 90),(R Z5478 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2099 u72 72),(R Z7024 u40 40),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u43 Z525 43),(R Z4337 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1507,Z5711,Z1507,Z1507⟩,⟨(R u45 Z2301 45),(R Z7334 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u84 Z922 84),Z4582,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1672,Z5802,Z1672,Z1672⟩,⟨(R u113 Z2549 113),(R Z7506 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1159 23),(R Z5286 u79 79),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1962,(R Z6766 u16 16),Z1962,Z1962⟩,⟨Z2780,(R Z7818 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z293 78),Z3864,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1384,(R Z5501 u22 22),Z1384,Z1384⟩,⟨Z2195,Z7069,Z2195,Z2195⟩,(R Z2968 u26 26)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4471,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u90 Z1550 90),Z5730,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2331 45),(R Z7359 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1020 84),Z4654,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1768,Z5840,Z1768,Z1768⟩,⟨(R u49 Z2591 49),(R Z7612 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3460⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨(R u23 (R u8 Z1211 8) 23),(R Z5308 u79 79),(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R Z1994 u110 110),(R Z6823 u40 40),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R u127 Z2827 127)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4206 u79 79),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1411,Z5666,Z1411,Z1411⟩,⟨(R u43 Z2225 43),(R Z7152 u40 40),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2999⟩,⟨⟨(R u78 Z705 78),Z4520,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u23 Z1580 23),Z5754,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z7378 u16 16),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u84 Z1037 84),Z4716,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1807,(R Z6078 u40 40),Z1807,Z1807⟩,⟨(R Z2652 u20 20),(R Z7667 u40 40),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3524⟩⟩,⟨⟨⟨Z141,Z3797,Z141,Z141⟩,⟨Z1292,(R Z5458 u22 22),Z1292,Z1292⟩,⟨(R Z2046 u111 111),(R Z6917 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2870⟩,⟨⟨Z455,(R Z4241 u79 79),Z455,Z455⟩,⟨Z1468,Z5687,Z1468,Z1468⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7301 u16 16) u40 40),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z3061⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u79 79),Z4543,(R (R (R Z828 u72 72) u76 76) u79 79),(R (R (R Z828 u72 72) u76 76) u79 79)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5772,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R Z7428 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3319⟩,⟨⟨Z1093,(R Z5250 u79 79),Z1093,Z1093⟩,⟨Z1866,Z6410,Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z7739,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1146,(R Z5272 u79 79),Z1146,Z1146⟩,⟨(R u45 Z1904 45),Z6713,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2759 u22 22),Z7787,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1353 90),(R Z5483 u22 22),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z558 107),(R Z4351 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1515,Z5715,Z1515,Z1515⟩,⟨(R u45 Z2309 45),(R Z7338 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u90 Z927 90),Z4604,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5811,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2554 113),Z7548,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1163 23),(R Z5290 u79 79),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R Z1967 u40 40),(R Z6770 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2784,(R Z7837 u40 40),Z2784,Z2784⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3874,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1392,Z5653,Z1392,Z1392⟩,⟨(R Z2204 u110 110),(R Z7089 u40 40),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u45 Z633 45),Z4492,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1556 90),Z5736,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2337 45),(R (R Z7364 u16 16) u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u84 Z1024 84),Z4674,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1772,Z5854,Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R Z7621 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1242,(R Z5445 u22 22),Z1242,Z1242⟩,⟨(R Z2018 u40 40),Z6852,(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2841⟩,⟨⟨(R u8 Z365 8),(R Z4213 u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u12 Z1423 12),Z5670,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2230 107),(R Z7161 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u78 Z714 78),Z4525,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u23 Z1589 23),Z5758,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2499 49),(R (R Z7385 u16 16) u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u84 Z1041 84),(R (R Z5212 u22 22) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1827 107),Z6182,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2669 84),(R Z7676 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3553⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3811,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1335 90),(R Z5462 u22 22),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2077,(R (R Z6926 u16 16) u40 40),Z2077,Z2077⟩,(R u128 Z2875 128)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4246 u79 79),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1475,Z5693,Z1475,Z1475⟩,⟨(R u43 Z2250 43),(R (R Z7314 u16 16) u40 40),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4554,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1654,Z5777,Z1654,Z1654⟩,⟨(R u113 Z2519 113),Z7449,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3323⟩,⟨⟨Z1124,(R Z5254 u79 79),Z1124,Z1124⟩,⟨Z1875,(R Z6426 u40 40),Z1875,Z1875⟩,⟨(R u113 Z2718 113),(R Z7755 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3617,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1132,(R Z5260 u79 79),Z1132,Z1132⟩,⟨Z1881,(R Z6470 u40 40),Z1881,Z1881⟩,⟨Z2731,(R Z7770 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z3820,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1341 90),(R Z5468 u22 22),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2086,(R Z6976 u40 40),Z2086,Z2086⟩,(R u128 Z2880 128)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4325 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1493,Z5700,Z1493,Z1493⟩,⟨(R u107 Z2271 107),(R Z7322 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u128 Z3091 128)⟩,⟨⟨Z883,Z4569,Z883,Z883⟩,⟨(R u128 Z1664 128),Z5784,(R u128 Z1664 128),(R u128 Z1664 128)⟩,⟨(R u49 Z2526 49),(R Z7468 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1152 23),(R Z5278 u79 79),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u109 Z1930 109),Z6735,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2770,Z7799,Z2770,Z2770⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3854,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1359 90),(R Z5491 u22 22),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2947⟩,⟨⟨(R u12 Z579 12),(R Z4358 u22 22),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5722,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2323 109),(R Z7345 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u84 Z971 84),Z4630,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1742,Z5825,Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z7593,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1168 23),(R Z5299 u79 79),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1981,(R Z6775 u16 16),Z1981,Z1981⟩,(R u23 Z2794 23)⟩,⟨⟨(R u23 Z314 23),Z3879,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1400,Z5658,Z1400,Z1400⟩,⟨(R u43 Z2214 43),Z7113,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4507,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1565 78),Z5743,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7370 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u84 Z1030 84),Z4694,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1781,Z5864,Z1781,Z1781⟩,⟨Z2628,Z7652,Z2628,Z2628⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1278 u26 26),(R Z5450 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2029,(R Z6870 u40 40),Z2029,Z2029⟩,(R Z2863 u40 40)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4224 u79 79),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u90 Z1443 90),Z5677,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2239 107),Z7253,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R u78 Z723 78) u110 110),Z4536,(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5764,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u113 Z2508 113),(R Z7392 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 Z3302 128)⟩,⟨⟨Z1076,(R (R Z5217 u22 22) u79 79),Z1076,Z1076⟩,⟨Z1853,(R Z6266 u16 16),Z1853,Z1853⟩,⟨Z2675,Z7707,Z2675,Z2675⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,(R Z5264 u79 79),Z1136,Z1136⟩,⟨Z1886,Z6586,Z1886,Z1886⟩,⟨Z2742,Z7778,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1345 90),(R Z5475 u22 22),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2096,(R Z7016 u40 40),Z2096,Z2096⟩,(R u128 Z2886 128)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4330 u22 22),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1504,Z5708,Z1504,Z1504⟩,⟨(R Z2294 u76 76),(R Z7328 u16 16),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3102⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4574,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1668,Z5797,Z1668,Z1668⟩,⟨(R u49 Z2530 49),(R Z7477 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1156 23),(R Z5282 u79 79),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1949,(R Z6758 u40 40),Z1949,Z1949⟩,⟨Z2777,Z7808,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z290 78),Z3861,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1365,(R Z5497 u22 22),Z1365,Z1365⟩,⟨Z2176,(R Z7065 u16 16),Z2176,Z2176⟩,Z2958⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4363 u22 22),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u90 Z1546 90),Z5727,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u109 Z2327 109),(R (R Z7356 u16 16) u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1017 84),Z4644,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1754,Z5830,Z1754,Z1754⟩,⟨(R u49 Z2587 49),(R Z7606 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R Z5304 u79 79),Z1201,Z1201⟩,⟨(R Z1990 u110 110),Z6799,(R Z1990 u110 110),(R Z1990 u110 110)⟩,(R u127 Z2818 127)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4194 u22 22) u79 79),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1408,Z5663,Z1408,Z1408⟩,⟨(R u43 Z2222 43),Z7141,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u78 Z699 78),Z4515,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1575,Z5748,Z1575,Z1575⟩,⟨(R u128 Z2478 128),(R Z7374 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u84 Z1034 84),Z4702,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u43 Z1793 43),Z5978,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2645,Z7663,Z2645,Z2645⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1284 90),(R Z5455 u22 22),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2041,(R Z6885 u16 16),Z2041,Z2041⟩,Z2867⟩,⟨⟨(R u65 Z440 65),(R Z4236 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5683,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u43 Z2243 43),(R Z7295 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3052⟩,⟨⟨(R Z749 u16 16),Z4540,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,Z5769,Z1630,Z1630⟩,⟨(R u113 Z2512 113),Z7414,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 Z3316 128)⟩,⟨⟨(R Z1089 u87 87),(R Z5247 u79 79),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1862 u40 40),Z6350,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2688 49),(R Z7735 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1143,(R Z5269 u79 79),Z1143,Z1143⟩,⟨Z1890,(R Z6667 u40 40),Z1890,Z1890⟩,⟨Z2755,(R Z7783 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1349 90),(R Z5479 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2100 u72 72),(R Z7047 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2916⟩,⟨⟨(R u43 Z530 43),(R Z4338 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1510,Z5712,Z1510,Z1510⟩,⟨(R u45 Z2303 45),(R Z7335 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4584,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1678,Z5803,Z1678,Z1678⟩,⟨(R u113 Z2550 113),(R Z7533 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1160 23),(R Z5287 u79 79),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z1964 u40 40),(R Z6767 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2781,(R Z7819 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R Z296 u72 72),Z3866,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1385,(R Z5503 u22 22),Z1385,Z1385⟩,⟨Z2201,Z7070,Z2201,Z2201⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4472,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5732,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2332 45),(R Z7360 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z1021 84),Z4656,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1769,Z5841,Z1769,Z1769⟩,⟨(R u113 Z2602 113),Z7615,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨(R u8 Z1221 8),(R Z5310 u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z1995 u110 110),(R Z6833 u40 40),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R u127 Z2830 127)⟩,⟨⟨(R u8 Z354 8),(R Z4208 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,Z5667,Z1413,Z1413⟩,⟨(R u107 Z2226 107),(R Z7158 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u78 Z708 78),Z4521,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u23 Z1583 23),Z5755,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u49 Z2490 49),(R Z7379 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u84 Z1038 84),Z4724,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1815 107),Z6118,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u84 Z2661 84),(R Z7673 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3536⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3799,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1293,(R Z5459 u22 22),Z1293,Z1293⟩,⟨(R Z2047 u111 111),(R Z6920 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2872⟩,⟨⟨Z459,(R Z4242 u79 79),Z459,Z459⟩,⟨Z1471,Z5689,Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R Z7305 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3067⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4544,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5774,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z7432,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3320⟩,⟨⟨(R Z1094 u87 87),(R Z5251 u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1867,Z6414,Z1867,Z1867⟩,⟨(R u113 Z2712 113),(R Z7742 u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,(R Z5273 u79 79),Z1147,Z1147⟩,⟨Z1913,(R Z6715 u16 16),Z1913,Z1913⟩,⟨(R Z2760 u22 22),Z7789,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z244,Z3845,Z244,Z244⟩,⟨(R u90 Z1354 90),(R Z5484 u22 22),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4352 u22 22),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1516,Z5718,Z1516,Z1516⟩,⟨(R u45 Z2310 45),(R Z7339 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z936,Z4608,Z936,Z936⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5812,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7572 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1164 23),(R Z5292 u79 79),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z1969 u40 40),(R Z6771 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2786,(R Z7838 u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z305 8),Z3875,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1393,Z5654,Z1393,Z1393⟩,⟨Z2205,(R Z7101 u40 40),Z2205,Z2205⟩,(R u90 Z2979 90)⟩,⟨⟨(R u45 Z634 45),Z4496,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5738,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7365 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 (R u127 Z3238 127) 128)⟩,⟨⟨(R u84 Z1025 84),Z4676,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1775,Z5855,Z1775,Z1775⟩,⟨(R u113 Z2613 113),Z7644,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5446 u22 22),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2020 u40 40),Z6856,(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2844⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4214 u79 79),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u12 Z1432 12),Z5673,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u107 Z2232 107),Z7165,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4527,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1599,Z5759,Z1599,Z1599⟩,⟨(R u49 Z2502 49),(R (R Z7386 u16 16) u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z1042,(R (R Z5213 u22 22) u79 79),Z1042,Z1042⟩,⟨(R u107 Z1828 107),(R Z6242 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u84 Z2670 84),Z7683,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3555⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3813,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1336 90),(R Z5464 u22 22),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2078,(R Z6929 u16 16),Z2078,Z2078⟩,Z2876⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4248 u79 79),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1477,Z5694,Z1477,Z1477⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7316 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1656,Z5779,Z1656,Z1656⟩,⟨(R u113 Z2521 113),(R Z7455 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3324⟩,⟨⟨Z1125,(R Z5255 u79 79),Z1125,Z1125⟩,⟨Z1876,Z6430,Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z7757 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33760 ok33760)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s18970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157785739360) (lf 57349) (lf 57349)) (node (lf 130854635749518) (lf 114359947362316) (lf 130854635749518) (lf 130854635749518)) (lf 14564368585) (lf 14093884496544902529118)) (node (node (lf 10403045515) (lf 954857689606422558) (lf 10403045515) (lf 10403045515)) (node (lf 12819325111) (lf 1153012775078117412) (lf 12819325111) (lf 12819325111)) (lf 106994141370981130044981282) (lf 3506487)) (node (node (lf 1269907) (lf 1080966177365033014) (lf 1269907) (lf 1269907)) (node (lf 128107668906181) (lf 1153029269497610302) (lf 128107668906181) (lf 128107668906181)) (lf 16040960235) (lf 3473791)) (node (node (lf 22542605918217) (lf 122607894986800) (lf 22542605918217) (lf 22542605918217)) (lf 114912858316945) (lf 1153054011731837160) (lf 139651064479870))) (node (node (node (lf 1597587) (lf 1144037460319125600) (lf 1597587) (lf 1597587)) (node (lf 466981) (lf 7010510423617259749390) (lf 466981) (lf 466981)) (lf 1810643) (lf 17249067233)) (node (node (lf 9731956871) (lf 1008911880251244574) (lf 9731956871) (lf 9731956871)) (node (lf 140750441922720) (lf 1153049058962374692) (lf 140750441922720) (lf 140750441922720)) (lf 7047258181) (lf 3440975)) (node (node (lf 105014166282391) (lf 131954281758832) (lf 105014166282391) (lf 105014166282391)) (node (lf 13758980235) (lf 1153052360450097232) (lf 13758980235) (lf 13758980235)) (lf 132507057627309) (lf 123158389719136)) (node (node (lf 57727649128457) (lf 140746615259144) (lf 57727649128457) (lf 57727649128457)) (lf 132506252353681) (lf 16443662549) (lf 927853686511222860))) (node (node (node (lf 2617368583) (lf 139649520484376) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 828753601639153702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321741) (lf 3178765)) (node (node (lf 936836693155233928) (lf 918839888374759464) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 125908377215173) (lf 7674728333653995716650) (lf 125908377215173) (lf 125908377215173)) (lf 15369543845) (lf 3473761)) (node (node (lf 319523) (lf 1144026468424073292) (lf 319523) (lf 319523)) (lf 1062970472298815690) (lf 140203907735759) (lf 900827138461597726)) (node (node (lf 1044936279962452104) (lf 6789149491433807593480) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16443482325) (lf 16577896681) (lf 113259361976344))) (node (node (node (lf 92918464454791) (lf 113262583201816) (lf 92918464454791) (lf 92918464454791)) (node (lf 1126004372998078634) (lf 140750240350270) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1827023) (lf 3227941)) (node (node (lf 10671546515) (lf 109964049088584) (lf 10671546515) (lf 10671546515)) (node (lf 1646665) (lf 1062963868517138480) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3457393)) (node (node (lf 10846928731713944436742) (lf 1004407179635572744) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 8781650092566125297806) (lf 62129722695729) (lf 113262785298510)) (node (node (lf 129753983303844) (lf 8560117987306438590472) (lf 129753983303844) (lf 129753983303844)) (lf 1777815) (lf 1153056760913526968) (lf 100067102031926)))) (node (node (node (node (lf 548875) (lf 112163072114764) (lf 548875) (lf 548875)) (node (lf 20402012209) (lf 17180262412) (lf 20402012209) (lf 20402012209)) (lf 1777865) (lf 115457101795695841518534718)) (node (node (lf 909820593553129611) (lf 105565599809566) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 17114325179) (lf 6789203550022498926628) (lf 17114325179) (lf 17114325179)) (lf 1876163) (lf 3227973)) (node (node (lf 10671579275) (lf 954868686333313078) (lf 10671579275) (lf 10671579275)) (node (lf 8560262142083443769540) (lf 1153051259730493502) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846282987) (lf 13087408152)) (node (node (lf 57727649128487) (lf 140752455090226) (lf 57727649128487) (lf 57727649128487)) (lf 132506252353743) (lf 1153054011597586640) (lf 112163273834572))) (node (node (node (lf 4630585349) (lf 1144001175226662936) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 1153049057485979662) (lf 1499191) (lf 1499191)) (lf 1827019) (lf 17248952513)) (node (node (lf 13892722831) (lf 819749701456150568) (lf 13892722831) (lf 13892722831)) (node (lf 565315) (lf 1153014974235623462) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3391829)) (node (node (lf 8191210140627843104910) (lf 1008922877246570580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 1153052362060709992) (lf 1679437) (lf 1679437)) (lf 1080994218401956012) (lf 13087637528)) (node (node (lf 128104447402149) (lf 87970057420808) (lf 128104447402149) (lf 128104447402149)) (lf 8855446076609906933904) (lf 8523800631) (lf 954876383787122766))) (node (node (node (lf 13355786375) (lf 954863182198259736) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651826838) (lf 114359947362352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761933) (lf 3326221)) (node (node (lf 114359947894920) (lf 1144019869743693864) (lf 114359947894920) (lf 114359947894920)) (node (lf 8412634141899923931268) (lf 8781587021274110623786) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 3162467)) (node (node (lf 1368227) (lf 1144027567935701070) (lf 1368227) (lf 1368227)) (lf 43435743043599) (lf 17114718439) (lf 1080971123556745246)) (node (node (lf 1342130965958639626) (lf 1153012773199069192) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 974937) (lf 16577798329) (lf 139647641436184))) (node (node (node (lf 110510650499205) (lf 139650862661656) (lf 110510650499205) (lf 110510650499205)) (node (lf 1564735) (lf 1071971071261786192) (lf 1564735) (lf 1564735)) (lf 12986944728738600517712) (lf 3227943)) (node (node (lf 12282159239) (lf 123158188621920) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 1071984262045827120) (lf 57729259970569) (lf 57729259970569)) (lf 128108608430249) (lf 3277175)) (node (node (lf 11342766215) (lf 140752454746120) (lf 11342766215) (lf 11342766215)) (lf 44535523156041) (lf 13577312605488510795824) (lf 107214867447862)) (node (node (lf 16040419495) (lf 7674728314962298044424) (lf 16040419495) (lf 16040419495)) (lf 1826967) (lf 1153055660596461752) (lf 116559776448596)))) (node (node (node (node (lf 1204357) (lf 131954281414768) (lf 1204357) (lf 1204357)) (node (lf 133603213631667) (lf 1044942872669356044) (lf 133603213631667) (lf 133603213631667)) (lf 680011) (lf 140204578824383)) (node (node (lf 147339658502148) (lf 954865386187816990) (lf 147339658502148) (lf 147339658502148)) (node (lf 17114325151) (lf 8560118002699601379364) (lf 17114325151) (lf 17114325151)) (lf 1892515) (lf 3424585)) (node (node (lf 1319067) (lf 7822338321638029361206) (lf 1319067) (lf 1319067)) (node (lf 8560262142083443769480) (lf 1153049061109858372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15772246187) (lf 13087752336)) (node (node (lf 31339370061861) (lf 140752455336016) (lf 31339370061861) (lf 31339370061861)) (lf 132505178579145) (lf 16846332147) (lf 123158390112352))) (node (node (node (lf 11074084997) (lf 100067101294616) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407855638) (lf 801730904363253796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056403) (lf 3219847)) (node (node (lf 13892706439) (lf 927836092513239080) (lf 13892706439) (lf 13892706439)) (node (lf 1613893) (lf 8560118003799113007142) (lf 1613893) (lf 1613893)) (lf 16443580645) (lf 3424599)) (node (node (lf 12953329823) (lf 927851487286640712) (lf 12953329823) (lf 12953329823)) (node (lf 130306155323595) (lf 1153055660998295662) (lf 130306155323595) (lf 130306155323595)) (lf 62129856929871) (lf 13087801368)) (node (node (lf 128105521160357) (lf 140748226887688) (lf 128105521160357) (lf 128105521160357)) (lf 1728707) (lf 2023655) (lf 1144037463741677664))) (node (node (node (lf 11208417415) (lf 112162668904472) (lf 11208417415) (lf 11208417415)) (node (lf 3825655833) (lf 140749435043890) (lf 3825655833) (lf 3825655833)) (lf 14832804045) (lf 3424537)) (node (node (lf 12013723795) (lf 954863188104085558) (lf 12013723795) (lf 12013723795)) (node (lf 5302198343) (lf 1044936275599491120) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3342691)) (node (node (lf 95119098552453) (lf 1080987068757049440) (lf 95119098552453) (lf 95119098552453)) (lf 100949364644900102929465358) (lf 1974385) (lf 12483657891)) (node (node (lf 102815948431499) (lf 828737101985349640) (lf 102815948431499) (lf 102815948431499)) (lf 974919) (lf 16443580633) (lf 954849992085504030))) (node (node (node (lf 900799099506311300) (lf 1144046255204073496) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106115691405471) (lf 140753058922600) (lf 106115691405471) (lf 106115691405471)) (lf 1585320401457315920) (lf 3244331)) (node (node (lf 1261056275853262856) (lf 1080976072298594380) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 99135754527527676485877768) (lf 140753461166128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16175145129) (lf 3375485)) (node (node (lf 127004935774343) (lf 1004393987374891044) (lf 127004935774343) (lf 127004935774343)) (lf 62127843434569) (lf 132507192107217) (lf 1008913531129298998)) (node (node (lf 12819161231) (lf 8781587002582412951560) (lf 12819161231) (lf 12819161231)) (lf 9076798002143725928598) (lf 17114816747) (lf 102266796376118)))) (node (node (node (node (lf 1597575) (lf 1008922874427998292) (lf 1597575) (lf 1597575)) (node (lf 1089973376418857106) (lf 140751447654412) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 614427) (lf 9445881521099197104318)) (node (node (lf 87420906365067) (lf 900825489194156062) (lf 87420906365067) (lf 87420906365067)) (node (lf 141300197695649) (lf 9002866882067200196644) (lf 141300197695649) (lf 141300197695649)) (lf 8929278100447367282850) (lf 3391821)) (node (node (lf 34636696870927) (lf 112163072458828) (lf 34636696870927) (lf 34636696870927)) (node (lf 7181279307) (lf 8781695128555888640080) (lf 7181279307) (lf 7181279307)) (lf 132507057873069) (lf 112163273441356)) (node (node (lf 57728185999397) (lf 639585914816921608) (lf 57728185999397) (lf 57728185999397)) (lf 132505178579089) (lf 16846315699) (lf 139651064529022))) (node (node (node (lf 13221798021) (lf 112161729380376) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669491) (lf 1044925284241702948) (lf 135802102669491) (lf 135802102669491)) (lf 2056347) (lf 3514795)) (node (node (lf 114908697059465) (lf 1144008874627416104) (lf 114908697059465) (lf 114908697059465)) (node (lf 46734412128261) (lf 8560226090190170095654) (lf 46734412128261) (lf 46734412128261)) (lf 15906676933) (lf 3318163)) (node (node (lf 15100813457) (lf 1144024269400817736) (lf 15100813457) (lf 15100813457)) (lf 130306960662733) (lf 140203907735787) (lf 94568940027934)) (node (node (lf 1044936279962468516) (lf 7674584199774221926408) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 102762974726248130400632900) (lf 17114783975) (lf 12483428376))) (node (node (node (lf 40133852209159) (lf 131953878499352) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416639145) (lf 1062950677867495480) (lf 12416639145) (lf 12416639145)) (lf 778319) (lf 3490079)) (node (node (lf 1237015) (lf 12886425772) (lf 1237015) (lf 1237015)) (node (lf 15503843527) (lf 936856480001851440) (lf 15503843527) (lf 15503843527)) (lf 62129454243913) (lf 3309933)) (node (node (lf 1026915284316102818) (lf 9371900864724097204300) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 131405666967695) (lf 62129856913489) (lf 12886310979)) (node (node (lf 15772115115) (lf 1044909887320358920) (lf 15772115115) (lf 15772115115)) (lf 1777875) (lf 17248886969) (lf 102265856852008))) (node (node (node (lf 1138699) (lf 102266125402142) (lf 1138699) (lf 1138699)) (node (lf 140200686117047) (lf 140753864228980) (lf 140200686117047) (lf 140200686117047)) (lf 9445746397716005191840) (lf 3244337)) (node (node (lf 1261056277933662216) (lf 1080987067414872160) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 114912455614601) (lf 1153035866164822072) (lf 114912455614601) (lf 114912455614601)) (lf 1925227) (lf 3359103)) (node (node (lf 8486322021408760414342) (lf 140752454975524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 62128917192781) (lf 132507057856721) (lf 113262785413198)) (node (node (lf 104465014505614) (lf 1153049057083326472) (lf 104465014505614) (lf 104465014505614)) (lf 6510288969) (lf 1144052310303654074) (lf 1144014370574942262))))) (node (node (node (node (node (lf 90117) (lf 131953878761584) (lf 90117) (lf 90117)) (node (lf 20401496104) (lf 17181179916) (lf 20401496104) (lf 20401496104)) (lf 1777877) (lf 14093884496544902398014)) (node (node (lf 11476787339) (lf 1008900885134966814) (lf 11476787339) (lf 11476787339)) (node (lf 105015911309471) (lf 828752495148138532) (lf 105015911309471) (lf 105015911309471)) (lf 1892581) (lf 3350935)) (node (node (lf 1269899) (lf 900825490804768822) (lf 1269899) (lf 1269899)) (node (lf 119310502109321) (lf 8707908142365311565886) (lf 119310502109321) (lf 119310502109321)) (lf 16846266603) (lf 3506559)) (node (node (lf 57727112241189) (lf 127558314950704) (lf 57727112241189) (lf 57727112241189)) (lf 123709085573321) (lf 1085498367919587536) (lf 109964049014856))) (node (node (node (lf 7158066364012550996100) (lf 94568603435032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 958521) (lf 8781505941087655018510) (lf 958521) (lf 958521)) (lf 1810635) (lf 17249067201)) (node (node (lf 113809185431687) (lf 1080969474289303582) (lf 113809185431687) (lf 113809185431687)) (node (lf 1153027620231119008) (lf 9003074047650059616292) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7047258149) (lf 3457359)) (node (node (lf 105014166282383) (lf 139650863153278) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893197963) (lf 1153055658985029712) (lf 13893197963) (lf 13893197963)) (lf 130307497500845) (lf 131954482741360)) (node (node (lf 57728185999369) (lf 7674485120582419595272) (lf 57728185999369) (lf 57728185999369)) (lf 8855446076609906966728) (lf 16443547861) (lf 1008918479804039244))) (node (node (node (lf 9597689991) (lf 102266795638808) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 936839992696242214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 794717) (lf 3195149)) (node (node (lf 114358941237384) (lf 954868685393788968) (lf 114358941237384) (lf 114358941237384)) (node (lf 125908377247941) (lf 8560172049193664806954) (lf 125908377247941) (lf 125908377247941)) (lf 7449944167) (lf 3490145)) (node (node (lf 352291) (lf 954876383585796174) (lf 352291) (lf 352291)) (lf 1062970472097464516) (lf 17114734831) (lf 918841536971112478)) (node (node (lf 163830118498314) (lf 7010510420318724866056) (lf 163830118498314) (lf 163830118498314)) (lf 16443416773) (lf 16577896633) (lf 116557896908824))) (node (node (node (lf 110510650499207) (lf 116561118134296) (lf 110510650499207) (lf 110510650499207)) (node (lf 1126004372998078618) (lf 140750643003460) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2089183) (lf 3326245)) (node (node (lf 12282159251) (lf 112163072344140) (lf 12282159251) (lf 12282159251)) (node (lf 40136939708425) (lf 1071971067906097200) (lf 40136939708425) (lf 40136939708425)) (lf 16175145191) (lf 3482023)) (node (node (lf 10847144912192706764834) (lf 950373879711924232) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 8781650092566125265038) (lf 62129722499121) (lf 123158389948512)) (node (node (lf 15839109284) (lf 1153022668803866632) (lf 15839109284) (lf 15839109284)) (lf 2023635) (lf 1153056760913395896) (lf 12483657872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113262583742542) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 1044939574134423564) (lf 1466419) (lf 1466419)) (lf 761931) (lf 141304358985975)) (node (node (lf 147335430619140) (lf 900822190659272734) (lf 147335430619140) (lf 147335430619140)) (node (lf 12819292319) (lf 7010564478907416199204) (lf 12819292319) (lf 12819292319)) (lf 1925351) (lf 3342661)) (node (node (lf 12550660251) (lf 1008911881861857334) (lf 12550660251) (lf 12550660251)) (node (lf 7969930299079227113608) (lf 8781587035567761784900) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040943819) (lf 107212988088350)) (node (node (lf 31338833174537) (lf 1004410481794383934) (lf 31338833174537) (lf 31338833174537)) (lf 123709085573265) (lf 1990771) (lf 113262583898190))) (node (node (node (lf 2483134469) (lf 94569274605592) (lf 2483134469) (lf 2483134469)) (node (lf 34638441930791) (lf 1153052356020912142) (lf 34638441930791) (lf 34638441930791)) (lf 2056415) (lf 17248821441)) (node (node (lf 10671480971) (lf 102266125484072) (lf 10671480971) (lf 10671480971)) (node (lf 1614019) (lf 828753594659766310) (lf 1614019) (lf 1614019)) (lf 7852564517) (lf 3473749)) (node (node (lf 8191210140627843072142) (lf 1080987068354396256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 59928551661581) (lf 1153055660595642472) (lf 59928551661581) (lf 59928551661581)) (lf 1067481769849749676) (lf 100066497314840)) (node (node (lf 101716168335497) (lf 828750301493657608) (lf 101716168335497) (lf 101716168335497)) (lf 8855446076609772716176) (lf 13798732086116386390070) (lf 1008919579315667022))) (node (node (node (lf 10134610055) (lf 1080963973643681816) (lf 10134610055) (lf 10134610055)) (node (lf 9076653868811560468630) (lf 127554087092272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3162383)) (node (node (lf 1237139) (lf 102266796605494) (lf 1237139) (lf 1237139)) (node (lf 8412670170696942895236) (lf 1153035865225297962) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 3228003)) (node (node (lf 1400995) (lf 1008922877649223764) (lf 1400995) (lf 1400995)) (lf 61028197523471) (lf 16040911055) (lf 1144021518340046878)) (node (node (lf 12550774955) (lf 7231889363602151653384) (lf 12550774955) (lf 12550774955)) (lf 729111) (lf 17248985321) (lf 94568604368926))) (node (node (node (lf 110512261111941) (lf 954875276826345496) (lf 110512261111941) (lf 110512261111941)) (node (lf 69823216672799) (lf 1098992669026058320) (lf 69823216672799) (lf 69823216672799)) (lf 12986944728738600517712) (lf 3326247)) (node (node (lf 819742003734659206) (lf 131954281644144) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 57729796874249) (lf 140753058463792) (lf 57729796874249) (lf 57729796874249)) (lf 16175145189) (lf 3449251)) (node (node (lf 15503532199) (lf 17181696012) (lf 15503532199) (lf 15503532199)) (lf 53331750412365) (lf 13577312604388730732592) (lf 107215270101046)) (node (node (lf 12819193999) (lf 1153029265873731592) (lf 12819193999) (lf 12819193999)) (lf 2023623) (lf 2056315) (lf 123156846215264)))) (node (node (node (node (lf 1597573) (lf 139650862809214) (lf 1597573) (lf 1597573)) (node (lf 133603213598867) (lf 140750642249740) (lf 133603213598867) (lf 133603213598867)) (lf 1007699) (lf 140204310388927)) (node (node (lf 1171471) (lf 1008908581716361246) (lf 1171471) (lf 1171471)) (node (lf 9371810785588751548574) (lf 8707691955289546227748) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1990891) (lf 3457353)) (node (node (lf 1810593) (lf 8855392018564662329398) (lf 1810593) (lf 1810593)) (node (lf 8560262142083443753096) (lf 1153051260133146692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1941613) (lf 12886237328)) (node (node (lf 26940786647049) (lf 140753059438696) (lf 26940786647049) (lf 26940786647049)) (lf 114912724066449) (lf 16443662515) (lf 131954281570416))) (node (node (node (lf 13221568645) (lf 12483657752) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091763) (lf 828752502127525924) (lf 105015777091763) (lf 105015777091763)) (lf 1728667) (lf 3252619)) (node (node (lf 13892837519) (lf 954857690277511208) (lf 13892837519) (lf 13892837519)) (node (lf 46734412161093) (lf 1153025969352065062) (lf 46734412161093) (lf 46734412161093)) (lf 15638241477) (lf 3490135)) (node (node (lf 15100813471) (lf 954873085050912840) (lf 15100813471) (lf 15100813471)) (lf 130305886871749) (lf 62129856897103) (lf 112163272884248)) (node (node (lf 128104447385737) (lf 6125057697579801018376) (lf 128104447385737) (lf 128104447385737)) (lf 1990867) (lf 2023607) (lf 1144046259834699888))) (node (node (node (lf 13356032135) (lf 113262180548632) (lf 13356032135) (lf 13356032135)) (node (lf 3825541145) (lf 882806692772347960) (lf 3825541145) (lf 3825541145)) (lf 1810645) (lf 3473689)) (node (node (lf 1745043) (lf 1008906383632629814) (lf 1745043) (lf 1745043)) (node (lf 13893181639) (lf 140749836845104) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 3178857)) (node (node (lf 125905692598437) (lf 1144037463540351072) (lf 125905692598437) (lf 125905692598437)) (lf 100949364644900102929432590) (lf 62129856946281) (lf 13087752364)) (node (node (lf 129205167038635) (lf 855758700152225800) (lf 129205167038635) (lf 129205167038635)) (lf 581655) (lf 16443580601) (lf 1008893187614048286))) (node (node (node (lf 900812293645844612) (lf 774711505487986718) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 140200686117051) (lf 1071986464424575084) (lf 140200686117051) (lf 140200686117051)) (lf 141302345375905) (lf 3326251)) (node (node (lf 1261056277933662230) (lf 1144027566593523790) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 114912455614661) (lf 9002839868166017318962) (lf 114912455614661) (lf 114912455614661)) (lf 132506789159081) (lf 3391869)) (node (node (lf 12282290311) (lf 122606552743972) (lf 12282290311) (lf 12282290311)) (lf 62128917192783) (lf 132507192074449) (lf 13087801530)) (node (node (lf 16040583335) (lf 9002947931467330224136) (lf 16040583335) (lf 16040583335)) (lf 6510288981) (lf 17114816699) (lf 105565331259446)))) (node (node (node (node (lf 1204363) (lf 1080980468466057300) (lf 1204363) (lf 1204363)) (node (lf 466995) (lf 140753058463756) (lf 466995) (lf 466995)) (lf 1007643) (lf 9445881518900173848766)) (node (node (lf 9731956875) (lf 918839887703670814) (lf 9731956875) (lf 9731956875)) (node (lf 106115624272032) (lf 1153025969217847332) (lf 106115624272032) (lf 106115624272032)) (lf 1876069) (lf 3457357)) (node (node (lf 10551960965571011592206) (lf 113262584086606) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7181295691) (lf 1153049061915164752) (lf 7181295691) (lf 7181295691)) (lf 130307900154029) (lf 116559172468820)) (node (node (lf 57727112224777) (lf 882780298318807048) (lf 57727112224777) (lf 57727112224777)) (lf 132506252353737) (lf 9224480056519836713138) (lf 918844288233209928))) (node (node (node (lf 1105927) (lf 116559775957016) (lf 1105927) (lf 1105927)) (node (lf 105015777091751) (lf 1098968479770247204) (lf 105015777091751) (lf 105015777091751)) (lf 9224371956932425629850) (lf 3547567)) (node (node (lf 114909770817679) (lf 864791195287994408) (lf 114909770817679) (lf 114909770817679)) (node (lf 97926681079912863791333380) (lf 1153035864956862502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676901) (lf 3375457)) (node (node (lf 15101075617) (lf 927853686309896268) (lf 15101075617) (lf 15101075617)) (lf 130306960629957) (lf 16175194347) (lf 107213927727134)) (node (node (lf 1044928033423917192) (lf 8560027915313891016712) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12544200349672429731908) (lf 17114783927) (lf 12886081560))) (node (node (node (lf 40133852209157) (lf 139650460008472) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953526441) (lf 1098979474886524984) (lf 12953526441) (lf 12953526441)) (lf 1040479) (lf 3522847)) (node (node (lf 2080579607) (lf 116560716202068) (lf 2080579607) (lf 2080579607)) (node (lf 13893165191) (lf 1044942872669356080) (lf 13893165191) (lf 13893165191)) (lf 62129454227529) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 1004392885984198664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 131405532684431) (lf 62129856913457) (lf 13087801516)) (node (node (lf 130303739125925) (lf 140746615554056) (lf 130303739125925) (lf 130303739125925)) (lf 1827033) (lf 17248755897) (lf 105564391735336))) (node (node (node (lf 1006739467) (lf 105564660285470) (lf 1006739467) (lf 1006739467)) (node (lf 12953575583) (lf 747687701318516772) (lf 12953575583) (lf 12953575583)) (lf 9445746397716005126304) (lf 3309873)) (node (node (lf 1269787) (lf 1144037462198173792) (lf 1269787) (lf 1269787)) (node (lf 128106595147913) (lf 1153049060304551992) (lf 128106595147913) (lf 128106595147913)) (lf 7449976939) (lf 3383707)) (node (node (lf 1384489) (lf 122606686961702) (lf 1384489) (lf 1384489)) (lf 62128917192777) (lf 141303419347153) (lf 123157785895008)) (node (node (lf 130854635782310) (lf 1153051256106614792) (lf 130854635782310) (lf 130854635782310)) (lf 6510288921) (lf 958573) (lf 12886425744))))) (node (node (node (node (node (lf 90119) (lf 139650460156030) (lf 90119) (lf 90119)) (node (lf 167133284016168) (lf 855775192826560524) (lf 167133284016168) (lf 167133284016168)) (lf 15101272265) (lf 14093884496544365527102)) (node (node (lf 13624270987) (lf 837769596852682782) (lf 13624270987) (lf 13624270987)) (node (lf 140200551866551) (lf 1044925280483147812) (lf 140200551866551) (lf 140200551866551)) (lf 1925349) (lf 3547567)) (node (node (lf 1532059) (lf 918839889314283574) (lf 1532059) (lf 1532059)) (node (lf 128106595131529) (lf 1153049060707205182) (lf 128106595131529) (lf 128106595131529)) (lf 15906726091) (lf 3539327)) (node (node (lf 31339370061863) (lf 17181696048) (lf 31339370061863) (lf 31339370061863)) (lf 132505178595529) (lf 1153054011731837136) (lf 109964250579016))) (node (node (node (lf 1089541) (lf 102265184829464) (lf 1089541) (lf 1089541)) (node (lf 7852204069) (lf 1153029266276384782) (lf 7852204069) (lf 7852204069)) (lf 2056413) (lf 141304358904001)) (node (node (lf 10671497359) (lf 1144019869072605214) (lf 10671497359) (lf 10671497359)) (node (lf 140750441873568) (lf 1153051257985663012) (lf 140750441873568) (lf 140750441873568)) (lf 7852630117) (lf 3490127)) (node (node (lf 8191075032088930599054) (lf 954875283671515212) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15772246155) (lf 8781713156148537688168) (lf 15772246155) (lf 15772246155)) (lf 1080994218402152652) (lf 139651064135806)) (node (node (lf 101716168335525) (lf 1152999579059339272) (lf 101716168335525) (lf 101716168335525)) (lf 8265082710607389065360) (lf 134706416615636) (lf 1080976073842098252))) (node (node (node (lf 10134560903) (lf 105565330522136) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 140748629737510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820749) (lf 3244301)) (node (node (lf 114359947894926) (lf 1008911880922333224) (lf 114359947894926) (lf 114359947894926)) (node (lf 117111747289221) (lf 1153029268155433002) (lf 117111747289221) (lf 117111747289221)) (lf 7047274535) (lf 3514795)) (node (node (lf 417827) (lf 1008919579114340430) (lf 417827) (lf 417827)) (lf 1062970472298815684) (lf 16175194319) (lf 927848736225869854)) (node (node (lf 163834346430498) (lf 7674593206973476683784) (lf 163834346430498) (lf 163834346430498)) (lf 9003002018649834406084) (lf 17249001705) (lf 123154966773784))) (node (node (node (lf 110512261111943) (lf 123158187999256) (lf 110512261111943) (lf 110512261111943)) (node (lf 1126004372998013082) (lf 1044949473497514064) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1826975) (lf 3162407)) (node (node (lf 10671546503) (lf 113262583971918) (lf 10671546503) (lf 10671546503)) (node (lf 57729796874309) (lf 140751447654448) (lf 57729796874309) (lf 57729796874309)) (lf 15638257865) (lf 3506545)) (node (node (lf 10847144904496058220550) (lf 1004417075240370184) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 8781650092016033906830) (lf 62129454063665) (lf 131954482970736)) (node (node (lf 12819194023) (lf 7674701293364533772296) (lf 12819194023) (lf 12819194023)) (lf 1827015) (lf 1108019664322756792) (lf 12886311056)))) (node (node (node (node (lf 1106053) (lf 116561118625876) (lf 1106053) (lf 1106053)) (node (lf 7717969971) (lf 140750239547404) (lf 7717969971) (lf 7717969971)) (lf 1007709) (lf 141304358985967)) (node (node (lf 147339658502154) (lf 918836589168787486) (lf 147339658502154) (lf 147339658502154)) (node (lf 17114325175) (lf 9002812838871671652388) (lf 17114325175) (lf 17114325175)) (lf 1990887) (lf 3375433)) (node (node (lf 12550627475) (lf 1080969475899916342) (lf 12550627475) (lf 12550627475)) (node (lf 8560226109437932765320) (lf 1153035866970128452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943787) (lf 107214598701110)) (node (node (lf 57728185999399) (lf 1044951124778221630) (lf 57728185999399) (lf 57728185999399)) (lf 132505178595473) (lf 7986913395) (lf 113262785462350))) (node (node (node (lf 4630618117) (lf 102265856000024) (lf 4630618117) (lf 4630618117)) (node (lf 65425170178103) (lf 747687708834709540) (lf 65425170178103) (lf 65425170178103)) (lf 1826971) (lf 1157564758318907584)) (node (node (lf 13892706443) (lf 105564660367400) (lf 13892706443) (lf 13892706443)) (node (lf 1630403) (lf 1044926379994775590) (lf 1630403) (lf 1630403)) (lf 6778560549) (lf 3490133)) (node (node (lf 8191210140077751713934) (lf 1144037463137697888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 100344827939109294114947140) (lf 1153052362329145452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1080994217999302828) (lf 13087752216)) (node (node (lf 128105521160359) (lf 1044923083607834632) (lf 128105521160359) (lf 128105521160359)) (lf 696403) (lf 2023667) (lf 1080980471888609364))) (node (node (node (lf 11208351879) (lf 12886425624) (lf 11208351879) (lf 11208351879)) (node (lf 1515577) (lf 828760198708920370) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 3375385)) (node (node (lf 1269907) (lf 105565331488822) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 1153049059365027882) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911047) (lf 3260771)) (node (node (lf 1466531) (lf 1080980471687282772) (lf 1466531) (lf 1466531)) (lf 100949364644900102929465414) (lf 17114718415) (lf 107215269986344)) (node (node (lf 11611234443) (lf 7674611221371986198536) (lf 11611234443) (lf 11611234443)) (lf 680007) (lf 17248985305) (lf 102265185763358))) (node (node (node (lf 110512261177481) (lf 1144026463994478616) (lf 110512261177481) (lf 110512261177481)) (node (lf 106115691405495) (lf 140751448309840) (lf 106115691405495) (lf 106115691405495)) (lf 1585320401457348696) (lf 3162411)) (node (node (lf 31337759301641) (lf 139650863038590) (lf 31337759301641) (lf 31337759301641)) (node (lf 99135754527527676485877828) (lf 1071986461069115440) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638241449) (lf 3187075)) (node (node (lf 100616656707719) (lf 122607895838776) (lf 100616656707719) (lf 100616656707719)) (lf 62127843434573) (lf 132507192107241) (lf 918841538581725238)) (node (node (lf 16040583339) (lf 8560226073697495678984) (lf 16040583339) (lf 16040583339)) (lf 1630359) (lf 1040507) (lf 131952939237488)))) (node (node (node (node (lf 1138823) (lf 954875280852942924) (lf 1138823) (lf 1138823)) (node (lf 837769598262853778) (lf 1044949469739221004) (lf 837769598262853778) (lf 837769598262853778)) (lf 679963) (lf 9445881521099734106334)) (node (node (lf 43432789794827) (lf 1080966175754420254) (lf 43432789794827) (lf 43432789794827)) (node (lf 106115691389089) (lf 9002839860469435924516) (lf 106115691389089) (lf 106115691389089)) (lf 1925315) (lf 3539273)) (node (node (lf 14765260954) (lf 8855446061760190873654) (lf 14765260954) (lf 14765260954)) (node (lf 1663051) (lf 1153052359644790852) (lf 1663051) (lf 1663051)) (lf 7584194637) (lf 13087801488)) (node (node (lf 57727649128485) (lf 140753461993582) (lf 57727649128485) (lf 57727649128485)) (lf 132506252353741) (lf 16846348531) (lf 131954483134576))) (node (node (node (lf 1351813) (lf 12886310936) (lf 1351813) (lf 1351813)) (node (lf 101717107957927) (lf 855774099891798052) (lf 101717107957927) (lf 101717107957927)) (lf 2056395) (lf 3293443)) (node (node (lf 7600770206283894702214) (lf 1008900885806055464) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 55531042054213) (lf 7674728331454972461094) (lf 55531042054213) (lf 55531042054213)) (lf 15638241445) (lf 3359067)) (node (node (lf 106113677910161) (lf 1008916280579457096) (lf 106113677910161) (lf 106113677910161)) (lf 121510062301381) (lf 69826572574799) (lf 113262784528408)) (node (node (lf 128105521160329) (lf 738665108900970504) (lf 128105521160329) (lf 128105521160329)) (lf 1728659) (lf 17114783987) (lf 86871082516504))) (node (node (node (lf 7305658333200028598407) (lf 116560715481112) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106115288719529) (lf 936849888300892216) (lf 106115288719529) (lf 106115288719529)) (lf 1810637) (lf 3522841)) (node (node (lf 1745029) (lf 1080963977670688822) (lf 1745029) (lf 1745029)) (node (lf 15503794375) (lf 882809985133166640) (lf 15503794375) (lf 15503794375)) (lf 9076870068535266164902) (lf 3342697)) (node (node (lf 125905424130181) (lf 1144046259633373296) (lf 125905424130181) (lf 125905424130181)) (lf 114912858300615) (lf 62129856946257) (lf 12886310947)) (node (node (lf 129204227498123) (lf 882780298319101960) (lf 129204227498123) (lf 129204227498123)) (lf 974871) (lf 16443449529) (lf 1144001176435408926))) (node (node (node (lf 900812294115631238) (lf 837761900271173662) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12953575607) (lf 140753327358060) (lf 12953575607) (lf 12953575607)) (lf 9445746397716005191888) (lf 3178801)) (node (node (lf 10330573028832560988168) (lf 1008922876307046484) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128106595147973) (lf 9002866889763781591090) (lf 128106595147973) (lf 128106595147973)) (lf 15638012073) (lf 3416479)) (node (node (lf 15503646887) (lf 1004403882979688484) (lf 15503646887) (lf 15503646887)) (lf 53331750395977) (lf 141303419363537) (lf 109964250529864)) (node (node (lf 16040386703) (lf 1153035862943596552) (lf 16040386703) (lf 16040386703)) (lf 5973385289) (lf 16846315707) (lf 954863186225037366)))) (node (node (node (node (lf 1597579) (lf 1144030863249358932) (lf 1597579) (lf 1597579)) (node (lf 417829) (lf 140753326931980) (lf 417829) (lf 417829)) (lf 104576584825608356753915930) (lf 9408965512754617893054)) (node (node (lf 113809185431691) (lf 927847086958428190) (lf 113809185431691) (lf 113809185431691)) (node (lf 140750441922744) (lf 8707800041680603316260) (lf 140750441922744) (lf 140750441922744)) (lf 7315726437) (lf 3359055)) (node (node (lf 10551960982613777399830) (lf 116561118969940) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893214411) (lf 8781713142954398154832) (lf 13893214411) (lf 13893214411)) (lf 132507057823949) (lf 116561319952468)) (node (node (lf 31339370061833) (lf 936823494652559368) (lf 31339370061833) (lf 31339370061833)) (lf 123709085524113) (lf 2007157) (lf 927851487487967304))) (node (node (node (lf 1006706695) (lf 123156845821976) (lf 1006706695) (lf 1006706695)) (node (lf 101717107859607) (lf 140748495519780) (lf 101717107859607) (lf 101717107859607)) (lf 1810525) (lf 3178761)) (node (node (lf 114909770817673) (lf 105565599891496) (lf 114909770817673) (lf 114909770817673)) (node (lf 97926681115943859833552900) (lf 1153049059096592422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547845) (lf 3408225)) (node (node (lf 1008911880453079184) (lf 954875284074168396) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 990906280989769924) (lf 140203907735783) (lf 107214867251230)) (node (node (lf 8560118005452542083208) (lf 1153011673687425032) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12544308438262711230546) (lf 16577781943) (lf 109960827043864))) (node (node (node (lf 40134926082057) (lf 109964048269336) (lf 40134926082057) (lf 40134926082057)) (node (lf 105565532897448) (lf 140749837697080) (lf 105565532897448) (lf 105565532897448)) (lf 778271) (lf 3178789)) (node (node (lf 3691192343) (lf 123157785968736) (lf 3691192343) (lf 3691192343)) (node (lf 15503777927) (lf 140750642249776) (lf 15503777927) (lf 15503777927)) (lf 62129453998121) (lf 3342703)) (node (node (lf 1026913085091496068) (lf 122604673695752) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8781650092566125297862) (lf 62129856716849) (lf 112161729380387)) (node (node (lf 11611226276) (lf 7674647250169005228040) (lf 11611226276) (lf 11611226276)) (lf 1777863) (lf 15638143161) (lf 954855489643642920))) (node (node (node (lf 2885787659) (lf 900814494077878302) (lf 2885787659) (lf 2885787659)) (node (lf 17114341567) (lf 6789149506826970382372) (lf 17114341567) (lf 17114341567)) (lf 9445746397715736690848) (lf 3326257)) (node (node (lf 2080595987) (lf 105565600006198) (lf 2080595987) (lf 2080595987)) (node (lf 128107132035269) (lf 9003074058645175894072) (lf 128107132035269) (lf 128107132035269)) (lf 7315742763) (lf 3408255)) (node (node (lf 26940786663461) (lf 1004403883113906214) (lf 26940786663461) (lf 26940786663461)) (lf 114912858317001) (lf 141303419314385) (lf 123158390063200)) (node (node (lf 130853293572238) (lf 1153052355618258952) (lf 130853293572238) (lf 130853293572238)) (lf 5973286937) (lf 1711434936395595868) (lf 112162669461580))))) (node (node (node (node (node (lf 548871) (lf 109964048859208) (lf 548871) (lf 548871)) (node (lf 167133284016168) (lf 140748628738060) (lf 167133284016168) (lf 167133284016168)) (lf 1843417) (lf 14093884494345342271550)) (node (node (lf 13624500363) (lf 864791194616905758) (lf 13624500363) (lf 13624500363)) (node (lf 12819325087) (lf 140748494602276) (lf 12819325087) (lf 12819325087)) (lf 1990885) (lf 3195205)) (node (node (lf 10671579283) (lf 927847088569040950) (lf 10671579283) (lf 10671579283)) (node (lf 128107132035209) (lf 8781713133058793504830) (lf 128107132035209) (lf 128107132035209)) (lf 15906726059) (lf 13087752227)) (node (node (lf 26940786663433) (lf 1004417078058942514) (lf 26940786663433) (lf 26940786663433)) (lf 114912858284177) (lf 1153054011731804368) (lf 112163072270412))) (node (node (node (lf 872488965) (lf 105563719712792) (lf 872488965) (lf 872488965)) (node (lf 958501) (lf 1153035863346249742) (lf 958501) (lf 958501)) (lf 1810587) (lf 17248952545)) (node (node (lf 113810124972175) (lf 7822338308443889827870) (lf 113810124972175) (lf 113810124972175)) (node (lf 1597507) (lf 1153055656032239652) (lf 1597507) (lf 1597507)) (lf 7315693637) (lf 3375445)) (node (node (lf 8191210140627843104918) (lf 1008918479200059468) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8634004080183119200394) (lf 1153051262549065832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1080994218402152620) (lf 11544059928)) (node (node (lf 92919941079177) (lf 738678308946083848) (lf 92919941079177) (lf 92919941079177)) (lf 8855378520966094717072) (lf 8523800691) (lf 1144026468625399884))) (node (node (node (lf 11208302727) (lf 900819985864507416) (lf 11208302727) (lf 11208302727)) (node (lf 9076626847213796245654) (lf 936842191719497770) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 761941) (lf 3293453)) (node (node (lf 936836693155233928) (lf 1080969474960392232) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7822338331541218279556) (lf 8560226092389193351210) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927719) (lf 3539297)) (node (node (lf 1351843) (lf 1080977173152399438) (lf 1351843) (lf 1351843)) (lf 1695823) (lf 17114718443) (lf 1008913529518686238)) (node (node (lf 1342130965958639626) (lf 8560036922513145774088) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 729159) (lf 17249001657) (lf 131951059927064))) (node (node (node (lf 92918464454789) (lf 131954281152536) (lf 92918464454789) (lf 92918464454789)) (node (lf 1126002723126591642) (lf 1062963872007028816) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1843297) (lf 3211559)) (node (node (lf 12282224791) (lf 116561118855252) (lf 12282224791) (lf 12282224791)) (node (lf 44535120437257) (lf 1062977062656868400) (lf 44535120437257) (lf 44535120437257)) (lf 15638257833) (lf 3252619)) (node (node (lf 12282306727) (lf 1044957718224109576) (lf 12282306727) (lf 12282306727)) (lf 1712209) (lf 13577312605488510992464) (lf 139651064365182)) (node (node (lf 11476983951) (lf 1153025967338799112) (lf 11476983951) (lf 11476983951)) (lf 2023647) (lf 1153056760108089528) (lf 112161729937484)))) (node (node (node (node (lf 1138821) (lf 123158188392544) (lf 1138821) (lf 1138821)) (node (lf 102816619585683) (lf 936856480001851404) (lf 102816619585683) (lf 102816619585683)) (lf 761883) (lf 141304358953199)) (node (node (lf 1207006482449645572) (lf 927843788423544862) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 140200551833759) (lf 1153019372147982372) (lf 140200551833759) (lf 140200551833759)) (lf 1892547) (lf 3408201)) (node (node (lf 12550627467) (lf 1144019870683217974) (lf 12550627467) (lf 12550627467)) (node (lf 8560262138234951729288) (lf 8707908145663846449220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16846250155) (lf 12483584144)) (node (node (lf 57727112241161) (lf 1044957721847988286) (lf 57727112241161) (lf 57727112241161)) (lf 123709085556937) (lf 7852679219) (lf 116561118781524))) (node (node (node (lf 1122437) (lf 105564390883352) (lf 1122437) (lf 1122437)) (node (lf 34638307680295) (lf 90170691289124) (lf 34638307680295) (lf 34638307680295)) (lf 1728715) (lf 3187075)) (node (node (lf 10671480967) (lf 918828893258481704) (lf 10671480967) (lf 10671480967)) (node (lf 1663171) (lf 140748628820006) (lf 1663171) (lf 1663171)) (lf 15906709733) (lf 3359063)) (node (node (lf 10805829777) (lf 918844288031883336) (lf 10805829777) (lf 10805829777)) (node (lf 114912724082885) (lf 1153055660864077932) (lf 114912724082885) (lf 114912724082885)) (lf 1957999) (lf 12886237208)) (node (node (lf 101716168319113) (lf 1062937482117349384) (lf 101716168319113) (lf 101716168319113)) (lf 1745107) (lf 2089207) (lf 1080987068958376032))) (node (node (node (lf 13355835527) (lf 109963645616152) (lf 13355835527) (lf 13355835527)) (node (lf 3825655849) (lf 1098976176351641650) (lf 3825655849) (lf 3825655849)) (lf 1843421) (lf 3408153)) (node (node (lf 1466515) (lf 927841590339813430) (lf 1466515) (lf 1466515)) (node (lf 1630279) (lf 1153052357899960362) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3309923)) (node (node (lf 10773348921001831055364) (lf 1144030866470584404) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 100948774286038799349235726) (lf 9372026984762366017742) (lf 100067102187574)) (node (node (lf 15772000427) (lf 8560054936911655288840) (lf 15772000427) (lf 15772000427)) (lf 974931) (lf 17248985273) (lf 105563720646686))) (node (node (node (lf 756683911430455428) (lf 1144030862041055256) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12953575611) (lf 1062977066146562152) (lf 12953575611) (lf 12953575611)) (lf 1585320401457348688) (lf 3195179)) (node (node (lf 1261038683667218440) (lf 1008918478260535372) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 99135164195684672269221896) (lf 140753326932016) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16175145161) (lf 3219847)) (node (node (lf 127005875314855) (lf 17181696160) (lf 127005875314855) (lf 127005875314855)) (lf 53331750412361) (lf 141303419363565) (lf 927848737836482614)) (node (node (lf 16040419471) (lf 8707800026287440527368) (lf 16040419471) (lf 16040419471)) (lf 2023575) (lf 17114816755) (lf 139649520631934)))) (node (node (node (node (lf 1204359) (lf 1008919575893114958) (lf 1204359) (lf 1204359)) (node (lf 1089971177395601554) (lf 1071971067906097164) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1007691) (lf 9445881521099733975230)) (node (node (lf 1216014781350232070) (lf 1144016570537721886) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 141300197744825) (lf 1153022670682914852) (lf 141300197744825) (lf 141300197744825)) (lf 1990851) (lf 3375437)) (node (node (lf 1302559) (lf 109964049203272) (lf 1302559) (lf 1302559)) (node (lf 5302231115) (lf 8707908152260916215888) (lf 5302231115) (lf 5302231115)) (lf 13429734148749317144652) (lf 109964250185800)) (node (node (lf 31338833158153) (lf 140753462091886) (lf 31338833158153) (lf 31338833158153)) (lf 123709085556881) (lf 16577880243) (lf 139650862964862))) (node (node (node (lf 1613957) (lf 109962706092056) (lf 1613957) (lf 1613957)) (node (lf 101717107957911) (lf 936838893184614436) (lf 101717107957911) (lf 101717107957911)) (lf 1663131) (lf 3350935)) (node (node (lf 88520417992841) (lf 1080958479844114472) (lf 88520417992841) (lf 88520417992841)) (node (lf 55531042086981) (lf 1153029267886997542) (lf 55531042086981) (lf 55531042086981)) (lf 16443613413) (lf 3391835)) (node (node (lf 12953329809) (lf 1080973874617516104) (lf 12953329809) (lf 12953329809)) (lf 130306155323589) (lf 13503584177088541573222) (lf 131954482479128)) (node (node (lf 828755251310133384) (lf 6789140484234552836104) (lf 828755251310133384) (lf 828755251310133384)) (lf 1744981) (lf 16577880247) (lf 11543904280))) (node (node (node (lf 1122313) (lf 123157785346072) (lf 1122313) (lf 1122313)) (node (lf 12953526455) (lf 1044936279357980728) (lf 12953526455) (lf 12953526455)) (lf 794719) (lf 3359007)) (node (node (lf 14228275332) (lf 1144014372453990454) (lf 14228275332) (lf 14228275332)) (node (lf 13490512007) (lf 1044939574134423600) (lf 13490512007) (lf 13490512007)) (lf 1908841) (lf 3178861)) (node (node (lf 774711505958748292) (lf 8265096220299510841420) (lf 774711505958748292) (lf 774711505958748292)) (lf 131405666967751) (lf 62129856946225) (lf 12886311075)) (node (node (lf 12550758539) (lf 936823494652854280) (lf 12550758539) (lf 12550758539)) (lf 103367511432038938879508502) (lf 17248887001) (lf 94569275457576))) (node (node (node (lf 900812294115631236) (lf 819749700785061918) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 106115691372703) (lf 140753461575790) (lf 106115691372703) (lf 106115691372703)) (lf 8302034753247350751392) (lf 3211569)) (node (node (lf 10330573028832560988168) (lf 1144030865128407124) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 110514274869385) (lf 1153055656971763762) (lf 110514274869385) (lf 110514274869385)) (lf 8855486620552901755048) (lf 3506557)) (node (node (lf 127005875298439) (lf 1044957720103157796) (lf 127005875298439) (lf 127005875298439)) (lf 62127843418185) (lf 141303419347177) (lf 112163273785420)) (node (node (lf 16040583311) (lf 8707908112678497615880) (lf 16040583311) (lf 16040583311)) (lf 5973385241) (lf 16846250171) (lf 1080963975791640630)))) (node (node (node (node (lf 1335443) (lf 1080987065535823968) (lf 1335443) (lf 1335443)) (node (lf 958515) (lf 140753461166092) (lf 958515) (lf 958515)) (lf 1827037) (lf 17249067249)) (node (node (lf 87420906365063) (lf 954868684722700318) (lf 87420906365063) (lf 87420906365063)) (node (lf 1153027620231119008) (lf 1153035864822644772) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7852597349) (lf 3408207)) (node (node (lf 10551960982613777367054) (lf 123158188736608) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15772262603) (lf 1153051260938453072) (lf 15772262603) (lf 15772262603)) (lf 132507057823917) (lf 123156242235488)) (node (node (lf 57728186064937) (lf 1044909887320064008) (lf 57728186064937) (lf 57728186064937)) (lf 132505178546321) (lf 958549) (lf 1144024269602144328))) (node (node (node (lf 2617319431) (lf 131952938975256) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 91270202916902) (lf 135802102669479) (lf 135802102669479)) (lf 6510321749) (lf 3227913)) (node (node (lf 87970662170760) (lf 1008908582387449896) (lf 87970662170760) (lf 87970662170760)) (node (lf 117111747322053) (lf 1153052357631524902) (lf 117111747322053) (lf 117111747322053)) (lf 16443547813) (lf 3440993)) (node (node (lf 303139) (lf 1008918479602712652) (lf 303139) (lf 303139)) (lf 1062963875027697860) (lf 16175194343) (lf 107215269904414)) (node (node (lf 1044936279962468488) (lf 747672308155727880) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14564368581) (lf 17249001717) (lf 112159850332184))) (node (node (node (lf 9740205152082650513412) (lf 112163071557656) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855786745484361882) (lf 936853186835775550) (lf 855786745484361882) (lf 855786745484361882)) (lf 1843423) (lf 3195173)) (node (node (lf 3691241495) (lf 139650460385406) (lf 3691241495) (lf 3691241495)) (node (lf 8486430125394151096454) (lf 1044949469739221040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282160193960349040680) (lf 3375473)) (node (node (lf 1026915284114751620) (lf 1004403881100640264) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8191291231262545068174) (lf 62129722695761) (lf 112161730093132)) (node (node (lf 15839109290) (lf 7674674271766769500168) (lf 15839109290) (lf 15839109290)) (lf 2023641) (lf 1153056760913527000) (lf 1144006673993547816))) (node (node (node (lf 2885804043) (lf 918828892587393054) (lf 2885804043) (lf 2885804043)) (node (lf 140200686117023) (lf 8560036937906308562980) (lf 140200686117023) (lf 140200686117023)) (lf 876647) (lf 3424567)) (node (node (lf 1302683) (lf 1008908583326974006) (lf 1302683) (lf 1302683)) (node (lf 114912455598217) (lf 8560172060188781084734) (lf 114912455598217) (lf 114912455598217)) (lf 7449960491) (lf 3441023)) (node (node (lf 31338833174565) (lf 1044957720237375526) (lf 31338833174565) (lf 31338833174565)) (lf 123709085573325) (lf 9445818464107210014928) (lf 131954483085424)) (node (node (lf 130854635782286) (lf 140747017928716) (lf 130854635782286) (lf 130854635782286)) (lf 15101272277) (lf 2089087) (lf 116560715972692))))))
set_option maxRecDepth 524288 in
private def p18970 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c4dc84ab027e01fc0e186710dce19840a7400989fe130c00440d1829a0552012c0d10cbe00941024161800e26e409f81610dda19740a781c7800e26e425589f3000e26e4251849a81a3001c4dc813f044e27cc06889ef0952053e0e3814e81a305342c980d1000e26e409f896312ca12dc319814f095a128c59a89e913da08e4155803707860c041654633800e26e40e3c02b133905864e289d702c218ca0b1c07b011505863368665000e26e409f822902c6058423f84c7000a01044f889a3038e07bc4e64633829a033c10b859313e6001c11389b88c6304fc0e14163800e26e409f8229046a27140be816281a308dc06882168c5f10041f845dd8b2e17741f845e980a605e22f0c03716a9163e0fa89a28a5b17841ef85e88013071c0048480821f043c086802289fb1bbc32144fb8976149a19dc33b066610ea252c0f70c76195224fc435068105760a384b502b9127625d82cd828e0572117c4cb02f2014402985d70b8a0fc20e2c04f07e1057e15582cc82b3014c1f840258dde19da003c025000d05560678214828b033c5ba403b8dda1992012c1470282050c0a289c5139a277401281a513be055411189f3019e00ea0aac141138a00940d289df028e00d40af84bf044627ca012c143139a051c01284bb03b60562012c20d02aa08bc4f94007800e051c01284bb0389126e2e989ec804b001c0ab89e9028e27bc10689f30936055411789cd093a0574012899d00fa0cac5b9449d800e08344f98155045e273424d89ef094a055c4f489d7096a27b42b0899d00fa0cac36b81c882af051c01c84c102b905564f789d7028e1d7c0ac815713d212d44f6899d067e158419588f10a5a05540fa8582893708344f989ef09f613f44f889cd045e1d7c4f4899d067e07bc195852c845f051c10f89dd006a033c0ae848703960862106c147097e071601a815c8077072c5ba400780762774003821b13bd001e01d89dd0936001c0ed89d7036227b44f78561093a06944e284c502f6127c4eb81b113da27bc2b0849d034a2714262817b045e27945c9862f0cca07ac0b280411345001e0d889ed034a2714262803b13ba05ec4e68b8f171a083433786310cce0594003858f13de12740e2458f834a27140d889ed098a05ec24d89cd171a19bc318866702ca001c00280010ce218cc365866d0c5e190401d89dd171e08340a88153133a087c4f9858f13d22d54194808e8b1f1904250848109f213fc4f8858f011e0ca4292458f8ade27d224dc0350935127e0b18b950cc9126e0d889ed034a2714262803b13ba051c0af849b0976130425f89ef13d227cc154858f038a127c4e644cd8c6619a224fc14702be13044f484bb13de275c4ce833f06561d7429641c5838a13f433983c1890218dc368435b855a013c1ad84cd05bd00ee0a380350076057c25d84bf173a27ba0e2c4fd038900ee067803502f6051c5cf89cd17420f044ef81a503622e3c4e289ed04522e342628b350cde19c424b858b0b2617d4318863313e6199c365849f02ca2dbc003803b1346120401184ff021e27c40fb826487832e845cf89cd02a6033c01a817b13ae258c4b28b8d0cda18bc320867517222674111807d13e608142a880d707860f0408289e9005a023c1948ba58a4a2e8e281850508752e465cf89cd171a19b4317867513de05ec4eb822313e608142b08b9113d92e865cf80cf028e2dd410a89f304522e3c11189de971f2e3c4e64b9f819e051c0ed89ef03962dd45cec5fb13e52e6e33286ed0ce92e6624c802302ee126401185bd172f03a41244b958c5e2e4e36984de9723172c4fa4b8f82f606940d889c513da13140b186670c6219bc5c6c99d171701f40e14b898cce2e1e377866e970b04141314b83828e057a5c0cb790c812dfe155803909820b225bec2ab007213041654b7b8282058a5bcc6ed0cd90d161f08248867f0d14211833e96ef0aac166802308aa0c841a046d98db2191e35c864696e70724336862f16e51a2632286e70d112dd62c98218915f051c0ab475f828e00e4260815a8ebb135c3af815f097627bc0f785610b0623c20aac9c509ae0624457875d004a05544ce852d16ea27340f789f10ab623c42c185070a552dd603e8b730c5e19b40e14b738c82023a5b8c6330d96120236bc5170cda1bb436b452d81861f9a294c44b07fe11da242c529090a14b25b7c143008205925b6c6fb0cad2dae0a68101020a0862598cb3116552da601f84c502c92cc659785531661021e043843a8d271b8c3494b6788be10141ce8476813f027c5ad4b6588be0ebc1ff83f096c706240be89ba96c3117c203862708f12d7e00b800d01ad2d7622f837f063a0d7a5adc0ff02490c0618082f507e12d66284854e96af099c189c5f70bea1262083c107025a0424011430d86260f741864b5585560f0c25e82cc8a17051c260815e8a13142c284843a96a70404081802296a31af45a7c6f50d511a9608480888c17118c1f8860b087518e631c86a4969b1184169831d06fa0d7a5a5c2d308be0e0c1af4b4988be0e3c2268474968f118c2dd85f30c3a07bc1324b45937e27440c689d89687195c37d864c9683180c130c6590d8a1c0a12fc2610872097a083c0e1020e04b259fc10b024d2cf622b83f3087e11b259dc0ff024d2ce606f811c966f0fec2344b35819e085a599c13f029d) (ReplayFast.packedGroup 6 0x49e232812682531194094461788c6185a30dc4630c351d762028b4284ef04c413b46918b6a1d72346c405169111b6346846c88f7113c22f813908f51a36227845f080e1a3431386cb0fc91a3641a810911d61f94203844f08be04e43658b3f08b6117c23b8367138a2d9c1c588e311c223941fe805d09ba1a32236c83508da1f92328c0e7051604b6232812c85e30fec22b837b09ba11c435f86eb0d22194417883d304a603da236c8e9021211b41fd8109167a1afc375865104a62dcc5a0cb4101e511b6473825307f6115c221846d0d7e1bac3288bac94b3121428a8a5880ef036c06e887b00ee23325d6c3fb174d2eae1268ba697530de428a8b1e974f1d5c3ad80d501a603cc06c80db10f61194097809f16e9046e08d8419069d2e4e5d088e506220c3c1c982b11726238a5d0c2d3070e0c425cfc0a911c92e7628a8a74972b238c4728b938a2a2e4618b832c971f00bc039801701ad2cde1fd845701ee258c59b4b8d863a0d025bac09900452dce1fd8b3d0d7e1bac32880f301b621ec3f2812f11b3190c46c4b6f814a042c1438465025e04a203bc463051e01da5aac17509a92d2e05e8074968b118416983f08b17118c2d7858a8d1b0b4418b853505e21a341a6409988ca026217dc2fb07e12d0e22f844d071e11da5a0c0dd11992cfe31088ec8d3b1a7437b439588be0e5259cc5af0c3e2cd6231858b8be6162a547c63105d929e622b846c93e7117406d811c93df0dbc4f449ed8dd61a42077c96301dd1be637d845b0df2180a36bc567069a144c36b468d87961a321ddc3ad077527a616882f08d7316bc2f1463586f20dec1b988e311c22d34472400b80161ae431a463b88ba18ea4f2c0db01e51ab622e826b167108be231822e8d27068c4de46538d26194a34ec6c50d590f2e37d869c81f313242a740ef81f20f2c07749df8cd21b7a1e2c3af07891b8637186e093730f841f785e2917316c427185de916b2ab40d18b448cb3116c45a424388ae110c2f68658848309041f78242916b2d0408e48ad884a109c131464388ca190a117c285045d22ae2a388a88d5f1bec35783d6915316d42dc849890e7106c32a482b88be0e6c20284748d470874519468f8e0219b637186a284c3117413582608cb3180c336846c88f70e8423d4109821222d431588ac8c67117c099882a821322b431981088c9f0c4c3274109915a1a3c45c844302121aec37d86f90bda19644398655115222ac4dc88b0916f115408a48b184da0a6a32cc659115a110c08486bb0df61be434788b90bda18a445b8131116222a413bc0ff04ed11a61fc837b08d122ce1d9843a8c9f0a0413182650422193a2f4c43f0b3e17a2415c0e705162cea330c0ab0045196645686331372198453c8659115216cc2f184030b3e22ca32cc82b10e622b431588b50d1e196445c482b915a26e407f8277115220ac1288a5c93bb17b432a4395889a0e5423a48b188ca116c2d486030c0209a429a88ab1162042c05981288d0b119434242618bda098459c46c787ce0fbc342c271167d18ee31d80db0d8e047432dc6850cb52716226839708ed19661358658937322b4415862b116a0fec12b88a901ba093422189650211268e1138a8e8cff1bac33f496581e6258e35f88f18dd61942338c5b10b5a126232cc68f1172116c33886550df21c0c37d86c50d761964084840f1671098613086548faf034c01146718d1e22e422d841b081a2ce408486578ce2195a3afc5f10bde12623aec3b30bde166a1e2c2bf0789042622b81088de711541c0831d06791b5e18a834280ef039c03b46d1875e0f12361c6c50d851b2e09c84788a532d0c0794077825e2cea03ac075001a01da275c4eb0a511b262d085a30d53151c2a484988d1f22b413988aa8a7314e429e84988ce31bec35d427788ca09dc07381268cc3198445541098c7620aa04fc0e5013d026608480990249198633088ac8b1f0fdc1d6858e8cdf102427785e68cc318ac33088b48c57117c203862a8cdb1aec334c6fb0df1198633088b30b3a10fc2f4466188a6041433046658542173c14d4661822a18cc456465588b616a413586028c9f076424c46438506039c59f462b827618aa31ec4ef0b0d18ee1fd846c8c6f1bd437945dd87ee0eb421f85dc8c6704dc3eb462b889e18ac23c46318d521bd434745e9875a0fcc2eec3bd16a22cf22c7c3bd01e61aa437a864e8b170a2430b42738be616bc231862304e6185a294c5af08c6138c24c85f10a721852269c3af0b46142424c44d18d8a1962265c325087512b622f85288957100c2f144a986462d2a15ec05f0cca1bb431e423989a613441f8422f8be616ec30b41c78292134c2f4400980122774003821d1371002600489df000e08844dc4145829a05120d6c04b07e105862d9840909ea17920aac0d7029f114c08a413f85520cac15e4053829a164c10b402585ae008a004c9d7000e26e4004817d138a05ec11a814d032a27b4265817900a2014c00b896312ca177410b4009829a001c4dc813f02c208d401289cd02aa08bc0bc81ad038e27b424d858b029e1974376866d0d9218c4004807f0b1e27c20a7c007137204fc0a7422f891a126a0aac04d0472268c2c9815513e500964eb8161046a05344b1896503d227c4012855b13da27d40d6822e8937053459a4239846a053400b821682ab)) (q (ReplayFast.packedGroup 6 0x3542298251119a16cc11285a31706088451b42258806093453586d10bca08942598b83146d0ad620184f1058a1792053c8e9014e10fc41a83fb001611ac35f88f101e2037406d88cd11b221ea053c8e9087e20d41fd846b08da015c35e8b4f07760ad447186bb07962db400580a705c621ea060c00b01821bee203844f08ed030637d88e8814f1aec35e83cb169e0eec15882b500b6238c47084550de60cf405380c111ca0c54049834e8eab20d41fd843f08d6258c1d646fb906a11b40058a5504b2233406e83fb0886259423546d582ce080235ac167049119f60b68b968b57059c0df43c1878219f2285c0390a15163618b834c89030fac2f2445d87960d321d6c46d106a093412c8b4085df00dc16442c58b460ae65c181c0814f0b3c16888e5014e0c741af42b7857e016a15ac2b10566016c47040fd866210ea04ac5350699016e27a830c801720d4097813910f623a406d83fb05de02f402d88e700162dca02dc2ef017a20d409c88e907f604bc43d80db08da114c201805b11c611045a186bf11e2025441a88e308822d0c35f88f10d7a1a641fd846d056203f45bf822d11d613c45b1422d88822d0c35f88f10d7a18dc34c83fb0a2a0cb420b85fd044603ca07ec40308da0e7c27a82f3172623aa02dc40308a60bbc05e8835027223a41fd846d07260e0447088e505a20aec35f89ed11e2016c04ac6d10b4603545d38b83049a09440db81671199016e41a83fb08da0ac416282c305da2e0c26b8b62801720d41fd88e7087e2d0c35d86bd0d7e2d3c478805911c6016c0058b6911c1002e1e58b6d075a20d406d845d08da1d643aa839f070e102427a830f11d62394167831702361abc1a6803d012a0eec1de80f3056e0ae42c6800a80b72d1c4734059906a10fc5a186c10dc21afc47886bd169e1aec1e58b6d075a0fec06d845d0eb21d5422a839307020e6447088e511d6016402d82d102361abc04a83bb077a03cc15882b505d21634367800b8a6614d429884810b561ad4116800b01fa27ca177c835027223a41fd812f10f6036c36a8b8b05de238c2208a9c85df20d409c88e90df6114c1fd846d0eae1d6c5ad80b700c2019c03682ef067a034c19080228df70fec4f686bf05750bbe15888e10df60bbc1a082d1063a23925adc13911d204bc43d846d16ee13c45ad4b8b906a04e447483fb025e21ec06d88e716e710fc54ecb430dc71afc47880f08dab20d409c88e907f604bc43d846d00ae1b542788a9d11ce114c2018b5b11c611045a186bb0d7a1afc1e5869911e21b8c5b986d10b4603545d38b83049a07025b9c46d09e220d45bf8b6397560702371c4030dc52d6e201845308da1d5c3ad8b5b0da20cf42d085a301aa034c18f832117061264011817103752d6e061883507f6036c15f88e116b61aec15d4b5b96c62e7a54ec83507f62d6a36ac057106a04e447483fb025e21ec4758b7308a6100c36a82bb0d7a1afc34c863711e22ddc4718b8b0da2168c06a8ba7090a2e0c28a822115392e2e471844111d60ac45bf8515090a0cb454e8417044e17f25bbc13911d220d41fd88eb05761aec36a88e1025e21ec06d8b7716c61bcc4724b77827223a447586d511c220d4097887b01b61d5c3ad86bb16c62394229831d0682118416182c5075e149c28180c30676028c5a94b6387962db41688b628dab100c236883509ea0c3415f88e308822d0c35e86990da92dce41a83fb11ce2d6e21f8b430d761af45b683cb169e2d6c47082e311c62da615983ba85c720d45ad88e100ae036c1dd82b105c61bcc4728b638236024c0614b5b80ae11b427a830d168f0ac41dd4a6785a60c2237dc8e1056200cc25c82ef05920b3c168833306be239237ac59d0bf91bbe01780728ddb03a4375c04907e11ba616186d08dcf121428a8a668dc70c441868ba1059e0ac415f88e511c60c5c1b5832d069a144c29785828dbb038c01146db86da145436bc32d069a0f2c34b46d5861a2e8415882bf17291b3e22c86d68d9b00dc5bb44d38b42134a08dc4590235041e232810689d7187c27546cb85022d1a362c45f0d9504fe253813e88e3061c5b14457831e2da20a1c14317150aee22b847082cb05040b241c38286070a0e4c14303910aa615482ba869f11641a743bd875a0ef21dcc3ad077111be22b846e8c07116c301411f88ba047a302c45b0c09180622d86008c13116c304435388b20d4a1a6c45906990d4622c83508d671b14359463f8dce18fa343c6ef0d0d197e377865e8d371b8c34d43d78dd60f5a358c6f50d611a6637a8698883b1bec20e46838d061b7235bc6830da91a2e341868a8b571b6c2d5464b8dda192a2d5c6e90b55120636684808d6b1b3c240441d8d6a1072358c6b708390f5e35883d68d671acc1eb446988ae11a25a4c0df023b117408e4b4387f611ae22b846a878b100422883c48c0f116c30349c588be27120b0c25902c1027e232809e967f11945ad42cb85560b2a2cdc3b30b35056e0a3815a82f305240bc447988be11e223bc45f08ed11d622f8474864f0abc19342c785560b1a164c2ab05910d7e230835e88fb117c23e42df855a0b7a1b0c46106c10d76230835c86c711841b1436588c20d9230ec4630c39185623186148c33118c30c4219829a086210bc14d042d08560a68214825711940954b3b88ca2cea092c4650249) (q (ReplayFast.packedGroup 6 0x1be61fc837b0df126fe01984b3060a0b224d9c9bf032a06240d089b2937f2ffc0cd8183137d2ffe5ff89b49803044421d4bff831e29ea5fec7c706f21efa5fdc13117d52fe630c861b0b721d7a5fbc44108d52fd6220837908d52f6e22986d0973f15041c685868cc32e7c53c4417820a0452094c417069903965ed8b3b01fe04a406a80e50cc12fce212842704c92fc60b584d497df01845f6c0a1017d2fae07f81148eb709943ad825e829f2d4c0a74be99152186a5f3c09b0142008a5f2c1030202019c030802297c71d7c455c6171156186235bc3fb14f1198e35b8662825704d40954be184e20a825efc10b02512f762d482428d0b087c11840e181c21a125edc0e116752f6609b82a097af072c0ef4bd586d62f4e18b835097a3072c12f410d821a085a15ac0e5056902561bb831705a202525e7c0a502512f3613782a0825709ec052812a9797150c2c04bc9816604a25e3c101064e10ea5e2c27d0c35163e223858e9787032c0754bc1806a12fc5c14bbd801e006c06b452981b614a44f94af7806e057a1a5c34b0c112a9e21f83bc93472a9c10f89a2954f2bdc553498993122ef237cc6f908d5262610f8988977b2ef45274ba7888e2e9a5dfc07f03852ef610e8a3a9313089c518497992f208744c44af7843a2bda362c44f0d892eee1378bb9839609925dbc1cb03b92ed60e582669767074c24c4bb185d2298a5c3cb870ced2dd60828b7496b7095c2d98b5a8df31be435d4baf881213bc1844ba781ba167c5d340c187ea03025d6c083004513ee28384fa975716ec5b14ba784a2163a5d0c25101e52e7e23e86ba973b0abc21d4b9784aa0a725b1c5430c352d6e314866e8fd309bc14e46b5801604ec35a8b5b00151ad60058b630d6a1fa25cac27d0a9a186a340c75f0c2911b6340867f09a21bfc2364b9382ce06e25c5c169036d2dde25b85010931058633e816702c12dd62f9826296e713d42f34b6783b20992569c19315a52d8e5b1883b07f623d25b1c3f707e620f25adc1370fd51ad635a8b3c8fd304dc3f44b4789e214b25a0c4b905912a7616f83f0951f037c537c9dd0b520f5c37f4a598be61872529c2d306b927161cc8340935f16b42cd496585a21632053c43f07e60dd415980a691db04b4475c0ab015e008a474c2850c39239e30f85af0bcd23960b4805491c716bc30a48e18422166a46cc4ed09312336260815e90f719b4360487386d6163241ac04703711f962a484d48faf19b438086068eb7166424d469d8d3a17f2359c45b01ba16a435987030c011d662a2835c8eaf0d3434786008eab113c08a46e78736113c20284768dbb03fc073828b024d1ad635e8b4f0d37111c34d46ab886a0d0a160c4010b460b04368469b8b3e0ef231cc4f509da0b2231ac5ed0c0118c61f585e68c07135c187451d85161ad2242c4170c0111f65b6866908db21cc356445d8b760a3430b43c1821604b21dcc02f00e10d8631883b8858b09ac16286548017002c3f242b786420cf204ec31f0875002e0058367056e0d8404e84070c4e11f21b0c09d00160adc1b088e311d60ddc470844f16cd0eb607486dc86c3027415b82e3880e2712162c70309a2047a15bc13901390496203862708e90276236800b11d20adc47583670eae1d6c09282c500c2019c03688e106de0dd447288e3063a11543798341018a147404e87d705950b16005836701910ade1bd837311c2239403682c4824b23a4221883507f6002c1b3846d024a239417188eb09e20adc470837511c60c741d68057016e0d84297854111da17b453c86bb0d7e19a4478860107770f5407843ad91d2110c09288e500160d9c05480c285c718d41bd80b711c20b1620484f517410ade03684091741049641a83fb00160d9c236836f06d62384471806d00b60adc15888e707762d3c35e8a7881db0f0410140c185660eec196869b0d55029e1dd8b4f0d7a11aa04cc44505662a3c1dd4059869a159c31c86e48017029c02c838b11ca0e841cb88e3073a002c23688350eae1d6c24282c501b2037406d88cd10f6096404c80c101da0b8c03080670172008c0668124858b23ac28a844911c20b441fe8317075a188416288ed01e214d422e864c875b2e7447542c585a20c5c31088ed0a6a0d3434f83cb0d321b7c19682e90acd0ad6070802282c31b74124409f8bda180a02cc8e9106a029c03b86bf11e20fec005805900ae02e416280f080b320d41fd800b0eae1d6c02c88e701aa034c03b86bf11e20eb45d38251119a027c43d8161045b036c07841618eb61d5c00580d501a620d41fd80a708a601dc35f88f1174e0944466809f10f611b42d982b50d760f2c5b680ed0eaa058447088e311d6100c242822d0a2a29d415882e90da2172c537416188060e1c27a816111ca0f0c18782cf0dcd1d561c9838111c2239416886e6813f027c0738b748dcf046c04980be80ef0fec15d4059906a0fec053800b08da10fc3aa846b0d761af435f8669169e23c41de83bb0b3a0ac437388e10566238c1c0839911ca23ac03b80f1014e002c02c80bf014a21ea03bc0d907aa036c03b887b11da2cec29a82690c0d1b9e20484f50903120418742e391c623ac2428515135d0b1606c80db167e21ea112c2e914a503064718a5911d5029e00580a7080e271423e88e30c4e1b9c47540a78016029c47380c1106a) (ReplayFast.packedGroup 6 0x30a276c31d08c216cc12b826d020a115446c81670cfa13b412081b9037e17941088031097e01c464c85a49997172c0e044ed9946139c276831316ce22ca664c62904ae1fa2663c44308dd331606d811e99870fec6454c4585022f9c0e58bb703be319424e41b78502059c5f381b7048206fc0fc8211096a3112660c3e1049532fe1908088973b0ec45ce4cbd86de202a63cc57b18f1271629089c499330c741be8c989977084422980d50da20b0c63a45fb8bf62c7a65cc3eb00a932de22a852303c613041a14cb5863a0df452948b389320c4c4594cb3886a0d9264cc455193132c61e586bb168510fe21f86b6928f0dec4a34caf86e624c2350c2d907e10f5e1bb80950a6a0c5c16886a10eae104c1eb4cad82ce06da4a3c36f128d32ae25c815e9953041422b48e98b7623a252bc16d00a908961128a56994f1aec5ff45298a52279420789628cd71a0c3354ca585a22ffc35d83cb10e531561408c5486c3018c0748360994705340a5825e994314840f14653897212dc36840f581ea194c4f44c9f820a22da4e2c4371389327621b811499372f9c05f4c99857e0cf20d6c04f035931062218c40992f0aac293834299030cb464085fc92cb0da44b24c9582ce16ec146824899272d7c1dc4c91857e100401280630615323e15f82b718e132360da8a6498e303546388c3e9917110c53c4c838a86320a2c7c0db0b1d32261ab83f086b70d6c1f84087810e10ea36ac2810da9321e1408c3a8a23133432240878be6021c1328511064d32162278139082d08de11b83f0804b0ab40124c838b760a3430e4b638b760a345b14c81856216746114c7f8b760a3430d42bd828200fc15e4c7d85ba135220ec10308750f3618b83cb083a0f342c64c71875a18ba58bc48318e1125e24b8495055e2c5a466c039119931ee01b82c698f315c430a446d806a0b32118c46d04d608c210cc0cf04310e9e16d83a68c5f0b5c3174c77828e052c0ee4a95843a2a5263ac14d041e2e62282c4b90a0a1492639c5070a4931c6245852498df00d406b4c6d8bf62c9a122c3e1048931ae2c885f898d3201413587f081c7090412480e30431319e0b9824898cb059c0fc4493890e124c2924c6386d62fda3adc4bb1705031e0e5875a8147028c0634c61826e041420b84251775317e0b781be98bb12fc1664c5b8af6031262cc26f17b1315e229843a98ab072c0ff4c5388c20b4c3174c51839607ea41ac835038114e629c8b62989f146424c4835906a01c2626c27d16c52eae13a829a8c4b09e43128baa95ef12e457b450988761424626408788c617cc0438264989b15341934c4b84ea311a624c2550b55311e09b829a988b07640eb8b98988709544584c4193ca258e4b186b691b30f7c1f088d8987f034c06a8022987b0a242f98c3b820a2ee261cc103022930de15683b107e12f1e00d83b5178d0d86050817306c10c8e0818323011130d60a68149048d0d8616b805485db0d841764bdf850e2f7a5b4c44516d12e6e0c48b9a8b1f167c2c742c581be0b1204cc3f50131303e0cc8c0e8a57141c29549c588aa271234dc04517850ade22a82b68c330fdc34d413f805a04fa094c5350252181229cc5b90b6a1d7c29c86188c5f0ebc3174c3386de0b441a646d7862e1b5a36dc31708921b6a618c317069d2f3e09780ff179d30be07f8c0a874702a41d14aa38c520a92549caa30446089c5494c2d826e2bf6137829a95472bf41108aa298570aac157845507320cf2614c40317b5309e22a87a098470ffc22586d08ecb1d843b385350ec92c5e2fc843a9367167c1de47a185560abc1a1479d962e2b7c2ab8b1888e30e4c19e43d59366308c2388a7f0326271a08ec3d502391e6e3cd836b06ea1e723cdc7a106de1e6a612c39f00dd308e4d989d9150a06045564baf85560ab45d74b8b81d60fc2533c61f11c51a7660485250a0618521dec4470d3a0ef21c2c38514cd260e29784d70b0123660b3828104911c1627388d88c77103420d863a8cb7196c3828604919709ac465498180c22e2a4bbc53f0a761262472c167048d115e0a6814b04cd05060a0845687d30f941f488e492bf257c4c1497588c6117c4b9c4f10c59259e216842b1771257e4af8967032625da4afc1951845133e0fc84cf0a9d257618b85ed0e01256e4af895b12e6065c4ae495b833a06444ad495f930225d40c9895e983700b40b1498392e625740cd898292fb011c02181fc92f723f460d892292e325c44c0897302fe25ea4b8cc2512e206444be4c25830a05f44ba4c238342256a4bfcc23184a25c40ca897e984b06240be8976984725cc4c1818312f530862ad8204983f0b841d14c1d88c6117c3164bb5885a10ac2318465176a0a4a60dc26b1111305601f8c14983308ac5bd4c1789fe072260ac4c702c9304e2a88c089823146c24c4b87898a059203fc07f170e080a607c19503362742599c40900e514ae25d81db0a5500ae0158b3285ff0bfc5bf4b87970e07225cdc041098a081c5cd8164981b01f40e44c0b84f6302a1a7c2d106de0d3a605c135179d30262808524980f01143774c05860a12cc01982ca890310242404c03895e12dc2ef4081819a02040114bff87f20aea43dc85d078a217a380c3730a6a19b430083c907a211ac43d834c8cdb1c04381866d0d860d341e3846a8faf14d404a85a90fad)))) (q (q (ReplayFast.packedGroup 6 0x13ae27585ef14cd298609e8a60972b0a2c5ca4c1984ee1f42602c0cb01ad2f26257852c8c3716bc30d41c787c208f40e344758a420cfa0e3c1c702f201441f84081880a11d2034c0c9018a0454034806301012ede1c980d5057e0adc0698c91187d2e7613d8bc8973304bc59f4b9581ce02cc5c1c0ff025908c62d4823096f706040c98aae96eb0b541874b698ab615845964b398a6a0d42051c38701452bce0e18b8916f522be24e81df115d0a8e13d82a28d0f1a1c575855915c91a1e2ae855b1635017e013805e8ccf12840a082a90d0e199a54aca95154f07ac0ee4a95806a12740f581de810f17cc2318086951f061460c4a8d951e2a341108af2951f086c54a4351879619a41a84a59880e113c23a498180620572479c195005523a602381a700e523865418a91031229f211cc23915391b964bb8580869b1b7c37283cb0d8611bc15d840b078e0d321a9c3af076616921a8c35306a20f4424246158be6185246ac10502a91d6e0ed875a809f012c02783f108062d7a467c6230b5e2e5243dc9230a6a2482374c5a308061ba2424c1371885211e1f98aa68ff304dc64f45b78b6e2382282c3330a091f7e1fa8b68829f03540a747c988b62a3a1a2c3450bcd1ef62d7862318991e3e16c83648ecf164c2d2472f88860fec35f88f10d7a18dc35c89e48c630f74318472b8d7a2d3c30c460581be334a269c54d0379115e23e87a0862b301401982cb097a1792142c2d5061108be20183f0837b0a2452c41b7837a181409b872b036e17cc22a810508c60ebc21d831d06420c542d7822f0c0a04dc0de8443173a0ca4397886110ce0dcc23786bb0796034c14288e918e214bc619885c850b0f2c2f9828916ea1874029852f186621ea117cb39036d06f60db84550c0a04dc11784430d6e1af45a786190f1e1afc47883fb01b604142f98463173a3104078824d04a2094c02b890911860a144748b7504ca1434067821101ae1c1401a81e903790b0e2a18a66845f181409b81b7045e17cc22a810508c60ebc21d831f06420fec5ce845701aa034c61f8c41049a09441298403187a0a241618b7504ca26042698cbb117508be302813708aa04140db85f308c62e7411746b589e2179a302c1b708ce045c139813c823b2db433486050c0e106c08e45298b2611a625f85a4883309642f2420f87f614a20dbc1b7041e21a4395846910ce045c233813d0e5e1cc406a80d308321ad442244198bda110c2d4826b04c21be420c885d0e023264430446988d21cae2f4886288d3045c233813d0e5e1cc406a80d308d21ad6622800a88d3110c19488450cc20fe4395887a841f06dc09b876708d217a43ef86b50d7619a4424826d0396077c10781dc8deb077c24e81dc88d304dc3e48443026e17b43de80c70ff211a435e863701aa2edc1368ca304ae100c0e5884703be0aac28986f51851211e0828bbb039610d40ef8cb70a2612743e0c6f50571031e082826f018d1ef609b87b688d311bc23483730f7a32643e047f9826e1f1a3efcb3d0f851d9e09b81b70ece14f435a47a18d7611ba3b3c53d0ecd195e32b846e8ecf3324420876707f21cac1e287bc8e5717b4221840301a603542ce83c30e56195437e87030c6e1b0c2fe846f0a260d9c19f472b8e56211c1c884ef06120adc01242c381aa2f045c182c318511d9e22186611061149e0678c6e841f00d40ed80d7041e097a122c2450bc913b60b581be89a70ebc1e185a30b42014c26984290686141c29344d3973a10ec190831f1731076625b85a4836f0fec2218c8b0d7a2d3c31b861903b204dc0db894f0bda134c62041b7826e0fec64586bf11e21af431b844301b603540698c4101e20934128825300ae13b43cc8797121e06dc46444ed826e17b4269cc7500150ae62fa85f70e0a0c4c2d885e483b3045c233813d07f6322c35e86370886041462087670d6a041422183fb19161af431b811708ce04f4620876709a6094c12880db0d7e23c407881d9057213b23b3cbbb039617ac46a44ed91e61d9c46b84ed02110ae62f68c750bda094c128824d08aa088c08485fd0a261e84201805704de0ae43ef84ed0fc11f7e46783a909ea312215cc10508aa0d0419f843506420c7c18e83c304c632ec46741d988860fec64586bd0c6e310412980db0d7e23c4078805704a2041415c81d918ea1fba0ecc26f194617ac13182650ff21f7c10881d918921c9438242b987f6322c35e8637088617b415c8c75839623560ef85130d73088c2fe42b988aa0ae42448495055e325a15cc0d500ae094c12883fb19161af431b810508aa17b41a3824d04de110c2338223021217f428986b907520b0427a82b88d730d0419f8315086a0c8418f82c30e02098c46a821118e9134e2698c2b073204dc1fd8c8b0d7a2d3c30c86bf11e21aec5b680db188203c4126825104a6015c0618093023e09a465789090b56230a29ec52117ad134e1fd811708ce04f4620824d0c521fa2117c61f045e17cc533853d08c6100c35c845709a51ae630f85af0d72177c278825c8b5713c42d54caf9946035406980f100ae33324a3c5ed0c09212642489dd10dd196632688f116da1afc32c4937995e251c49b4caf86f632ba66ac6c309a2196635b840f13e518ee1fd80db04d616a4330863b081e1962669c5a90cb13346277830c999f0fec6204ccd97ce) (ReplayFast.packedGroup 6 0xdac22082ab055a11bc652834d0d761afc2b48567079623c426b887307a60f1c398878508120c3c02b806d01ee067c3a6415b823e1cd43bf836b088211bc35e8b4f0b5e06f459a873707620074082850908a618643d6411f8e6a046c0ad87b30e6e1e541b5844108b20fec06d8b430d762db43348ac10fee09ac35685a9023e105420d834b0d5d056e0ad84e118321e045eb876489c31254247854f02b6122439a836b05560ab465285250f3e14542048b1d069a29cc2b380bd0c05056e18d873482371d0c39f87490e6a1cf41398608802708fc07687350ef2138400987430e7a1d041fc8c630d760f2c61880930e7e09bc33240138e6a03b411f87790f36138422c86150ee6180400987850f121e643b582d107f2037c13585a918c61aec5b686af082a2d22009c7790e62036c1fd8013091200643c2878905a2110463186bb0d7e2db41e589ed0236024c36a8c550e9a01cc0ad805d13d22cdc32bc19f033226d230ac7bd0c521de430a8c590ee91856314845905a20fe432b87770f02318c35d8b6d0e5a036c5ec826904ea27cc3b484150b521aba270c7790e6a14bc30a84e10cae1e22270c7790f361cd427086578c523162270c52f0ef211043c284e10e6118563bb877507f225941e58980847f03b411f46018b5e187c30a446b88820c5c33681270c021aec1e4846a8c130c6c3a545a788120c3a11fc7110b4e1c8c38a86290c1209c411f46098e321cd41b584410cae1c642d387230e2a1cd41b5871104e61c9438584410d9e14bc383870d0b5209ac5a4841b0c121c0c38486c316851c1e1b58b5b194a1c5a367c71104de006400e80b50ccb08040bcc629091e00643f48cc904b605e22d3c7350e321c4418d872504e61c5218dc44112b903b6076871501da169c385831b04e61c94332870d04ae06dc57e466584d627743818cd50e11169e18d80ed05561c241fd871519161af45a7861900a6100c22886650da1136e3148c74890b042c205c13102290c6e0768710854f14d42d4860081db30ac5b880ed08e21dd2076c73516e21dfc1b98b830e5a0c6c3c080ed0796329a076cc270a261154168878d06e60fec38382ab054e30cc205846b0d761afc360866913da1b8424286cf0ad2169c26d80ec8f1b14bc29a878d0f012e0e5b88772890b14d42424b7196e22e0a5d7c4dd13d12e0e3fc8c9f036e1cfa5b8c12f193d2a36205875693df06c4236453388022f6a298c0e7170511d61cc84748637188c09b827d054103b607685310a66156c5b889ef0cf2017410140ed86de0b4461986cf0636137426c80ec88e30aac157845508e1260635d8c628f571c3413b870a8f5309f414e478d8b5e188c5e246c7951a1b1c1118a8c8c37188c30d4497880e11941d8844f01fe310c3108496872b101c31383948ef30e7c5d745ab84b216aa3b7cbb114e108e612c82388e6b1cd43c64761820a0a4a3a2c1b313011cd639a862b0f551cd639a85e90f511cd63b0876f0c561eac15587790e6a09441fd8c2918821d14332c271026219923b0c77904e6100c24a801d091e006412b85b3186e33242a78c4b016a31543b04c3788ca039c61b49ef87f227ba627c03502b9306624484950a492fee28f8c4e97c31454224831706da030236dc2d105661b6a5ccc1af18b92e5e06e8ba096ef167c423409f99160f2404f4b7387f62f725b1c535024d2bce2628af282ff05fc56843238b66096435a41d7987e075c0568322965704140db88b6962b0a445e74b0b8c3e2d8a35ac4070c4e1ad2560c25718951476315800a87eb02cc5ef423981ce16cc28e415982b208e2176c3f505660da416882ec952716c427185e6951316c42d68a3f8b122ddc2c342a5826e0a924f8c9d1138205f44db46a38d4629324e6c019004203ac61b49738806179a48acab1032a2aaa486c43302291b4e01780d6847f04c415040e5826209ec072423d847a08fc48644e1996225920a0c4c309c20504369491387d6177a0a0c03b028124360b98238920327c41748b0a916310242d9825916e5060651f8a2f030226a2353c6a70fbd22b615a83f0890b121461946a78d4e0f2c4b2484b826a0a6a41ac0a517311fde3fb890c903b02945ef47f7909618ac48a83fb0fee04dc64586bd169e18644898453082e240240dc4091689206622a8bfa902b1024188480d97e6105a120c14d029209023ffc9fd16520ba458a47f595820ba44e647dd895e14922bfc4eb0afd1f4625589730bc903be0778a788f870be402482de8a13118c30685088e3b100c165471b98da2caa363c2271511163610f8a8c8ae700bc41a43d18ae613aa093c3cb0cd216341e8860080a7014c3e140e18b4a1792029cc91103220343ff871d0e360fec45887f504a22ef4082881d18821f44232827117d6049c07086c70842115445682b5042e20540298035005e12345cb86291036124c28a8a9304b617640e383d50fb92e5e3ff8be1101920766488819101a1ffc139881d026218ec3e848b1901a306464a86bf11e21af431b80db192220641fd880d0ffe09cc40e80f304a61f742f684430d722e5c406825711621ffa5cbc80d0ffe09b46488819036e205428a881b0c522e5a64acc9119862062648c62b101931d613d82a098e309ec098829a989b096464a438987120492622c5af0c422cd204ec09d0931310e227813308f1)) (q (ReplayFast.packedGroup 6 0x56e29688e30b5e17bc0ad404b809602d23abc12302790b2617082c8811f01f439f808e8e9b12fc30443b585fa2dfa154c02d06560ed415447478e8e19023a5c51303bd1d2633a874796f2050a250c95304d6242a0a0c4a102811d0e20386c48e6f1cdc3dd47418a2a226a39fcb81182d125e24b893e8c0b23e428a88ee8b7b061c54041358b7a04d2270c26b0c091166225840709c211642f246838a6a1a0a39bc7db00ba201a357c87b12350996189826484f709ec425441186e20ff42d48410824f0db409344118a6a0b44208429d8c520a72247c5bd091d1a861d68c528d1b02a4447466b82a6078a29bc4c702ca19ac29b46659682078a324c16b0cc915fe25d8c0884cb2ecc13244b18c3e12c2210c42112190aa619582a887ef0fbc1fb418f894623ca0a0c18f028112c6324857e85230a441e242af88c216f435042ad855a0abc35743c5896222aa0b6c0e902da091a086c25f021a0992142c4070d1a0e3c15f83c50b42172c142809c8e6b1a4435444518a82299a04ec3af03021144189809c8e6716cc20182590fa11cc61d7865317491c961e284f68e47004c5f346e597f61b9238cc5b10b5a2fea38bc3e107de177a1c2c4ef08120e12085c10b050e2ee20b7c16f03711c362918c1081330b441b48098889b11341bf8b8c80d701ac0dd46a98a9a004c354469582d61d7a341c36d17a51296341805d094a1a52385c5150cfd1a762d78c030d391c1e1bc8cc68dff10d421b82628dd3188c3d446d58a5a16b42d246cf886a10dc5dd46c78992179a361c81d00a51ae6212843506791ace23a815719411abe1b280128d5b146c0e781de8d1714842c0461d8b5e18721e0c0b306ca0fb41e0440b924a24f420580528c2f18a45e6440b820a102c60588a68817102c4ac868b12ae21ac31d8ac11221102e49e8273124909fe13f85af0c46185c21c842508151a8e56e82e913b51a2e315893c8d0b078c0ee865318e519fe2f685a901be09ac32a86fd0dfe18dc33f85fd0d721a12208c75708221aca093c5350bda112428a8317024e1a5c3788c808d070ff402e8bae81db03b407b8031093919ce45d8251105d03be1fd80ee8cdb109c133466781a22942332c60903f5192e3258a97150e06744de464b8c96278c0c889da8c97065c5694649855a0abc1ae80128c2b0ab41578013071a1d62309c3dd122518262a2801312ed180e5e086d08c03041413245b98a9216e40de4223844618040a285b68c03121c111c601043608841118a31041a293a300ca4d0d46087c1068a5a8be308343a2852c8b6f16dc1138223146516de52d82211475121e01a8219090e0b322c6c5af0c2d15a610e8a508a1314240cb819d150914265688193152113ee4ef8566813f19a4361809e8517039c14588ec89c30bbc61142a9894e00b415442bd831e009c15e44b386a6177a180c4b306021c741f844c380262f8c2a744b18bde17c43548be8892f14544a8448f82de0922235c40308b2168c2ef425584aa2e4a1fbc3e107ee26e222cc4b309621b421fbc4b10bcd0f5e23f8c0c87a713fc60b855b098619cc3418536833f067c61043cd87660ebc23443bd896a27ba1dac68b0c9202421d8c3af076a31ba0d8c1b102b90d460198caa869b12bc2bc84f680530ba4014434b88aa0d02176c45106810aee5bf820d0da10a8e1fb83bc84df0ebc62b423f87d6184c1ae42318b1a1b1a100c4ff00fa30545c481c8805300a433341c7888a0bb2051c063014506362388bb68317076c27d4189806223a20c2c0311731060622886e882ff116c1eb40f587fa03d20bcc0df0461030622280c082eb0fec4f2415f890612342d884e702b725cc2d2413582ea0922095c5f50b6d047e22a845302bd046e0c0811f023628b208fc187030a27c208dc191148103de07b811b116a067c0ce89c6823703dc4e08aab03422ac207bc0f70236061c0c489e0823703dc4e8818f15a103de0c2818d03162762076c0f701da23840c2818d150903de07b89150322066455640f794fa29ec0cf8a7e81db05f40c1817e803b192c320401985c20b7a009c019002600746428714803b18ac0094019802618ac3b9401380261df400c87b104e61e4200cc01301da1d1c3be8495003a123c24480190bfe1e4408f812b0f5e153c09a80f702b602d43fc8c470f46149412b85150ee209ac58340f78f5e1254244811b0e421dc43fc826b0f46149407b415b944609ac3b88257185a1c8209ac0130f2209bc3be412b80261e443be826f00261e443148bd90e41047e00987910efa03b439a801d003214bc29a87af0c5209bc0bc8bd9016a080208dc09318aa1d8a076c0ed023618ac38a411b802603b439040f78a2a2c1a076c12f01da207424b40ed825e004c40e877c802708fc00980ed16de2c543c040ed81da08fc00980f702361cd41b58773023e17b4235411f826a11941d8848f0a5e14d43bf827b0c52029409582a304020fbc12d81c6823708fc5b7801282330d443d040f796de1dda009c23f01da1cd4009811b01ee1e941b981190f4e1e2408f86bb08fa2b043b6411f85760fec39941198eee09cc3c440f781da08fc009811b0e6a047c0ad80f7092a1224292851506d6110423786bb0ee60f2c2d7845904fa188c3c6861716122f4c2f58119079903de076823f0026056c08f85af0e6a09cc0de852f0a2a) (q (ReplayFast.packedGroup 6 0x3540a7829917de02fc6038049045d0f1e0638137116e0334051829b0d02035c05f8035154d0ae663080c685570fec32c86b701b603c435d805716da1e5405f42a390de21b443883f316ee2d445fa42a186da060c29a86df0acd02362d0812a8043004401080cf01190a66054872280d311c4034427d85561bcc009427789ce317a13ac4e7037d096e27384ec82c316c4363413b881a1382063c0a302c2031c09d8baa82c3031c0b080a304ea0a720b0c161018e09dc3e980c704fa09d412d816104ee1f3213ec161053209f406382770faa17b411487ab07f6110c0518a790d7a18dc13a824105421f3214cc16105310a8613a80a303961b3c61d81df0dc632dc28988d90f810a6606382770f690a5e06a86a083a714540c6416182c220040b0829704fa20842f680db018e16cc390871f014609b4082829d103e072c3678bd10bee30ec12d8bf30dc632dc108849902ce236433e82b903a61c140708c5103f216741e185131892075c2978093067a015c40b83671672193437880f10bfa0f1c1e48a8c852f05843e2425b820a072c2fb82a082c309f422180c701460a5c35b829904ea0a740b088050bda096c39741618482110c35b86bd169e16cc30c8053030220142f6872f0e22144c0ef81e3039a00d40b082cc85330a5c063826d039630ec2f582988543077c37181dd02a6149214cc4430d6e1d2c39742978f72110c06380a304da0414595829d03962f4461d896717e608442f587090f7e1f1c5fe8515198e1af431b85fd0b3e014c20180d50e62074c37a4085810a09ba063c62b018d06362cf82a2818f063406382970f99063613e80c703190a5e0518c7081c3123427385b101c10a5636a85e684ff17042d186e483a719ac0e9427d81461ba20cbcaa115f6065c4fc425b900614543fe40f5817e326c05480128147028c07a813109b503d607a80a302f61ebc09b86290d662f6454a8665018a00bc1cf801708961bbc2e18c2916bd063663488010f7220145b987f081471e9c12d80a3031a30bc3ec418d814603d6315825b0f4e0934299882c8147028c61780f50f4e18ac40040f5814620643d380f507f616f438787110d7a2d3c30c80e500a503d607f881902621e9c42c885104fe216c18d8b9d10a5028e0518295053204dc31582570f4e09343dc87f101ea20043e6863b100903d62d7858d084a1eb43be877b0f3211ac1e240a38f4e18ac12680a310b224ac6678894814718ac12b87a7049a1be40c687af04b61e9c0518a95018a0d9c332802f0dea015c14b86f904ae0344315824d01ba0a8413e81ed049a224c49680f502f2170c2e4821f1346127459842a188862cda051c6f90f5e18ac12d82570f4e093415086230b8e176c051818d910a333c47f40a3814603d663b88930efa24b44ee86fd169e186449480d501a62f9c0c68788814731dc1268ccf01ba108439e889701ea01a4446831b111e028c5e18b4481eb093400b888b017e017426e837b01ea1a3237cc2570f4e210c3d787a718ee1cb4315827d10ae31dc37c472d84ae18ac15086231086215c37cc443104a1cb442d826b0bda16a433f86f90a2a213c03488508f5f1e9c31587b9049a20043d6cccf0f991e665d389288a6722fc6678874831b114c63b818d08021a140ab8c5d0a6501a622a839300d116f64018bf50ff9064e3cc8193134e068451c417d82fa1eb45bd85bc82fb1eb44de817d13911eb64ed8b7b150d1ea619b81e28f4f095c06346e38dea00d40ee419592c605d20c9c799032a064c4d64569947a126c2b441d39946077c0f181d103a6054424c83ad091d025e1fd80db0dc61ada00ec01d012d0266353898301311e4665e88068b8b17641ea42fb8b8a0bea3c0cb51108d1dc62a98ae28ccb2a5405f444b96fe19920c1c36d16c500ae0c1802a87c7139c3b843d987c60f62222c36908890ffe22583fe82c7009c0b1477581d2295a2d6c5ad0f0117062d68774850b117c14244a587fa1292259c5c115110f661ec84b281db05ec07646f78166004c47545f78bee2d9a1e0c52f07810dbe1b7893a813f1bc404f86f68daf100c2ef454d8f22004c2a68c7e888b0acc22282d10dad1e4614683c48953111c3c840ad815a12a23d2c45f0f491e8601787a100e1133e26781fe8f4b0e3c64747a38a962fc23d0c04500922d92171c13905c51e7e12889048f3721a4128890e8f3326a4525819b145d116622c81670f31163e3e780530b1e1eea3ccc5cb037d1e560498cc48f231124205466f8ef219c4337478d927e1dfe3bf837506d624c21f5c3dd07d6300a3bbc54d0026052c3bb4789802e02fa3c2c03105991e0620185a10bbd1d8607f8760802f00bc3778c0716be005c024822f085a0552340c8b7005e17ba11fc35d047e0b64340477f926a0da44a2475991521d623bcc4b717911d8e017876287df0fbc65c46eb80e61aae02286ea8cc700c462e405f807e017a26fc40308122df224fc425093d131621286aa89470834296402b898a128c26f8663005508be1d7822e8eef07b41e243ff87fe0aea2e8c5d107e11dd62d084aa8e9b051c3a6477182be14b23b6c90b174e252a3b5c7f3174e1eea3b4c465115904b615a8b3e81230ad4096408d875a091a001c08d000602420e2c5b304b9012e05a804b03891d965af8b328ec72d7c037475989aa1a022f7c10101ad) (ReplayFast.packedGroup 6 0x1792014c9a11426281c0148a1a82f316cc13e8248826b05e409a429782f20a5a1f9c17907e509fe0bc827e891305e43d2448582f21d6223ec1790cdd08fe0bc823e88d705e434a444b82f22fe221fc1790ed104b60bc812c812305e4048426582f20992148c179052110de0bc8718884f05e4386428582f20a1204ec17901390f460bc8670851705e414543c582f214e21ddc17907890eb60bc84b2871f05e45fd41d782f2075a1c4c179147d0d860bc86c8856b05e415a431382f213aa152c17907a10a7e0bc88b2853305e45f2428f82f230fa13ec179075909ee0bc8704821f05e4087414f82f2053a13cc179115109ce0bc875e84e305e45a9426d82f20c4a083c179020d095e0bc8b56833305e424c402382f2008a0cbc19704ae06640cd89e284af1a4c54b41cb8396002a12ac7f70a2a2412127c673049e094c422425185c213da121c937126a25141b88950844b12dc3b3420f83ce02fa0f0c5bb0292053414780e70495077e63b800a809716cc02541b79876002a0a5c17902962eb20bcc17904fa06dc24a84890a4a01243b981d397ae002a0dbc61502f10606227838882f3012438a4161972a04f2024c049001504de61e800a8213077c00540e5923a245c1598918808b10dc213838f0679004e0f0800b808a004c0058832802701140098840801709cc0054045890a0fec64586bd169e0394022800b0212114c31285bb04f2188c20182570c36233c23581610482151c26141098016004c3f781370a160112079c25919590116022800a81bb0e7c6684045808a004c46f843f0896114c06e80450c46100c0c08a3d043a199a06ec045026e1f8a022c48507f6011464586bf11e20372072c6190895037606e848507f62e82022c01304e6235a009c0e50a3a112c2298013082e20ca009c00b0a3a112c22984030302004c0728045090a0fec31d87e104ae322c35f87e311e216dc13689e5053e094c2e582550211004e00980f281cb004c07280f3808a1f2a072c00b090a110c2f680450fc61edc0db863b0d6e1f9c3f0872f04da14540e987ec808b011409b800a808b14742258013090a039406c817907f6011439d8739029e03a443b825101e621e447881050d7e22dc53c844110fd011628e844b01ca05e424282250ea21d4c0a780e9008a232c13d820e844b1474225820b88a6105a0bcc3ed00261474225848510461ca4393814f01d201144188833020a22dc41c84410cc2115c1fc836706f220dc41f84ef102905d647886bf19150396121851d0896114c0ba80e5049a089441881790416100c0c089890b9e16842b4422584ae002a072c51d089603940ba8729029e090c1388299106229744b6851d0896114c1d784030b660604376862f0b6e26ac41b83c30b96089214cc51d0896114c0bc821d08060604519427182ea090c2428271106211f435d883300161fe455188390e0e20fa138c17504e214742258453080606040058833044209b451a427b849a1474225845304a6002c08482a504f6100c0c0427b999616da121c013104605d61388175090a110c24283fb14f21afc47880bf0486015c1dd427180161214009851d089609c441183fb0e76039413d87f9029e21fc2208a790d7e23c414c8b9710ed0a6624280130ff221fc22088490212094c077805d06c221f213dc01310f209c60ba848504d6002c1388833017e110c13d427184e21214616824d199d09c6560883081cb05340a580e504d20a620bac27104d205d40a6814b0533097c3a842718a3a112c06980d501ca0a620bac51d08960354098c0d30531039600984850e4e1ce431d865902ea1d3c12685b31869004e28e844b001603941388ca300250396005851d08961d44009c13101fe2e7400980e4826b0a0409a864e887f1cac21f84848a3b17a4242c51d090914ce227841689db2d3465a80930a5e196c66244858016121447d827311b9121627688d30fd61214441800b026e23743fc88ef089219fc30b8604890b20f429988fb11ba12140054533962a1faa26dc5c502f91216098848508a611542f6844b031a136c302450b84ae2eaa276c00b04ae237461687ea88e304cc2278bea8897112c28e88f48897112c4408471025e014a238c8db08961b0c440444b889623dc23888d10c7620ea238c8db0016095c61680528897002c13988da855b0ab415c440d85ee0c0c1f843f382962eca0bbc17718f90f263438af11652159459043c7878e2b7c573855515d10f1e1e3855f0ab22bb21e3c77115c10ae63ce855d0ac62c92156c55b0aca2c7214ec7910f190a6e18f834084f7015c04b41d384ae0a720c0c50b0c05031e0c087248147271445b4049818e012405186290549027e22185ed013e17f2066c443012d012606380a304f6031c05182a50c5604dc3118c77019a0ae4024829b03a6114c06a840301a604543428299018a02fc15682ff17ca317461442ab8846327214dc049018e028c09b829b03da077c2bf81dc83a724b442b892b125217b40e989268547186420540cd8572031c0518137053609a463b82a50c4601245d580cd08a6035420180d3022a0a64342842d018a02fc17f8c290b7e08344e68be4819b110c06682ab112e223444888950bda074a066c2a310a2216428a88550bda0fcc4d94049818e31dc09b8069116e09f42168437019a32dc3568671078e))))) (q (q (q (ReplayFast.packedGroup 6 0x84404cc25904ed01e6007880f094a0fec02580530886009439987fb020a16842d1825919161afc47880cd01e21f3c06c8264804b0094252800f101e1f6c39b825301dd00963fd804b00a61294007880f07f6322c35f88f1172e1fcc06a80d30e260414012828b0f9d00960258053094a003c40783fb19161afc4788b970fe602340828453058203540698403075e1c4c0668ccf00ae094c3ed873309ea0f0c2d38b7507ca132c012404b8c42003e0258053001e060440880791012145440985ed0c0d012e0078181102201e4117813300961fcc2d98713013202b414b4099801e06044088079045e04cc02587f30b66202440387a106ee0264239851f04b2116204cc079045e003c0c088110266012c3f9845f0e26296407481d70ff5003e405800f00f2202c04c8053045e04cc3e784a5075e101c404844f08be204c313882b100e0b441fe80df0fe616cc19181c70f421f6c15d823d09b5026603c8809089e003c313812510560d9c04c880680f30e5403c800f101501e61ca837f094a204c2f6831d0e261fec05881d700a6111c063818c809712943e788130bda098413582c5082a024c02584ed16ba201c16783fd0f91012e3e7881304c2103c3858808801f204400787db009611c43e780b50fe616cc3e788130e26129406d83ff04a6201c2c7812709122022025c813102214d41a385ed101e0dcc221846f02321c0418d86bb01260d2440483cb0cd20a9c09487f304d20abc29887ce801f003c3e7847100f1003e03c80b50fe6003c02540b59022204c13080fb0bda1fec11487130ed6014c09384a5101210441428806801f0d1c03c87fb02ce09642d98633080e1c4c08281cb08d60a042fb82410a9e02d4084848304ea03840078b17050a01c203cc81310220d1c2f6880f06e6110c237831b0d76202433482a70fe608e415787ce8097204c4088535068e17b4025880f0c5a0dcc221846f16421aec1d4866911620a9c3f9404b88be1fec0bd8813102214d41a385ed080e14cc09983430f9e26540e58af1159e080c33a8b79177e070c1628a2b00f2012c3f943438ff605ec40988110a6a17b423984a5039604243fd81cb089e117c08288110e26144c0c680530b6e0a14403837115c62b2450b874904050abe157880e818f144c22a831d089a2e341a1880f06ce0df440383f907821fcc06387cf055f2cac3fd40c78b6618b4073862f00a60efc1e183af055e1ccc06386d6878311bc35d8669102617b42d4865517ba18d43fd87cf04d20f02317c6330c43203c59e872b0949181e0c684a4845f113c5b088111012145422488130bda1c4c30387f30cfe1fec11787ce8c0f113c203847716c2117c07484fb98720a3a1d3c4fb0c0d08be32187f310262f7c1fa809310161a0c34782a681d316cc074862f074e08ba2c9c0ff05150f7e1ef83dd16a9150614e851f80ea1cdc00441c58bbe071429644e1828e12fc1dd44b1988a188420386c50c561fea252c0490f7510ce21986ab04e10ffe12983fe892b14342c0448f834e07f20d1c1a30cad11ee067802285b70bac1738a1081630b6c058835e80df1aac0374451916e00bc13843eb8af2078a1aec36b172109b623d826c850704bc5f542658506123c132423f88a210d430f854109620d741f5823e869b0e7c31e42418502319206fc0df069905e612081788493077c124402180360082248c8af03b911ee248863682df139c0b7446b81d21252131c0490a3d08461408ca304da098c2fb82110331112e1388114829b05342c981988827077c3664149829211aa11fc23f08950996651826487ff0dc425243ad8b7e0eb21b4c2b306d10d361a68415082613821a6c45b14dd071e2278125080e20ac23d83950bc62a4c2f3859d09ae0d340e3805307fe078a265c26d09960662326c4250cd919260e581fc825b077c5de812c8c6f1234241864888eb11d45be85388c53147419f462582a2078a087c10f04cd188e1ef8cc086d30da4586461b83de031230bc98d131e0fc230ac6150aba158c5964615963e155c590416f84b205ba2ccc5990bf100ae54d802b1609181612e852c80e70b84039402b956600ac5064191832227620d0c41f07e1028e05185b0833714240d0819b1505165e2cb82188c07265c2ad89928bd7118464443398d22109a07ec33901f9172605e813c8b8b00bc61286ee897b173c2ea869c847708ec12e43ab817604f21d1c3a3075506860d0850886e7203c1b9880a881b187c2e24315897a0c541a9840c8b8b15041898b9e81330c5c0608513013116f65e38214878f109c1a142b98eda2192156c3c7055a158415c45bb87a208ba2dbc4030e6116c602488668147094c463400b8146002a1f9c3f3001509fe13f800a8aff2f4400545698dc6002a2b3c7a90015157e332800a84cb099400545598d16002a21bc4370015109e213800a8217042c00545478d5a002a1c7c38f001511d623a800a8a7b2a5400545399942002a291c53d0015148665b800a8a3f2ed4005451b8a36002a0a8c1510015076e0ed800a839f073c00541cd839a002a0eac1d50015146628c800a8a3b148400541e383c6002a285c5230015054e0a9800a89ef147c00541dd83ba002a0e8c1d1001513ae342800a8987130c2598811089e04e420b8920898718ac259c04912a11266643800a892b0a04633424987a2) (ReplayFast.packedGroup 6 0x442c081df168e15640ec8591044a012c0e081bf03b605a408782a4809f012427885810096013c0a881db045e01c42d5802480d701244bd82930475013e2b981c080971de42048294802313c42c08259009e00442ea81df07ba2fc41c7804b084a26bc03580d0810b01244bd82930b9209aa035c4f10b02013c00885d503be0f745f8838f009610944d781cb042604640ee404b8092077c27885810b0e013c00883dd17e20f6c201840709ee14642ac804b020a039414f8115027a0e34090404b809213c42c080c70b0e0964027801107b6100c2ea85190ab201ac1c68283010a25ec14981db009616642de406b89e216042c38259009e00442048403018e101c2ea83dd17e215640ef838f074a01ac042c04903ba06940a881fb03fa0984091829280d7076c64980d1037626bc0f38cb2809f077c21b401189e2161c2c080c703be177c601801108ca03fc2ac851907b20394635808503b21234075810b0876013c059836507da044c59f404f8b0e15642c08519021605ac62181df0b02161c2ac806b08ca15440ee81af034a054446681fd056a048c02782e11362291453b8a63028229c2035c1db03ca06ec3e1843f00ce01ac1d2416b81560734352410b821604865de83268217108c07f846506aa0fc4090811481d7012400880c7179e003a072c287039609b408540118092039427885811806177c12c8587018e0f64042876702d60034008815101d607740e5897b052600bc0dd823f0476117c0c0839b02b108fe1c6834d12f205620b5c04909e216042ef80e5010a07642468c030ece0f6428c855904b2161c06381df195605ac0d581a502d207740e581e5039a25ec0118bc3047e08ec1c6834d05be056448b861712c20ba44c5423f88be113c0c08bc684770124530416b8092096406381df02d61d6c0fd876104ae0a4a0b5c25909e2077c0dd816b083e1aac34d83f10f860be41c6807082d705ac355842d047505ae28c8271047605ac1c2838d077105ae3e1816a8477012422f85c9022905ae5e38b8a810b13c42c085190ab2300c2c381df08a616b40cc829705b20b740b583e505aa13ec5e38085037602f41dc408583be00d43ad8271004602140fe40e589e2160460185df0b0e031c0ef84310856164428181d9033217e414b805105b205ac16a80e50ab20d6c1d240e580921d0c0a783ab0c91031e02485af0c3e039411d84f10bbe031c2f3423b809208ec585825c8477077c07288e70a860c4a0f8c5710211056e082825681cb187c2c580e48293012415c40e58c3e05240f880e50a3a0d22072c04903be05240f8823f081212c414e80e48293012425884030812077c2068475054213dc28c81490ae20c8c07241498092077c30f83c507ba299c189815b090a052411d42a18c3e077c2a182a0854b012448b83a904e907c60ef82a508120f7430f85af09620f0427b851d18f215c428c83c504e6121421a81f106850f0630f8bca81cb0124204840318f6187c0728b0c8753012448f80a7123109d6024891c84d701245828b0113ce0ba448b41d1886e09ac1e841718b4616840e883f3051e05c413a4395839615a21bfc0490b1a2e144bd437d839a0422127c049049d0dce024825c86e32b5c4e982e915a90a46065829086df109421c811486d70c8420e42d985b21e8a1b0c103197d014616e83f100a213521adc62b0962003a1a4c5430b090bfe17f81e2868b077c0cc43438ae21e3c1d243238efe24bc1b7893e859f030c029424b805e092a162c42d0d55066e4a5894306d6102a0bac19b02e90b0e01f83d702c90abe39f812980fa04a2153c1af0f09039e0738b3a850b16cc1a2413f850a2ca4593855715d500b6016813f0d12022a150c3130b0100ae4bd802a852f18241e88bf103310a4606b86d3006e169a145ca0502c62882142cb6915de154c2b08af084ef119c26142378b6608da135c495021109962788295097e2d1a130c5ef0229094e20382948497100c3b240fd940e03f450e8561143509065898561162108be0b4822e847323343ae8b7c845f25f40df421f96d6045210ec403083107562d085a3051e07540cc41d7817e1f0c06241c78c1e0d6a0e1c5750c3505d64f08c0f136d04ee22b840f027504c6253832b0a2e1b640014129804e022a092c79f10bd046601a81b10dae035a07ec9ff1736286a074c5ed0a2a0a82027c04f1539031e08c81290ba6173c25880e903ba069427080c70586150c2c3842503fa045405d8756818f04640748129018e0492074c5d30b9e077c07481cf039a164409881e3096e07641dd877704e60a3c0f280fc826303a42c885d30b9e077c25f81a508d21ddc139828f01fb0b7424240c7823204a42e784b10baa077c0ee8109097e06140d280350762138434e8291027a031c2c8861108d204c40fe40c788c6031c07e80c28253173c0ef84390202238c074836118de0772092c115116e109425e80e9021104662e7820d03be09742a684b703c503a62e7858d03da238a070c61515de2bc42aa8ae481bf069410640c791c607dc2c640b584fa092a058c5d312fd02b60ef85a10b4616ec03cc2dd0331012e0258a99043e2a2a025c227043a2bd2012c00f09621fcc252880f07f6012a007c00f101e12941fd80250fe6012e0ba8b96804b003c407804b00a6110c01287330b461fec082807900ae)) (q (ReplayFast.packedGroup 6 0x1ae0f0806b001e032417183a100a5083e2af800e80d707840f184af03ba1d54082806b0417083c007413d896e12e409e41e1806a08341668035089e130409ecc2304c104ce28a8224815f0e7c05940ab895a08e2032c2e90165014e0f18c7303b9009603280b2801f003c258828b004a04f42f4805304160a4a012c0ab04520092055c297001e1b7409980ff0ca21b2c0f080af01560a3c02985e910010b4e16980b286b7206c0594355880a02ca040c08101650d460f781dc83371d1c09440498092066a092c04902490096024802481470124051434d80920eaa12ac04904a9090e0248242869301244bd434380921e6a193c0490e810c8e02484968627012425042ff80921aba177c0490e650b7e0248c1c85bb01244ba42d980921e4a168c0490f150b3e02488c4827b012409e42b98092250215ac04911810a96024893a8543012444d429f8092241214ec049127d0a660248786852f01243f9429380921fea145c049101d0a260248942850f01244a442838092218213fc049123509b6024889c84d7012448342658092251212ec049129d094e0248862847f0124484423d8092252a11dc049118508be02488c8844b012442f422380922192109c0491089081e024886883f7012441741e5809223f20ebc04912310746024884c838b012448f41c1809218b20dcc0490f2d06ae02488a0832f012445141938092221a0c4c049113d0606024888882fb012445241778092209a0b5c049129905860248954829b01244a941418092248a098c049124104ae024890a824717ec591412188121c7208cc049083e119409e8114821f0c34059410d94e229b41728a6280b30c5c1b682d109ba0162085c5f319060a240e5810c820f294c05940fb98b6078a075c10903ba039625d852481bb03ec3aa40b380920374059885d07f6322c35f88f101ca2e5c48140e58092037405980e510ba0fec64586bd169e1864499878301a603542c940e580922264072804901ba02cc42e83fb127217b4645872f122e144c0e940e5809204dc48b40dd8092113c4038139082e245a059c04912690216313800080d70f54045404b800215ec0f14013829a095a008cabd05d22ada000c0c703be0044009851d086e021400084090bbe178406e800e8003004c008800100d602cc2b88a590a3a15c42a2820d03ba07bc061804a816702cc000801100261474042806b09ee0d4c2c381dd0396013c07580e5071a022c1ea895f032e175411e40e581ca0e92075c04904ba065c04540e5809205840c9808a81670004106806a812307340ee406b810a004c27b81df00020244304806b071d024602480010022004c04286050a5a13dc095846d0121021600984f70a3a077c27784e3071e021420185a105de2f6a042c0490026077c271838f0022000404285d304ba04ac6278091934608d40be808b809222f2007c049001d021600080110026138c27b80850116076c024864b1179022e62781dc810b077c08281cb04ae149c0ee40138002004c10681e28057055c0f140138092004c2968581000204240e981ed03d2078c015825d090e188a009c001002501c6024813d0445012e02485408027313c0f140118022004c2c4874503c5004e0008011002613bc204802b0cc6078a015c0490389004e5a5807500160bfc0f186630055004628c81df086e000400985790096179c20180108097012400985710af2077c21b800100960e3c2e2817704b901ae02488b907be1812025c013000215e42d68571171e0d343b1401389ee14640ef84370a3a0004009853f0a8a15b430485ad00220a9c025824b0bbd012e2d683510b2217545c7830907ca1d8c3698bc703ba044c0f781d68027077c28e858709c626fc1c784ef0002004c2e9802b98522e3a009c4ef0b822e3a008c1df08fa2e3a000c00109e2077c008853f018e004c12c857114b20e3c2d6804b035e06ac0ef81dd03de07b40e581cd005603fc0178090805701242a8802a809701ac02581ba80d714742b885450a5e052402484a9119a01ac1fd8a790d761af41e58b4f0c32102c167809317aa250a035c049061a2174024886310be0da4430400183c60004027c74306b5000600981af09e216240ef80110a7609642a280c700021c5c0a9860907a2177c20484df009e0e9429184c501a226ba027c5890212074c41a81ef010a02fa000c1090c4a00443a685a10b2214ec29f84bf029a004c0d281af09e216240ef825902f6031c2a881cb03de07340f6804f00d60e7c1658000809f03fc048400180922f3c1bf891706e2081c33c8677099a13f402780710002001401f804101162662038c165170e11fc5818a0b02622bfa027c28b1385004e008853f09e2077c5a3804f04fe004c25f825300e1004e0dc81e9002501c6008853f03be2d1c278804f04fe09942948409021216242a281df03d206fc0388399192501c605983a4809f077c008853f0a762d1c27880c70ae21de423e8a59075a0e240a685e70b2216842b8851d07c2077c02781db00e206fc649829904ce0a92038c15103e607d40c4816902ce06dc08380c300d5013e0dc804b83d20772008c4f103be160400887790096074435a404b8022077c2788b4707c609fc27885810b0e00440ef8b47009608942ac804f016607040a88070816702f414c8115054a072c326407189e2) (q (ReplayFast.packedGroup 6 0x31c13e808b04b216cc042802301ae05b40a28c4d05dd05060458085038a04b40eb80a704e9031e06381e481e7022c06380f303c902160f584b102820914114808504fd08a609c86fb046a075a042c085010e049c13a41eb810a092a0bac44f02720332096c0c704b6079208bc17503d5031e0528117018e06040e88141025a18ec0e2412d810a045e08b80a50301045e08b81c503a20fec64586bf11e22e5c0e84117822e021c114844f09620d241228139019a1bec11a814104fe1f5c0eb4081825a0202130c157041a2f6a12dc12f04b2059c03681be806700cc0f840cd86aa0332034c0690959093e04d83608497091413f80870272113c258840708ee0bfc11a80690db6075a122c139043b113c203821d08ed090e057810e83d705540f5416b805e0184011413185a60d8a066c06908ed00de01b81fa81930ebc04740a382aa09ca043c0a5019a12cc22185b10d6e1af45a780870c3205aa04ec2d306bd021e06684b3088616c435b86bf11e20fec0438b970fed021e16c80a302620a3422983af0b5e118c26985b9020a023404e8086801f032400741c38386003a0d1c1a3001d02be057800e80db01b4007406380c6003a11cc399001d08d61cb800e84630e04007421d8716003a05dc0bb001d02e605c800e817b02f4007406780ce003a09cc139001d0186030800e81430284007409b8136003a05bc0b7001d0296052800e843310b4219405f89ae017a0c3c1870585083e22a836a840316cc10e402188820d7200fc01f004107ee17082ca83e30b8416340b3862202ca0f5c3090165078618580b283a70bf405941c7857e02ca0e1c3930165068e1c380b283430bdc059419985ea02ca0cbc2f30165064627980b280db01b4059417989d202ca0bac4e50165059618280b282c30c0c059406380c602ca0aec4010165056616b80b282ab0b54059413d881202ca066c4b1014709dc0cb81df038212cc22181610bda16c431d86b7019a1fdc09886bd0e5e015c2d98b4f0a2618640b58403199e093405185e302e2042207bc0f713e904be27a80b2825b0e6c05940c38186003a08cc7f505ca0bac4e540fb958e2b0c17389ce816b0c3405980fb023202d44eb411985ca0bac4ea40fb861a02cc56f80fb13b103fe03282db133d03ee1738ada81ef2c6c1748b0c81db2c9c4fd82e916250196507899d142a0c3403240e7870602ca065c1cf03b903160f881fc814b04bc05280c500d603fc097811508a600bc05c812c817f1dbc4d840ad82ea068c2848191137501e6082826680df27dc1738b0e80bf0b6c172899a8007000c0b2405582d209e402a83ed00be139c3f2405f833209cc2d089ae80ab118c05680550d2201e2020c9a5144a0ba4514403f808200fc4d2405b86fa0a3a008c0111391001e0a38455006a112a001c511000500160a382b708aa0cf42178429067e12ec18f81c104f2023c35c81db00de00d40bd805b0166017c1218007180a02d400285db0b9a096c19c4005816617fc0ac81c7000a2c645638ab904022852002c7f512020ba427f83d30ab62ad40028536816b2b641748ade811f100c0d6828e80df00d40a380cf0a4e008c20181ac80bf051c2e5827b1852149c2cd4027804e000c322863f00be2aa40478abe80bf061c02f406981660e740074045861e02ca00bc3910165003630681c08017005c006802f008a077c03484210496002c0e084630b5e1aac21986eb08a2055403a80cb05f61792005c00b0ad2072c045400b80de01a42b48017001a002c0e180b5171e13bc1cf80c50b06079c07640b5801a092c037806903be114c0a7804300c60aec07d4075841a078c25b805280df0034022801700d200bc3b18421049601d422982c100de105c16685970b7e08c2034c00f002e00342f881e30ef2077c2b4850707a21084125806908a6053c162811480d3005c00685f103c61de42b4850703be00045c780690a49020e062800e802f0034017804503be15a41b984210b66092c00b806f00c602fc0a58083019e079c0f580b480df01bc2168118817f108401781df018a018c17c8307029e0a440d08260815302a4007400d801a083c0e5880c801b01ac29e80e7001a01ac0ef856906e6020c0f385b3016a00d405f40e7801a03442438235017f136c045407783d60772006c20f00d601140ef800d0ad2020c03b81e3006a08340ae811b051e0984212852d03de01c203bc569001a062c03b80d501ce22dc082820b017d039e0c5849303b208c40e5821880ef15a4283806b0106003402281df02360a3c1388261116e109429281ef0ef201c630e81c0801b01dc03581df0ad2020c006828f00e2093c01a820d02ba149c2d98244801b00340268179049d01c62b48077008a093c07380f7039601c207bc1e300d603241f5857b03ce0a1203bc06b001e032407b806b0ad201dc62781e703c6141c3ee8c9f017d01de022800f03be046c0a780c906ce04f40c58175059e07ec11d859f0f0201da09ec06b001e032402282ab03c600d410682cd02ae120429083a281ef04f40f380010af615f407b81d3011504f608481dd0af615e4251411b97da003a07ac1df01ea003a05fc11b011501ae05f800e808b1d540f081e300d6113c0ef802f04e2010c11c8045051604f40294045866e0114171807485171b9c1d080748473031423b840500e9) (ReplayFast.packedGroup 6 0x3c034804d08aa0cf418e8429085e04440488b58803313240d98250802f009419f4005800a006400b8023809a0ada00cc51d0b09005e02d8005010e0384285804b002a076c00b897d01ad005e01a81df051e12442938c0508aa0cf418e842f0d7200140438023002e077c1e884e704f604bc4d780190ba10016007813908aa020c08481dd0a3a005419e8035063a020406180050921020608481dd016e01de01a848f0939006e35581ad0185003e0ef800b001e006c2284073836e007a034c2390c521474012405b88aa146c14d40178b0e005a02ac5770001013600a804b81060772021c20b03b900e619a845303e1009e00a856703c612e402980150095009600a81e2802f0f240434015807200540ab8639002d008e4c889850aba265a00bc027002e005429581470072130408f88cd0592055c1d8802301a600ac02180f5004a053a021c6f7069a010c03b402b9812124c0fe81ff02d2059c138821704c62e92011c027002e005429581470072130446680d30592055c015804d0046026c057805180da030a026c1690086031437b834c8057053c012811a804f009c00b80390982047c00a83b1005600542608039023e0b243138080808705640128169008500ae22f81111749009e00a88cd098200e4164845f02ba047c0ab81471872053c0558479004a0ed4035804d011d005e2608039002a0b244668017027201a200bc1090072005446680d30196055c0848017028e00e42608015119a034c16480c3032e02bc0e781cd0396008c3ba8169042a0fbc02a81c10bc2009a00bc015119a130401c82c902ae051c012805a802b00540ab801700c2046a00dc061001d005e00a8017098200e408f8157022204e403080d702ae018401c8b5f077e0f0c26083b1066e0cbc05d83e900c2042400d843b0a1e00ac246807300a2003436b4073828e09ea015c14704e60704013401b87ce0fbc21d81a9034a143c1244017802a02840ab801500c208e40614015807213040a3801703f60a3c00d801503b6093a013c6d7036212aa00dc1470072130400b81fb051e0cdc1be4017838600e40e38c05002e0ca40ab801b03b6146c015807307b6117c23183e508c20704059896b130a25a40d480f9004d01ce01c84c1023e051c00381c7180a09c400b801b0a3600ac061833303b6149c1d8833b027202140398089015901ce043807303ee0f22042c15700720ec40a3817903320c042ca84268057071c0ab84c10762051c0d9816103420a9c1e8829505be0fc200dc0390982051c0e38c0502ae0ec41a58429063e006c0d083d102c20fc200dc12f0035005e0e38527098200e408f8157028e147400b819102121624042834b0056127c286842907a2166c09085cf03d20c540df402b80560d0418f834481af028406140cb8142052a058c0b1021d031e0ad801e8163046407d40ad838204f4305408f83be0ebc147808f004a171c0df402b891a120c01585a507860cfa015c33f015a123401581df091609ea056c1e3005605442458483024209240d7801b821202140f780c2802b0cfc00a801b06420bb4209402b80560cfa051c15502f20112048c137003d020e0e5801e80ef026c0114063827e160404340438166043c0dd815d119900ce005896f06de0aac0ef800f010600bc021806d08a209c41378033021a06cc0da8a3d0442297201dca6d007628dc113822114d6173c52a403b8016018c01d8a4700ee2804041800f00fa07dc0fa81b3035e297c5218a6514aa08ac579407794d22924005803b148e2804007807d036606bc60b8a6514aa2de433a819e807700ec041800f001607bc048403b946e28040318a490106003c03b800b06a2079c52f80a314d2290c32e865f098e00ec33b8a8f040a29542ad8c8c8147063c5328221036a2952048c1db03660212045c44f06aa11da042c2ad0b06021a039c25f003f01cc09c81c5003e2cf435e8b4f0c320742023c2d30346078200fc27503be007c0bd840304c2011c048808506e6136c0b9828e810b077c00f817b0806098402380cb08a6078c32983d1012201cc1d7895b0c9602b42bb85cb010e30a4042808f03a6030a044c0a30381021600f81d100ba04e417881c480e7007c031c17b0015011e00f817b0016100c229802f00ae077c00f817b04c2074409c80bd038a07740f185070ca60f440428c29008e01cc0b285e5049a110c0774047803e05ec201826108a600bc05e81e303ba141c32981df07a202146148139038a0ebc03180470d560b244b8897f0a721764043837b132102160ef83d108060ebc0bd85a107860d1408b8073008e1aac0588970803f02940e8808b025a0ff404281c503be031c2d98259003e015c03080d7011216840a280f3034e038c123826901b203c432c818081e707740b781d481af022c00f806703be031c12c85b3177a035c13e80cf11c90226045801f00c2031c0ef8201051e06cc048401f8116031c12c85b303be02140798153003e05045de83af01320224190816d040212ac27881c105ba09cc107416d8b420f0c1e340898116031c04c80f302a2007c00a81df028207445de8403075e30e40818153010a071409680a505921b442d081450302075c667837504360d140ea8325021202245d180bb130d050622984550281007e04580f302a2031c12c85b302da059c00f416d83be)))) (q (q (ReplayFast.packedGroup 6 0x27c01a8283015611140938252806b17b4258802d0892027c0c6803504b200f4135867f04d900f62f6812d024e08fa01ac09f00620a2411d80ab00b100c60138c28805b023c011807300ee17b406d812d00ca09640a180788037012c00d8017005a1c6c25d81db01ae0a9c50d8acd165227e403e82ae805b006c00a80050976076c07280d7054e13e4016803113b6282415e846d034a2aba018c0b1143e2b3c4fe807d025219045bc81c8805b1a8c05887fe8037006c28983bd03c5006e00b801b005a2cba00dc01b005b0214038809b095e141c28181df018e03e4119849a8037089c1de8aa4802f17542e180170b9e174c25b80d7003612dc03881d906a6077c22980d5015a040c0888219019201aa00dc13f1309005e0f183cd030a12fc2e785d30b861754067820d01be005c05a8031021e00fc026806e802f013c084803500c6005c1ab83590bd601140208c05003603b41db80fd028e01ec01640178a1a04640518777002d00e6062807103b1007603d801d02c500ae00c80c314322b94015804b13ea076c565807d0252191432084cd16f2061c60b8abb03ea2c82018c0f7021d00ae00c80c3021207bc0154019806200e400c81e3030a048a01cc0310032020c0ee84bb054d00c602b80a5017202f40ef800b02f601b4033806104e21d5408a843d0072114c018803d14c601fc1598073012e008a03fc253012e062201ec23d00be0acc060808315ba289418c807f158900c60998135012e032a00ccae5143200c40f1802b163e00540508b0d16360aa425a8018806300c451380b7007500c657c803104422a7a018ca1915ca00540ed8031161a306c323867b040605ec248401d807a0072043c44f027202ba040c4b90102035c0834001810e000200cc019000100ae070800080070004001802a82330004001811880eb0004001807480a7000400180528267000c099800081d7000c075800080b30164000414997c20002072c001000603920a3c241000104960018124828b000c15140e981d200020a1c3ff000105063838000827f180c00040fb8002000c07d40ef8002000c07741378306000209ac003064e0002065c00301960002096c4110001031600080030189049e09380008167000400180b282430c6c00040ad8002000c056411f80062bda04dc00301360002085c17f00010216000800301090206040800080e3000c038800081ff2ea400040d78002000c6094095812a0002067c0030bc102c62ad8000815714d400040a18ac2000204fc5150001023e00182b880f3000c15a407780060a92039c00305410196001829e80bf000c14e405580060a62026c563000101261b6800080870ddc000403f8aca0002017c3790001005e00b800080530dec000402380060892006c00d0001007e2b580008027001c06b4001809600140018001006a14ac1b7801f019e023a008c5ed0e5d002607880570185000609c8023005e003c0ef8083005204240ee85130156010c008801500a2004c086807304d2000402a8c29007e02c406180090152000c0a4804900ee027c2ee8206805300a408585b50141008e0118001005e01340418079021200fc05a80b10012082433a8b790286017c07f40098012066c03240778006167c024402f800202dc002802f010601dc0ee408788be118c00640198aa2006202ac055010d00ae2a8802a8233154460f40798486021a00fc079003d01d62a8807480a7154402940eb8aa203aa009c013003d045e0b8801e80030004043410b803e042c04340e58aa20392086c211003d0416265801e81f715442db40f98c02007a046c08d003d03d624c801e81e70fd400f40ef8aa20952071c135003d03661f9801e81af15fc00f40d18bee007a065c551064503162a8873081771bfc00f40b38aa213aa057c417003d02b62a88ba481570e3c04340a1837a007a04dc5510fb9023e46a801e811332a400f40858aa22c5a040c5510a0901c62a8849280d32fcc00f405b84ae007a028c5f5003d010e28c8086807f15ec043402f8ade021a014c543010d008e2718086802f15442a7401189ee021a007c105003d00362a881c0800f0a0400f40038006002c0ef800f0006002c00b811b000e010c0dd40038096000c002c0830211000e00280bb046208e4289851b031602442678005047208d405e81c1001a009c05280bb002e021c11881c306ce0ca400f8395050205ec00183f917fe2cac35f88f103262e5c5ee88288007007c140814d025616a4001853504c9000e3ff83a703e613640088029007e000a00dcadd13b60ba4575400d8096001413480bb001a020c0fc400d84d2006c08484bb0019006e0028027002e08e411a81db03d2018c2628070801b00142a3826908aa077c05d8239046208d408484cf03fe0cc423183bb0d5200341d98c00802f006c02580170366046c003401b8096005c0d48547000a08c411c80bb003e04dc0e580f903f9005e627804a801f01842284005800a003c01a802f06a2030a007c455009a0cf418e8429085e1ae4011800500d2005c285850103be003c02d80f904f204dc00d83bb0eee11740fb81dd01a2014410687348037077c2e585d70e6a006c23d405b821e01b4012c395003d003e02686b900e6003c00280690272005c28581ed03ee077406182a7003200942a481c10a5a057c1064025800a) (ReplayFast.packedGroup 5 0xf2c1fd831702320d3c0498008800f015c001813d008a135c097801f033a08ba001c001002a000c04f8449000e084c008867f02ed004600a80f308e20042003c007010603d4009806900a2087a00ac139014a000c00a800f044605dc09d802304250056000802f044500460008003044604841414003800217fc0198003008600bc05281ab00920994007836701520274098854b002a004438184d113e6106c207852f023a1bc409e800d013e17f42ce801b0cfe04aa00dc5b30036178a00ac42f05a6118409e8269062602ec2d9810d046e00341fb835a80230004001802f006601241328367008602a4098852f128d000e000801507f62fdc001863b001e008c07780108007005401985ff001a00640528003006200b200ac001000600cc09e85ff001a006404f803504ca068c0238081163d000e01980a5002a000c0c4823d0c7600ec11f4003805200cc052840308a60ebc2ff800d01aa034c0ef8083004a00ac002834d0ca6000a00ac5ff006600e400082b3014a00cc01485ff002a0d340138119068e003451289eb003a284a00ac00105660edc01985ff002a00345864015802a00dc25c81e2806704e40144017808a184c00b8630805b00d41364029814a00a40ba8029005a00ca01dc00f004500ce000803304da04840d540338bfe003401983670076006401a403b84ca18ec007802304d500d600085ed0892027c09e831701d204dc26b86970de20cb42fe82b10b3a184c02240338bfe00340194029800200b40218029023200ea014c029005a00041fe84490bda00d406d803d007e0a24168811b029d00fe000845b062e0254085869f079e0374358403d800217b404f818c8053000402185ff03be00a401cc00d003100d6000826d024202ac0d586a7024e0622018c001027a068c023808101fd00b62ff8031005a00340d180328063118410e8001008617fc006801900760dbc1558a03004e298c05f832b14ea021403884af001e022406c805b04de149c029402d81ce022a011c083000e034407540018002008c0928087014a01cc667805e8003008c0438000805304e43aa800b020604040b54001805a0ff4052807301b6017c22186b70d7e23c4000805701e1000601680010232118402f84430d6e1af45a78055003605140138453015e100c6148111007201d408b81088003017c22186b70d7e23c435e8b4f005a00a402a85b30062015c02e8079001e05141d78453080602cc04680c3005602640a98001020a0322018c0a507fa08b4039402d84b6009200dc01b005a0244006402d802e113c25880a50272091437d80cd005a00d414380310292097201ac4b1005a)) (q (ReplayFast.packedGroup 2 0x25c02b8007000a04f40d18081008d0026000800508ce00bc00180af001a114c00c811f04ba029c09e8017025e002a003c00100060a1c052817d03720014289802f0882003c0a082070d7a1b0404b819501b61a64370824d00420ac404181dd0976002400383ed01c60d0a004c00108ce050435f88f10d76) (q (ReplayFast.packedGroup 1 0x1d540a640058002000c0488139029900060488001000a003c00180090226001c0a084610d7a2d3c00587df01f60972005c001000602940be8441040e) (ReplayFast.packedGroup 0 0x122000400780050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18970 : (runProg 6 (evenMask 217) (s18970,get4 s18970 0) p18970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h30 h62 h64 h70 h74 h76 h78 h87 h88 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s18970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4854 u8 8) u29 29),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z6926 u16 16) u70 70),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u107 Z2270 107),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z231 65),(R Z5216 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1609 87),(R Z7410 u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2505 49),Z3578⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5659 u29 29),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1877,(R Z7802 u64 64),Z1877,Z1877⟩,(R u113 Z2708 113),Z3884⟩,⟨⟨Z992,(R Z6456 u88 88),Z992,Z992⟩,Z2079,(R Z2888 u88 88),(R Z4552 u29 29)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4897 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 (R u26 Z1318 26) 30),Z7087,(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,(R u109 Z2314 109),(R u124 Z3296 124)⟩,⟨⟨(R u87 Z332 87),(R Z5272 u32 32),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z7482 u64 64),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,(R u49 Z2525 49),Z3683⟩,⟨⟨Z756,(R (R Z5713 u29 29) u32 32),Z756,Z756⟩,⟨(R u109 Z1925 109),(R Z7841 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2776,(R Z4032 u8 8)⟩,⟨⟨Z1008,(R (R Z6730 u64 64) u70 70),Z1008,Z1008⟩,Z2095,(R u124 Z2975 124),Z4624⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4965 u22 22) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1407,(R Z7310 u16 16),Z1407,Z1407⟩,(R u45 Z2331 45),Z3372⟩,⟨⟨(R Z401 u70 70),(R Z5374 u32 32),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1771,Z7612,Z1771,Z1771⟩,(R u113 Z2558 113),Z3761⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5767 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1993 u70 70),Z2821,Z4220⟩,⟨⟨(R Z1041 u88 88),Z6796,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u74 Z2200 74),(R u124 Z3080 124),(R (R Z4744 u8 8) u76 76)⟩⟩,⟨⟨⟨Z173,(R (R Z5014 u32 32) u76 76),Z173,Z173⟩,⟨(R Z1514 u94 94),(R (R Z7376 u16 16) u64 64),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3491⟩,⟨⟨(R u107 Z551 107),(R (R Z5464 u22 22) u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1837,(R Z7674 u88 88),Z1837,Z1837⟩,Z2651,Z3829⟩,⟨⟨(R Z957 u23 23),Z6000,(R Z957 u23 23),(R Z957 u23 23)⟩,Z2046,Z2853,(R Z4344 u22 22)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z6843,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,(R u107 Z2230 107),(R u124 Z3100 124),(R (R Z4801 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4860 u8 8) u32 32),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R (R Z1225 u8 8) u22 22) u23 23) u32 32),(R (R (R Z6981 u64 64) u70 70) u88 88),(R (R (R (R Z1225 u8 8) u22 22) u23 23) u32 32),(R (R (R (R Z1225 u8 8) u22 22) u23 23) u32 32)⟩,(R u124 (R u107 Z2276 107) 124),Z3237⟩,⟨⟨(R Z244 u70 70),(R (R Z5258 u29 29) u32 32),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1613 87),Z7434,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2509 113),Z3635⟩,⟨⟨(R u109 Z659 109),(R Z5666 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1884,(R Z7814 u64 64),Z1884,Z1884⟩,(R u113 Z2718 113),(R (R Z3976 u8 8) u76 76)⟩,⟨⟨Z996,(R Z6532 u64 64),Z996,Z996⟩,Z2083,(R Z2892 u88 88),(R Z4560 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4936 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1360,(R Z7166 u64 64),Z1360,Z1360⟩,(R u109 Z2319 109),(R u124 Z3308 124)⟩,⟨⟨(R u87 Z336 87),(R Z5315 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7500 u64 64),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2529 49),Z3708⟩,⟨⟨Z774,(R Z5738 u29 29),Z774,Z774⟩,⟨Z1943,(R Z7847 u64 64),Z1943,Z1943⟩,(R Z2784 u126 126),(R (R Z4064 u22 22) u76 76)⟩,⟨⟨Z1019,(R (R Z6767 u16 16) u88 88),Z1019,Z1019⟩,Z2100,(R u43 Z3018 43),Z4652⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4996 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1411,(R (R Z7337 u16 16) u88 88),Z1411,Z1411⟩,(R u62 (R u45 Z2337 45) 62),Z3380⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z5381 u32 32),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1780,Z7620,Z1780,Z1780⟩,(R u113 Z2602 113),Z3765⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5773 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2009,(R u87 Z2831 87),Z4240⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z6805 u64 64),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R u43 Z2213 43),(R u124 Z3087 124),(R (R Z4750 u8 8) u76 76)⟩⟩,⟨⟨⟨Z180,(R (R Z5020 u32 32) u76 76),Z180,Z180⟩,⟨Z1572,(R Z7385 u16 16),Z1572,Z1572⟩,(R Z2456 u64 64),Z3501⟩,⟨⟨(R u107 Z558 107),(R (R Z5468 u22 22) u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1853,(R Z7679 u88 88),Z1853,Z1853⟩,Z2664,Z3855⟩,⟨⟨(R u87 Z968 87),(R Z6028 u64 64),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2050,(R Z2864 u64 64),(R Z4472 u29 29)⟩,⟨⟨(R u87 Z1187 87),Z6863,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2237 107),(R u124 Z3104 124),(R (R Z4807 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4864 u8 8) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1293,(R Z7017 u70 70),Z1293,Z1293⟩,(R u45 Z2306 45),Z3252⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(R Z5262 u29 29),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1618 87),Z7448,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2514 113),Z3654⟩,⟨⟨(R u78 (R u74 Z698 74) 78),Z5681,(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1888,(R Z7826 u64 64),Z1888,Z1888⟩,(R u113 Z2726 113),(R (R Z4008 u8 8) u29 29)⟩,⟨⟨Z1000,(R Z6672 u64 64),Z1000,Z1000⟩,Z2087,(R u113 Z2924 113),(R Z4572 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4954 u22 22) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1383,(R Z7296 u16 16),Z1383,Z1383⟩,(R u109 Z2323 109),Z3320⟩,⟨⟨(R u87 Z345 87),(R Z5320 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1731,Z7526,Z1731,Z1731⟩,(R u113 Z2550 113),Z3719⟩,⟨⟨(R u78 Z806 78),(R Z5754 u32 32),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1972,(R Z7852 u64 64),Z1972,Z1972⟩,Z2790,(R (R Z4084 u32 32) u76 76)⟩,⟨⟨Z1030,(R (R Z6778 u16 16) u64 64),Z1030,Z1030⟩,(R u109 (R u107 Z2139 107) 109),(R u124 (R u107 Z3033 107) 124),Z4708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5004 u29 29) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1416 26),(R (R Z7352 u16 16) u64 64),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u109 Z2360 109),Z3434⟩,⟨⟨(R u65 Z446 65),(R Z5448 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u43 Z1789 43),(R Z7647 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3774⟩,⟨⟨Z921,(R Z5779 u32 32),Z921,Z921⟩,Z2020,Z2840,(R (R Z4326 u22 22) u29 29)⟩,⟨⟨Z1076,(R Z6819 u88 88),Z1076,Z1076⟩,(R u43 Z2222 43),(R u124 Z3092 124),(R Z4778 u8 8)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5053 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1601,(R (R Z7391 u16 16) u64 64),Z1601,Z1601⟩,(R (R Z2460 u16 16) u64 64),Z3521⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z5484 u22 22),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1862,(R (R Z7686 u64 64) u88 88),Z1862,Z1862⟩,(R u124 Z2672 124),Z3873⟩,⟨⟨Z972,Z6296,Z972,Z972⟩,Z2055,Z2869,Z4496⟩,⟨⟨(R u87 Z1191 87),Z6871,(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2241 107),(R u109 Z3145 109),(R (R Z4838 u8 8) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4889 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1305 u90 90),(R (R Z7026 u64 64) u70 70),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u45 Z2310 45),Z3261⟩,⟨⟨Z328,(R Z5268 u32 32),Z328,Z328⟩,⟨Z1670,Z7466,Z1670,Z1670⟩,(R u113 Z2521 113),Z3672⟩,⟨⟨Z738,(R (R Z5709 u29 29) u32 32),Z738,Z738⟩,⟨(R u45 Z1898 45),Z7834,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2764,(R Z4020 u8 8)⟩,⟨⟨Z1004,(R Z6713 u70 70),Z1004,Z1004⟩,Z2091,(R u113 Z2937 113),(R Z4588 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4958 u22 22) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,(R Z7302 u16 16),Z1390,Z1390⟩,(R u109 Z2327 109),Z3337⟩,⟨⟨Z386,(R Z5326 u22 22),Z386,Z386⟩,⟨Z1749,Z7552,Z1749,Z1749⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨(R u78 Z818 78),(R Z5760 u32 32),(R u78 Z818 78),(R u78 Z818 78)⟩,Z1983,Z2815,(R Z4194 u22 22)⟩,⟨⟨(R Z1037 u88 88),Z6787,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2176,(R u107 Z3042 107),(R (R (R Z4740 u8 8) u29 29) u76 76)⟩⟩,⟨⟨⟨Z150,(R (R Z5008 u29 29) u76 76),Z150,Z150⟩,⟨(R u124 Z1448 124),(R Z7358 u16 16),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u45 (R u43 Z2393 43) 45),Z3465⟩,⟨⟨Z512,(R (R (R Z5454 u22 22) u29 29) u32 32),Z512,Z512⟩,⟨(R u107 Z1827 107),(R Z7667 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2634,Z3816⟩,⟨⟨(R Z931 u90 90),Z5827,(R Z931 u90 90),(R Z931 u90 90)⟩,Z2032,Z2846,(R (R Z4331 u22 22) u32 32)⟩,⟨⟨(R u87 Z1083 87),(R Z6824 u88 88),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2226 107),(R u124 Z3096 124),(R (R Z4788 u8 8) u29 29)⟩⟩,⟨⟨⟨Z194,(R (R Z5211 u22 22) u29 29),Z194,Z194⟩,⟨Z1605,(R (R Z7397 u16 16) u64 64),Z1605,Z1605⟩,Z2484,Z3547⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R Z5499 u22 22),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1870,(R Z7758 u64 64),Z1870,Z1870⟩,Z2681,Z3880⟩,⟨⟨Z986,(R Z6348 u64 64),Z986,Z986⟩,Z2063,Z2878,(R Z4528 u29 29)⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R Z6877 u64 64),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u43 Z2247 43),(R Z3153 u126 126),(R Z4848 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4855 u8 8) u29 29),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R (R Z1222 u8 8) u22 22) u23 23) u32 32),(R (R (R Z6931 u16 16) u64 64) u70 70),(R (R (R (R Z1222 u8 8) u22 22) u23 23) u32 32),(R (R (R (R Z1222 u8 8) u22 22) u23 23) u32 32)⟩,(R u124 (R u107 Z2271 107) 124),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z5217 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1610,(R Z7424 u88 88),Z1610,Z1610⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5663 u32 32),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1878,Z7808,Z1878,Z1878⟩,(R u113 Z2712 113),Z3885⟩,⟨⟨Z993,(R Z6476 u88 88),Z993,Z993⟩,Z2080,(R Z2889 u88 88),(R Z4554 u32 32)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4922 u22 22) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 (R u26 Z1320 26) 30),Z7149,(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,(R u109 Z2315 109),(R u124 Z3297 124)⟩,⟨⟨Z333,(R Z5273 u32 32),Z333,Z333⟩,⟨(R Z1676 u88 88),Z7484,(R Z1676 u88 88),(R Z1676 u88 88)⟩,(R u49 Z2526 49),Z3684⟩,⟨⟨Z758,(R (R Z5716 u29 29) u32 32),Z758,Z758⟩,⟨(R u109 Z1931 109),(R Z7842 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2779,(R Z4036 u8 8)⟩,⟨⟨Z1009,Z6742,Z1009,Z1009⟩,Z2096,(R u124 Z2986 124),Z4632⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4991 u29 29) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1408,(R Z7314 u16 16),Z1408,Z1408⟩,(R u62 (R u45 Z2332 45) 62),Z3373⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z5376 u32 32),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1774,Z7613,Z1774,Z1774⟩,(R u49 Z2576 49),Z3762⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5768 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1994 u70 70),(R u87 Z2822 87),Z4224⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z6798,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u74 Z2201 74),(R u124 Z3082 124),(R (R Z4745 u8 8) u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z5015 u32 32) u76 76),Z174,Z174⟩,⟨(R Z1515 u94 94),(R (R Z7382 u16 16) u64 64),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3496⟩,⟨⟨(R u107 Z554 107),(R (R Z5465 u22 22) u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1841,(R Z7675 u88 88),Z1841,Z1841⟩,(R u124 Z2659 124),Z3830⟩,⟨⟨(R Z958 u23 23),Z6006,(R Z958 u23 23),(R Z958 u23 23)⟩,Z2047,Z2856,(R Z4352 u22 22)⟩,⟨⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z6847 u64 64),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,(R u107 Z2233 107),(R u124 Z3101 124),(R (R (R Z4802 u8 8) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4861 u8 8) u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1254,(R Z7011 u70 70),Z1254,Z1254⟩,(R u45 Z2299 45),Z3238⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z5259 u29 29),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1615 87),Z7436,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2511 113),Z3641⟩,⟨⟨(R u109 Z660 109),(R Z5667 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1885,Z7820,Z1885,Z1885⟩,(R u113 Z2719 113),(R Z3984 u8 8)⟩,⟨⟨Z997,Z6604,Z997,Z997⟩,Z2084,Z2893,(R Z4562 u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4937 u22 22) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1365,(R Z7171 u64 64),Z1365,Z1365⟩,(R u109 Z2320 109),(R u124 Z3309 124)⟩,⟨⟨(R u87 Z340 87),(R (R Z5316 u22 22) u29 29),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7502 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2531 49),Z3712⟩,⟨⟨Z775,(R Z5743 u29 29),Z775,Z775⟩,⟨Z1962,(R Z7848 u64 64),Z1962,Z1962⟩,(R Z2785 u126 126),(R Z4074 u76 76)⟩,⟨⟨Z1023,(R Z6769 u16 16),Z1023,Z1023⟩,Z2101,(R Z3021 u60 60),Z4656⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4998 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1412,(R (R Z7338 u16 16) u88 88),Z1412,Z1412⟩,(R u109 Z2356 109),Z3382⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5443 u22 22) u29 29),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1781,(R Z7622 u64 64),Z1781,Z1781⟩,(R u113 Z2605 113),Z3769⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5774 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2015,(R u87 Z2832 87),Z4252⟩,⟨⟨(R u87 Z1070 87),Z6811,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u43 Z2214 43),(R u124 Z3089 124),(R (R Z4769 u8 8) u22 22)⟩⟩,⟨⟨⟨Z183,(R Z5030 u76 76),Z183,Z183⟩,⟨Z1591,(R Z7386 u16 16),Z1591,Z1591⟩,(R Z2457 u16 16),Z3506⟩,⟨⟨(R Z559 u76 76),(R (R Z5469 u22 22) u32 32),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1856,(R (R Z7681 u64 64) u88 88),Z1856,Z1856⟩,(R u124 Z2665 124),Z3861⟩,⟨⟨(R u87 Z969 87),(R (R Z6100 u64 64) u70 70),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2051,(R Z2866 u64 64),(R Z4476 u32 32)⟩,⟨⟨(R u87 Z1188 87),(R Z6868 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2238 107),Z3105,(R (R Z4808 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4867 u8 8) u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1299,(R (R Z7021 u64 64) u70 70),Z1299,Z1299⟩,(R u45 Z2307 45),Z3255⟩,⟨⟨Z300,(R Z5263 u29 29),Z300,Z300⟩,⟨Z1621,Z7449,Z1621,Z1621⟩,(R u113 Z2515 113),Z3656⟩,⟨⟨(R u78 (R u74 Z710 74) 78),Z5694,(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨Z1889,(R Z7829 u64 64),Z1889,Z1889⟩,Z2734,(R (R Z4010 u8 8) u32 32)⟩,⟨⟨Z1001,(R Z6688 u64 64),Z1001,Z1001⟩,Z2088,(R u113 Z2928 113),(R Z4574 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4955 u22 22) u29 29) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1387,(R Z7297 u16 16),Z1387,Z1387⟩,(R u109 Z2324 109),Z3322⟩,⟨⟨(R u87 Z346 87),(R Z5321 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1742,(R Z7545 u64 64),Z1742,Z1742⟩,(R u113 Z2551 113),Z3722⟩,⟨⟨(R u78 Z807 78),(R Z5755 u32 32),(R u78 Z807 78),(R u78 Z807 78)⟩,Z1975,Z2793,(R Z4092 u76 76)⟩,⟨⟨Z1031,Z6779,Z1031,Z1031⟩,(R u109 (R u107 Z2140 107) 109),(R u124 (R u107 Z3035 107) 124),Z4720⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5005 u29 29) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1427 26),(R Z7355 u16 16),(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u109 (R u78 Z2362 78) 109),Z3436⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(R Z5449 u22 22),(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨(R u107 Z1815 107),(R (R Z7651 u64 64) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),Z3793⟩,⟨⟨Z922,(R Z5782 u32 32),Z922,Z922⟩,Z2021,Z2841,(R (R Z4328 u22 22) u29 29)⟩,⟨⟨Z1077,(R Z6821 u88 88),Z1077,Z1077⟩,(R u43 Z2223 43),(R u124 Z3093 124),(R Z4779 u8 8)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5193 u22 22),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1602,(R Z7392 u16 16),Z1602,Z1602⟩,Z2481,Z3525⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z5493 u22 22),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1864,Z7695,Z1864,Z1864⟩,Z2673,Z3874⟩,⟨⟨(R u87 Z979 87),(R Z6304 u88 88),(R u87 Z979 87),(R u87 Z979 87)⟩,Z2057,Z2872,(R (R Z4516 u29 29) u32 32)⟩,⟨⟨(R u87 Z1192 87),Z6872,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u43 Z2243 43),(R u109 Z3147 109),(R (R Z4839 u8 8) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4890 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 (R u26 Z1308 26) 30),(R (R Z7030 u64 64) u70 70),(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,(R u45 Z2311 45),Z3262⟩,⟨⟨(R u87 Z329 87),(R Z5269 u32 32),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z7467 u64 64),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,Z2522,Z3675⟩,⟨⟨(R Z746 u16 16),(R (R Z5710 u29 29) u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u45 Z1904 45),(R Z7836 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2770,(R Z4026 u8 8)⟩,⟨⟨Z1005,(R Z6724 u70 70),Z1005,Z1005⟩,Z2092,Z2942,Z4592⟩⟩,⟨⟨⟨Z88,(R (R Z4960 u22 22) u76 76),Z88,Z88⟩,⟨Z1391,(R Z7305 u16 16),Z1391,Z1391⟩,(R u109 Z2328 109),Z3339⟩,⟨⟨Z388,(R Z5353 u32 32),Z388,Z388⟩,⟨Z1754,(R Z7556 u64 64),Z1754,Z1754⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨(R u78 Z819 78),(R Z5761 u32 32),(R u78 Z819 78),(R u78 Z819 78)⟩,Z1986,(R u87 Z2817 87),(R Z4196 u22 22)⟩,⟨⟨(R Z1038 u88 88),Z6788,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z2177 u10 10),(R u107 Z3044 107),(R (R (R Z4741 u8 8) u32 32) u76 76)⟩⟩,⟨⟨⟨Z156,(R (R Z5011 u29 29) u76 76),Z156,Z156⟩,⟨(R u124 Z1457 124),(R Z7360 u16 16),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u45 (R u43 Z2394 43) 45),Z3467⟩,⟨⟨(R u43 Z519 43),(R (R Z5458 u22 22) u29 29),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1828 107),(R Z7668 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2640,Z3823⟩,⟨⟨Z932,Z5972,Z932,Z932⟩,Z2041,Z2847,(R (R Z4332 u22 22) u32 32)⟩,⟨⟨Z1128,(R (R Z6828 u64 64) u88 88),Z1128,Z1128⟩,(R u107 Z2227 107),(R u124 Z3097 124),(R (R Z4789 u8 8) u32 32)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5212 u22 22) u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1606 87),(R Z7399 u88 88),(R u87 Z1606 87),(R u87 Z1606 87)⟩,Z2485,Z3550⟩,⟨⟨Z618,(R Z5502 u22 22),Z618,Z618⟩,⟨Z1873,(R Z7762 u64 64),Z1873,Z1873⟩,(R u49 Z2682 49),Z3881⟩,⟨⟨Z989,(R Z6356 u88 88),Z989,Z989⟩,Z2066,Z2880,(R Z4534 u29 29)⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R Z6880 u64 64),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u43 Z2249 43),(R u62 (R u30 Z3176 30) 62),(R (R (R Z4849 u8 8) u29 29) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4858 u8 8) u29 29),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R Z6951 u70 70),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,(R u107 Z2273 107),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z5247 u29 29),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1611,(R Z7429 u88 88),Z1611,Z1611⟩,(R u113 Z2507 113),Z3620⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5664 u32 32),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1879,(R Z7811 u64 64),Z1879,Z1879⟩,(R u113 Z2713 113),Z3886⟩,⟨⟨Z994,(R (R Z6492 u64 64) u88 88),Z994,Z994⟩,Z2081,(R Z2890 u88 88),(R Z4556 u32 32)⟩⟩,⟨⟨⟨Z35,(R (R Z4926 u29 29) u76 76),Z35,Z35⟩,⟨(R u26 Z1322 26),(R Z7157 u64 64),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u109 Z2316 109),Z3299⟩,⟨⟨(R u87 Z334 87),(R Z5276 u32 32),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z7485 u64 64),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,(R u49 Z2527 49),Z3686⟩,⟨⟨Z772,(R Z5726 u29 29),Z772,Z772⟩,⟨(R u109 Z1936 109),Z7843,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2781 u126 126),(R Z4048 u8 8)⟩,⟨⟨Z1017,(R Z6747 u64 64),Z1017,Z1017⟩,Z2097,(R (R Z2997 u90 90) u126 126),Z4636⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4992 u32 32) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1409,(R (R Z7319 u16 16) u64 64),Z1409,Z1409⟩,(R u45 Z2334 45),Z3375⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z5377 u32 32),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1775,(R Z7617 u64 64),Z1775,Z1775⟩,(R u49 Z2579 49),Z3763⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5769 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1995 u70 70),(R u87 Z2823 87),Z4228⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z6800,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,Z2202,(R u124 Z3083 124),(R (R Z4746 u8 8) u76 76)⟩⟩,⟨⟨⟨Z177,(R (R Z5016 u32 32) u76 76),Z177,Z177⟩,⟨(R Z1516 u94 94),(R Z7383 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3498⟩,⟨⟨(R u107 Z556 107),(R (R Z5466 u22 22) u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1849,(R (R Z7677 u64 64) u88 88),Z1849,Z1849⟩,(R u124 Z2662 124),Z3831⟩,⟨⟨(R Z959 u23 23),Z6008,(R Z959 u23 23),(R Z959 u23 23)⟩,Z2048,Z2859,(R Z4356 u22 22)⟩,⟨⟨(R u87 Z1185 87),Z6857,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2235 107),(R u124 Z3102 124),(R (R (R Z4803 u8 8) u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4862 u8 8) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1258 26),(R (R Z7015 u64 64) u70 70),(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u45 Z2300 45),Z3239⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R Z5260 u29 29),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1616 87),Z7442,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2512 113),Z3652⟩,⟨⟨(R u109 Z663 109),(R Z5668 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1886,(R Z7822 u64 64),Z1886,Z1886⟩,(R u113 Z2720 113),(R Z4004 u8 8)⟩,⟨⟨Z998,Z6610,Z998,Z998⟩,Z2085,(R u49 Z2895 49),(R Z4564 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4941 u29 29) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1367,(R Z7293 u16 16),Z1367,Z1367⟩,(R u109 Z2321 109),(R Z3314 u126 126)⟩,⟨⟨(R u87 Z342 87),(R (R Z5317 u22 22) u32 32),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7507 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2532 49),Z3713⟩,⟨⟨Z776,(R Z5746 u29 29),Z776,Z776⟩,⟨Z1964,(R Z7850 u64 64),Z1964,Z1964⟩,(R Z2786 u126 126),(R (R Z4080 u29 29) u76 76)⟩,⟨⟨Z1024,(R Z6774 u16 16),Z1024,Z1024⟩,(R u45 (R u43 Z2103 43) 45),(R u124 (R u107 Z3028 107) 124),Z4680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5002 u29 29) u32 32) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1413,(R Z7343 u16 16),Z1413,Z1413⟩,(R u109 Z2357 109),Z3432⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z5444 u22 22) u32 32),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1782,(R Z7626 u64 64),Z1782,Z1782⟩,(R u113 Z2613 113),Z3771⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5775 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2017,(R u87 Z2833 87),(R Z4276 u32 32)⟩,⟨⟨(R u87 Z1071 87),Z6812,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2216 43),(R u124 Z3090 124),(R (R Z4773 u8 8) u29 29)⟩⟩,⟨⟨⟨Z186,(R Z5035 u76 76),Z186,Z186⟩,⟨Z1599,(R (R Z7387 u16 16) u64 64),Z1599,Z1599⟩,(R (R Z2458 u16 16) u64 64),Z3517⟩,⟨⟨Z573,(R (R Z5472 u22 22) u32 32),Z573,Z573⟩,⟨Z1858,(R Z7682 u88 88),Z1858,Z1858⟩,(R u124 Z2669 124),Z3866⟩,⟨⟨Z970,(R Z6256 u16 16),Z970,Z970⟩,Z2052,Z2867,Z4484⟩,⟨⟨(R u87 Z1189 87),Z6869,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2239 107),(R u62 (R u45 Z3108 45) 62),(R (R Z4809 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4877 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1301 u90 90),(R Z7022 u70 70),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u45 Z2308 45),Z3258⟩,⟨⟨Z315,(R Z5264 u29 29),Z315,Z315⟩,⟨Z1657,Z7451,Z1657,Z1657⟩,(R u113 Z2516 113),Z3660⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z5698,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1890,(R Z7831 u64 64),Z1890,Z1890⟩,(R u62 Z2748 62),(R (R Z4012 u8 8) u32 32)⟩,⟨⟨Z1002,(R Z6706 u64 64),Z1002,Z1002⟩,Z2089,(R u113 Z2930 113),(R Z4576 u32 32)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z4956 u22 22) u32 32) u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1388,(R Z7299 u16 16),Z1388,Z1388⟩,(R u109 Z2325 109),Z3325⟩,⟨⟨Z348,(R Z5322 u22 22),Z348,Z348⟩,⟨Z1745,Z7546,Z1745,Z1745⟩,(R u113 Z2552 113),Z3733⟩,⟨⟨Z811,(R Z5756 u32 32),Z811,Z811⟩,Z1980,Z2795,(R Z4096 u76 76)⟩,⟨⟨Z1035,(R Z6781 u88 88),Z1035,Z1035⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3037 107),(R (R Z4734 u8 8) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z5006 u29 29) u76 76),Z139,Z139⟩,⟨Z1444,(R Z7356 u16 16),Z1444,Z1444⟩,(R u109 (R u78 Z2364 78) 109),Z3439⟩,⟨⟨(R u78 (R u74 Z503 74) 78),(R Z5450 u22 22),(R u78 (R u74 Z503 74) 78),(R u78 (R u74 Z503 74) 78)⟩,⟨(R u107 Z1818 107),(R Z7660 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2626,Z3800⟩,⟨⟨Z925,(R Z5785 u32 32),Z925,Z925⟩,Z2023,Z2843,(R (R Z4329 u22 22) u32 32)⟩,⟨⟨Z1078,(R Z6822 u88 88),Z1078,Z1078⟩,(R u43 Z2224 43),(R u124 Z3094 124),(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R Z192 u76 76),(R Z5197 u29 29),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1603 87),(R (R Z7394 u16 16) u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2482,Z3545⟩,⟨⟨(R Z589 u10 10),(R Z5494 u22 22),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1866,Z7710,Z1866,Z1866⟩,(R u124 Z2674 124),Z3875⟩,⟨⟨(R u87 Z980 87),Z6312,(R u87 Z980 87),(R u87 Z980 87)⟩,Z2060,Z2874,(R Z4520 u29 29)⟩,⟨⟨(R u87 Z1193 87),(R Z6873 u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2244 43),(R u109 Z3150 109),(R Z4843 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4893 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 (R u26 Z1312 26) 30),(R (R Z7033 u64 64) u70 70),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,(R u45 Z2312 45),Z3263⟩,⟨⟨Z330,(R Z5270 u32 32),Z330,Z330⟩,⟨(R (R Z1673 u88 88) u94 94),Z7475,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,(R u49 Z2523 49),Z3680⟩,⟨⟨(R Z747 u16 16),(R (R Z5711 u29 29) u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1918 109),Z7837,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2772,(R Z4028 u8 8)⟩,⟨⟨Z1006,(R Z6725 u70 70),Z1006,Z1006⟩,Z2093,Z2946,Z4596⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4961 u22 22) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1394,(R (R Z7306 u16 16) u64 64),Z1394,Z1394⟩,Z2329,Z3351⟩,⟨⟨Z397,(R (R Z5363 u29 29) u32 32),Z397,Z397⟩,⟨Z1756,(R Z7560 u64 64),Z1756,Z1756⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨(R Z828 u76 76),(R Z5762 u32 32),(R Z828 u76 76),(R Z828 u76 76)⟩,(R Z1991 u70 70),Z2818,(R Z4212 u29 29)⟩,⟨⟨Z1039,(R Z6792 u64 64),Z1039,Z1039⟩,(R Z2178 u10 10),(R u107 Z3045 107),(R (R Z4742 u8 8) u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z5012 u32 32) u76 76),Z161,Z161⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z7361 u16 16) u64 64),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3488⟩,⟨⟨(R u43 Z522 43),(R (R Z5459 u22 22) u29 29),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1830 107),(R (R Z7672 u64 64) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2647,Z3825⟩,⟨⟨(R Z933 u90 90),(R Z5984 u88 88),(R Z933 u90 90),(R Z933 u90 90)⟩,Z2043,Z2850,(R Z4337 u22 22)⟩,⟨⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z6833,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,(R u107 Z2228 107),(R u124 Z3098 124),(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5213 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1607 87),Z7401,(R u87 Z1607 87),(R u87 Z1607 87)⟩,Z2486,Z3551⟩,⟨⟨(R u45 Z631 45),(R (R Z5653 u29 29) u32 32),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1875,Z7764,Z1875,Z1875⟩,(R u49 Z2688 49),Z3882⟩,⟨⟨Z990,Z6364,Z990,Z990⟩,Z2076,Z2883,(R Z4536 u29 29)⟩,⟨⟨(R (R u87 Z1197 87) u88 88),(R Z6882 u64 64),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u43 Z2251 43),(R (R u62 Z3179 62) u64 64),(R (R Z4851 u8 8) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4859 u8 8) u32 32),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z6958 u64 64) u70 70),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,(R u124 (R u107 Z2274 107) 124),(R Z3236 u64 64)⟩,⟨⟨(R u65 Z239 65),(R Z5248 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1612 87),(R (R Z7433 u64 64) u88 88),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨(R u109 Z657 109),(R Z5665 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1882,Z7812,Z1882,Z1882⟩,(R u113 Z2714 113),(R Z3930 u29 29)⟩,⟨⟨Z995,Z6512,Z995,Z995⟩,Z2082,(R Z2891 u88 88),(R Z4558 u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4927 u32 32) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 (R u26 Z1325 26) 30),(R Z7162 u64 64),(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,(R u109 Z2317 109),(R u124 Z3307 124)⟩,⟨⟨Z335,Z5286,Z335,Z335⟩,⟨Z1678,(R Z7488 u64 64),Z1678,Z1678⟩,(R u49 Z2528 49),Z3707⟩,⟨⟨Z773,(R Z5727 u29 29),Z773,Z773⟩,⟨Z1939,(R Z7845 u64 64),Z1939,Z1939⟩,(R Z2782 u126 126),(R (R Z4062 u22 22) u76 76)⟩,⟨⟨Z1018,(R Z6764 u16 16),Z1018,Z1018⟩,Z2098,(R u43 Z3011 43),Z4648⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4993 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1410,(R Z7326 u16 16),Z1410,Z1410⟩,(R u62 (R u45 Z2335 45) 62),Z3378⟩,⟨⟨(R Z404 u88 88),(R Z5378 u32 32),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1779,Z7618,Z1779,Z1779⟩,(R u49 Z2588 49),Z3764⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5770 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1996,(R u87 Z2828 87),Z4236⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z6801,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2212 43),(R u124 Z3085 124),(R (R Z4747 u8 8) u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z5017 u32 32) u76 76),Z179,Z179⟩,⟨(R Z1517 u94 94),(R Z7384 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2435,Z3500⟩,⟨⟨(R u107 Z557 107),(R (R Z5467 u22 22) u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1850,(R Z7678 u88 88),Z1850,Z1850⟩,(R u124 Z2663 124),Z3854⟩,⟨⟨(R u87 Z967 87),Z6012,(R u87 Z967 87),(R u87 Z967 87)⟩,Z2049,(R Z2861 u64 64),(R Z4368 u22 22)⟩,⟨⟨(R u87 Z1186 87),(R Z6862 u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2236 107),(R u124 Z3103 124),(R (R Z4805 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4863 u8 8) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1292,(R Z7016 u70 70),Z1292,Z1292⟩,(R u45 Z2301 45),Z3242⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z5261 u29 29),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1617,(R Z7443 u64 64),Z1617,Z1617⟩,(R u113 Z2513 113),Z3653⟩,⟨⟨(R u109 Z664 109),(R Z5671 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1887,Z7823,Z1887,Z1887⟩,(R u113 Z2725 113),(R (R Z4006 u8 8) u29 29)⟩,⟨⟨Z999,Z6612,Z999,Z999⟩,Z2086,(R u49 Z2902 49),(R Z4566 u32 32)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4942 u32 32) u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1371,(R (R Z7295 u16 16) u88 88),Z1371,Z1371⟩,(R u109 Z2322 109),Z3318⟩,⟨⟨(R u87 Z343 87),(R Z5319 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7511 u64 64) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2549 113),Z3716⟩,⟨⟨(R u78 Z805 78),(R Z5753 u32 32),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1970,(R Z7851 u64 64),Z1970,Z1970⟩,Z2787,(R (R Z4082 u32 32) u76 76)⟩,⟨⟨Z1029,(R Z6775 u16 16),Z1029,Z1029⟩,(R u109 (R u107 Z2129 107) 109),(R u124 (R u107 Z3031 107) 124),Z4696⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5003 u29 29) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1415 26),(R Z7351 u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u109 (R u78 Z2359 78) 109),Z3433⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z5447 u22 22),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1784,(R Z7631 u64 64),Z1784,Z1784⟩,(R u113 Z2614 113),Z3773⟩,⟨⟨(R Z906 u22 22),(R Z5778 u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2018,Z2834,(R Z4322 u22 22)⟩,⟨⟨(R u87 Z1072 87),Z6813,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u43 Z2217 43),(R u124 Z3091 124),(R (R Z4774 u8 8) u32 32)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5046 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1600 87),(R Z7388 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R (R Z2459 u16 16) u64 64),Z3519⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R Z5483 u22 22),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1859,(R (R Z7684 u64 64) u88 88),Z1859,Z1859⟩,(R u124 Z2671 124),Z3868⟩,⟨⟨Z971,(R (R Z6292 u16 16) u64 64),Z971,Z971⟩,Z2054,Z2868,Z4488⟩,⟨⟨(R u87 Z1190 87),Z6870,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2240 107),(R u109 Z3143 109),(R (R Z4812 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4884 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1304 u90 90),(R Z7024 u70 70),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2309 45),Z3260⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z5267 u29 29),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1658,(R Z7452 u64 64),Z1658,Z1658⟩,(R u113 Z2518 113),Z3671⟩,⟨⟨Z724,(R (R Z5708 u29 29) u32 32),Z724,Z724⟩,⟨(R u45 Z1892 45),Z7833,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2757 u22 22),(R Z4016 u8 8)⟩,⟨⟨Z1003,(R Z6708 u64 64),Z1003,Z1003⟩,Z2090,(R u113 Z2934 113),(R Z4586 u32 32)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4957 u22 22) u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1389,(R Z7301 u16 16),Z1389,Z1389⟩,(R u109 Z2326 109),Z3328⟩,⟨⟨Z384,(R Z5323 u22 22),Z384,Z384⟩,⟨Z1748,(R Z7551 u64 64),Z1748,Z1748⟩,(R u113 Z2553 113),Z3735⟩,⟨⟨(R u78 Z817 78),(R Z5757 u32 32),(R u78 Z817 78),(R u78 Z817 78)⟩,Z1981,(R Z2809 u23 23),(R Z4108 u76 76)⟩,⟨⟨(R Z1036 u88 88),Z6783,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2155,(R u107 Z3041 107),(R (R (R Z4736 u8 8) u22 22) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5007 u29 29) u76 76),Z141,Z141⟩,⟨(R u124 Z1446 124),(R Z7357 u16 16),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 (R u43 Z2383 43) 45),Z3460⟩,⟨⟨(R (R (R u74 Z509 74) u76 76) u90 90),(R Z5453 u22 22),(R (R (R u74 Z509 74) u76 76) u90 90),(R (R (R u74 Z509 74) u76 76) u90 90)⟩,⟨(R u107 Z1819 107),(R Z7662 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2628,Z3810⟩,⟨⟨(R Z930 u90 90),Z5823,(R Z930 u90 90),(R Z930 u90 90)⟩,Z2028,Z2844,(R (R Z4330 u22 22) u32 32)⟩,⟨⟨(R u87 Z1082 87),(R Z6823 u88 88),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u43 Z2225 43),(R u124 Z3095 124),(R (R Z4784 u8 8) u22 22)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R Z5210 u22 22),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1604,(R (R Z7396 u16 16) u64 64),Z1604,Z1604⟩,Z2483,Z3546⟩,⟨⟨(R Z590 u16 16),(R Z5498 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1867,(R Z7732 u64 64),Z1867,Z1867⟩,Z2677,Z3878⟩,⟨⟨Z982,Z6332,Z982,Z982⟩,Z2061,Z2877,(R Z4524 u29 29)⟩,⟨⟨(R u87 Z1194 87),Z6874,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u43 Z2246 43),(R u109 Z3151 109),(R Z4845 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4894 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 (R u26 Z1314 26) 30),(R (R Z7035 u64 64) u70 70),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,(R u109 Z2313 109),(R u124 Z3295 124)⟩,⟨⟨Z331,(R Z5271 u32 32),Z331,Z331⟩,⟨(R Z1674 u94 94),(R Z7478 u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,(R u49 Z2524 49),Z3682⟩,⟨⟨(R Z749 u16 16),(R (R Z5712 u29 29) u32 32),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1924 109),(R Z7839 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2773,(R Z4030 u8 8)⟩,⟨⟨Z1007,(R Z6726 u70 70),Z1007,Z1007⟩,Z2094,(R u62 (R u26 Z2965 26) 62),Z4620⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4962 u22 22) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,(R (R Z7308 u16 16) u88 88),Z1395,Z1395⟩,(R u45 Z2330 45),Z3353⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z5368 u29 29),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1768,(R Z7565 u64 64),Z1768,Z1768⟩,(R u113 Z2557 113),Z3760⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5763 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1992 u70 70),(R u87 Z2820 87),(R Z4216 u32 32)⟩,⟨⟨(R Z1040 u88 88),(R Z6794 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u74 Z2196 74),(R u124 Z3079 124),(R (R Z4743 u8 8) u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5013 u32 32) u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1513 u94 94),(R Z7371 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3489⟩,⟨⟨(R u43 Z531 43),(R (R Z5463 u22 22) u29 29),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1833,(R Z7673 u88 88),Z1833,Z1833⟩,(R Z2650 u60 60),Z3826⟩,⟨⟨(R Z934 u90 90),Z5992,(R Z934 u90 90),(R Z934 u90 90)⟩,Z2044,Z2852,(R Z4338 u22 22)⟩,⟨⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z6842,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,(R u107 Z2229 107),(R u124 Z3099 124),(R Z4798 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5214 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1608,Z7406,Z1608,Z1608⟩,(R u49 Z2495 49),Z3575⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5658 u29 29),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1876,Z7798,Z1876,Z1876⟩,(R u49 Z2694 49),Z3883⟩,⟨⟨Z991,Z6384,Z991,Z991⟩,Z2077,Z2887,(R Z4540 u29 29)⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R (R Z6900 u64 64) u70 70),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u107 Z2269 107),Z3211,(R (R Z4853 u8 8) u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18970 ok18970)

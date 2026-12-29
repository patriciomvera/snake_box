import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s29648 : Store4 := (N (N (N (N (N (L 3589 51216448 14320007159876 3589) (L 31451858058 8949222598010920 31451858058 31451858058) (L 15192072781 29973616676 15192072781 15192072781) (L 15194169905 12941312149524 15194169905 15194169905)) (N (L 13766483841670 17350645315704 13766483841670 13766483841670) (L 93751 17486992433196 93751 93751) (L 59093657 58555454 59093657 59093657) (L 66973367 15965777612842 66973367 66973367)) (N (L 14433815 8878989144779800 14433815 14433815) (L 34141465758 7261198969503796 34141465758 34141465758) (L 28627557 11289895127060 28627557 28627557) (L 208137 6697284791723044 208137 208137)) (N (L 87715 34132786206 87715 87715) (L 104011 7895481355115584 104011 104011) (L 29153899 27966642256 29153899 29153899) (L 51195928 12255703884848 51195928 51195928))) (N (N (L 99979 16518894116916 31993683006 99979) (L 15183667753 8950596987555880 15183667753 15183667753) (L 32405562057 14523739169812 32405562057 32405562057) (L 16593399697584 8315626333429780 16593399697584 16593399697584)) (N (L 27417449604 6344752262828056 27417449604 27417449604) (L 8739122713 27696602166 8739122713 8739122713) (L 108187 6905913366551560 108187 108187) (L 33356411 46743602 33356411 33356411)) (N (L 6054836710420 8950594840072216 6054836710420 6054836710420) (L 99907 8741141631516724 99907 99907) (L 64342693 42014776 64342693 64342693) (L 208177 25544391716 208177 208177)) (N (L 10351222039006754 8738252460682270 10351222039006754 10351222039006754) (L 10757641284 8880507415730248 10757641284 10757641284) (L 15195231821 16799264467052 15195231821 15195231821) (L 17476664491032 49373232 17476664491032 17476664491032))) (N (N (L 51714693 14182024780864 51714693 51714693) (L 12531150963858 66649132 12531150963858 12531150963858) (L 45591 28369308710 45591 45591) (L 31779429 49358868 31779429 31779429)) (N (L 21258761 16513104893976 21258761 21258761) (L 5624718383880622104 30117249096 5624718383880622104 5624718383880622104) (L 114335 16789062871048 114335 114335) (L 32827500 49889342 32827500 32827500)) (N (L 21247108234 8882974874460184 21247108234 21247108234) (L 20746823 7261748993757238 20746823 20746823) (L 64868007 16789600790564 64868007 64868007) (L 197987 25544916006 197987 197987)) (N (L 14105727527 7262020650440734 14105727527 14105727527) (L 8317833031813260 7895482965728332 8317833031813260 8317833031813260) (L 16524545476812 8315625528123406 16524545476812 16524545476812) (L 14044987168798 32795322416 14044987168798 14044987168798))) (N (N (L 70153 17344739735628 70153 70153) (L 25414690469 17344184225836 25414690469 25414690469) (L 102039 55402544 102039 102039) (L 17350255036596 16239850215460 17350255036596 17350255036596)) (N (L 13906453 6767789364766744 13906453 13906453) (L 33325631 34150087776 33325631 33325631) (L 6381115388755739682 14318919786504 6381115388755739682 6381115388755739682) (L 34291445487 6274522567693348 34291445487 34291445487)) (N (L 7824008685366414 14039999600670 7824008685366414 7824008685366414) (L 3101732118235144 8742241411588150 3101732118235144 3101732118235144) (L 33481412265 25279141936 33481412265 33481412265) (L 209263 16240641863722 209263 209263)) (N (L 23800925833 8953894180286494 23800925833 23800925833) (L 8389164252632206 8882982122217550 8389164252632206 8389164252632206) (L 8953355324476622 11703824700436 8953355324476622 8953355324476622) (L 26894700588 32795846706 26894700588 26894700588)))) (N (N (N (L 4650039322884967428 58820192 15970885226576 4650039322884967428) (L 14642600491 8738253802859560 14642600491 14642600491) (L 25469513 55408780 25469513 25469513) (L 7779823689776 22050523156 7779823689776 7779823689776)) (N (L 19682827 21246262296 19682827 19682827) (L 25683650215 24474840116 25683650215 25683650215) (L 48715 16799283079276 48715 48715) (L 16271069753 12255731147824 16271069753 16271069753)) (N (L 48050839 7261195211407384 48050839 48050839) (L 17071160 8950048842350644 17071160 17071160) (L 28625477 19900952596 28625477 28625477) (L 208165 25275953188 208165 208165)) (N (L 5263726381306497570 7190002638284830 5263726381306497570 5263726381306497570) (L 28089931 8951012525644864 28089931 28089931) (L 28087851 96396 28087851 28087851) (L 13216056901656 23936918576 13216056901656 13216056901656))) (N (N (L 68101 14044993460278 31726819396 68101) (L 32397157033 8952246255009832 32397157033 32397157033) (L 16522794081484 55388180 16522794081484 16522794081484) (L 65923827 12943191204884 65923827 65923827)) (N (L 73231 7189177199251480 73231 73231) (L 16255315481 33870641206 16255315481 16255315481) (L 8811378329097370 12939161511944 8811378329097370 8811378329097370) (L 65147 31180509240 65147 65147)) (N (L 21649239689 8739763483875352 21649239689 21649239689) (L 102083 8953347377258548 102083 102083) (L 29151847 31180527720 29151847 29151847) (L 202041 8601226628356132 202041 202041)) (N (L 12529537205382 7261196016713758 12529537205382 12529537205382) (L 28105348749 8739907365280840 28105348749 28105348749) (L 16805829165 12939163084814 16805829165 16805829165) (L 42810398 25547537456 42810398 42810398))) (N (N (L 3936775 17480549957667 3936775 3936775) (L 16654588003474 17066620905516 16654588003474 16654588003474) (L 111315 55399466 111315 111315) (L 6705727369736931380 27956125716 6705727369736931380 6705727369736931380)) (N (L 20996104 24199063576 20996104 20996104) (L 32013354 34143796296 32013354 32013354) (L 25476184 8174062599686152 25476184 25476184) (L 34021431997 16795511613520 34021431997 34021431997)) (N (L 12632735246 8954168252889112 12632735246 12632735246) (L 54366919 7262023871666230 54366919 54366919) (L 16270021193 12117481644074 16270021193 16270021193) (L 199017 6274935689863210 199017 199017)) (N (L 6587435529 8950870523287582 6587435529 6587435529) (L 106063 8951014136257612 106063 106063) (L 122479 16236883767310 122479 122479) (L 17068644167710 16791473516594 17068644167710 17068644167710))) (N (N (L 19157513 15420862808142 19157513 19157513) (L 32930883237 17069842143276 32930883237 32930883237) (L 49753 55403570 49753 49753) (L 31780407 12116950016038 31780407 31780407)) (N (L 24333593221 7893689279997976 24333593221 24333593221) (L 16543263 33887942776 16543263 16543263) (L 117443 25537051656 117443 117443) (L 17557085600958 8596691142857764 17557085600958 17557085600958)) (N (L 30249665177 17063668111390 30249665177 30249665177) (L 28104298121 7261750335934528 28104298121 28104298121) (L 33481411273 16791211403312 33481411273 33481411273) (L 203659 14318928699434 203659 203659)) (N (L 31319216805 24203257896 31319216805 31319216805) (L 13040393805 8882984538136672 13040393805 13040393805) (L 17487022116046 25274951700 17487022116046 17487022116046) (L 30115938348 96312 30115938348 30115938348)))) (N (N (N (L 83589 63014512 60913768 83589) (L 90673 7190828614189096 90673 90673) (L 30253883085 28374538320 30253883085 30253883085) (L 32409244369 6696732888421396 32409244369 32409244369)) (N (L 53287563 7188490004479000 53287563 53287563) (L 16929599868054 30112006196 16929599868054 16929599868054) (L 113363 21511606280 113363 113363) (L 33485089513 16241460828208 33485089513 33485089513)) (N (L 48053911 8879676339552280 48053911 48053911) (L 25954187953 8950598598168628 25954187953 25954187953) (L 62247653 16237697488916 62247653 62247653) (L 207143 43020324 207143 207143)) (N (L 24337795717 8738115021727774 24337795717 24337795717) (L 53843595 8882980243169344 53843595 53843595) (L 62248619 16793090451518 62248619 62248619) (L 14040690628632 15966568214576 14040690628632 14040690628632))) (N (N (L 18098693 17343528368182 8390129521055848 18098693) (L 63013041 50364460 63013041 63013041) (L 124627 29975199786 124627 124627) (L 65922739 25271758868 65922739 65922739)) (N (L 21243958406 8878027072098328 21243958406 21243958406) (L 7664325145 27699223616 7664325145 7664325145) (L 33881701068 11428943645704 33881701068 33881701068) (L 66975475 25550733374 66975475 66975475)) (N (L 11015690987656 8739900922829848 11015690987656 11015690987656) (L 5840188786643076100 7050093003833398 5840188786643076100 5840188786643076100) (L 29150759 11704359474212 29150759 29150759) (L 200005 8174891259944998 200005 200005)) (N (L 15829951136902 8950045889560606 15829951136902 15829951136902) (L 31864494789 8741144315871304 31864494789 31864494789) (L 32408721101 11703823127566 32408721101 32408721101) (L 13424767036446 8317829114798128 13424767036446 13424767036446))) (N (N (L 37556871 15420057501768 37556871 37556871) (L 15718443571 15417615608876 15718443571 15718443571) (L 111255 29976719408 111255 111255) (L 34022484709 31982672916 34022484709 34022484709)) (N (L 47000211 27420301336 47000211 47000211) (L 50428596 34144844876 50428596 50428596) (L 15491736383696 12942114313224 15491736383696 15491736383696) (L 17419646130364 60899432 17419646130364 17419646130364)) (N (L 25677872795 7048440515153950 25677872795 25677872795) (L 8106588688450694 8950873744513078 8106588688450694 8106588688450694) (L 6489413298765219880 13079554325546 6489413298765219880 6489413298765219880) (L 207209 8597104265027626 207209 207209)) (N (L 14103628297 8951007962242078 14103628297 14103628297) (L 3312839157124110 8882981853782092 3312839157124110 3312839157124110) (L 12885191691914318 16243066722318 12885191691914318 12885191691914318) (L 17480961031198 16792831977522 17480961031198 17480961031198))) (N (N (L 27022135943 17347415701600 27022135943 27022135943) (L 32932981397 17070110579756 32932981397 32932981397) (L 25473609 28371417156 25473609 25473609) (L 6741826535768509494 14315973287974 6741826535768509494 6741826535768509494)) (N (L 12389946041476 8949220450527256 12389946041476 12389946041476) (L 25954184863 7190143030029364 25954184863 25954184863) (L 118467 27952979976 118467 118467) (L 197891 12942926962724 197891 197891)) (N (L 30115185310 24469072926 30115185310 30115185310) (L 31329723081 8880231464079424 31329723081 31329723081) (L 32407655081 13080628067378 32407655081 32407655081) (L 26213893662 49370154 26213893662 26213893662)) (N (L 15966585310372 32256352296 15966585310372 15966585310372) (L 15187877449 8954180064049264 15187877449 15187877449) (L 15195757137 16239310198804 15195757137 15195757137) (L 34134096940 51415096 34134096940 34134096940)))) (N (N (N (L 83591 66668158 64059508 83591) (L 17064493 8879678487035944 17064493 17064493) (L 32405562063 15352397864974 32405562063 32405562063) (L 32408720049 6274932737073172 32408720049 32408720049)) (N (L 53302923 8736602387921944 53302923 53302923) (L 7664855593 34138553396 7664855593 7664855593) (L 114379 36769800 114379 114379) (L 17144231350488 25279676466 17144231350488 17144231350488)) (N (L 7656975881 7895063669542936 7656975881 7656975881) (L 25953925296 8950873476077620 25953925296 25953925296) (L 64346853 22322157606 64346853 64346853) (L 208171 16243072489508 208171 208171)) (N (L 15690632610948 7049402587835422 15690632610948 15690632610948) (L 105037 8954173621598272 105037 105037) (L 65918635 16245750552656 65918635 65918635) (L 15419375140888 14318930272304 15419375140888 15419375140888))) (N (N (L 43324037 13769707917376 43324037 43324037) (L 14445107 58769452 14445107 14445107) (L 23103508 28369307684 23103508 23103508) (L 32828019 38826004 32828019 32828019)) (N (L 27690344070 13764315338776 27690344070 27690344070) (L 16257413673 33873262656 16257413673 16257413673) (L 48671 21510516744 48671 48671) (L 16809257068 31724748908 16809257068 16809257068)) (N (L 14864921996424 8741137873420312 14864921996424 14864921996424) (L 14045668541572 8738942876680246 14045668541572 14045668541572) (L 61197991 25275996196 61197991 61197991) (L 206151 43544614 206151 206151)) (N (L 5513169417 8458014432464926 5513169417 5513169417) (L 31863442061 8882981316911176 31863442061 31863442061) (L 34020383437 12941579013134 34020383437 34020383437) (L 13426109218846 31184703536 13426109218846 13426109218846))) (N (N (L 52240007 17481641819208 52240007 52240007) (L 7664323093 17479207775276 7664323093 7664323093) (L 114375 15971284734000 114375 114375) (L 17350658483428 12116681580580 17350658483428 17350658483428)) (N (L 76309 33325903896 76309 76309) (L 33873296052 34145369166 33873296052 33873296052) (L 15491735330976 23657996296 15491735330976 15491735330976) (L 8743779097694 6203878945082404 8743779097694 8743779097694)) (N (L 7821947101064334 12390725867550 7821947101064334 7821947101064334) (L 10890807817 8459666921144374 10890807817 10890807817) (L 6489413298764681256 16790406096938 6489413298764681256 6489413298764681256) (L 203117 8315766725174314 203117 203117)) (N (L 14107824649 8742238190362654 14107824649 14107824649) (L 32132931215 8954175232211020 32132931215 32132931215) (L 32409243343 31712663566 32409243343 32409243343) (L 15419379335208 8386961177345074 15419379335208 15419379335208))) (N (N (L 11565309168772 17074693664880 11565309168772 11565309168772) (L 16792832795796 17072526508076 16792832795796 16792832795796) (L 23368217 31733938284 23368217 23368217) (L 65400503 12254925841450 65400503 65400503)) (N (L 8139287 7260508016634904 8139287 8139287) (L 25819966622 8878992902876212 25819966622 25819966622) (L 120483 21512132622 120483 120483) (L 209815 8597103459721252 209815 209815)) (N (L 22051 30106239006 22051 22051) (L 8177095005538440 8458293873776704 8177095005538440 8177095005538440) (L 8460291869348008 31712139320 8460291869348008 8460291869348008) (L 13422886408216 26351274026 13422886408216 13422886408216)) (N (L 87595 7049266491058216 87595 87595) (L 29663823 29969422356 29663823 29663823) (L 15195742769 5992633124538388 15195742769 15195742769) (L 47793718 16386939738168 47793718 47793718))))) (N (N (N (N (L 5637 52528712 15969274613828 5637) (L 31451858058 7049403930012712 31451858058 31451858058) (L 25469517 28366673970 25469517 25469517) (L 3983407711297584 7329639273875476 3983407711297584 3983407711297584)) (N (L 13766483841668 17488084270200 13766483841668 13766483841668) (L 8470687283 17350626701356 8470687283 8470687283) (L 65385161 16246167885892 65385161 65385161) (L 64868023 16240655521834 64868023 64868023)) (N (L 40185491 8949357889481752 40185491 40185491) (L 98881 8457467629436980 98881 98881) (L 27576901 11702211990548 27576901 27576901) (L 198949 8315765919867940 198949 198949)) (N (L 91811 6415946446563358 91811 91811) (L 20748875 8458431312731200 20748875 20748875) (L 28628555 31724738668 28628555 28628555) (L 12391423174680 6697286402335792 12391423174680 12391423174680))) (N (N (L 83603 13218609922102 8177094309748804 83603) (L 29647401 7895340694935592 29647401 29647401) (L 8459670569720008 28369299476 8459670569720008 8459670569720008) (L 16593130201264 8597101312237588 16593130201264 16593130201264)) (N (L 53549706 6415121007530008 53549706 53549706) (L 16257413687 30112530486 16257413687 16257413687) (L 128715 8594763239398408 128715 128715) (L 32831083 49365048 32831083 32831083)) (N (L 6054836710408 7262019845134360 6054836710408 6054836710408) (L 35395 8952247865622580 35395 35395) (L 60132005 49365132 60132005 60132005) (L 197939 7331840444631076 197939 197939)) (N (L 10351220159693830 8949358694788126 10351220159693830 10351220159693830) (L 14516525642 8950876160432200 14516525642 14516525642) (L 16806894157 61937772 16806894157 16806894157) (L 17480959458328 6909217270168624 17480959458328 17480959458328))) (N (N (L 43330181 15419385626688 43330181 43330181) (L 16654588274338 12531118139436 16654588274338 16654588274338) (L 36375 29975146538 36375 36375) (L 31779381 8316588406111252 31779381 31779381)) (N (L 20978696 17062862805016 20978696 20978696) (L 5624718865319612440 32264740936 5624718865319612440 5624718865319612440) (L 115297 42012680 115297 115297) (L 34023009005 16244145182788 34023009005 34023009005)) (N (L 81439 8953343619162136 81439 81439) (L 27038279 7895067696074806 27038279 27038279) (L 60657319 43063332 60657319 60657319) (L 200035 7331840713066534 200035 200035)) (N (L 14107824679 8458289310373918 14107824679 14107824679) (L 8318658068976780 8458432923343948 8318658068976780 8318658068976780) (L 17349582640332 23659569166 17349582640332 17349582640332) (L 14178131155998 25279623218 14178131155998 14178131155998))) (N (N (L 6558213 17482160576547 6558213 6558213) (L 25414690453 17481623703596 25414690453 25414690453) (L 126615 58548272 126615 126615) (L 17350658476212 16789606033444 17350658476212 17350658476212)) (N (L 10757 7049264343574552 10757 10757) (L 8740695583 33348972656 8740695583 8740695583) (L 118501 15968187240456 118501 118501) (L 34291445439 11704337454116 34291445439 34291445439)) (N (L 25946308249 14177439078430 25946308249 25946308249) (L 3665232767781896 8883528656810038 3665232767781896 3665232767781896) (L 33483510501 13080359631920 33483510501 33483510501) (L 199029 16790399774762 199029 199029)) (N (L 31319216807 8954169058195486 31319216807 31319216807) (L 8389164117101710 8953350866919502 8389164117101710 8389164117101710) (L 17487022118118 12116141563924 17487022118118 17487022118118) (L 27431573548 25550683192 27431573548 27431573548)))) (N (N (N (L 69253 62971939 16245763135568 69253) (L 14641550885 8878991292263464 14641550885 14641550885) (L 29663817 28369819710 29663817 29663817) (L 32409246441 6204151675507732 32409246441 32409246441)) (N (L 37558923 6344065068055576 37558923 37558923) (L 13081309170838 25817022516 13081309170838 13081309170838) (L 63051 61974124 63051 63051) (L 8330924839000 23664291888 8330924839000 8330924839000)) (N (L 41758355 7894513913724952 41758355 41758355) (L 17071152 8458017385254964 17071152 17071152) (L 28625445 25271801876 28625445 28625445) (L 197927 13078728568868 197927 197927)) (N (L 5263725831013024772 7260371382986782 5263725831013024772 5263725831013024772) (L 5948486421909898250 8459668263321664 5948486421909898250 5948486421909898250) (L 62773995 13494555543614 62773995 62773995) (L 13426107645976 25279098928 13426107645976 13426107645976))) (N (N (L 5509637 15419383005238 8319482677219408 5509637) (L 50422440 8883526777761832 50422440 50422440) (L 16522794081480 58533908 16522794081480 16522794081480) (L 64349875 8315763772384276 64349875 64349875)) (N (L 20725263 7259545943953432 20725263 20725263) (L 8739121705 34139077686 8739121705 8739121705) (L 59095757 8384069322156040 59095757 59095757) (L 66976507 31717382200 66976507 66976507)) (N (L 21649238665 8880500973279256 21649238665 21649238665) (L 104131 8883528388374580 104131 104131) (L 27577895 31717398636 27577895 27577895) (L 205113 31718430756 205113 205113)) (N (L 15829951401634 8457464676646942 15829951401634 15829951401634) (L 27567950477 8880644854684744 27567950477 27567950477) (L 6561611630829422668 19901458446 6561611630829422668 6561611630829422668) (L 51199006 7331842055243824 51199006 51199006))) (N (N (L 10228231 17480549959232 10228231 10228231) (L 92725 17478939338796 92725 92725) (L 114393 58545194 114393 114393) (L 34022484723 31177363476 34022484723 34022484723)) (N (L 75283 24467500056 75283 75283) (L 32007210 32265789516 32007210 32007210) (L 25476176 22047377416 25476176 25476176) (L 34021423805 54607952 34021423805 34021423805)) (N (L 6467960450062 22590017566 6467960450062 6467960450062) (L 52792967 7895342573983798 52792967 52792967) (L 16270021161 12254920598570 16270021161 16270021161) (L 201065 12117459623978 201065 201065)) (N (L 14105727525 8458426749328414 14105727525 14105727525) (L 14919441935 8459669873934412 14919441935 14919441935) (L 17075330639 13494287632398 17075330639 17075330639) (L 17339227109406 46690354 17339227109406 17339227109406))) (N (N (L 9808654857 16522790363232 9808654857 9808654857) (L 32930883221 17344721098796 32930883221 32930883221) (L 45641 58549298 45641 45641) (L 33353331 12254388970534 33353331 33353331)) (N (L 12389946041476 8456639237613592 12389946041476 12389946041476) (L 33324599 34156379256 33324599 33324599) (L 117411 7331836686534664 117411 117411) (L 17557083503806 22860026916 17557083503806 17557083503806)) (N (L 25812090008 17338547066910 25812090008 25812090008) (L 31327621829 7895069038252096 31327621829 31327621829) (L 33481411241 46209072 33481411241 33481411241) (L 205175 15968196153386 205175 205175)) (N (L 31317117577 24471694376 31317117577 31317117577) (L 15187877453 8953353282838624 15187877453 15187877453) (L 17486886587598 13078214245396 17486886587598 17486886587598) (L 32255041580 16243326221368 32255041580 32255041580)))) (N (N (N (L 99973 65111672 16799277049964 99973) (L 8737020457 7261197358891048 8737020457 8737020457) (L 32401366733 31730767980 32401366733 32401366733) (L 32409244337 8315214016566292 32409244337 32409244337)) (N (L 40705675 7258858749180952 40705675 40705675) (L 16930540702870 32259498036 16930540702870 16930540702870) (L 113355 12113454063624 113355 113355) (L 17144231350488 16791216646192 17144231350488 17144231350488)) (N (L 48049799 8950045084254232 48049799 48049799) (L 25954187937 7262023603230772 25954187937 25954187937) (L 64344805 16787453306900 64344805 64344805) (L 208167 13494293399588 208167 208167)) (N (L 30783394469 8878852511131678 30783394469 30783394469) (L 61710027 8953348987871296 61710027 61710027) (L 65920747 49879102 65920747 65920747) (L 14044985595928 16241447170096 14044985595928 14044985595928))) (N (N (L 18106885 17479207775267 32004693096 18106885) (L 32262677160 52465708 32262677160 32262677160) (L 108179 29976772656 108179 108179) (L 8813030826419378 14313536385044 8813030826419378 8813030826419378)) (N (L 14177456166022 39868440 14177456166022 14177456166022) (L 16255314473 30115151936 16255314473 16255314473) (L 49759 11703821554696 49759 49759) (L 66975467 26356039748 66975467 66975467)) (N (L 7610840062175368 8880638412233752 7610840062175368 7610840062175368) (L 30789702341 7190830493237302 30789702341 30789702341) (L 62771943 12116676337700 62771943 62771943) (L 204101 23665860646 204101 204101)) (N (L 86569 7191377027829790 86569 86569) (L 28105345677 8881881805275208 28105345677 28105345677) (L 34019333837 12116139991054 34019333837 34019333837) (L 13215362729502 8388197859500080 13215362729502 13215362729502))) (N (N (L 43848327 16519569137736 43848327 43848327) (L 7126927893 16517131430956 7126927893 7126927893) (L 108231 28369313840 108231 108231) (L 34022484661 32787982356 34022484661 34022484661)) (N (L 47001235 27688737816 47001235 47001235) (L 33873296052 32266313806 33873296052 33873296052) (L 7931769028452512 12112896221192 7931769028452512 7931769028452512) (L 17419646122172 61948012 17419646122172 17419646122172)) (N (L 21650812559 8878027877404702 21650812559 21650812559) (L 102985 7895480012938294 102985 102985) (L 6489131342348980264 13491871189034 6489131342348980264 6489131342348980264) (L 209257 23666909226 209257 209257)) (N (L 7663276553 8741138678726686 7663276553 7663276553) (L 3876751318748174 8953350598484044 3876751318748174 3876751318748174) (L 34288819947 16792822540302 34288819947 34288819947) (L 51204136 49374258 51204136 51204136))) (N (N (L 22722974341 17347405463619 22722974341 22722974341) (L 32930876053 17344989535276 32930876053 32930876053) (L 31769177 28374562896 31769177 31769177) (L 65400563 15965240741926 65400563 65400563)) (N (L 24198325380 6767926803721240 24198325380 24198325380) (L 34276212407 7260511774731316 34276212407 34276212407) (L 118435 31174217736 118435 118435) (L 203659 6697147352768548 203659 203659)) (N (L 30115185304 25811255326 30115185304 30115185304) (L 31327621769 8950600208781376 31327621769 31327621769) (L 33481396905 16241724020786 33481396905 33481396905) (L 11222520970264 8316591358901290 11222520970264 11222520970264)) (N (L 15965644998792 33866971176 15965644998792 15965644998792) (L 21274185 8954181137791096 21274185 21274185) (L 15195757105 16376749153300 15195757105 15195757105) (L 34142485548 16245742149688 34142485548 34142485548)))) (N (N (N (L 99975 66684542 7331843934292030 99975) (L 15183667757 8950047231737896 15183667757 15183667757) (L 30253882057 58530830 30253882057 30253882057) (L 32408707761 12114506833940 32408707761 32408707761)) (N (L 7118946179815563 8877339877325848 7118946179815563 7118946179815563) (L 7664855577 25817546806 7664855577 7664855577) (L 128735 5217063493704712 128735 128735) (L 33484820696 14317583900722 33484820696 33484820696)) (N (L 7656974857 8458013627158552 7656974857 7656974857) (L 25953925280 8880642170330164 25953925280 25953925280) (L 62245573 22859028522 62245573 62245573) (L 198961 16792828307492 198961 198961)) (N (L 8034428933981316 7190140077239326 8034428933981316 8034428933981316) (L 10891859525 7262026287585352 10891859525 10891859525) (L 61707947 54597712 61707947 61707947) (L 16518886776856 15968197726256 16518886776856 16518886776856))) (N (N (L 51712645 13770118172736 51712645 51712645) (L 5516420680164066322 62971948 5516420680164066322 5516420680164066322) (L 30453780 29979920420 30453780 30453780) (L 30729781 15968190386196 30729781 30729781)) (N (L 12852745 14039194294296 12852745 12852745) (L 16257413657 34141699136 16257413657 16257413657) (L 115423 25274945544 115423 115423) (L 32830580 32798490740 32830580 32830580)) (N (L 14864921995400 8881875362824216 14864921995400 14864921995400) (L 8036082504795268 8879680366084150 8036082504795268 8036082504795268) (L 64872167 13078749019172 64872167 64872167) (L 203083 13081977060390 203083 203083)) (N (L 14103629349 8739489411272734 14103629349 14103629349) (L 31867640461 8953350061613128 31867640461 31867640461) (L 34019330765 8314938333350926 34019330765 34019330765) (L 13765814292510 8390122004863024 13765814292510 13765814292510))) (N (N (L 43855495 15420594372684 43855495 43855495) (L 15718443557 15420031537196 15718443557 15718443557) (L 126687 15972895346736 126687 126687) (L 8883537143515316 12254120535076 8883537143515316 8883537143515316)) (N (L 10771 33862776856 10771 10771) (L 97855 32271032416 97855 97855) (L 52837 13074970472456 52837 52837) (L 8743779089470 6696460157996068 8743779089470 8743779089470)) (N (L 7824008820896918 12528165345310 7824008820896918 7824008820896918) (L 14112033289 8741141899952182 14112033289 14112033289) (L 33483510503 44636202 33483510503 33483510503) (L 209261 23935345706 209261 209261)) (N (L 23800925861 8882975679766558 23800925861 23800925861) (L 32132402831 8459670142369870 32132402831 32132402831) (L 34288819919 31981100046 34288819919 34288819919) (L 99884 25548061746 99884 99884))) (N (N (L 13764332424324 17349571573872 13764332424324 13764332424324) (L 16791892478100 17484844941356 16791892478100 16791892478100) (L 31765017 32804534388 31765017 31765017) (L 66973427 22858985514 66973427 66973427)) (N (L 14430743 7893826718952472 14430743 14430743) (L 34141732534 8949361647578164 34141732534 34141732534) (L 124611 25270229006 124611 124611) (L 198921 23665336356 198921 198921)) (N (L 26147 32253730846 26147 26147) (L 8177644761352328 8739768852584512 8177644761352328 8177644761352328) (L 8742248285573288 32785885240 8742248285573288 8742248285573288) (L 21917358104 8601227433662506 21917358104 21917358104)) (N (L 10492233063875594 8456641385097256 10492233063875594 10492233063875594) (L 13040392777 55394444 13040392777 13040392777) (L 15195230801 6203739358644244 15195230801 15195230801) (L 51211318 61921336 51211318 51211318))))) (N (N (N (N (L 5639 53577292 16244152522820 5639) (L 31451858058 7190141419416616 31451858058 31451858058) (L 29663821 55384120 29663821 29663821) (L 7780093173808 8314801699702804 7780093173808 7780093173808)) (N (L 11279883 17488621141116 11279883 11279883) (L 7664854567 17488066179116 7664854567 7664854567) (L 56988313 55412804 56988313 56988313) (L 8953906156129462 16790411339818 8953906156129462 8953906156129462)) (N (L 41759383 7050088977301528 41759383 41759383) (L 8740696625 8738942608244788 8740696625 8740696625) (L 27576869 12114528854036 27576869 27576869) (L 202021 8597240898675748 202021 202021)) (N (L 84517 6767790170073118 84517 84517) (L 28088907 8739906291539008 28088907 28088907) (L 28628523 31993174126 28628523 28628523) (L 12528862129176 8315767530480688 12528862129176 12528862129176))) (N (N (L 99987 13426115510326 27968708676 99987) (L 29655601 8950871865464872 29655601 29655601) (L 15421268400328 14526155098132 15421268400328 15421268400328) (L 124531 23661142036 124531 124531)) (N (L 27417449604 6766964731039768 27417449604 27417449604) (L 7664849433 32260022326 7664849433 7664849433) (L 104091 19094576136 104091 104091) (L 64123 25543343160 64123 64123)) (N (L 6054836709384 7895338547451928 6054836709384 6054836709384) (L 38467 8742241143152692 38467 38467) (L 8601235784829092 25543383102 8601235784829092 8601235784829092) (L 198969 26349701156 198969 198969)) (N (L 5299825683971458054 7050089782607902 5299825683971458054 5299825683971458054) (L 14516525636 7895482428857416 14516525636 14516525636) (L 16806894125 64034932 16806894125 16806894125) (L 21918930974 8316592164207664 21918930974 21918930974))) (N (N (L 51718789 17343120734272 51718789 51718789) (L 8527149196461202 13218315528236 8527149196461202 8527149196461202) (L 60951 29979923498 60951 60951) (L 32828005 25540197396 32828005 32828005)) (N (L 20996110 17337741760536 20996110 20996110) (L 16541227 33338486856 16541227 16541227) (L 13043806288 5851894024521736 13043806288 13043806288) (L 34023008957 51462212 34023008957 34023008957)) (N (L 12624604174 8883524630278168 12624604174 12624604174) (L 19172871 8880230121902134 19172871 19172871) (L 8671741968485542 12116944773158 8671741968485542 8671741968485542) (L 204131 8317827772620838 204131 204131)) (N (L 14103629321 8739764289181726 14103629321 14103629321) (L 8318657665534092 8739907902151756 8318657665534092 8318657665534092) (L 17349179197644 6697281838933006 17349179197644 17349179197644) (L 15419376713758 13080607617074 15419376713758 15419376713758))) (N (N (L 10760713 17482160576579 10760713 10760713) (L 32932981427 14183613110316 32932981427 32932981427) (L 8670640303869078 28369314866 8670640303869078 8670640303869078) (L 126583 43073572 126583 126583)) (N (L 27157 7190001832978456 27157 27157) (L 17062723127 33885845616 17062723127 17062723127) (L 120549 16792820967432 120549 120549) (L 34291441343 12942121653284 34291441343 34291441343)) (N (L 30241275545 15414394378270 30241275545 30241275545) (L 3665232767780872 8953897401511990 3665232767780872 3665232767780872) (L 32407669449 13492676495408 32407669449 32407669449) (L 200053 44593194 200053 200053)) (N (L 31317118601 44062760 31317118601 31317118601) (L 107089 8883531878035534 107089 107089) (L 16524813913294 12253580518420 16524813913294 16524813913294) (L 27700010028 31724722232 27700010028 27700010028)))) (N (N (N (L 71301 62998128 54622288 71301) (L 14642600485 8949360036965416 14642600485 14642600485) (L 29672017 29980432446 29672017 29672017) (L 32409246417 11702189970452 32409246417 32409246417)) (N (L 40704651 6414433812757528 40704651 40704651) (L 16930540709030 26890768436 16930540709030 16930540709030) (L 32029770 64071284 32029770 32029770) (L 8330924830776 25279152176 8330924830776 8330924830776)) (N (L 48049811 8457463871340568 48049811 48049811) (L 8740433968 8739492364062772 8740433968 8740433968) (L 30722629 13076601535508 30722629 30722629) (L 200999 16239836557348 200999 200999)) (N (L 5263726380768838660 7893690085304350 5263726380768838660 5263726380768838660) (L 54368971 8881880731533376 54368971 54368971) (L 65919723 14319189270590 65919723 65919723) (L 13765812719640 13080339181616 13765812719640 13765812719640))) (N (N (L 9703941 17068650459190 8389851421921360 9703941) (L 32262677160 47212588 32262677160 32262677160) (L 16522794080456 28363014180 16522794080456 16522794080456) (L 65924851 8597238751192084 65924851 65924851)) (N (L 27824823947 7892864646271000 27824823947 27824823947) (L 8739121689 26893914176 8739121689 8739121689) (L 66437853 19899885576 66437853 66437853) (L 66451187 32791128120 66451187 66451187)) (N (L 29167530645 8950869717981208 29167530645 29167530645) (L 100933 8953897133076532 100933 100933) (L 31252071 32791140468 31252071 31252071) (L 209815 32792176676 209815 209815)) (N (L 15828072088710 8738939655454750 15828072088710 15828072088710) (L 31863445133 8951013599386696 31863445133 31863445133) (L 6561189211801688108 11291506264078 6561189211801688108 6561189211801688108) (L 12391424747550 26352846896 12391424747550 12391424747550))) (N (N (L 18616839 17480969944128 18616839 18616839) (L 7664330277 13768341875756 7664330277 7664330277) (L 111303 15348380230704 111303 111303) (L 33484564149 8601224480872468 33484564149 33484564149)) (N (L 13380115 25809682456 13380115 13380115) (L 16390841386 33339535436 16390841386 16390841386) (L 30257029793 6203875186985992 30257029793 30257029793) (L 34019326653 16248977021032 34019326653 34019326653)) (N (L 21650814615 6415121812836382 21650814615 21650814615) (L 60661447 8739767510407222 60661447 60661447) (L 15194165801 22853742634 15194165801 15194165801) (L 202089 12942928535594 202089 202089)) (N (L 7661177353 8739901728136222 7661177353 7661177353) (L 14918915599 8881882342146124 14918915599 14918915599) (L 17074802255 14318921359374 17074802255 17074802255) (L 17343522076702 13081980206130 17343522076702 17343522076702))) (N (N (L 4758337233296296964 17072546181216 4758337233296296964 4758337233296296964) (L 25414683285 17482160576556 25414683285 25414683285) (L 62041 55408696 62041 62041) (L 33353319 22322114598 33353319 33353319)) (N (L 20440228996 8738114216421400 20440228996 20440228996) (L 33324575 34157427836 33324575 33324575) (L 120551 8176261622958088 120551 120551) (L 17556546632894 6274934884556836 17556546632894 17556546632894)) (N (L 30107057304 17475986544670 30107057304 30107057304) (L 28104297097 8458018995867712 28104297097 28104297097) (L 33483510473 23927484466 33483510473 33483510473) (L 199555 16243074062378 199555 199555)) (N (L 31319216777 26887622696 31319216777 31319216777) (L 21274189 8883534293954656 21274189 21274189) (L 123505 14315164835860 123505 123505) (L 32263430188 16380765699128 32263430188 32263430188)))) (N (N (N (L 71303 66143868 61962348 71303) (L 12868137 8457466018824232 12868137 12868137) (L 30253883081 32804509812 30253883081 30253883081) (L 32409232049 8596688995374100 32409232049 32409232049)) (N (L 44899979 7892177451498520 44899979 44899979) (L 8668436843023510 33333243956 8668436843023510 8668436843023510) (L 128733 18826162184 128733 128733) (L 33484826856 46219312 33484826856 33484826856)) (N (L 6414433838244998 7191376222523416 6414433838244998 6414433838244998) (L 25954181793 8739767241971764 25954181793 25954181793) (L 61196997 38869012 61196997 61196997) (L 197931 14318927126564 197931 197931)) (N (L 12392097727620 8949221255833630 12392097727620 12392097727620) (L 61707915 8883529998987328 61707915 61707915) (L 62772939 16244139939908 62772939 62772939) (L 14178129583128 16791205081136 14178129583128 14178129583128))) (N (N (L 37032581 17479207781942 32810002536 37032581) (L 32262677160 53516332 32262677160 32262677160) (L 30706197 55408800 30706197 30706197) (L 125557 16237689073684 125557 125557)) (N (L 27686409350 12389920561176 27686409350 27686409350) (L 16255314457 32262643776 16255314457 16255314457) (L 48719 12116138418184 48719 48719) (L 17488635880682 27966652496 17488635880682 17488635880682)) (N (L 14864921996436 8951007156935704 14864921996436 14864921996436) (L 27567426181 7261199237939254 27567426181 27567426181) (L 64869095 12254115292196 64869095 64869095) (L 206149 12254361707558 206149 206149)) (N (L 6587436581 7261745772531742 6587436581 6587436581) (L 31864494733 8952250549977160 31864494733 31864494733) (L 34020383461 16789064443918 34020383461 34020383461) (L 13216058474526 8319478382252080 13216058474526 13216058474526))) (N (N (L 52236935 17069324955720 52236935 52236935) (L 15717393957 17066889341996 15717393957 15717393957) (L 126675 14526162438192 126675 126675) (L 33484556981 11429486808100 33484556981 33484556981)) (N (L 47003283 30104666136 47003283 47003283) (L 66158781 33340059726 66158781 66158781) (L 15491736383648 12942919622664 15491736383648 15491736383648) (L 17419644025020 62472302 17419644025020 17419644025020)) (N (L 25677872791 8948396622106654 25677872791 25677872791) (L 9816541705 8880642438765622 9816541705 9816541705) (L 6489412817325690920 14316504916010 6489412817325690920 6489412817325690920) (L 199021 12254898578474 199021 199021)) (N (L 14107828777 8881876168130590 14107828777 14107828777) (L 32132931275 8883531609600076 32132931275 32132931275) (L 32409245391 49355790 32409245391 32409245391) (L 13426111840296 7331430006815794 13426111840296 13426111840296))) (N (N (L 27017941637 17347424090208 27017941637 27017941637) (L 12943601780884 17482429013036 12943601780884 12943601780884) (L 25473561 31193921640 25473561 25473561) (L 66974455 16789874468902 66974455 66974455)) (N (L 24199113348 7049401782529048 24199113348 24199113348) (L 34276212383 7893830477048884 34276212383 34276212383) (L 124651 31979527176 124651 124651) (L 206083 8174890991509540 206083 206083)) (N (L 18979 26885001246 18979 18979) (L 8177645701663940 7262025213843520 8177645701663940 8177645701663940) (L 8742248285587656 46733362 8742248285587656 8742248285587656) (L 13421544225816 8598066337709098 13421544225816 13421544225816)) (N (L 15966585310344 34135407656 15966585310344 15966585310344) (L 15192072783 28369293320 15192072783 15192072783) (L 15195755089 16789066016788 15195755089 15195755089) (L 47269428 54566968 47269428 47269428)))) (N (N (N (L 75403 14044992935988 8601230118017086 75403) (L 29647405 7895065817026600 29647405 29647405) (L 32401365705 14522128550932 32401365705 32401365705) (L 32407659185 12942922768404 32407659185 32407659185)) (N (L 37033092 8947708622027800 37033092 37033092) (L 16255315509 26891292726 16255315509 16255315509) (L 108235 11014210853896 108235 108235) (L 33484296408 15966851354674 33484296408 33484296408)) (N (L 3851651917832 8739488605966360 3851651917832 3851651917832) (L 25953919136 8951010915032116 25953919136 25953919136) (L 62245541 23664334896 62245541 62245541) (L 201009 49367076 201009 201009)) (N (L 15692243223684 7893827524258846 15692243223684 15692243223684) (L 14649955909 7895344989902920 14649955909 14649955909) (L 8812479994762410 16248971778152 8812479994762410 8812479994762410) (L 17068642594840 16243075635248 17068642594840 17068642594840))) (N (N (L 39131781 14044585826368 39131781 39131781) (L 24609384083 65073196 24609384083 24609384083) (L 45639 55396388 45639 45639) (L 32830069 16243068295188 32830069 32830069)) (N (L 21241353 14176633772056 21241353 21241353) (L 16255308313 27432884296 16255308313 16255308313) (L 114383 15964429144072 114383 114383) (L 32830572 96416 32830572 32830572)) (N (L 41760403 8952244107526168 41760403 41760403) (L 15694935983236 8950049110786102 15694935983236 15694935983236) (L 62770887 14315699609636 62770887 62770887) (L 209227 49368102 209227 209227)) (N (L 7663276583 8880226900676638 7663276583 7663276583) (L 8318658068976836 8883531072729160 8318658068976836 8318658068976836) (L 8882986311862476 12942115886094 8882986311862476 8882986311862476) (L 13770109259806 8601228238968880 13770109259806 13770109259806))) (N (N (L 52252295 16520106008652 52252295 52252295) (L 15718443541 16519547359276 15718443541 15718443541) (L 114327 16795918460976 114327 114327) (L 17350658483380 22053679140 17350658483380 17350658483380)) (N (L 13906453 34131213336 13906453 13906453) (L 17071671 33344778336 17071671 17071671) (L 54887 35680264 54887 54887) (L 8743776992318 8174203796737060 8743776992318 8743776992318)) (N (L 7824008820896910 13215362734110 7824008820896910 7824008820896910) (L 14114132489 8881879389356086 14114132489 14114132489) (L 32407670441 12255725904944 32407670441 32407670441) (L 197999 25277526058 197999 197999)) (N (L 22726658697 8953344424468510 22726658697 22726658697) (L 8389164252632262 8741145121177678 8389164252632262 8389164252632262) (L 34288293583 11291507836948 34288293583 34288293583) (L 24201947180 8601228507404338 24201947180 24201947180))) (N (N (L 13766479907972 17487010528368 13766479907972 13766479907972) (L 8597930391455892 17074673999916 8597930391455892 8597930391455892) (L 59093705 108220 59093705 59093705) (L 64874167 25277579306 64874167 64874167)) (N (L 8138259 8456776676568088 8138259 8138259) (L 17480567057566 7050092735397940 17480567057566 17480567057566) (L 124579 37296142 124579 124579) (L 200969 12254093272100 200969 200969)) (N (L 84643 33327476766 84643 84643) (L 8177645701663880 8880506341988416 8177645701663880 8177645701663880) (L 8742248285049000 71736 8742248285049000 8742248285049000) (L 26212325400 31720003626 26212325400 26212325400)) (N (L 44909706 8738116363905064 44909706 44909706) (L 15187876425 58540172 15187876425 15187876425) (L 15195230769 6274108103346196 15195230769 15195230769) (L 50364451 64022584 50364451 50364451))))) (N (N (N (N (L 9735 54101582 51476548 9735) (L 6588487205 7893828866436136 6588487205 6588487205) (L 15192072777 58529848 15192072777 15192072777) (L 7780092125232 8596276678510612 7780092125232 7780092125232)) (N (L 19668491 10878089968664 19668491 19668491) (L 8470687271 17488603052076 8470687271 8470687271) (L 65385113 16385220598864 65385113 65385113) (L 127609 44646442 127609 127609)) (N (L 40185479 7190826466705432 40185479 40185479) (L 8740433968 8879680097648692 8740433968 8740433968) (L 30726757 12251967808532 30726757 30726757) (L 207141 23933772836 207141 207141)) (N (L 7125357093 7049265148880926 7125357093 7125357093) (L 20223499 8880643780942912 20223499 20223499) (L 29152811 32798480500 29152811 29152811) (L 13424765463576 8597242509288496 13424765463576 13424765463576))) (N (N (L 6836920372497540 13770115551286 31189946436 6836920372497540) (L 10703754299201576 8881877510307880 10703754299201576 10703754299201576) (L 16520780028104 16246155302932 16520780028104 16520780028104) (L 30729779 12251945788436 30729779 30729779)) (N (L 53549700 7048439709847576 53549700 53549700) (L 16255315497 33333768246 16255315497 16255315497) (L 128667 11015016163336 128667 128667) (L 33355379 27959271480 33355379 33355379)) (N (L 21649239701 8458288505067544 21649239701 21649239701) (L 101059 8882978632556596 101059 101059) (L 118375 26348689476 118375 118375) (L 201017 27960320036 201017 201017)) (N (L 31052354215 7190827272011806 31052354215 31052354215) (L 28105348805 8458432386473032 28105348805 28105348805) (L 15195216429 11015017736206 15195216429 15195216429) (L 26213898270 8598067143015472 26213898270 26213898270))) (N (N (L 51726981 17343530989632 51726981 51726981) (L 16654319568018 15417347172396 16654319568018 16654319568018) (L 8121537825814 16797527500842 8121537825814 8121537825814) (L 32827957 8599300335509524 32827957 32827957)) (N (L 10750008328 17475181238296 10750008328 10750008328) (L 32013362 33875359816 32013362 32013362) (L 13043806288 6203737748031496 13043806288 13043806288) (L 34023004861 15970877886544 34023004861 34023004861)) (N (L 12632735254 8953893374980120 12632735254 12632735254) (L 5876288089845695494 8950598866604086 5876288089845695494 5876288089845695494) (L 119401 13079017454630 119401 119401) (L 207203 8390120662685734 207203 207203)) (N (L 7663276581 8880501778585630 7663276581 7663276581) (L 8318658068973708 8880645391555660 8318658068973708 8318658068973708) (L 17349582637260 13075775778830 17349582637260 17349582637260) (L 16518888349726 16241715605554 16518888349726 16518888349726))) (N (N (L 19149321 17482178690124 19149321 19149321) (L 24340417173 15420568410156 24340417173 24340417173) (L 111193 16247773780018 111193 111193) (L 33354359 11704633152550 33354359 33354359)) (N (L 24333593235 7260370577680408 24333593235 24333593235) (L 17062723103 34154282096 17062723103 17062723103) (L 124645 49352712 124645 124645) (L 17557085609182 6696735035905060 17557085609182 17557085609182)) (N (L 30249665183 16513910200350 30249665183 30249665183) (L 31327621831 7191381591232576 31327621831 31327621831) (L 32407669417 16241455585328 32407669417 32407669417) (L 205173 13494294972458 205173 205173)) (N (L 23800924809 12392068044840 23800924809 23800924809) (L 10892384841 8742247048732768 10892384841 10892384841) (L 17487022118094 21513662484 17487022118094 17487022118094) (L 30107549740 32798468152 30107549740 30107549740)))) (N (N (N (L 75397 62971971 16798740179048 75397) (L 14508120612 7050091124785192 14508120612 14508120612) (L 28105874121 28371392580 28105874121 28105874121) (L 32409246385 12942117458964 32409246385 32409246385)) (N (L 44898955 7047752515075096 44898955 44898955) (L 16930540709014 27427641396 16930540709014 16930540709014) (L 114397 10189308700680 114397 114397) (L 8330921685048 15966582919216 8330921685048 8330921685048)) (N (L 41758343 8738938850148376 41758343 41758343) (L 17068080 8880229853466676 17068080 17068080) (L 26511909 14313552125972 26511909 26511909) (L 202023 16789594468388 202023 202023)) (N (L 5263726381305709572 8456640042919966 5263726381305709572 5263726381305709572) (L 61709003 8742242753765440 61709003 61709003) (L 62248651 16243334633534 62248651 62248651) (L 13770107686936 13492657614896 13770107686936 13770107686936))) (N (N (L 18092549 17341778556982 8390126299830352 18092549) (L 63005352 47737900 63005352 63005352) (L 108227 29973626916 108227 108227) (L 64874163 23929578516 64874163 64874163)) (N (L 27824823943 8737289582694424 27824823943 27824823943) (L 16257413685 27430787136 16257413685 16257413685) (L 66435789 11291504691208 66435789 66435789) (L 66451179 81976 66451179 66451179)) (N (L 29167530633 8458425944022040 29167530633 29167530633) (L 20222533 8954172010985524 20222533 20222533) (L 29150791 82060 29150791 29150791) (L 198981 6274522836128806 198981 198981)) (N (L 8104935117636742 8879677144858654 8104935117636742 8104935117636742) (L 29717011141 8459669337063496 29717011141 29717011141) (L 34020383467 11428945218574 34020383467 34020383467) (L 12528863702046 8177091625394224 12528863702046 12528863702046))) (N (N (L 10231303 14045667956808 10231303 10231303) (L 7664330261 14180660309036 7664330261 7664330261) (L 126681 28366106672 126681 126681) (L 34021435061 31714236436 34021435061 34021435061)) (N (L 40708755 26883428376 40708755 40708755) (L 34007775925 33876408396 34007775925 34007775925) (L 30255981217 8174200038640648 30255981217 30255981217) (L 17419646130396 16798732839016 17419646130396 17419646130396)) (N (L 21650814607 6766965536346142 21650814607 21650814607) (L 54365831 8880504999811126 54365831 54365831) (L 16267907625 25277569066 16267907625 16267907625) (L 204137 6697148158074922 204137 204137)) (N (L 14107824677 8880639217540126 14107824677 14107824677) (L 3876751318750278 8742244364378188 3876751318750278 3876751318750278) (L 12886153900119142 15968188813326 12886153900119142 12886153900119142) (L 17476666063902 14318930796594 17476666063902 17476666063902))) (N (N (L 22722974343 17347405463587 22722974343 22722974343) (L 32932981413 15420836846636 32932981413 32932981413) (L 45593 31733897272 45593 45593) (L 33353271 25276530726 33353271 33353271)) (N (L 24199113362 8878851705825304 24199113362 24199113362) (L 17062194719 6767930561817652 17062194719 17062194719) (L 124647 26342361096 124647 124647) (L 8989227831901374 12116654317604 8989227831901374 8989227831901374)) (N (L 15418974878872 24200636446 15418974878872 15418974878872) (L 31325522569 8739493974675520 31325522569 31325522569) (L 33483510441 25279666226 33483510441 33483510441) (L 201607 16792829880362 201607 201607)) (N (L 12117354301576 30108860456 12117354301576 12117354301576) (L 13040393801 8883536441438320 13040393801 13040393801) (L 15195757161 15964432289812 15195757161 15195757161) (L 33874049068 49839160 33874049068 33874049068)))) (N (N (N (L 75399 66160252 62486638 75399) (L 15179471401 8738940997632040 15179471401 15179471401) (L 32401366729 108172 32401366729 32401366729) (L 32408720081 22855832596 32408720081 32408720081)) (N (L 44906123 8455127409114136 44906123 44906123) (L 8739122741 33870116916 8739122741 8739122741) (L 113307 14312477335560 113307 113307) (L 33484826840 23932727346 33484826840 33484826840)) (N (L 78361 7261744967225368 78361 78361) (L 25953657505 8880504731375668 25953657505 25953657505) (L 61196965 22053722148 61196965 61196965) (L 203051 15968194580516 203051 203051)) (N (L 15692244011682 6767927609027614 15692244011682 15692244011682) (L 8247326714725514 8953898743689280 8247326714725514 8247326714725514) (L 62772907 51451972 62772907 62772907) (L 15415080173592 46166064 15415080173592 15415080173592))) (N (N (L 39129733 17480967322678 39129733 39129733) (L 91699 54041644 91699 91699) (L 30453828 28374548560 30453828 30453828) (L 31779443 16787446984724 31779443 31779443)) (N (L 27690344074 12527360038936 27690344074 27690344074) (L 8739115545 33336389696 8739115545 8739115545) (L 65119 12253577372680 65119 65119) (L 129661 31187877992 129661 129661)) (N (L 14863981684872 8459662894612504 14863981684872 14863981684872) (L 15695473642178 7894517940256822 15695473642178 15695473642178) (L 61198023 22048436260 61198023 61198023) (L 209221 13078997004326 209221 209221)) (N (L 7661178405 7895064474849310 7661178405 7661178405) (L 29715958413 8742243827507272 29715958413 29715958413) (L 32408718029 42015758 32408718029 32408718029) (L 13215363530782 8389847126954032 13215363530782 13215363530782))) (N (N (L 43851399 17344202864712 43851399 43851399) (L 15717393941 17341768297516 15717393941 15717393941) (L 108183 14527773057072 108183 108183) (L 34021427893 11704364717092 34021427893 34021427893)) (N (L 7400970914441363 32252157976 7400970914441363 7400970914441363) (L 66157236 33876932686 66157236 66157236) (L 15491736379552 8174887233413128 15491736379552 15491736379552) (L 17418838718652 64045172 17418838718652 17418838718652)) (N (L 25677872783 41441310 25677872783 25677872783) (L 14114132549 8951011183467574 14114132549 14114132549) (L 6489413298765205544 16240650278954 6489413298765205544 6489413298765205544) (L 200045 6697285597029418 200045 200045)) (N (L 14105727497 8952244912832542 14105727497 14105727497) (L 28105870991 8953900354302028 28105870991 28105870991) (L 34288819943 27954552846 34288819943 34288819943) (L 13770111881256 8316592432643122 13770111881256 13770111881256))) (N (N (L 27022144137 17484863044704 27022144137 27022144137) (L 16792832795812 16522768597036 16792832795812 16792832795812) (L 31765065 31730792556 31765065 31765065) (L 65400551 12117486886954 65400551 65400551)) (N (L 77335 7190139271932952 77335 77335) (L 34275683999 8738255413472308 34275683999 34275683999) (L 120515 32784836616 120515 120515) (L 208131 8315628480913444 208131 208131)) (N (L 20003 27421874206 20003 20003) (L 7614145052117128 7895343916161088 7614145052117128 7614145052117128) (L 8742248285587624 25538100280 8742248285587624 8742248285587624) (L 11566789447704 25545964586 11566789447704 11566789447704)) (N (L 15966585309320 6767791512250408 15966585309320 15966585309320) (L 25469519 28358809620 25469519 25469519) (L 15195755057 42018836 15195755057 15195755057) (L 51210292 60870712 51210292 51210292)))) (N (N (N (L 83595 15419382480948 31725246526 83595) (L 17064489 8739490753450024 17064489 17064489) (L 32405562061 14523470733332 32405562061 32405562061) (L 16593399697616 6697145205284884 16593399697616 16593399697616)) (N (L 27417449604 22588444696 27417449604 27417449604) (L 8739122729 27428165686 8739122729 8739122729) (L 128723 12938356202504 128723 128723) (L 128635 16241729263666 128635 128635)) (N (L 6050675173384 8880226095370264 6050675173384 6050675173384) (L 25953394848 8459666652708916 25953394848 25953394848) (L 64342725 23932770354 64342725 64342725) (L 203057 8316590553594916 203057 203057)) (N (L 10347921624810502 8456777481874462 10347921624810502 10347921624810502) (L 14651005509 8458294947518536 14651005509 14651005509) (L 121453 60889192 121453 121453) (L 17343520503832 16792831453232 17343520503832 17343520503832))) (N (N (L 43326085 14044996081728 43326085 43326085) (L 32662973107 66123820 32662973107 32662973107) (L 61017 58542116 61017 61017) (L 16808995381 16792824113172 16808995381 16808995381)) (N (L 21258767 15413589071896 21258767 21258767) (L 5624718865320142888 27701320776 5624718865320142888 5624718865320142888) (L 130783 16239307053064 130783 130783) (L 16809257068 16243339876414 16809257068 16809257068)) (N (L 41760395 8742237385056280 41760395 41760395) (L 15695472854148 7191380249055286 15695472854148 15695472854148) (L 62770855 16239844972580 62770855 62770855) (L 207763 8386959566732326 207763 207763)) (N (L 6587436553 8950595645378590 6587436553 6587436553) (L 7754883078391948 8954174695340104 7754883078391948 7754883078391948) (L 17349582640356 12942921195534 17349582640356 17349582640356) (L 14040692201502 31721576496 14040692201502 14040692201502))) (N (N (L 6977933276680327 17069861826636 6977933276680327 6977933276680327) (L 15717386773 17069305270316 15717386773 15717386773) (L 126663 16797529073712 126663 126663) (L 17075377129652 15964972306468 17075377129652 17075377129652)) (N (L 12821 6415945641256984 12821 12821) (L 17071647 33881651296 17071647 17071647) (L 58983 13494286059528 58983 58983) (L 4476814898019390 22323153956 4476814898019390 4476814898019390)) (N (L 7824008820894862 13765120645150 7824008820894862 7824008820894862) (L 3665232767781956 8952248134058038 3665232767781956 3665232767781956) (L 33481412297 23659049008 33481412297 33481412297) (L 205711 13079533875242 205711 205711)) (N (L 31317118629 8883525435584542 31317118629 31317118629) (L 7825252091006094 8742244632813646 7825252091006094 7825252091006094) (L 34288291535 11428946791444 34288291535 34288291535) (L 26219669548 31722100786 26219669548 26219669548))) (N (N (L 7048439726935172 17350636927096 7048439726935172 7048439726935172) (L 16792832788628 17349552955436 16792832788628 16792832788628) (L 65389273 114364 65389273 65389273) (L 66973415 13491876431914 66973415 66973415)) (N (L 8138247 8738251655375896 8138247 8138247) (L 34141732510 7190830224801844 34141732510 34141732510) (L 8530729332999330 21513705492 8530729332999330 8530729332999330) (L 206089 12943195399204 206089 206089)) (N (L 85667 33864349726 85667 85667) (L 8177645701662856 8950875086690368 8177645701662856 8177645701662856) (L 120427 26356029508 120427 120427) (L 42807320 32793749546 42807320 42807320)) (N (L 61429410 8878853853308968 61429410 61429410) (L 21273161 28363003940 21273161 21273161) (L 15195218481 11289873106964 15195218481 15195218481) (L 50415168 49903678 50415168 50415168))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (packedGroup 6 0x519ad58cfe2b220c92be8c992c545ac56e155916902cc0b205a6323115a3227c6633b4f2843e7cb59a74f2810266980ca03491718cdc06a04e6333256840b25d82ca24089a9092c302102423b092888208e632f349a242872632b236a2d18c9ca9e23b80d21a087e61b1632351785ca520631f22888c634b631b2578b72367631733b8ab634963132328d262b686a18c3c95e367630b25f8cea37462fb368a2fa34b630711094758c0c43e18762ff237a29d8becb6a2d7a2558bdc95e36a62f316f86118bbc5da8bac96e0a362e725b8db58b8ca921b162df31a8da18b6c71a25462d72598d4236d62d3072851b3218875145c51623185198b1c8da8b162cf3528c7f31f8d758b2cd028a9c97e8a962c731e88758b0c96e8afccce1708d5236d620724b891e88162bb197886d8adccf633f89fd8acc97621088fa26862af06fa2ab31ea2018a9cd5637462a303382458a7c1be090607f25c85de81f629b167863d8a5c8e626462932598cd235485d636d628f16e86118a2c472163628781e804d8a0cd5a369627f33c8d2d89ec95620f89a189dcac689a89fd89cc88608f626f033823d89acb5e3578d9d899ca2e0cb6263350a1db176a1d9897c982178a25e02882bd897c982178a20a86c827a013625b323a201895ccee33989fd894c5aa75e624f2ed87b9892c97e17a82b62538dd1891cd6635889fd890c8623588c6588fca222df61a72c58c16869623b0688481041c1f20a34103040801604162372568da5872cac687262330519b1188bc4727e9622b3268caa27f621b33a897e3258ca2355a219889c1be21d62232898cc1887cd4a35d621b373a2172e98bae27f62132438269883c96e26461db25ba1d9882c982178a20708882b5871c90e8716203237887587fc9062b68d3587ec95e2dc8da987dc96e33785ca36d61f3352a1ef11c85d216361d725da1d587ac6921be61e725c85be0a361d3243a1d1878c5aa32985a1877c8d221d61db0a3888a36d61d723fa1bd874c2c60828269873ca6637361cb33a897e2ad89fe3598ba637361c70848269870cc9632889fd86fc95a26a61bb0848d0214761b73508d751cac72a25461b309f82b50c5c0660c54a870478bd12a0ca862a088c986bcd0237461ab27c89da0298359869ca222e044070c08405868cb22101c11e101615b29ca159867cd9228c8b89866ca7e2f1619704b8951053ca323694147051801a053548b24188c94f3d48a521853e4f361932c883fd861c306861618f29c83c684460fb226889e83e618b2998bc5861c1a2135a115860c10a0fd617f33c89062b98d3185ec12a1004e6b39f8e6985dce1638161731d68776254616f068807a075616b0c189da27a836200b8491859c5be16e9305858ca262bc60db02281e534ec08a8364d2b34a889e34e4e9b3b48e99857cb162df615b02b8361855c95e369615338b8de6843614f27a8bc5378cde2004614b28e8b7d3b2ceca3b78e9519fc64e1dc867d391c2fa02184da0ce4daf3b68e45368cda224a8dad851c64e19f614302e88c984fca662bc4ecf3af8ecd84ec2fa01f8329844c0ae0d64eb70bea1112e3c2fa2e34df337c8eb5385ceda38561370be808e2918335387ceaa2d64de73798e1d84cc65202c87b629e86a184bcb1a2c7895184ac44e3858eda38d448b0be8a42315833a00784891e3c3b60bea12a0cc89c6272878d84ac016006835a2768401392ce463b68e49849c2fa1308b8d848c64e0238a4619d4e2b193808e29186791bfceda38a400f0bd838614286fe00384751e3c35a00a84011e0c78e2498781847c2fa0238a460cc611b3ac8e0b3b48e0904ccb3604c8405845cc5612361132908c56123801e0ce4b8f120848600789ce0ce4b872e189ca2e3610f0bc809e0d141732998ae905bc16e00a8171841e106843973e1f6974d843c80a1fc9735842c5721518576451610720587fe1f99785840d1da033961983fc0962958345102cb2210260fb25d899e37389461ee4afb447912e2a491312bdcafa2718af583dc44a46b59930e0836a66460f325d88fe26a60ef25d88221c687bd83ac11e04e581b2cb8bc9605d81660688c9839cb3210060e38358bc1316c8ca2548c5a27f8d6634260df09f804d1bfca560d246f31bf889a1bc60db1938a3e19f60d72ca8b2625460d3242826d2acc90a09c4aaf2ac89b62ab60cf1c18741832c2fa0bf83e5831c97e2328dc625460c323e897620aa0ba24989a182fc97a1a4871a20787bd82ec69225d882a1ef60b725d883625589a182cc71a1de60af65c9962142996d82acc621234bd32cb84092f3cbd22768bcd829c90e09c427725c8291098c2762288261828c12e101609f2ee8169826ca262ba60972d9a0932dd89fd821c972821608f22f889e822c0ee1bd6087171a07d820c966234899159ce086820967214d9609821d21e47f852e4766083156854257b607f080828d262c96620688ea262607b04681222546077068848981cc2ea0c5606f01e813d) (packedGroup 6 0x25d89ad26ac97626a49a725d89a5268c976268435b0bf83590d5c2fe0d543530bf83511cbc6561cb4673193867119dc64e19d47bf25e87bd26cc97626c46a319486a10ffc3020ff44030c084011f0c97a1f047bb25e87b91f1c97a1f14ddf25f8ddd373c97e3734dd725f8dd5123c30612344930c18491120c30612044870c1848581dc30681d63d3084a0a50afc9820af42b326082b10adc9820ad42bb26082b9374c97e3744ddb25f8dd9878c8fa87863cf355a3098f2c5e68b2624333da241868c302868618f0bfa18d04cc30204c60b723ea0b58f1cd2e34aa316339a2758f0cd663588bae872a22a34a42c326082c18eec1f68edc8ea09163af1c687858eac9068e8cada349637301a80f18cec5ee88161cf33fa1cd8c9cd5686b4b5f2d7a2b58c0c97a1a488c98a7c4ba12f9e118a5c22214758bb21a98b989ecc8e35d61e325d895620d89a57c8c976241884226c54bb323a351523cc6a34a52bb25da27945aca2e2bc4fbb084826d2bdccea34b8d36326a1c9116c1260a042934f294622bd845a0a4948e23f89064ae410725c81050a4d3ca51882922bda37211aa339116caf68788d560a494624f289863eea30a16d845a45a890652e853e15b916e460a1ae11082de74a54bb8e891828f094b945acd563eea30a16d916a8c1860d3eee2968dc8fb92bdc29251893ca52388ce24389022428af626494f253b85722a5844211a9f218a5e39e53e62670bea265523c292878a29633a845a51893ca523a29e1109f418a7c29251d629751893ca8c0857251e61e30a494624f2a3268a5a29e23388fe878629f4f294620a4a3268a5916a8eb62978dca3aa8a54d1f347888a8a763ab8dca3b58e8c442183632751893ca820a3262438902242a3a98c9e0820a494624f2a3ba8f1853e155a3a28cca30611aa3261709f527d085fa33c948d8e8d3ca53ba3a253d63c7518829282093ca8f1950253d84428cc92da16f860d8f1d3ca5188292820a3ba17094728cca30611aa3c617e9f198f1ccf25239f158eec29251893ca8eb8572542a3a253e63af51882928eb63b78b08fba53e63af4f2a29617086118e8c4428d5c5c2185633f3578d5a27f62975408fbb110861d0a4c2923ee88ce243946223f93ca878c90626492b9669c1be21c54b78cf8d294aed4b645f8fbf035856e8ef4fbb51882924ae93ca6698d5633a897e373855634b8ca63258ca23ee8fbe88559a70a492ba33aa3921689fd1523e1e234b53cf2daa3ad4aed2ba8af82922b694624f2a3828e293ce66994f6523a38652853cf4f285564f359a72b6a38a66994b216ea3654aec29251893ca4ae916a8a5a35653194f646380d625d895a268883e040814664a635751885c251893ca0a4916a8d962fb23c824545ac53e15b916a8e5916d8a5e3c6669c5c266952bb0a494624f2a2964ae853e155a2fa25d895a268a33220f81468d585fa4f394b28e085c210f8c3a6b163570518cf28e58d361688c3a10f9ac18bed4b68e894a14aed3ca51882928a5a2fa53da3324ae92d98bed4620a485c28d5a2f98e8ccf28e58d2e523a32307288d68d762fb4f285fe8be843e8c8635751882928a5a33251c632752ca39652562978a599a652062fb8e585a27f1629717085ba53194b22388cf28e58d2e8d59495669cd52533c99221fa2e53f3cca68be42938e893ca51882928eda2963f399a64f24fcf355889e2258dce2ed8b9224094b63f38fd2537896a1a0a32653387ce1c1879d8c9cd56257a3258edc8ce8ee88fa264a3b58eee3ba8dca3c68b091868f094bd8f1d18e531a3c3035a3bf06f82398eec8ce24089928ea42938e882918edd4f68b094f18ecc8ea26442934f294620a499a78dc93ca10f845666963ab8ea94b50a4c2928e8e3a28af94718ebcb5e27f63a38e794798afc95a8ac429351893ca8e8829252d94be8cc85724af92bb16fa3650a4e2be25f94624f2a3ae25689a28cc88324ae89728ec94e216f82918ecc5722a7a3b2340a366171945d8eccd5625f8dce3088c2a10f9f218ebe3a251c636b13882698c9cb7287e8d9e1688c9e32ba2158afd4628e8a2be52fa2c253162bf4f294628ea897625689a28cc88324ae897216fa36a25ca2be8c994e98ead4f253d8a9e23b85723338d1d8e9c97686f62973559466259a2968ea8d0252a85ba8e963ab25f8dce2ed88e2259a29626387de53863a751e857218463a38e694be8e7c8e6264639b238899325989918e5ccf28e4cca634b638f23588758bacd5236dc96e1758cde36d620f176a20e220a2e98e2ccf234d638735485d68a263833298d2986bc98217ba1ad8dfccae367637b06e8c86880637725d82d626a637315c856e461636f06fa2018dad4e20a4c1560a4636710f860d8d8c6821b1635f31a88758d6c90e34b635731aa35307288758d3ccea34b634b19786bd37ac01239f8de92f4c3022f4634707c82418cfcc16368624f1a4a24d4aed2d24ae89764f28902268843e8cf92ce11a8a967dc8af682da343)) (q (packedGroup 6 0x3bd517345c8d0e52f8d5697754bf23781be256a49a21d8c6a3218da61679485527c1f223e89a220a828a527518b1678da545cc1f223781be256916e45ca26e52f517323e89a220a828a538516f07c88de06f895a902916e92194da21c865e531882a53a8e8945be3ce16d828d3bdc8fe95f4d170b3a5ee45b910e462a07e463a5fa82d91723458ef64614d172368c7a3348a9234565fb4628bda2e1a46e45d4ef723f8ef597be5f697b54af92694ad8aae2aa4b565f78ab947d97bc2ce97ba5f64b494ab81f94a997dc8fe92a92d64ad8d4291a895626888224b18b9636c646b4b58bda2e1814691a92c192ac8de06f81f281f824208f887603280ce31aa4a997bc2ce97ba5ea4b4a5f397394a997bd4b297392d997ac8fe23781be21d8c6a8d3648782d94c6393c0ce921457f03280ce15f86623988e4d979c07e04e65e3459a3b251c65df542a49a52c65db2888d2989ecd4289e64ab4f2a4aa52665d7461a5d331ea21d852cb2285265cf1748105972c92626865c78f29481970c53609065bf20987c196ec07685165b7195895196cca4232c65af114863196acb222e265a72ed87b995fcd5633aa3ce37386268d38d3636a8ca23258a6695f65a3323a21d967ccf28d385e634d8dd23768caa3beca668914ef73be8ef633aa4ba45b85e6966cdd2376a34e34d8d66358a5972998a2627f65938918dcd963c07e0ce658b2728401961ca3232f658328ca57f2c589fd95ecd022efa57195dcae634d54eb05594e992ac0c208da4aa8c16573179a246374656f0e49f2d95ace6e3846193032a1917d6df5a21a9c49959cbbe2ee89fd958cdce2e487a5957c27e05682b1956c6a22326053197a051955c1ca7206553352891994dc88e1b181ee94d64c79318e89953e07a04e4cb72778cb5952ca3e19b65471c88789950c20e03e653f045813994ec8be1be6537030827194cc21209c652f1a487b994ae0962dae33e367491724587452d7cb6a2d765271c18919948c08219c651f243a506946c8c609a65172b7a381944c082943ca3e19e650b05582751e7c6821e76507243a5032b78d3593fcade34a64fb19e8a361e164f702b836193cc8c634d60b3209a0b1387ce7a3874b072c1891993bccea34d64eb3a48aa1939cd56938ccea37364df1e981763034def337a3f9004cdee00464db2b589fd935c1ee3a264d3243826d933c8c609c64cb0828271931c8861e864c31f2898d92fc65a8c164bb174a3dd92dcb9692cc7a62218e8992bc69221464ab1968871929cb162e064a3197a0cd927c0a60f8649b07d85528bf649717b82b5924ca662f2648f19788713b4c1563b4648b176810536cccde36c648707c823d920c8c60ad62731b286c621aa27191fc7462458d7191ec22234085ee14764772518789916ccce916647307c828b055828991bc14691acb466d1646723c865e66964638cf8951917cd4236c645b2e58db1915c152061645322f8d35907c8f6907644f2518786912c77a0208679911c07a04e644333e847e319643f27fa43b1c98baa1ee64372c08a022a98b5a3968e9590ccd423338db190bc06e03d642b289a09a2778cb1909cd52908ccce8b9641f07d8552091641b01d8671905ca322df64130458149903c8fe26c640b23f89a1901c1f23a2640336389518b8c6828b863ff333a3fb350a2e58c1c9062b9a3061bd413704d804d331c71a1ee4cbb33189ce32e41af08581ad8fdca7e0d84deb37a8e758fccd0237463ef28a8675347c8f634763eb0238a460ce63e73558dcd1e7c7061e763bb0ef85218c1c8be34c62772b986f1897ca2a19b624f1a486e9864c54a8ee6183089a0ff02a88c9664cc6a2cf8d713b7cab689d428b25a82893b6c90e2bd4ed7088a25d3b4c5da09d4ec320ba24d3afc4268c1431728783153aec3028644eaf0bba1813a9c37e6644e8f0e2a0fd0cfc2ee0cf44770bd84750d1c2ee0d143430bb83410fdc2f20fd466319186610c4c2ea0c4431f0ba831d1e8c96a1e8499725989953a2c9720a2429725c829536ec96e36e4db325b8db136fc96e36f47a725a87a51e7c96a1e7431b0ba8319394ced23944e733b78e71398cede3984e5b3b78ead37bce5a37b4e873968ec139fce5a3a94e6f3968e6d1a3ce7e1a34dff39f8dfd338cebe3384e573af8e5539eceda39e4de33b68de13a0ceda3ae4ce33b58ce1270ce8a2704e7b3a089c139dce8e2704e733a189c11c5ce761c54def39e87151a3ce721a3401337b80118f8ca560d2c2ee0d263df080828f25c828d23ac8ea263c96626363db0ff89ea0fe803a12363d708282b5873c97e873638b243a38986cc98286c623b0c1a23986fc97e86f615b0bfa15985ec30285e61130bfa1112a1c3022a161170c1a1153adc4d23ad448b1348489839c30283960ab0c1a0a90cec2fa0ce43370be833519bc64e19b467b1938679319c86231960a30c0a0a106bc86606b432f0be832d0ccc2fa0cc432b0be83290d7c2fe0d743630bf83610fec3020fe49af) (packedGroup 6 0x8a988aa231889e355897e6b682c67c49afa14e9eee92e92b17d4c412998a60e6b95f13051895e81e813a01a807a09b5eef14e8d56375a66a7bb9eab17492dd6b6c59e8f29e0a7c444077d49eaa2cb84066b6660f2c58a3a99483398aac1de70684ae1299ec68aa9dc57c4df127f762ef10384127859fd61c29aed7c4d6c22d7a3ca167a62a7c4a2ee1629ec98bbdeaa7d4945a45988f607da60d7d4c40e1049dfa7e3870a6b65f13355a66a37556c3997862e8f2859e98a8d5637596c247ee66a47e56c38f2859e997862e2d7a62a7d485067c456b381ea4452d7c59e8f2a62a997862e7948b5e4cfdf127cb84a2127849a7e09c4a8f09df547edf027c6858a7a54b5f8f2a682997a686794a3ce8f28b5e5b096b20b482ce47e933e15a88f606ea3452d7cd56375a2a69a1889e8f28ff28bb8d9a2d78c1a26890558bbe686794859e8f3a3ca9a496b6236a2ee8d466933559e528f3a3ca2568d9e31a954e072a68f23688759a1de529a1a68b239a2d19a1e3ce8f2954d9a0c43a517667f0be83027755e538f2859e5445dd37749e521049df1997e65e3558dd699aa67d99ee676162a67999fdd821629d0d99edfde1269e4199ddeca1269dd599cc13299bcb2e828e0a22545eef7bba03f7d4840e1049e4280f870a6c9666b2cb83fd76cc38a76c66670f383294d0d32211c93417e4c5d27ed5f0b6a59a6a1059ae57acd1868ec94f1770ddc27ac9f0a1039e057acc4121059dd97a4c03a0795dc37ac9e921069dc1782de0a154853a4645e0b465856a5445bfb7e4a66678284ba6fe666712d84b27165f937e49c4e12f9df9998da6a1039ab9997e3ca167a62a750665b28e832d995c07a079665300880268ad64f729fa4f5993c806206924d992cdd63768cfe89166470519a5d990c082904663f047813d98ecc461ec8c4198dc9e227b8bc998cc36233f8a7e377662f10e9a3998ac4863188c5e37460df2b886f9087c2160af82ba087a0dd39de2b6376470b01f94fd1a3c11605a409b1c1870a2238e76026868d989c9461de48c322888c21bd66231de89468c65dcf1069dcd987c9ea32f62d7337a2d5085c27a08582b595ae56a19841af09e81ad986c03a10060932c5a091985c8d253966133239ca5983c1ba090660b1ec8851981c06a04f6603256a5878a98d5633d8da69618da997fd6c632395ed920e48226aa5fb22788a2892648324b892a17aa48297cc5ea37454ab25594a997bc1be6fb65e32cf8d79977cb46971cd4a35e65c323e884226c625b070a259962c9ea2e0657f9079ad192ac3fa913648722889a991ac5d24ca644f69c9ac21039a9d7b6c40e1069ed97cec4167ce641f1039ab18f0c0868edca420ce635f17585da4b862ef32195e91b8c0ce8ed46cf1b886ce2324a6f29b8a6a23262c723488de23592318aaca4232f592b80c9fa612a9e3953fca3a0ce54e307d8241530c01a10054bf20c89ad52bc11e96254ab20f89ad526c8fa26a548720689954adcdf22d6517306ea5c1031c0c64594fe38af895a20f8b72913a1f92dacb7282c40c751894c20b380c606f88de45c94aa8af8b6a5278fe24b492be4ad887631a8c865388da14adcb7291992c13f8e48a9714b6b8af82ce2da8fe252692b64b492be462c0ce9074fe38af895a0b388fe90292ba1f288323f892be4b0a4a24b14fe35268b6b25682ce2da8fe252f92b53f8e36e31aa5f2321a49a52c948635591892dac95a23fa40a8db8c6a8c58d2a8d38ac630b8fe23f98b6952ad4fe8b188de06f94aa8d7992952ac1be52aa2aa4b454ab8db94aa31e94ad64ac8fe4ae814692a92b634a8ade2b693ca040854a032992953fd4fe8b1e5f6527947953fe5f651e94fe543cc6a8db54ff23f8d2a8d38ade4b694b24f294a707c854a8bf51730b392ce92282ce4b394a653f95028f29171529e36e31aa2ae53e88fe15fa34e529a07e540550b33ca1fd541cab634a54eb032823907ac95e2dc8779077c1ea00781dd539c80626354d72418ada1ba54c382094714b5ccea374a3c2376466719992d5525e2ae53c52d72db877945be1ca34a4f4b29c8361345c01a03d40c7518a5e2031916634582ce92292ad357e352220a2ed345cd168f282ce46392da06f88de8db916e5428c86525859e2568c6a3698d5e36882ce8f292da2f6a4860518b826be8a223449b3d031d166518a5e234582ce06f88de031a48a4b5a2c64b488fe33c8d3691a8a8e255a0b626892be1f28822033a3624b1457f23fa27d031c8de51880c64b58f4a3d392da52ea2ae4ac92d223fa59d031d46207c897223781be031a2ae5438d021798dd224a8d3e15fa26e530457f23ea0b626894d620aa52653940c707c897223781be140949e54194ba352a226322891a08f824221c8d7a031873a15f549f23781be23f8cf28d78d2d345cd165279165538c59e4ac549f0b39172526a2ea4ad549b23781be25681f2531949e89b9499531c5de04151730b391723d28f4e4ad92da3bd94bf92692d13bdc95a))) (q (q (packedGroup 6 0x43d675f22d89513f6e75e2d18b523f6675f42e8b4a3f1675b31ea0693f2cfca3f98b963f6675723fa75325589a99d3ccea7cd605b35a8951815e0567d78be68165c0f6fe9c6e1269c0d9d2cbc61f162ab0f3833176ecf3a2a48f1d66bd022667cb9640d4ea78aa90d52d7cb5e66b8ea676e83926676747193865224286f5230c8c22ac674398da4e19cfc4522b783e99cec02601081399cde7327b0841a7a5673310384167c9672f235a351822c90a19386522b8a0899cac97e21786529c5cd029c541eb193865607a672719386562578b721e25e636af9af21049a9977ac656194a5a566bcb5e66b9dea0dc9e61535c64e19494d59c8c90e8e5671f0f4a6e99c6c90e217865233ca71708488c99c4c20a884670f08885259c2cca67d5c90e8d35e87433865e42c4b1b6668b7a2c68dcd791df567a1837e0da99d69b89e45893c82e89364db2b0a4d99c1ca662c989fd966c8fe33aa5999c0c90286f66ff25e89824aba6fb055946d9bdc01600a81419bcd02a40b89fd63cc3620f9588b622841663c4e8f0bb8e8d9abc60625f898217fa6ad9bbc30210089ee01366af9ab99017bbc07e7bb5863618985d619c11e0fe5863619840e61866eb28b981701f833122cc8b222d88ba22598159b9ca720d566e328b83d69b7c0720cc66cb0f2a6c99b6c6e603e66d729c835d9b4c65e4d266cf17493619b2ca72029835d9b1cb9656b66c302b83519afc97a26092f605595a59aed2e605595619adcb022d666b317385de54d66af25f898216f85c24c062bb25f89828ae930217495559aac06e03e66a702983599a8c0a69a7ca720d6617785da5859a6c35a00d89fd9a5c5fe1476693025a2ed9a1c3c29a0c0a629f835998cc10a0fd662b02583492c3cb0e0fd467f28d808219f66032948aa5961c09e8bb64634fa85da4a5635f02783458bbca620d162bb260a35d85ac09e2958345848cd3634b8ab688a611b25d89820b861072a9a09f39f8e25824ca7e8445f9f24089a97cdc90e34d5f0b12c9e357b5c40e797c05a81c5e2f8468b591b6c6da84849b726d89ba2d65e0739b8e0176cc9020b482696b7c06a904574f5d3973e1f797855cdc4b21279dd9203c80e12c849e781480f78684a67e34803200880d1f8c7d61f89739203c7ea20397355d3c7d21fd974d666cb162de598f6fb9cca12c9d5d662cbb21a687b95b0c95e91853f7235a2b919dca2228c8d25049c19e049804d101c8e2263407701d8a2a1b7867502fe2a633d84064fd80be0129e5e8f284927e953f710183067979ade4fcc02200f813932fd3f62a493f12d7cb5e0e583820eb99892d7cb5e0e883766664b5f76c998d02fc40602f8631135c01e04f448b7b59e2e1039f3502fc4d602f9e5e6ba40bf02f84d62d7a2a633da3ca121a2a61018cf68f28cae3688a3a122845d2d7cd561019e5e375a3ca3078da232ba62a6b744d7355a2a602f84067978cfe33d8dd68f284d63688cae98a9fa5135e092051448b8bb813713f81a212440bf8a98cf63558dd688580be11740df6c19a9e1059a7102fe2a633da3ce1018d56375a2b62c58daa3688cbe257895a24ba2169598b5e79788be231889e8f2885202f848a0f383d25b040bf18d81462cb8b162ca860602f81367c284ea03781d2031413721484d6124803a82782c20b6826e03ba1060519b01037c6067c284ea03182c6073816e04d40bf181802e1249f0a03182c6037816e02f4b5f79784068a988be2278d56375a3ca2d78ba62ee8b169618daa98ca16a256895e029863221483c65b0c6fa8419f9d2d7e2a68ad8d568a98dd68f2a4f61018cfe33d96c20d5a6320f0801600b8b5e124a2ed2d7c40618da2a6231889e8f38b5e98081e624b826e0b082d9997c402994c01a00e81d9983c01600b81d9961ccfe0d55e5f3558dd6797840699a9e018bbc32632b84ed8aad0da2a490a17d4c2822545f1309580f17bbca3a0cc5eb34349eb242988024275eb320387f642e50d343590a21f890d1797c4067ff5e031629ee16b6c2c60ad56c31018631524c82226852b30b4a3a547eca420cb4b5f101a3ce96144078f3859e4ac952a2d7847210192b22d7859e8f39eb247e949214d918547edeb25b084064ac8b5e997862e8f2859e98aa2a633f8cf622a8d56375a3ce25f9ada14391fa99a9e5e7d48146257a07a780802204e5e5f33f8cf62319e5e0bfa4f60b0827e6a59e03051813a009807e8249dc16b6dada6b88a867ab5adb1038412780a60e7eb51fb6b691f97acd6c24ac8b5e997862e8f2859e98aa2a622a88c62278d56375a3ce25f82c67c49eb27d4a66a6a55eb34b485d26b85adb14d85d244c51fb1749321101d2b22d7a65e8f2859e98a8d56375a3ce6b6840618b91f96b6d49211c9f8a17492d20b382c67ac44074aca65e8f2859e98aa2a633d8d56375a3ce1019ada7bb82c699a858a077a2aa70681be4765eef3558dd61679ada8f2a62a10192b22d7a3ce17493416b6e2ee7af8a866bb52b32d7a65e18b859e) (packedGroup 6 0x3b569db82a8dd1a75d46a2d18bda35ba80da74c14669569cf089851d411d046a72c21233ca79da71c52e18356af5d697c65ab8ada8e269c3886a9212b4cad22afa245a6fc83a2b68b7230f64b3055a50a16d8dda2e4a4b1244c03200f8161026c912026653723ba5358c4e3168c4627323ca271937c7f2937533f125933d1b2c8d61b26573340a571a6ec7ce8336913a44877d301cb9230169b72e48dbda6cc4d2a6bcc563306453226a451876cd5287669ab05595a9a36c12aa3669a70f18465a68c7ee265699f2b68d29a66ca42330699733b8d35a64c0860ce698f0339441a62c6561938789a61cd4235e6983033943d186c53e1864ec73b18c91a5fc0c28c1697b1a687bd091c0ca1528245a5dca3e1de69732b18d29146c8e614665b7217a5b596ce5b213a696f204881a5b660271e287821c688557b7e0267b784127cf6697084a695a5acb7220e8779860e18203e67bf0c1a7bda34c71aa3487c5a59cd4aa58cb4a35e695f2d2a029a56c43210f93c996fcae21ba64b71c6a5bd8b6c97a8b64deb055a4b51c3c70e37a695782f8ae9a54ce623a5694f055a4b1a0cc43aa0c4c0b10e8c09a52cb4a10e8c11207c71a207a52d969cd021798dd9209c71a209a5a5a51c71a3b0454f1539d5d8a1c8ae083a285a50e24288564cf227a4cda4fcd5687e676f008804607553ef9db8dd1159d3ee452856647053ef15a857a4fb693b1059cf9a15e1cea15a09a367650f022a50d10dc436185693729186793a1ce8638969330218329a4bc55e15c8576450452b0c182fe14a692b86f889e8a969270dfa691a48cd568c6691f24a8dd176acbce76a691b81f96651b0c6821f386c1a45c07a076691328d8b7da43cb5235e676b1c1a769a42c9da2df6907028804da2bcc7aa2b69032368cd331e8cd1a3fd59e923958da3edd5e151955193ee4fa1df4ec739e8ec5a3dc5fe76068f305595ada3bc4ca9a568eb76b9da23449d5da39c44a18568e3255883e26968df2d28d81a36c0ae05868d783e8bb620c892624a87ba22f8dcd1e7c7ce1e768d32298951a33c82226968cb06c8875a31c9567e768c31fc881648b68bf48d87e649768bb18185a675e64c7055870693168b706f9191a2cc546157857646f68af197a8a51e8c7061e868ab11295b59f5c202174a76a0a587029f568a723b886da28cd56a27c5f2374689b03ba0d132bccae32789fda25c156469634b1fea349a24cb4e695688f23e882a268688b112861da21c7da83368830558acda1fc0c2a1d47a31f687a1a1ecc8631e964da1dc8fa1a4882a1bb687310c9481a1bca3628886e9a1ac44a5726867202a8632d3874583ecbb620c94be83e89a1a17e216373685b3408dcd346c40e78e4cd3334854634668572888ae99d9c4fe28ca76535dcc7a35d4cb72718cb5342c9e227d8d0a7a8605b27d89ee195a059a14c9d22788ae99d2c9e219489ee195a749a13e6a609c684b0f3a7f5a11c0a20584cfb149851633e848da10cc1a373683f0409985a0ec56a15495f1a0dc0860cd68332d38c11166c2f20bd859904dc13613b682f0458161a0ac1a212368270d4835602d8a81a08cb4ea07c43a6b3658b273a589a06c132254681722788a21484a972f68a9632f63ef1b5a3eda04c55257d680f2e19da5a02c89e228851da01cc5235a46971a580e21bd5d9b02880f165fd97e9b89d99a00c65e49063f3179a3f19ffd97e75567fb27289ea32c67f7290981565fdbe208d997d086c516149821a12367c70f8a7c60fb5c571269c559fccd02376489722589511f4c7d226367ef17695c19facd5636a649f92783ed9f9e48a5df67e303396899f7cc86477649f92780f5915c0c291567db2d4874592bc6f692b86f19f5c1521f167d302980f99f3c7c21f1869221667cb2d48d819f1c0a60d867c31fd898d987c9ca98767bf0be84e99eec32613f67b7005801a05861eb23e882a87a4ebf3af84324f267b310c861d9ebc91635e4acf16f82752aecaba2b3a2459eacc7a321960d7dec40227283397a8c65221788c9302cb4e3025dd37749ea2106840e7bd5ea37de84167a867a76b4886a68267a322488ae09a651b227a519680da22680841a682679f0c182fe148679b22a886212385217f8dffa71c886a7f8678716fa785851c6fa1bb8a2a851679713f84ea31584919e4cf5e3d8804d3e5cf963e6804d921c2ba0af892e921678f23e882a269678b2d18b524b347d72e587d6302678716e85c24d1669b0bfa69945cc1f645c5f13235a48d5d3c8025d347e31fa87e17b5c06e7c443930e49ed57c2c4ba7c25f3b1039f391c5c64a1c5676325fa7613f7c59e3f76783350a1f5524c9565245adb0829ad9999c072999677f04a83f99dec8fe8d36497088a4953b0c97e3b043170ba83154acc9024ac64830b3a4818f0c4e68f06777256a4099dcc21276c4ef73bda1d59dbccfe33da2468858dd59dac972954676713f84ea3158cb19d8c85e194890e33a88c93f7cca63684fdb3f68fde4308b4e)) (q (packedGroup 6 0x33aa32dab9cd5a9106ae3208877dab7cae61be6adb23f82ce26c6ad70b3a3a5ab4c96ea85cd52246488b173828e222a3f9a75c26294686e67cd60a3828a359931c0e609b4b2b1f6a4c51cbcb2a1cb69af28a8d251bec9061be696f1ec8bcd8cec20a8ce6837290a835a47cceaa47a0f1a42c3060bf85153abca06a5b49bb38586fe84389ba3ab68e30d1a09e2a844771288475a1ecc7a86d67ab1fd89959c5ccf2243a38a34b8a26a6b4ab303b8ab1426e76242660a394681b27c45e6f321a68d6e3c1322c8a0a10c7de166e39ebe79b831e7f55fbb1269fb99bec03200f816983fdf3a83f65f7197930d91bc86212363430f682618a1c20a0ac627708085d2055829550acebe518842a10e9429860df3a4c860ff31e93257cecc8632393bd4b8c5be16e92e17c8c97e9c55b87083a0fd515cc8e51559fb271a90951ce7fa90546d39ea972a323960902ac6d202a86a1519e87a5f78c8e59252af084820a17c51671da8b85081c2068a1424351c8242459946e0b489024ab89a2255895a51952af51b82d20b289024ab9f2205ba6fa6e192ba05199f96e1d46251d84621129b857c8c8322089f217a6c5ce184424351c9e9a51e88fe09081f6517946b33c950e34b546705185aa6c442437ce94627a6947a23fa182268895623781be51a824208f9f1221c856e0309466196a2764f261837cea182519a2f303388f28a3c1be08f618351b899a8ac88367c85f3b08b9f3a51b5e9b08b946e7a69f3b18180c57a6d4627a69f3a520a182517a32697d618315da28d7cee2c25185e9b51885767a65f2351d9462118844a8d05e9b8bc92ad51bde9a459a646878895651988f2a85947626a89ae23f87ca20880ce51ea2e251b5edb197a8857a6de9a240a3a6a38946aa95a46e1f28832519a4a251b5e9b51d9f9e255895aa75947d78ce3d2084a21201b8cf2240897683ca5067c889228605de32cca66a373548b2bc8aee33c9489772ddca7b69f3a7a65dcb7789e321049dc9ab3dfd278e836e79e6acb309aa71ab1c13aab0c146257a079aafc5e21246abb80c8d128086ab7188862a75e629f1da81457f3dc628a79fcdaacc3d28996aaf18a9d45a76c5e6340a9da86e46cb1ff865e1b26aab7cd8a267d56aa7220a1e5aa8c7f2a536a9f2438cea08289820b29f9e248892a24b88ca938a1320ac6a9b0b2aa55aa5c90e95d4e4b308aa71160c2ae05b44771608e4a11d6a9333c851daa3c21214768cf255a8cdaa2e1c68f4806e0796a8717a82c60829ada0afa24a2278125585d6160af6a83243821233c897615f82d29dcaa2ea959f368f4a18624886ce2898a6e14883ca2bc6a7f079826da9ee3f224aaa2d3f3c59e3f36a6f352858da79dfde1889f2d3f3c90e3f3633b0b28902a9ba9e502cc2ca240822225d8d0217ba4968cea9e686c894226988ca1eb80b1a9dc0ba0d66a738728d629386a6f04982b586ae3d287182122438cea355a34e938a38a3258ca28618a6627f85220f2a1a929acda634a8d2e29aa33da5de02a78e84167b84fe320f8b722568daa3688fe2251a975a9ac8ae224826da99cb6e27f61538548eada98ccea3766a5f28a867998ccb0a98c6a5b1cf86b21986a5724089b1a94c4a612b9cc585ddd621629cf90c6e1760c66a4f04e9fa304682b178dc02a00680f977fdfa27009e3612b9dfd7e8dfa271484aa71f5fa312f84a67e86a4b00a801a03c431f285831e38186fe2c28ead11dcc4e11d6a472828319752c50a7524e333898e320d1800a0fd66439909ade1bb6a4375e9d821889d29a8fc94e0b06a3b150a28d538c54253862a323ca2a1a0fc0cea0f6a3706ca1dd394c5ea02f47173948715a8bc2d27e7654309aa5420985c5f71784b21299f95717dc721269c5d750dbee1299d4192bea2e92b8859a8cd9ce1ada00da8bc90623f8859a8ac7261f16a2700b803a05a5cbf93d8a7e05ba6362f38bca86b89ca89143970e59cbd752ce1636ba62a26f847574bdd4a73d858a74b64030b1820a33aa249585c90e049c27209a80a201b812532fc8660794a9f366a4012a5ca9632f8a9e5855f737dc8d127e04c573158485a0dc4e6a0d6a232808a561ae8bf62a96a1f2818e8ea86c6623988e19747c0a203d9a730068169221dd1e69c46c722088861b1423323c888608c86c5a85d4aa9915e6b11c853279a6a131738615a83c8e62636a0b1788635a5cccee33989fe870a971a81cbb6939469f1ee87c21a78161a80c4c2a78848e00e9f7903fc0a60ee80fd72fdcb272e83aa72f5bff6ff84ae7875d1f6c1841a6b0439774783960e39d51747dd1e0e79d15956ca829566237355a2352cccb320ff69ff25aa525a00e80249669fb7299ffa12c9e59a7dc19e07569f32188cc1a7bc5f6a7961eb2b980ee87a4ddf3408ddda7ac7eea5369e708282ca0af69e3007801a10089ea123696f1ad86615b5e96e5b588165c565b333aa50513ce5b213c69df02983c20d6646f878946a51fa5c251d8b8691b40eb0b182122ac80ea) (packedGroup 6 0x6ef85220e1850a504466338583666588a561428341024eb1a0249cc90ebe51a7cd409301486b600384122cf809237e886a749a666660409301486b61a99d7a0038412137886a749998269683ce01cab29014dd7a0038412ac680520249cb268e807e84eaafa1368197749886a6f140930149d7a68d8092065832a999832e0059922271835a0189a31065c4da13799fe050c86a69640930be807e84ea7f60cc84da2748a8e1158622a3a8d2a94f81465628092087a0be042e9aa4be40936da886a6d340630e288c1014dd7a284800eac68366024805201780620429962295814268b9bbaac5813a94f803a6d6a10e3898e7e2aa8d1207984e273141430429962295836628483ceabe997236b99828438d12ac1410b0d98a121049cb265aaafa0ee8e667499cd27458d12295ab06843409375e800e104ab1a05089be295809272c9a3a734807e0eeaafa745996a74983ae12584ba1289bc60429d11024c14229589be75eab1a65880920ed9cda68c807eabe9cea0eb849612e84a26ef9cd6042c1a20794093ac6800e1049d7a0508c922959962024810a26f836628482f268bab16065ab2219841971918e5e39b8de23808196036822e08d9bba01e81d612584e20eb9cc5324cece7328a560ed9a323249b5d3b3ca5626f9cb268e9b663999cd20be807e04580ae36baafa7459d260eb849612e84a29639bc674489d2068804d050c36675e8a120038412ac6993a0509cb268e8e6601f8daeabe9d167498d1221a8aaa6f18e96136ab09050d93a3b3836675e8a1268d83b66599a326d78aaa01f81163a58142398ab2568deb1a732593b0d9993a75e8a120038412ac6a10e68d8e9639886621cc9b6272a83b60519a2d72ac14668c5b63003841274a5a370d98a122aa9a3672c9a3a01faafa7458d127495a3773299670ed9cda68c8d1201faafa73a596365999620ed995d659c3c20f39ca964eca12386ab123894ecf0d988c20038412ac68dae39983ce68b9b5a3b2c06a94f4e6772c9a3a6d9807294f4daf657992264e8c9301fa53d230ca561ad805e284aa1e3a38b4e84143af3448a1201783b20eb86622d48b4e3248eca2ab43af3998e6a3b38ea23248b4a2ab400f73d800e73f83aeac69cae2cf8dae68d9d0a73eab020ca832e021807228b9bc265988c274084ba0ec82364505a3737e8a42ac0833201f9a4536bdcfa0d9800e73f8a120eb86a6ac69cae2cfab0236b8dfaaaca6660ed9d0a74099667338d122958aaa21a9a363a59bc201fab0936beb1a72b800e73f83ae1a9ab020d98b3e73baaf601faafa742a58e28b9d022fe8d122ab8e96398886a6f0ab0e65980ee077400f0eb86a6ac69cae291808e847833a0d9849673d9b62659a6e28aa83ba7409cee7338a022fe8a562a99cfa3a4aafa1308e1636b9d0a73c8c4e0035b6373dab1a72b808e6d89d0aabe9cf96d8eb1a72b808e291a11e0d983ae1a98b3e6d89cce0ed83be73b9d02abd8bfa3449cfa2ab8e463a89bc237f805608dab1d6d8eb1a72b808e291833a125a11e0d983ae1a980966d89bc201582360368df67529cf21309cf9752c19a7525b63ac69cae2919b610ebeb1a72b83ae38a9cfd6d8ce4673e43af0ebab1a72ba9360f49d020ed9cce2959b6228083662cf9cfa65986b673dab0237e9d0aacd8d120218aaa68d8e96ac2ce62ac36b03136ab01a4dc3aeac69cae8479cfea4d9d0228baab29ba83326918086ac0c4deac29bc1a4deb1a72ba936021832a1369cf9a4ddb62659ab1a72ba11e73f86b66f0a936691ab0247e9d0aacddbc26599cf6098823612e91c5ac0c4deac269378479cfe9fdab090ebdb62659ab1a72b8b3e73baaf601f9cfaa4da6ea847832a7409cfe13686b60eb9bc273d826208d914da4deb1a72b8b3eabd807e73b9cfaabe9d0a6d899660d9a93639184da28b8a467409cfe1ad8bfaac38e6a3a8ab022ab6b0f0178eae1cc81e600ea06da4deb1a72b8b3eabd807e6f0ab0ea4d9cfdac3eb1a72b8b3eabd807e73eaafaac25b63ac69cae2cf80729b89d02280ab3673baaf62fe9cfaabe9d0aac383660ee9cce73d8a563448aa23a48e168d79b61ac3c072abe9d0a847832aac39cfdacdeb1a72b8072999a2aa0f38a422919d0a73fab2a691ab0f136ab0daccc0f6acbc02a04e6b2b78d8139ac9c732198654f3628d9695368e3027a8e1ac8c7320516b1f03680926d8e53e6d86b1b1059d0dac5dcba1059cf537ed1fa8f08a428eda58e014808e01c836667faaf66959a4e648aab20ed8a126949a3269086b6295809608d80da37e8e02ac4ce6239f86622d38aa5a4ec86a7625d73a4e9d71ac3c86a6f062ab01ca2a9ac2c86a7426b078278aa985de17674c6b033449cf5abfda361039a2dabec4de8ed6af768e9a561049a35972c43e186652f23e882a972a52d95dc90633ca575abce18e34a6aef16f8105abac0ce1f98185858ccf2243a38a8588d2d177cd0214942972d48749080c20217782951e9c6821f987a59f6c7069f6632f)))) (q (q (q (packedGroup 6 0x468a4a246943f30fc958a92695390fcc1be923953e0fc9599107c3960b394aa97085ea1078b3a2d7958a91995992d7c8f68ab81bea3f4b3b46e91b2a1e91b5107c3960b394aa97085e217a898283c88fe903892224b883265b8fce31a913ea09841e2ce8a8e30e863e2d793e6132946e05193da10a99254f9d3e623786ca8d495194f9d5a254fa3865474b5f46786ca4684b3b0e582ce970a0f224b88fe903883265b913e10789221788982a098fce3ab892a24994aa34d88c633982b2a89a6faaaf93da2d7862230a8c3651b81469df8b3a03791fa2908332009a2292d7c63e2d784dea6653db82b93d544fc8fe3ab82ce83c892e1789a422b784520fa88c60d880ae0ac4fcf0e582ce83c892e97088fe903883265ba4fe153d986107c41e44f80ce4f6441f03280d2467439717885ea16d83960b1841e55195c246aa42656e81f606f88de21d8c6a93f82464f7441f0e582ae18a86267d09baa05f89950e5c39617a841e570aab656ea32a548a87a8a695bd107c5e217a8fce16d854e57593e6167a29a108947a69181466198b720039d72107454f909955697495da8a6845215393e94f9d5d28b5954d3f3c5b63f350338a495293f3cfce40c53d314e9fd140cd5d68ca95313f3cd523f3a4225534fcf8a4a38654a46e35519bda57043f31549d5d0e5d58275e85e217a83969c4a3b2465a2ea46e439717885ea16d83f20e581de16784e255491b634aa4fe07d8ada4f986e2563439716d85ea17883f2082890e09c806e0e5955640c90365768fce88e9532079847200e813a68f4397082890e09c806e16d85ea17883f21888d528e6858e0e5859e138a99e56343974f4847254e80ee2b6832a0e593d54f4d51a03b8ada4f4832a0e543f335285920fc9992517a2ea52059930038d79560c5e217a85b655195c2aad8d523379c6a18f824216795be36f8b926648ade2b6a6e656093de46a842a082890e884827207484da78d813a6a29abe0db9a6571ac5e2551952217aa386570599334a9992310558307d8ade2b693de560854a035a2f96f7d5d6570a1d65765bdb8e195216f1c80e71a5bbf0e39e656dacd2a3398cc13d2c3de3d283ed6d9cd56a155b6323fa3953b1cc9eab94a1b88999a62868ec56d7c59ea825b5b33c9a416d3c01a0ce5a53aa98991690c8fe9405a3718182d568ccb46a614ebf11a8ebe68e59830779bed65ec83226c59770519a4d399e20a08282b288482720288e669aa596f0409d1e2b7a4f20ac420305582011bec8fe2108ada87f8d2a22f86f965ac8f289b596717ba7f1658c6729068261657c956a8b4a3f26182411bec6ea1be8a3e96e594f22f8ce690f593b850a5591afc8d619787ce1a086bd14cc53211c9e6a77e836a7c05923a8982b13f1d3ca00d8fc63f0a6d6201865e791541314883ca9a84b6b2578b693bec21286185213b3c212a134eaf33b8ab634d4e9f13791f939bc8c682380ee34ea0d1399c452941a4fe2b78cee8f0a7c51b8c54a1b84e5f356a1569624e572778d06389c48e1474e030178ead37ec5e69fc8bae95c4df700d804a08a9ea1378c5e61494daf07d85428a84c9333a89062b48d352d5cceaa988efa3744aaf33aaa727cd467302286712aac1f609143530af82ba231894e97c421f0d5a6c20d489e2005821d26fc042012828296d48c303486c9198e86e311434b83e8bb60bcc92a938419b2888c162df41432c58c1e90540db2c58c1e2e0408f1d9a3ed015c952355a0e1003eb1a0039cc9014ca560e1a8e1003c05276282f20038412ac69d2a0238a460ce84c28478366abe8e468aa83d20ed805605081966489a426949a5a67f9a3e0369a31050dd8e7539d3676499e26f69ce2036c50a34482360668475015e11e0ed83d2291a2aa023833a13084960d9aafa3918b0a0509bde7679d3a65e9d527398236015819a2839d4a025850a3aa8df611d80da20587fe31e8b55050e11e0ed8a468aa808e0ce84c21258366abe8e461048bf605099626599bbe73a9cd673686ba2ab82360668e9e11d8e56141861616141432fd8a020d98a560509972660996e344866293a4143050aa210bcc05200384126919d667469d46291a11e8aaa58e0d983d20ed997675b9cde29580960659d6a1aeaa223a48ea23858dfe0d2850a74c84ce6f4820f08d805603641971d98145024ca5602441433a48e163a340932a9a09e8434053ac69cca0149d7a0509a5201f8092136820d024c07eabe8092767414375e800e1048b3e28b8e46065aaf667faab21378141065ca2e391807e9baaafa0f48195024c86a6f7405375e8a12191800e2c28412ac680521a986b602482f2230985a6179cb268b995e01e813a94f803a78d9b5a0d999620278a560d18e1a39c89be138a54e16b49bf7318c4e07984c672d48c302184da230820e68e48c313680869999922083de9204e409301486b61a99d7a0038412ac680926ee994e6f399fe6f183ce01ca666a12810203ea5421309bea94680a6083890e6f28d12) (packedGroup 6 0xa68900d3bac05640445333ec8026274903e0cd85313b3c90e33ca1c63b38efa89f4db72538d9d015c29a403805636d8eea3dc820a4268d5241da9fe41f50773ba8f72412c2caa314eeb25da71a89d904936dc056403802601080360b4aa2e24b89560918db63e0813e0598cd536dd00e01582d2a8b892e091870625592b225a8026012804200d813e0599076335c15667c42470108036082816a0ac40574038cd60a682460158db61c18732009804a076897625a80423ba82ce04f81be1f69a1e266891a34f89bd3bac0564038cd61c188fe25a8026012804200da3a63ba90779548f953bad00e0a68cd6091805623fa3a69209cb2a7f4db723f8eea920aad66649cb23d18db63c340570a68cd609180563c98eea0b3a755015d00e335829a091802601281da25d86562178042278803641d8956190a0b683c80f60b3828226f8f8e3de81be72a8d5603380563e88b96655507700980423e0813e0b38fab06f99fd091c8fe3dc8f16664904a23781f606f864e8db8c6a65a823e0919076030a3063ea4cd74038b2a335594b06f9c9d42de46642c4cd70a1829a403802601080363358156059994a72a8f1682d80f642d5cab190895623f8976217804a01082828168cea37da6369694cd7335900d652e4723c94cd791c8cd542dd0760339949335c95a0a1897626f8d563b48f451c4c1ee0a3429b0a69caa16fa50a403429b820829a40389821c4a8e672b9c0e9c68cd643590ee4158d52a7f90b6735a78243a5cd79cea725335dc0e0b2a1d672c89829c68cd6a7fa8c687d9051335c64e009804243e8642335813e7a19a4d72ccd52352910972bcf323cd86423359bdb3c99eda3c7471317085ba1c48cea7038f326f68f0d72ae0820a686064038026195885e012804227880363e28eea25da71a9e485ba72a8f8e72b895a0a089be0158d5672c8fa172bd00e8209cad72cc5fa2e5a04172bc03601080260128f963e29caa3e389ee27da5de8879cd631aa77a35a5cab1908cd63e09eda3de459b1708599714cc6a8d65c0f082a7616f9c4727145bdf72b95493b8ccea72a9a3d36eea3a4134cd721094d52e6c95a23fa3750a6dcb20a6900d190c8fe4ae459b3548b9636e429babb8ee20a68d0e19088de06f94e28ec871235485991c4d0ee41b82226f7459b25a891a1c488de1708dba166a2e61848b9a3358a193b8c29a34386423b88fa235485c2237a36eab487121638dba1848c4e2e68a1b1568a190a6c02608b804a0768d4a23789f627b8d6e35a896a06f891a1c194e28ec8d7a2cf9cd66f9829a43b9c0e1708dba649879a241aaea428429b3529be62608d6e193865621788fe649905241b89561de85c236ea05a20f8b920a65be73328cf241b85c28b9429b23f9a3e649829a552906e2e59be5735cf823e2a6ae25589bd734e77a733cc6a8875cb397a88de264901172bc5428bf5cab8f382aa8755c6b11c85ba7e25c0f8ec90556f7ccf268f5bdb23f99256a6e4826a2cd5626f5a736fe9c0e12784a67875a3f25d88fe7a8599333c992565bcc262f2592726082227a857c706ca1c5561c8d652e558324f8936232546f6b1840e6a8545f7859f1a103841a6bb9ebe8689fd54f9d3ba05597c54f6c956268518b25689a144fc08613683293f7c8fe3494fcf290a9b137bc4c27de46e318c863e0aba8450e5c5e217a83961b882ce0b18dee551a2ea5704def8ec948646b46e31b88b5e17885ea16d8dee0e585ea3f394865734fcf17883965218e678ba954935cc6e22d785e217a8d7252185b637bd54637b95c135ccb5e17a839617895b635c95491b8cb5e0e585e217a86e256d954a573901a40895ca35c95c68e19526167a29a3f78ca634a8e669859595399cb661178e5e9364d738a495cd1b8d4862d785e217aaab656fa29a1b84b5f17a85b63998b5e23ea3a635ca4265764d73399839617a8d72a1e95cd35ccd4a44f8e6617a8fce5688c7a2d18d713f3e87a3994b5f3998b5e17a85b63f3513f3998b5e17a85b68788fcf9099591399cb5e3998956878a0f25624e6717a83962d78fce17885b644f8e66337918a4f6958a57488faab553db354a1d6903958e20a95ae2e58dbd462d5c687595c944fc5ea0e58b5e3f38d5225b913e56195c6565a40e20aa526569513f17a8b5e3f385e216da5de37b953d3f3c98656495d66f795a29038d4a20aa9fe56c4b5f17a8b5e3f395d683c8956568a4664fd91ba31aa0a13f3c5ea2d78fce568a8ae57692b291991b93f3c5ea2d789563f3aa2e46e4fcf17885ea2d7918a5554e67554a1d65534b5f0e585e216da2ea5528b5e554a3fe553a0f2255a5de54f4b5f875a42655346c3079841f0059a710fcc0a278d81690e5c3960b394aa97085ea16d83f2082aa9aa8b9db24ac890220c892e06c82720308e6610786c12cedabe69b840e6a646c3568959a8ff959d107c41e7c4958ea1e9591107d58a56a88d619786c10fcc3960b394aa97085e2107a1d6ab5895a52f88ce26b87ca0fc919e)) (q (packedGroup 6 0x1fa84053a9c9f62748d1e0158f1e32ca8523d38ea69d690e93d3d00e3c78d1e36e87ea2654dbb4298f4e4354d1f0158f1ea1490024038fa63f18fca36e8fc6409a85227d89d232c8d1e76ea75a3cf4d1f3478a928ab90ad347c5763474dbb3f1902625da8522568d5626fa1ae36e4fd31939dba81a9c9621aa04d36ecdba76e8f0e1519fed36ec57636e8a927fb4fcb27d885e19489d224086027c88cb23f2910241685ba97790be255840a9428f913f2c65221789027c886023f290aea40904d3f2ca929d6860240b4fc7217865242990f223b8fc624086027c890f633495493f1cf3606f8fad3f0cfc2abb8f353f0c85e19489027c8a0865524fa73c790220159026400900e3e9a2c23ede8823e84fa74008f1e015a8523e9a2c242c8a9216aa0213e9e2c2015a852009803642c8a928cc8f4603d80ce6794d0b0828d093c7d00e3e98f1e7b6829a4024faf15d80ce08e4f1f3e990024038f1e42c85c218584323f04f1f25a829a42787062ca8f7a95490ae8cc8f1e8c98db93e9d00640390123d3c7de1014f4b7b89f42104a0293bae32643a40f303c86ed180c97e2568d568cc89bd0d7c13a1df431f193865223e884296f429b0098656010895682d883e04ea4f908ac5ee86b8222a8f40570a690020d780560c786023ba8f4a08a8f4e33a802600d80f640387ee27b89e23e983629cf88562f28dda80686267654fa733a89f601285e6969851e98d848e96b84ca93f4f4f33a89e200d835a3788fa68648ff508ac31e00980363d280f6180900e3ba87ee33a89e227488a208a8d363d38fb62bc8c2267880ce0328fad3edc31e1808cea08a88a234d89ee2788fb53d3d00e1fb89ee2788f4e3edcade2f24f4f3c7802600d80f627889d22bc8ef230889613d2c60233a897e0c789067a88f4a08ac04a00da5a637685ea08a4f4b1808cea87fa635180cefa180496303499e1180c05640386023d280560c78f4e25899924154f4f3cc8026012804200d890607680f642881be033813a6474963015831e3cc89620a69086403860200989ee27d804a010850217584920e58f4e100813a3f49a4a6bb9ae218b854a1428fca3ec9a8e13783be34a4f4f14089e200d9f9a7f1850a0d89e753d2c0564038ed23e2496301289f6123900e015831e18080262748efa3cc903e23781c2078a38621d905631a8cf214ca31e34aa3ba0cd4603a6890ed14cda726fe84a212a9bfd0d7cf020c7d0d20c78396426431f41d831e0d7a4ba41d435f8ba8fa10c7e74e0c7804a27d90761408492015864e00989ee01089e22748036100813a0d7a70a9398d560ce836298da1fa96c8ada3098c2214ca44e3f1435f009804204e89ee100a74e0c78056403835e1808b9225880de3f4a9ea3d3496333a802627b89e227483329418bc9180e74e009804204e835e27b84020c78036059804a27d9076140849201589e2938892a0d8a98a3d28026010813a33a8dda16da76207b89d296c8332037828e3d3435f193865627b89d22df8b8a30b819a0bc877d0c7c042012828200d816643489f641d8502124805600989ee27889d20d786029d3813a0c7896216d8fb60d885ae1388fe69d08bca24a8b7e19386561e28f493f9c90e96c8ada9504f4b40388523f68f4a3f9850a7ef4fe76e49ff21e59fe53d2de8e7a287966dd49630c78602434a74e27b89e2258431f009835eabe804204e86029d890d29d38036059907627b862618b8252a9880be06685ae12589ee010840201289f6140849200d8f4a0c785d23d54963a98996e18e46030d7805643490761408fe618089f627b804201282826438fb635a864e00989d200d863a04e85ae138a212946826222e9f360f680fa96d8adaa7589622df87813f9d90e189862e00989ee010840204eaafa3f28fd23f9a20e3d34fcb51b9a753edc026195885e0128ca63658d8a079895222ea21218999010d7d0d201289f641d8502124805640380262749f56643a31e0d7859e0ce81e688486267909c5e655435f7d590761408602434a31e34a890e0d7862e09c98320f6845d2f5d99e410435f7d580420128d2a41d990e00d816627d8502124900e00989ee278840204e85ae1258fca2b78ada03e8bd60c78c2e0d799ae6bb435f7ec9b8a1e59fa90c7c50227880360d7802627483320c78fb666b9dc10c7d9b6517831e0169e1566bc026274833214089e200d835e1428fb651b9db53f2c04227b840241d990e00d804a27d850212489e22748bc22df8fca0d899ae79f850a7f659af66b900d3f2c9ee2788bc27ec9f067ab9fae1048fc9655e9a240f590f17485d63e85833243802600d8ade2b680fa09c50d30a6900e015a9a24215077243805640389ee217865201089e200d90766559f229c68cf2664a5060598bd6643885660c87ee434590f03b8ae69d158336439832667a6bd655d00ea689055426c04200d82c6082816a0af507724380564038efa415999241d8f8a16da50941dc9ee27d89e2274821233ca69a1494efb) (packedGroup 6 0x2ba90052dec0561938656010a0baa1d82a6a114aeb408871240b8b4627489ee1cc8b7a193a0511c4cdba4268aea33a8ee28f39a3e3d585b61c44aeb426902227889d24098ff646288fa2ba4ff7409909a408805627889d220a8aeb4018aea2a4865e193a04d3c0cdba4269022015864e00980363fda1d6256a702409a78e6d98f024018a9219780f603399d93fdcff6421d026408902e2d189d227b87322de909a015802601089e2421882a04f90062ba8a926ce4ff7408902e2d189d227b87322de909a015864e0098042903882a04f90061979b2936ec056426865219589ee2788bc61ee882a40180360098dba3c080f603380562088026010813e64c4dbb4268056194865627b89e22f187ba20880360108ff605880260b28db9062c43a062509b40494864085087408805619486561ee89d2666900a009804204f880a6cc5003400844a408507730aa609418c05ea87505b0bf9cbd393c8f2393435317a8351177c212177505723799a5414cd02778504f735a9c1410ca12a96503f33aaaa93e9c8663e9503b104a6312d7c2ce2d74def4038ded3f7ccea3f7419b2c5819903fc07203f500f130a9e13fde74a0154fe777a8055026c64a0264fd3015a3113f2c7f237a4fc395ea5a53edc97aa344c0b2028c093ecc80aa0c4faba30a8bd3e9c8ae9e64f9b257a969159e92e1594f973e585e6544a4024b785b68f74f9733aaaaa9d38fee3fa8b553e3ccee29c9f353e2c71a82f895e2dc8b6a1e1866a94f4f8316795313d3c1be4784f3b01aa0e93cdca1681c41ab13281aa8454efb1069a2d3badf5a7e04857213a7522154ebf25785ad3a9c6222f54d73993926e2029249347c32e0ca89ca5304bd79df8bd5342da1268984a26834cd72859e5d334c7da9f64bd70ae827e0fe4bc30888cf92acdd7e74f858a74147eb24382c6932459b25689ae46289020b5435f227a3e50c7c86a68a429b1979005059cade52340f39a98525015c056409900e05980f223987ea26340f303c9021059d01203c831e01589f627481660a692b20d78cd10a6c0f2059831e403802627b804a2788f368ab90f633581da2f090fa06fa48a728a37a3e38bd60b39b5e35c954a1759c89059c0f2015802627d804a2748ab2076816635b8cb20a6a5de3c9a0b6a148fd10a6e2ae059c0260128ab207680f20c7829a3cf81be403804200d859a9208f9a05981566d5459b40389ee2788bc24428b96728429b009804a2ac81da03c831e015900e27b89e23358bc20a68d0a23ea0b6ab58f261668f81342e85234281be3d19dba3d34d0b7259ca22a48b9642c429b33586020a690b63d14cd725689766a6429b256897623eaad626f829a355a4723d14ab30c78ab24ac89ee27d89e2274a6f12acc9f601589d20c792b232c8c7a2ac4cd332c8ab30b49dad180cd52916429b6a28fa103cc0f2404900e1fbaa0d091c5ea6b640f30c7802601080f20b494aa970813e0a6831ea8b892e0b4aa5640387ca01080360918166335a4a23de429b0c792b242790c223b8c7aa32831e27d805627492b232c82d22408026012a772124a32a40e84f6098a5420f5a8e903cd00e03c829a6f680260a6804204f86020c78ab20b38f552acc02601281da3ea4603403829a91c8b2a3c9459b92290cd0d7cc7a43d431f1668d1e4008056403835ea6886022ac831e4158f3215185ba822a3663ec431f1808026012804200d88428af831e0a6aa9a97490c22ca8f950c7c9f6274a2be32c831e1938026012a10a0769fe12acc5768bfa2ae07d90628af9055180c6028e78ab203c8f32abba2ae3ba8f8903cc64e009865200d80f12acc64e009865200d80f28b090ed03cc8fa0c7884203c460321786522429f228b0a39e43ba2be97491090d7c59a3479002015900e3be835e435844a3f1a3563cc90ee242a72a3e490550d7c85e19488fa0d786022ac8f367c8a2c243e4ab3abba2c23e390fa3409925180d54a8b090fa3f08f8e1808f3607d9bdd180c6020b290f68788d4aa7f90b90d7c8fa112835e3f18ab23428cd2977861616e9061334c8da4308cd24144d0b112a3563a9a5de3cea72a3c94ab3112a35623e8d0a2ac8f4686f8d5686b82d52acc026010844a0d7813e8d586020848fb60b28ab23af4d0b112a35625d8fa61808d0a3ed4fc715da8893e9cf0e3e4c5ba185435f1938026195804225588360d74f3b43ba0b65684ea721786524428f3e2429f21166c056403859aa6890d9166c0564039002347859a3a98f393c7cd4aa7f4ea73a982caa208f913a9c026010a1e236ec13e697459b34788fa015900e40088de36ea2be43c81beabb8f92538905a6498d02166910536ec056347900e4408d4a25a864e195891a1c190be25588369788779347cd1e3c78dba3a988da3e990a6435a7c242e4fa73478f1e36e9eb22118ea6015a852401864e2a4a046197900936ecd1e3c78dba257864e009865601088560d74f4f2e5a0653a9c0564094dbb34780563c7900e36e8ea643690aa))) (q (q (packedGroup 6 0x2b4851a1ed4dc3177a9da86e863a0688cb79a18261146cd5656f8dca2539ada0728d562e48cb6234898e206851a5f78bb65f24cb71fba9eaa8393bd1edcad203f8dca32487ae355894e5c6922232d935e08282c23f98d56370893e25f890e23287b6a68970d32dcc921eb8d5603f92222b4971a1698dca358828632d905e43b90c1417cd563f9e68a5ca4ad303f8dc23728c921eb8d62355892a2b485a6488840a7e7935e32d90ee43681ca3f94cb7121967611c85d27e64ad324a8d5603faa2e46d499f35595bd03fc0fe355a3b256f48f31eb8667355957103fc22e077866632481ba3708dca1eb8d62355892a03f899e83c89aa3f9a5fa23c499f24a8d563588c923728dc219980fe08b81de06e87ae267908a423a59a3f9499f2678dc292088f2920822e355897e237a36e31a857e3f7917237d905e2a38ad25a2a7e289c48f33558d3e23c8cb682d882a237a2d25f2a9fe5ea48f323c90d68b493bd435c1ba39340ff08b81de06e89a223e88fe32e9c66723856a14d84b65de96c670180ce08680fe67846678ec8d5624a87ca19990d643889a223e87f21f997713f9ccba3f950e335587f25f450d7199a3b235595be1f28c9206e822e1eb8d5624a89a223f81de32e889a23e8fe61f28d56251a48243587be054a4064ed88164de50d75f088165d546673558bb656b87e61994fe716986d271f46671f2a3b23248fe61f686653f9c7ca355892a8aca40a32de37a5de46673f98d62355894624a90e25e69766199a215324cd5654b47af3558cb654b87ae32d90d624a8c92102952252195251ebccb61eb90d624a8c921029522358848607a8fea8e7952a2439cce8cb50d732d87ae859860617c8d5618185a67ff4c931eb8cb65448cb6324aa3a36be0824744c931eb8d5618185a6324a8b27f44c93324892a23f89a21f287ae32d90d646494c282d8dad530d51e2d1a7ad435ccb6464892a1eb8cb6549a2b236bd51236b9519324c7ae355860616996727f447af32487ae32d9529324c7ae35586061698cba31ea0311ebd0d632d94d643585b6a988c923408d66253893e24a897e92582220b094e223f89a223287ae53054e318182e5535c5be4b74c93181894e24f897e243a9ca9c682124309f2243b82c2a988c9284c50d735586061699ffe435860637285ee44182d5530ca7a84ca2b22f2548fab393c951bccea23fa77a517ca2634d510b3588cea3559f568889f35441c97ea72a71a2ab50fb28d877e2e150f732ea03143bcd02084852a25fa71a96682e1436c212a0a851d430cd62871a82a86e4cb79688cb540ac20a0b282b532dccb6355860616992fe16f90c235592fe16f902a7f1852e9fc955140acd564bf85be07a902a18185f243695d22ab810646d50db1579fd1430cdca7ff4cb718190d6436898632d82e5401e44e51f4cb735990c217b894e08882c285e8d0214a8d5618185a63588cb6149851e0d3a0aaa0a803a007804a27f90ee401a4d242983c243d500732e8aea0ed900651f4cb73408d62355893e25f852614780ae0d6a0aaa0a89c62a0801e0cd890e32d8ae943dddca51f50ef28e8a322ba50db43090d6355860616990ee436500704ea44e28e90066b050f3a448b8543bc5ee25382220b08d623598d5685e95be0b291b615681ba43aa82a71850eb7809fa5436d0c217b90d6355860616995be0b291b61569fc5430cd56436852e358848618185a643050db3559551435cd56a2e4aaf3588d6624f897e084890e8e28c922aba4da29ba161434c86691b50cf208871a912a3ad430c4727e150bf077a55542ed84e641886a64450b7006824942cce2a614990a21a991942bc38285a485f218885e9654513144a3f542ac862217a581429c3ba9a943432988341428e9522a950631ad9061427cc1e426cb162f2508701e8cbd3d5cd923d5502f219806e40b503701a885e2198116a41502f09581d9409d84608d97e9225c8922254e87298a5862e8ce862e850231049a9e3919a05404d00a69f840e6ab500b104841a698500732e9ede10c86d13fdc4b67ee4f5728ca9f13c0c56e4fe4dbb27189ca2f14163204881a5cf404300d80420584b7b202881a5ce482f6d1873e6cd458318a85820ab882e0b8a8d617f4aeb7f39f0a70084b671f49f719796e127bc59a0b849e300b803a05849d3809885920bc62a11847bb255895a66647139e99ac9193eafe68e440719ba54aa6b429b959a4e507ac7122ba901201581ea20b9006238a4c107acaea404871207a8b7a40994d6204900507acaea40481eaa83902507ac71227d89d227b89e2101a6f207a900a19394d60a6a049101c7123f990362ba9012015865219587ba2e4a43240994d610190052decaea8e790112bac7122ba8642402805620c94d62de4aeb01587122ba883207a900a8af8b7b401865e19387fe8124aeb0158712a359036409865219588321ee8b9290c902d1c4c056426871240288221938656255a73a1df47131c490863c08dba4268cea68f8b7a) (packedGroup 6 0x8e198527229c7271298568ca85da535891a16587028779ca68db8d96362927244a91f6254822206aaa91535c1de35482ce0729c7271285968db9111165c4b61289c12165841268a870a72754c36a1841a6d1545f769862e7df45df17985dd0d7c35e8e943571458a7e0d5416b028816e05a827e6b6aa49135c03a1355343277a14d0d5c3560d68d02a734e5708582220af8bc2395a1114a5c04a8fc52176b6892e102510b33a804a3744e1f012a1cd283ca0e38750fb0b1820a585a3d5351d29692e93d5317c4863158c5e8d646c3a8986c12c1cd462c18d7943dccf28d650e3438a4d143ac26e438c26208282e1435c8fe52450c34049acd422d93a148505f14b9c69411c49a1289e593fcc62202f4fc318980bd3e5db1e69d84166a84eff3bf8f967c3849a77c4f9712d84a27764eff7ca9dde12a9f0139dc90633aa3a1389c8aa835a255324e4da34a4c7f20ca40d2efc2ca9c44aef0729f112b4c90e8e44a0b2f7a6b5267cbde90d475f457915a9dd91610e8ca0a0e8a0711d3c84e215875e1d3889523cd566233d2f2821954515ac00e695422728b83d22bb41632018161086ca3a39140ff23688d22379271012c04a3fa88ce012a76e3bf81ba0be83067179c11012c21a01290ee03f421b23381de01280fe0868f968968d5646a8ad232e81ca984421b233804a330821a08991aa9208ad231f42272678049086c8ce077804a330899e46a8d621218d56920856a44681ca6f9892a83c8626086404b330804a92095220129486330a48208988ce475a3b258f404b233804a4b7919216d8105012c8f201288ce3308e762b482da18e48f323c88ce2ef82da086952a7829fdd2efccc23558c9123cdeaa544404b35585ae01247b7162a6751ebe9e6790849a7ed404b330804a16d862a108aa42330434f2baa82a64a421b23f897e33aa59a2b48df5012c04a089845d012cd660ff8d6201284863d4404b33087b623c88ce0b68d660ff82261eb8d623558d02086a5a60d383b62f2804a14788a25248b8605180de031404b08988ce33087ae355894624aa0aa00e801e012813a95c80c60378a36ab88b8523ccd660ffa17682a803a007813a69147b733085ea08988ce1eb8d66355894e251892a3898ff234088f29259966088a0aa1ed8de20b0802e00e801e0128bbe3f087b20d6a17a0ed80c604e90fa0374ff33308d6212185ea35983fe3d4d0ea7ff422708988ce3fc91b22678f513fce32a3d4c22639dcf5203f451b3588d668858e75089ccc2089851a92088ce03fa25a43b91a9146ccc208985eaa988bb60158cea23387ae3588d662538fea872a216389863230783fe18d851a34a80c60b08a420378f5b94f80161a34e2735585ad0a3c8820a3422708988ce03f81de3898f5a3e5a25a4444f97896a1f24654f5b3d6919204185d25444f5b25186523588f5a445a1ca5438d29389cd5632e8f96389930644593221548c7a06f9c6d389ce268aba5ce57b4f9735884863558cba896a32a47f84720728c8e716456b32e9f3a15a8c7f8ca913115ac1ba7169c6e15a9341089ccc29698bae1798d023588c7e0898f9633085e6355905d3e5c35a0864f539749529389e5d24764c7f33085e63408d623898d0233085e6358821a9698bae3559089233d0c23e588ce2538cc209180fe31fa2ce4be894e0918d62251a74e1948f528724c7f25382462518d3e87b8c7e194954e34fa1ee358a74e3fca1c93e5c0fe330894e0918f9635590c2411932283fa21d411cf9692e9045430ccc22338d56179a5a6a7685de2eb908b00b835a417c5ae96b504797495ed40fe32a56e4fe7788849e78348cf03f8cc23f988ce206910a355903d233d04624aaa2e44288ce8ca97cd411cfe624aaa2e4429046233963d411cd56206903d3f9cd623558fe624aaa2e26588ce5f3a32a58f48cf24aaa2e253824624f904659093a687c96b6340821296994ba5618b922339762aa8a3025ee50478b3952140fd4668874cc3435905e40f90c203f87ae422904633090ee59b4cc325fa71a3308aae372a1b9430c7ae43891c240fa5ea43050e303f87ae43590e248590ef23494b9438c7ae435a3b255950db0d38525435d03e73480fd430c7ae559908f8ec9199422d05e35885021218d56169a22d417c7ae545503f35585a61eb87c71b490f5194c65201580422ed87c5370cdc29694fe77d5a2229d34cc33588d569c58485324c5ae18d4ad33588d5615f946e330499f89680fd23cc5e6340a2951edc5e6340894e088a2960b0aa2682a466715a81c23219c6d146c8a2517a31d03fcd5682087ae03f9572355892aa8b95bd03fc0fe8ec851903fcd5623c95be1ed80fe1998c9214681ba267aa6218981de720499f9698d568ca93be97396c51edc0fe96986661468c92355892a83c89aa0778cba2278dda16d87b615a85365b147b706e81067ce9c6d199c7ae199851a8eca482267451b35591b503fc51a35580fe46d451b146a74e299903e3588d66355a6f1146cc92)) (q (packedGroup 6 0x167830a0858e520039d821628e46882822233ea9f601ea18e2f08569391e77e0c28216394859e16282223958cfa86383c29ff8bc3364a8ea54a458b1209d2e5eea812596421f0c2859e03a8e463a986220858e520878bc2120858a5ee9d81087ce4618889820c2859e087a20a8818222395894a253aa920f181aa34a421f0bf830a16780ea3918ea618882163948482087858a0f197ba34a800e3649d7d162c1de47881be6f29bc21629bd5391c30a0e586392dac06a3b2aa4d03ac30a16780ea0e58b692e3d0124304b6b87487ea01b821607940eb1678fee3fa92b21679522394859e54c9032167899654480ea204951924dc30a18e4597077a5ed0c2c59e24d82c62e392b20c2a3ea165931a26587ee201881a4c593122da931d165e4ba1654b8f24d82c61658502167830a2e38fc21898e468e192d9391ce4624d82c64ac8596167830a0be8fc241b952e64385d24eba32a234a6164f0a35226593922438c6a2068ebe8f193b954bc5d6165506f14085d654b4f8b01ca6e28ed8d2924dc93618180c6165859e18b862635485d660d49373f08596140859e24d81ca077830a2e38472713853646e4c6710e928524dd1e254b8f8a0419329165d762167830a3f0859624d8b8e072a32a5b28c6631aa36e87792064ac96bd319d06e0be8d2a8998a2e2b98ac28cf968e7c496a2319a30d24de32a16786260c289363f095d557bda0a1049a21391c30a18b8626167987a391961657b987e7f7988e127966e6b84e4718b86263ad8e46623d87a7f7988e7ba84ba708588f623987d391ce46273a829623dfde12e9f4e6c884121c2a039585dfde7ab84a212796167ba587b0ff83fa2729b4d57be3c208695ee104987961fdc3e68684121c29c85165c5965d8587b7eb9fd6128a0395d8c6261678fc2516976257d862e5ee8d5260de03e16457631678fc20c2862624d952a54c97628e795215d8d2b20b3919292292dd24dd76224d85163ad867d5d8ccf234a8d363ad88a2aa4467f33ca31e149430b167830a19f9459319cb66825a256319467f5d8983619f984e6199efa1069dd5613c40e1049e5519fd8365d88d9a364988e103987e796987a6139c1219f886a792588f3ae8d9236698926259efe6139c2e19f985321a9ef160dd7625309a863ae980f1039ab55d8c62e6309761600cb16305a1895d8d7623648d9a18b98c66b5984e641576318b97626b550c34309a661059a915eec5d65445763619862e77d9ea6105945d5cdd902779571b2dc8145561e736633552f57d8f8a91a548317695310c2c30a3f08596520430b561862e0c2952e5c697362ce98a2777990a5d857375c6952e18b84b677d571b54b830a3638d92366859e60090d218b9f2a77c98be614971954bc30a364958618b952e10397367b1988e5c6990a907573754b840e0c28d8e3648d9a12f84b6603973554bc30a3649a865ad987e642430b1679802561862e54b90120c298ce60d989a12e97ba77458cf7718412786589b53584127025837068a6550c2c40e9cd841a12d830a7bd552f600958618b98369cd952e12da186774583718b993a646580356186263f9a67a6359e0e7e584b67f098d23629aea01eaac5561c59e04c83fa9df83fe2cc801a00e812e27a848e60095863f98cbe254a6fe60d58031678d966218531561c62e3ae83fa047803a16783fe27a848e52c812e0068b3204c8d9e5618cbe25454b352c9801561c62e5619a01203c41a2039c566f14fe77178fe670457f31069ae61269af152cd4b210698ce12698dd52cd8a212698994b6d2da52c84727e4558718b991a4049586203841a69b849e69a573718b859e3668d9236385324349736103995686897f26e3595770684b670a593b18b9dde167976699584a66fda11612e9df1649c90e647cc6a89f573770d84b671144a75cd991e70d84a67c0591f12c849a70c573777797366fd591b6999abe12684b612c9aba6b4a1866824f8b0b182ce478964623a87ca1fb881a201881258e965258c8f8a588591331a857d642cd9a1679086613590719f8ee9640df4a1059e9d621c01a7a45857047a06d614cd9e18b8d8e6e3a57e613cd8e5ac580f1679852367984e603a1a262158534219809613c62e6e396b22ce58333668d8e6e341ab43481a95eee1165d9c03a00781395d8c4be70d840e706571b12c9c46106840e6899c9a8689c295ade9fa5ad84b612e9c115addc7212f9e2157bd5ee7c6567359c9e3e1039ee559cc412773566f290a58d590e1960fe56178f09c2157bdf4e1289f05574d33e7b2840e1049e227fd870a6be49370efa265121c48612089ea986491f24789363675587845803a0fe430b0c29ec212c849a535a186770552f53884b2705951f1059c41538e7327a541ab06a8951535dc26705841a6fc53a7020aa5d165cd5225b862616785964ac82c6072a3868caa1da2468702820933a4e9821233caa928d690d23658d8a86181aa6158951165c606031859e0778d5225b862e18981ca) (packedGroup 3 0x2ca91c927ac58a3e080ea0c2859e2f092b244589ea4754bc316780ea3e090122f0963d404c59e03a8f822f0859e03a8f820c2931a27ac5da10eaa4100ec3fa0ff802a00e89da27a835a12385153e0cf8203a859e4b7a4ba7944fef00b80160794fc301c94fd3bec11e9bb4ea77c09dfa1069f8d391c00e7554cfb5389ddd2f0e20e521931d24dd6725cd474b1fe865e1d2458b08b830a16785950aec00e16282ba748458b0039d050aec40e730427f619821f68e8efa69540eb0e5893603a859e464859e0c2821e0858e522f082ba0af827e08883fa1629d812f0c0ea087a77e))))) (packedGroup 2 0x10136b09b061049a9d3e0d89a6fd4cfb12e9cc52f0c02201181e527ad58633e458b2438eae870a9728d640eb27a858a3e080ea0c2859e2f0901240c931a8e6a39e4c393222b69f3634aa51a31aaa3540ccd5217694ce5485013445a20e4744bc325692b252f94aa44591ce))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,22859012653),(4,256661320673644413977103364),(14,13081309697704),(16,51199119),(18,66975412),(20,2165675699793579535),(21,105667),(24,3842321375579657),(29,31326309001),(35,16039741299332),(36,1034912703362023575055),(38,146353042327853445708337654793),(42,15833585258121),(44,17553713610393),(47,34291942078),(49,21648932908),(54,16455824414897),(55,8316453934667821),(58,17411981207597),(60,4439647520219540617),(63,33344794713),(64,26887663753),(65,16268825),(66,17070120562703),(73,1995748864155709680783),(76,104107),(77,8601642183781028),(80,17350254254769),(81,104589),(83,8918857877403836),(88,16520107311697),(89,33483477621),(90,7261269054791305),(91,54082703),(92,8742249091680456),(98,15187597838),(101,54889101),(102,33885641449),(106,2310264362924567259315),(107,23932512403),(119,47263893),(122,195),(128,17066389023),(129,1182643179314186465122948),(131,4758338403678032390),(133,25543392915),(134,31859231381),(135,8315628494592045),(137,8742248285561509),(138,34273574542),(140,3664682068226583),(142,7522756616),(144,49196),(145,17549412349081),(146,62215818),(152,21515020424),(157,16268814),(159,8315629435174957),(162,20725270),(163,23362591),(164,34007502892),(165,8600692230189),(166,2356526289790286267554),(172,11016497343630),(173,13078217176214),(174,8315629300957229),(175,13078217174158),(176,13078081645710),(188,34290916573),(194,34007775905),(196,10280715588489253),(197,20075359784997),(198,1025597568283200200196),(199,19900983877),(202,24203315844),(203,30648914085),(204,30645766788),(205,15692244011652),(206,30648912516),(207,20210784423430),(208,20218438504487),(209,20217226874374),(210,17556950074063),(211,8601642183247925),(212,17549412613774),(213,8988464387024040),(214,30914203270),(215,17557486158496),(216,30917873286),(228,10280715185572361),(229,50691743),(232,10281058110280196),(235,17142330241684),(252,14183099866761),(253,20492642702858),(254,87690),(255,119979),(256,61429386),(257,8777842686005445),(258,30256742041),(263,54075013),(269,15183674413),(278,21247108239),(285,1108914338275098898450),(288,24474904210),(289,24474904235),(290,4185967233640484909),(291,32527967890),(292,32528492178),(297,6274934910249520),(309,53552781),(316,4548370804061332628),(324,16449637535366),(325,25549431974),(326,4602519489358691490),(330,16930540701334),(332,16791486146613),(339,13766485946504),(345,6767791535354425),(346,16240655538221),(351,33484292791),(352,25682068111),(354,4566420324400841881),(357,24201211929),(358,17416281227422),(375,17549418646681),(384,17077428815),(390,4475101929513),(400,33483506381),(403,6204153852401709),(404,17555866093214),(408,2227020073428786187440),(409,16787448293913),(411,30655221957),(412,27432946325),(413,17144229513944),(414,30654171780),(415,17143948734118),(419,27686410886),(421,8177644760814215),(423,8388202044406922),(424,15833181032070),(431,13979392585),(432,27696114319),(433,7157582147080),(434,13978866184),(435,4439755275993715350),(436,8883530013665856),(438,14389802781321),(440,6803526734648457),(444,15970888681608),(446,17143555266761),(447,199467),(450,31856872077),(451,141381939357399861166017612804),(452,8598479468304432),(453,11020003217282570),(458,4511883240118236299),(459,16451657373322),(466,15194954313),(467,2310173832572843671706),(471,1921493159177290272792),(480,16245767637132),(483,23801450149),(487,14784698953),(488,10623421454),(489,14784696846),(491,1783540200930192943664),(493,11704339294771),(494,8460705125745373),(495,14321487285390),(496,16383207117966),(497,8883530015795264),(500,13042228813),(501,4476195072416304),(504,7895344994361935),(506,17137095488136),(512,7262026296771153),(515,2179928144047046416933),(519,31998188233),(521,17555867409094),(523,16245750536773),(533,8459120813904032),(535,8636626584839842),(545,8316454739974189),(546,17078452767),(549,17209454072986),(556,29980432446),(560,13978866217),(563,15417631883329),(570,25468953),(572,15418980383840),(580,42810511),(581,16537133133),(583,34021169375),(589,4258095196422569005),(600,14311925781033),(610,29671961),(611,25473104),(612,49752),(613,49744),(615,1025761566907089049640),(616,30256771280),(617,15491466895520),(618,30256771232),(619,30256767136),(620,30255718560),(621,12814822678501420),(622,13689750181400079),(623,17209723291294),(624,7173748923172946978),(628,2217868583339120756876),(632,41494159),(634,8315629300903981),(635,17413995315870),(637,4546678509609978432),(642,6561154027295381548),(643,283428026553844494749947938),(646,153795246397391717552517039129),(655,115244),(666,1197059743353617554962594),(667,8213862748890262),(672,8142874722520726),(673,62740109),(677,4330504908779606580),(679,4565996803046603418),(682,11825599001),(683,2356490260713819686041),(684,8316592448946284),(686,4602519490029769378),(691,17055246),(692,17419512408729),(698,16792828323893),(699,20222517),(701,4602449119003896482),(702,2291726768534783802392),(705,32822878),(707,20493313791498),(710,4602555018950068428),(714,20748831),(716,128683),(718,6204153847115821),(725,4602448570858699938),(727,30249680543),(730,11016496290441),(734,7895344994361928),(737,33885903564),(739,8315629300946989),(742,8918787537583256),(744,10387101273607246),(751,17141390455444),(752,47269525),(755,34154340046),(756,62740106),(757,25546277023),(769,8416844752920624),(770,15195478573),(789,32931145907),(790,41280851924197894279029089185571615894),(791,17135624611481),(793,4584111932994509336),(799,17143555268256),(804,4494186877221950114),(811,4566279105339288226),(813,8421250732995220),(814,33888004788),(815,28367202948),(816,34291417268),(817,16383207119558),(820,16797964845),(821,10281332988987913),(824,7192186498505559094),(830,4401294476116772885),(834,8597238757485076),(837,13764332950150),(838,12941286201899),(839,24204103845),(842,65399016),(846,32936921749),(849,24471747624),(855,17076087327),(860,8459669884412440),(861,32830585),(872,34021169340),(875,15417361852440),(876,17077689399),(877,17418838718619),(878,34154340069),(879,8743779097662),(880,4600475285040742553),(883,34291182830),(884,34291182782),(885,34291178686),(886,34290130110),(887,17557083487415),(888,8988945826008214),(889,203559),(890,8742561160735),(891,13012050987658),(892,208749),(893,4439367833563511960),(894,4602166747720937122),(895,207625),(896,22279223282185),(898,203557),(901,199463),(903,34286718644),(905,1178151740606210692957338),(906,52529829),(908,7317582353594601511),(913,16240655495213),(914,4602449121289536674),(915,9806033428),(916,34291942047),(917,6697630564434079),(918,201581),(919,8918446368742076),(920,201541),(921,32260030064),(922,207685),(923,4458192573355610777),(924,7083676930625537058),(925,17556950868681),(926,7011619336587609122),(927,208745),(928,199535),(929,2021525393107865103),(930,8137742),(931,39487557129),(934,203625),(935,32932974757),(937,4257672983123878957),(939,33483509464),(941,64317093),(942,121515),(943,29715954356),(944,17555867407561),(945,34020880053),(946,37558921),(947,8776738735734937),(948,33332767),(949,1792817403956320604804),(950,4602449116047688857),(951,1197059743847644161737890),(952,8989434389563039),(954,16793905211440),(957,4602590407456031394),(958,11770663341188),(959,8597242521872944),(960,2290644776101278410777),(967,32808525),(973,10281332988987908),(974,44898953),(978,16243075666989),(979,8949220450527253),(980,25550742698),(981,16868136811188),(982,54075021),(992,2179892327468521244692),(994,33467484809),(995,33480855193),(996,17067568),(997,4258094783294110765),(998,8918235100058308),(1001,28368005286),(1002,8458432396960280),(1003,8324871631380),(1004,15193905709),(1005,4511988654049408142),(1006,14868009003144),(1007,9814954521),(1008,31856872073),(1009,16270000665),(1010,17075314207),(1011,33887184549),(1012,603209015174944097327197318),(1014,17349573969517),(1015,17556950864097),(1016,17418433174204),(1017,23933823029),(1019,47262343),(1020,17557474343601),(1021,4403828994703911461),(1024,32263471153),(1025,4546255203830143100),(1026,5992632068366893),(1027,13012050987653),(1028,8316454741547053),(1032,2105997087206264822292),(1033,7436841672274457),(1034,15487425393817),(1035,28362222217),(1037,14521590422153),(1038,20493046666767),(1039,33344766005),(1040,11407237869474308),(1041,16789579000371),(1042,30252809881),(1043,8989434393762466),(1044,66940587),(1045,34841),(1046,16524806540943),(1047,13080608402997),(1048,7225763712521),(1053,8424486197093007),(1057,28367202957),(1058,1163753641891093773378710),(1059,25809699392),(1062,16524814699726),(1063,16455824940209),(1064,5858627394517110824),(1065,30913940105),(1066,8636626986706594),(1067,20217631886863),(1068,16795924777620),(1069,62215813),(1070,8601232957581420),(1071,25280196661),(1075,4259435576538536648),(1076,55404723),(1077,33479302861),(1078,8671255282406038),(1080,8776327622895752),(1082,7896168564861064),(1083,32817717),(1084,2328621563735804318860),(1085,33484271257),(1086,4492424285449174681),(1089,8989296954011289),(1090,34290891956),(1103,25411275413),(1113,17349582627469),(1114,8460291861991589),(1115,4602449328664315042),(1116,11825605145),(1122,34016178384),(1150,32930615461),(1157,15487836176025),(1189,34276208308),(1195,25819951767),(1196,34016166553),(1197,7335808347709413420),(1198,32405565645),(1205,4602449116050057890),(1208,24469078591),(1231,23936920112),(1232,34155127023),(1257,31325260429),(1267,4566174034208326818),(1268,25264680501),(1270,30255718605),(1273,4584115648161439759),(1275,4602484304986602658),(1276,83597),(1277,30448201),(1284,8671391780514953),(1290,32262672433),(1301,4548365709676407336),(1303,16243750131760),(1305,8883536456116848),(1306,33476931097),(1307,34290911969),(1308,17350658482413),(1312,17478922823711),(1313,57953),(1314,581386830296207356271087766),(1315,12941853804588),(1316,30255718093),(1317,8741134243223577),(1318,30256763552),(1319,33479290393),(1321,7392738841),(1322,32405559968),(1323,60118669),(1324,2180739286500249725485),(1325,8918790100606652),(1326,32813109),(1328,16239844942381),(1329,17060085273),(1333,2179892327468521247764),(1337,25473101),(1338,7526953492),(1343,31856872068),(1345,33484301031),(1346,33483494071),(1347,125465),(1351,2179891545427051039252),(1376,17281662946454),(1396,3248866667398195757),(1403,4257600687010240020),(1424,8811378329097387),(1435,32930613901),(1451,1201781422644042313273398),(1452,8811378329070221),(1453,32792193077),(1456,612804715951486085588665498),(1461,8459669358027328),(1478,34020383373),(1491,8458432946422353),(1497,75405),(1521,17135753572885),(1532,4257670494322711077),(1536,34154076905),(1539,11701114395173),(1541,30645766797),(1542,16524812852395),(1548,8917962505943723),(1555,16239821085227),(1556,13491865146389),(1557,27425319565),(1560,7858232463802413),(1561,87693),(1566,47273637),(1569,47262347),(1570,8318861533796901),(1582,8599510239698965),(1596,4187445389450875014),(1604,33479290485),(1607,33476931189),(1608,7258997147643027),(1609,33468265077),(1610,16792832002101),(1618,31714236441),(1619,1178151776705787165770914),(1623,30252827289),(1624,14045668524185),(1625,34288004767),(1626,9804459028),(1629,27431878724),(1630,16591649611424),(1631,2179693816136331194905),(1632,24201211924),(1634,16592452820682),(1635,22053726261),(1636,17140191948447),(1641,23103513),(1662,33885903591),(1664,4257601787620514324),(1676,17078477389),(1677,21650550849),(1680,17144230560425),(1684,25461279),(1719,27417975433),(1750,17143555255977),(1752,17419506904757),(1753,4602590340760058056),(1754,8883606128806068),(1761,4439367835569164935),(1763,8812409392309419),(1775,6203864581950501),(1795,17556937981593),(1812,33484780149),(1815,23929580069),(1843,125565),(1845,34020367043),(1872,12253580519973),(1894,11565310743172),(1898,17487013429358),(1900,15487826472084),(1904,4257672983957496877),(1906,8316454741559341),(1912,66972843),(1919,8597929985124405),(1921,166665),(1931,5282166917628467244),(1932,8777500291055769),(1933,26887657097),(1943,10280714513697289),(1944,8315629294612525),(1947,31746580),(1958,17062719519),(1973,11566520275590),(1974,20748873),(1979,31853726349),(1988,20222484),(1997,33484820633),(2004,2309849960702902084746),(2012,8600953362346544),(2024,5640446100970123),(2040,32800581688),(2057,2217868583338583885964),(2069,2199422119911302156368),(2075,27419548298),(2076,10280714513697284),(2077,16654588274325),(2078,8811378329066123),(2079,33320479),(2080,97),(2081,17067551),(2084,32122162831),(2085,4566173758384342178),(2086,8742592823282888),(2089,17132664728712),(2092,8495681052187332),(2093,59087561),(2095,27836912270),(2096,30253355662),(2097,1206236493492571726492822),(2098,31182898824),(2099,10758167108),(2100,13833189533832),(2101,8425243860378778),(2102,26488154770),(2103,4349084185837261448),(2105,65885834),(2106,44898948),(2107,15489719176334),(2108,33479309472),(2109,16513092575768),(2111,4548366539411483166),(2112,4474620094707689481),(2116,30914203279),(2117,32930621074),(2118,58556577),(2119,51728549),(2120,2301059674753244687010),(2121,25414952613),(2122,10387094950402088),(2123,8354875116201114),(2125,26488164517),(2126,24203315853),(2127,8460704588861608),(2129,3898442473245577348),(2130,17349582608037),(2132,1913118077396995599),(2134,31320526479),(2135,17349583166180),(2139,12393570708109),(2140,4511953607518925965),(2143,17143951617705),(2144,4548366539411221022),(2145,64317077),(2150,17487022118055),(2151,16868142848189),(2152,62215821),(2153,32140284620),(2154,2356526286485699772569),(2155,34291150495),(2156,13078217174155),(2157,33356404),(2158,17549015999641),(2159,17557482746016),(2160,4566420599288202402),(2161,17135753573012),(2162,4602449191089046690),(2163,34291176167),(2164,17137095488148),(2165,34022474400),(2166,65055),(2168,30252831392),(2169,17055254),(2170,8776398368232089),(2175,33484825289),(2176,30421524),(2177,15212553781407),(2179,33341983),(2180,17132664728724),(2182,4602590410152707234),(2183,64116),(2184,17350255039156),(2186,4494221511301360290),(2188,104636),(2189,17557487731388),(2191,17349582640361),(2192,34289608370),(2193,8989294401258658),(2194,8988945819975318),(2195,8495405637407428),(2196,66158752),(2197,8777913827689634),(2198,32795161),(2199,31326310597),(2200,33356319),(2202,17418840037084),(2205,20737567),(2206,33356341),(2207,33484288183),(2208,17418840553660),(2209,11016497345166),(2210,16390843957),(2211,11817724936),(2215,62235277),(2217,34291969214),(2218,30648126089),(2219,32829977),(2220,32405567689),(2221,8989020060222626),(2222,58551359),(2223,34020377289),(2224,33354305),(2225,30117277785),(2226,34291940535),(2227,32830005),(2230,8811239547181722),(2231,34019047541),(2232,2183724111765475848),(2233,17077693502),(2234,65079),(2235,20218434833926),(2236,19149334),(2237,17419644017340),(2239,14692886),(2241,8777703231672968),(2242,34291184318),(2243,17419646130381),(2245,17143962128088),(2246,17419646132941),(2247,65398935),(2248,64262709),(2249,34291936927),(2250,62005),(2252,34016149145),(2253,37033097),(2254,7929840842391193),(2255,8918925657080994),(2256,8210144768897684),(2257,6054838284820),(2258,3982992703001158),(2259,34290919640),(2260,30453813),(2261,33325616),(2262,33484826777),(2263,20217226874383),(2264,3665232769356296),(2266,4421140471510807190),(2267,59417),(2268,11565310218886),(2269,7931631046311064),(2270,31746585),(2271,8918857743186101),(2272,34022478005),(2273,33320501),(2274,33481125529),(2275,30446100),(2277,17419504545461),(2278,49737),(2279,62049),(2281,34016178336),(2282,17144231355081),(2283,8318658069502604),(2284,49689),(2285,32930613892),(2287,14692872),(2288,64309909),(2289,2338007312130887484578),(2290,34291942071),(2291,34291970750),(2292,17135753573000),(2293,13078217176217),(2294,47277739),(2296,10351428197436934),(2297,34291969262),(2298,51734693),(2300,34291155639),(2301,32125832838),(2302,17078479934),(2303,17078481470),(2304,17556937457305),(2305,8139278),(2306,33479309520),(2307,33479303328),(2308,27417975428),(2309,17350254516970),(2310,27432946313),(2312,17077695038),(2313,33354302),(2314,8883537142993608),(2315,13764335571590),(2318,16592989691590),(2320,17212682104501),(2321,39131786),(2323,6626779440683053),(2324,65392839),(2325,37556816),(2327,17078479982),(2328,17477337120296),(2329,20222489),(2332,20725273),(2333,8847524772546700),(2334,34273584287),(2335,8605532201037),(2336,34284602015),(2337,15487425658510),(2338,33308185),(2340,16524813914830),(2341,17548070436506),(2342,31747609),(2343,4186389445971357828),(2345,16524814698700),(2346,6626778629084205),(2347,2300951271014707333256),(2348,17556505140767),(2349,16593392081550),(2350,28191),(2351,8777703224578117),(2352,54837848),(2353,7611458537465989),(2354,14864923570824),(2355,33193800328),(2356,17131724417160),(2357,39599630),(2358,4494115958587740834),(2359,3983407167867913),(2360,34291184366),(2361,34291970798),(2363,34290913496),(2365,32125832847),(2366,3970500136137726084),(2367,33484300969),(2369,17144230531737),(2370,20741151),(2371,32935873173),(2372,32935873165),(2373,17419511098025),(2374,33193800340),(2375,8777492768830100),(2376,27432946317),(2378,1197013590535555301868706),(2379,32002907849),(2380,14868010840712),(2381,523012946070601720504816198),(2382,8706511870202504),(2383,37558916),(2385,8318657663932555),(2386,32936923333),(2388,32816202),(2391,14246448278667),(2392,4602484628689554446),(2393,4602202692574348450),(2394,10315903189158404),(2395,12102154865161),(2397,33472999081),(2401,20218434833935),(2402,32677944012),(2403,30648912525),(2404,4602343361617167522),(2406,8989156282301602),(2407,2356453067808730606242),(2409,34288009911),(2410,17349177612459),(2412,17556950045337),(2416,32405557920),(2417,64108),(2418,8740433449),(2419,14433817),(2420,64121),(2421,17062864115736),(2422,33484298981),(2423,32825933),(2425,43326090),(2426,34290909721),(2427,42018841),(2428,17557085586079),(2429,3609223756902590494),(2430,17552642490527),(2431,4548366679802964534),(2432,6489131755068493864),(2433,27417449609),(2435,39922311),(2437,49741),(2439,33350342324),(2440,2337917134241624332996),(2441,8847524773337796),(2442,10351222039006729),(2443,12116139500077),(2446,8495682662785167),(2447,27425315460),(2448,3898442473245580941),(2449,104608),(2450,8988400770710690),(2452,39922315),(2453,24198325389),(2454,31856873637),(2455,31451852949),(2456,3212766672973224491),(2457,24205675145),(2458,122539),(2459,4512023977606616235),(2460,8812546831262891),(2463,42751012),(2464,32122162825),(2465,32124522121),(2467,31778836),(2468,20218434833929),(2469,4584325795690396825),(2471,31316856454),(2472,31316856457),(2473,30914203273),(2474,13766483055238),(2475,114241),(2476,13218600484383),(2478,14182023462927),(2481,8880635056808559),(2482,31320526473),(2483,4582423495455047223),(2484,3609645969367662622),(2486,8212343651896452),(2487,30645766793),(2488,61164169),(2489,31320527015),(2490,31316855437),(2493,53549703),(2494,54085263),(2496,17557482717337),(2497,4530145099213014178),(2498,17557489019545),(2499,16930540702879),(2501,8883597525214873),(2502,17140997254809),(2503,31319214733),(2504,17419495893657),(2506,17552508808857),(2507,30446133),(2517,33479301792),(2519,8813096316015770),(2521,4548370460463941780),(2522,16797964831),(2524,15487834337940),(2525,34022474448),(2526,34290919649),(2527,87695),(2528,17078452791),(2529,17479216169535),(2530,8455123784473118),(2533,6627193233942674),(2535,33065617046),(2536,28361962132),(2538,25467465),(2539,16805568589),(2540,17068077),(2541,41492101),(2542,8600748830315156),(2543,25280464532),(2546,16807664173),(2547,4331844943832257678),(2548,13766487773828),(2549,8388132096732703),(2551,4545972073400691224),(2553,4584537443732045337),(2554,17557485631676),(2555,17484837060127),(2556,34288008375),(2558,33888004843),(2559,8314526829172761),(2560,4582848597644053016),(2561,17488635882218),(2562,29175148210),(2563,17349573951596),(2565,29173310630),(2566,8811378329081498),(2567,8315625261029421),(2568,8315625261013549),(2570,32527967893),(2571,21243959942),(2572,7779280525869),(2573,32927468181),(2574,4546044366290186777),(2575,7048440804577817),(2576,8989227832695505),(2578,16860071664265),(2582,34291178679),(2583,2356472141043391890594),(2584,7776058512429),(2585,15186826285),(2586,17349552931377),(2588,34124366385),(2589,15489718126728),(2590,33356409),(2591,15489718126601),(2592,20742687),(2593,20748868),(2594,29655608),(2595,30256766665),(2596,8314525749385773),(2597,14176621441039),(2598,13835337804948),(2599,8989227819822238),(2600,8989433978252446),(2601,16270791236),(2602,16522764386865),(2605,24199063573),(2611,15490927663776),(2613,34288812751),(2614,22995090575),(2615,16807682605),(2617,29655614),(2618,32810025081),(2619,1201754456466003013745814),(2620,17344989511183),(2621,17480558918718),(2622,8878990218555969),(2626,49901219),(2627,16809237037),(2629,20440229005),(2630,3681705219385753631),(2631,17556945861792),(2632,17557487739597),(2633,20218437193225),(2634,17557482732704),(2636,24203315861),(2638,26348677653),(2639,17557486934716),(2640,2356363878522562372770),(2641,17555867409097),(2642,8605128499245),(2643,14784962079),(2644,185157),(2645,2291727934577092434574),(2646,44073521),(2647,16243062268461),(2648,16809255469),(2649,32825901),(2651,17487022105231),(2653,16243074091053),(2654,15902170780814),(2655,8777703231672841),(2656,4474619265758016009),(2657,33356396),(2659,4582705657620214281),(2660,30648912533),(2661,33481150168),(2664,49743),(2665,16523997569703),(2669,16441032633406),(2670,10623423044),(2671,8918789697149641),(2673,4475101932080),(2674,33468270233),(2676,31728943212),(2677,8775298040541844),(2679,30916562569),(2683,4583586923737330318),(2684,17350251357876),(2687,32022093),(2688,16655527532197),(2689,17557489050319),(2692,17062715423),(2693,33340490),(2694,10386271933336068),(2696,6489025786398395913),(2697,54077071),(2698,16386830994574),(2699,30256759449),(2700,13494286078537),(2702,17067545),(2704,25945996336),(2705,10281059184822788),(2708,8596278272615957),(2712,34290916542),(2713,2236405857767107429538),(2714,28360124552),(2715,32799794),(2717,30922330279),(2718,17553716244121),(2719,3897453799275040900),(2720,8777431574212249),(2721,8985372407709337),(2722,8773508515574418),(2723,16930540709017),(2724,17136699139222),(2725,17144220045977),(2726,30253596313),(2727,8989156283858585),(2729,23364127),(2731,13288543969848),(2734,16798740181561),(2736,8918855859116683),(2737,8918855859116676),(2738,4602449121285595810),(2739,25276532777),(2740,65098),(2741,17416283325087),(2742,17141403320991),(2743,8775229331034760),(2747,17055257),(2748,17143945318031),(2749,8315629299898413),(2750,32932973188),(2763,37031556),(2764,13764333474436)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29648,get4 s29648 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29648 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x2a3828e4c791ce1af91c90cdc60614ba5ea330a4e22eb8ba644286420d288fe33a897e1be9a429de946e93b82f23098c229dda40ea7c85420aa85a604088ca1a8801600a833604f84024049505150d1164478aee448452f97a834a015864223f86fa93b8af62a38f2a3c886be3c642f330b8c160bca40909ec4761718e4a18182e609e98ce387427b1818cc29388bb607782e6150859614ba31e34a8ac62f4848209e9921171c4761d7828617186521958c6a8db9a5246a45c7181875e0a18cea11da89e358aaee1718caa39d8ef21e78ab53bcc6060b99d5d39dccaa33aa1fe1818ade03d8ab719485f214645c793f8ab63c38ef2171a5c91e7cf0a14f8eed1d7c47618182e61e7875e894479f633879d392c1de44285b618182860b7a5ee330a4e22ed8b9233aa1fe46481ca0a39bce6f48c6a15585a693fa9224f04e1f18182de33aa1fe165912a3b9911644790ee2bb9136413912136bd1d248c8aee492452f31a8cea87fa2c61818cc29388bb6015852e886a3523c1452f18185a636b8992474852e47d4daf0779c620728dad2f4cbb6015a9420be85323c1454307786060b785424469116072852e6f3454306f9bce15685424c14ab713d916d1e7c6521958c6a1e7465713d87d1194c65619447d334a8ab62b1a1ca891a4411e7cbd28db899244a475f11d8ca639da2c6939a66a2e4aa0601598be35b860652d8d2a93f84f62b1aaca3928c160a4a94284989ea387875e1f491f247a879e47b47d314f91561f491511d7c75e14f91f5387c54215b93d503dc03200880f683244f70c1802201182fa07684f52f4c8d2237912911dc4762f48e1e678954a43d8c6a56999ba44285b60a39525678e08666e55a743886069de946e326910656981ea406a565569ccea2438d3618190e266e9106299946e0158bca27c8b5616da50a56959bb43892f5387c4762f490e233a897e18199ba330910a37399e225689be17ca9ca8e290f6387a1c22c585a29fa59e31128cea18199ba44290e216985f24aba38a9c58522a699f41676c676676428f0a3a351676c95a3288d9d66ed0e29de8c9a33a890e34d946e18199ba441ccea376a4e244185f166eccea25fa8e616d92e2374a9ca9c6a705438c90e33a897e082aa9eaa6840a24888ca1b3a451401e2469384bd38208bd1377e56605b4bd311d890e33a897e18199baa2a8bd20b88dde084a9ca9c6aa8a8f4a1c686a886606885222a085a6a779d19377c8ce2f4e8aa1818cc22438cea08299da17b8dde86e85268f38bd2a69a68634ca1864384bd318185a63308dde54881ca70e988686181a2079a6562f49f3e0218c8e40159db551a8aa54885baa7159bb11da70a33a95be714a21d66dc9420ac599f4c68fdfaa9887511dc4763f7a0f6667a3ce66bc5b6185599f3f7a77a31aa21e46d599b23fa4ed3f7c60606f8fde0b599993f7d99e3f7aa3a552599f23f999333a822217b999214aa5993f7cfde16da8e53f7c8fe33a8dda3748b9224a89a21f2844a8db8c6a3f78c0d11dc47682091a911de3b211daaee4bc423365a881608c447718182e66338475666dbee0779d7a138a77911de3b2a8e9545110c1caa2d41fb16fa21ea9ba1e6184861607e844211d5997329a77965bd1be2bb91e9655c40a24b9029057e55e057804d64ec5be18552170b5949943ec8f6033a2e1378c2d218d4dc39c690f92d7cb5e4854cb70848d021798de286ea7f2370863a32d8635399c82a26c4b1b9778e65297ccea19d8b19214e7ce214409b2978099646cb5e921590f94fa4f9642c1561a087e69585907350a9614fbc5e218c53a7311877a4e98785146c51a4fb42ff23fa59a33a946e00c89e60bf80220be8d362bc80f60f7590394c98df03081913b5c5e2a428ed5635cb3293858d3084890e8f48cf28719f3634ba18650458cf925894e86b402f148988e00b8359631c432185508b9c5908932dc4c632d589b243a9ca9ca98993b3e38a2b7890e3ab8ecd630ccf22579cd68e58ec632988a29e78edd62fcca6a4857c70b897c5628c94e374589b179890e96791092d8cb62a99588f2438eae941988d625cca68f1588f0d6a6a6005aa7d61fdb128688d193b7cede34a58372d29da55eec62e6954fdf2a38fdd3b5c2ca240a5323b5806e9dc5763352a90d5cdc95a26b56cb9b195d9099c9020b2820a099560b5828f0159ce1c28f1560b159855a155915d3c0c5664768f025825617135a6553fdd61669a841a3fd50474119f9678384b67f0436b0da93c9411d04678884aa7fe563f9989a952cecb3a585c49a1289a81561db4212b9ae554bd4fe8ed8da1533c89a2278a890dbdf727cb436b54b94ce9b2836e7cb836a79c436f0db9bbd54bde2277d83a60de99969b29dbd541d3ca538d4ce7889df60e99995533d4ce66e838e66c54cf0e6a56d346dee23469f4152fc11e868a0e636a53c345391561e791514c7d1da2b691c54c3c8866199dc94b6c1f28bf50c39fb92f125ac96a41bc706a8550333299505) (packedGroup 6 0x820802606382320bd927643990de16342f746a8d4225b8bda237a36e31c85c20bdaad108cd1ba2378992570418f009818e331a77608c84361108b062e495262bc92f5110c18e331844210dc2320638cc623f80268cc95ce10d91ae54988de2f0a352647954910dc0260638cc608c95ce6d88a0e55242330638cc600982321aaa77611084364c09532821955643d8c6a8d48882235828a564882a56c444368da1d508cc18e33182328cc81de18184421689c8108cccc6063a3320098231331ccc682095b5331d4863134cc333caa8d313c02657085c2303d8c60904bd3257a5292f0e386a8e91d52e4d3ba594a08655290f631aa35222088d63a2977620a93e52c1db625528a0e6d8954a8cca0864ee4af3173a086192828d2aee3865524a1b2b98e6eaa5486f8ef80caa6347c31fc818908cc2321f0885f17089c11f0db62481875f16e89c108cc1be6d88ca6a8e86aa21b844a5068d2a2a38ae618782325a34613184927910ddb629e1843628f4613abb93ad163ead21708d528db8592184858d182e5f64c4418f06395ca063802657385c218580261d7818e57385c2182860610f90024f8901a1f0a2624bd47c323f820a0b2a33a93285f6887aa6e33c8c6a11b8d320f28521182d5ce170861617098c625ba0f6237aad2669a36e407901631ca3faa618b06182453f10f87c1063c18ea1a80268d595d9063c6aa06341fb66d9b85063c75e009818e14f822e286850207e9301063c44a25d8606217818ea72a71a66ba339063c2ca08285f6a7b902a054892e26b87ca82980c2063485f2178aba46e886e4fa4abb23f8aba06f91b92aeccf288791ba31aa17e34ca88a5648a8e08c453f009860614f82d62ae844a18585be44e886e4aa4abb23fa5de2ae81be44e925a16fa50aa3392692aeccf2112a21e31aa17e34ca88a1858a8e16f913a08c937d2adc9564334a5b2088cc5292c8ca2a0aa75286d3028219555283c5ca270d8c628f486f15ba88914fc02621b920614f934521be086a8e9139217d556a8e91b91f0c56e187475f009875e1f0885e21b97e2170a86a185486f217948656f485f73390f51f0c0261f0a0825f585c263194ed1f0e0821aa96be16e98c653d479f0728f4d1d7c6060b9a2511aac5c2a3946a333c8d521708606163846e9a54657195a20e81f96b9195e0824ea464b6499549184cb1231388de8b986123368a190bdd9a6a9b864a0bd85928fe8616a618b06104860b336873a283459728a8af1150d27a5da8fbe514453f25c802606f88de8db810682181f231a8c72322906a419a34608f90562c1860a15b80c2196941a8c1968e1aa86b21ad888e3038a5a33889c10d2cf8e9a940ff7249ca22fc9c49009c02603f853e1818656150834a8b285b60a38c6a168a235009c0fe009952903fc0fe0d2853e02c8542340a70218189ee084a79e240a72a3b185963558dce256a85e306a37d165c0261a8454300980fe0d2853e02c875e150a8d6165a88256a45431e7854264e479f4ef938a97793b11d7c02603f853e24092ba1a8c54264e8657009853e03f834a02c92f914fe08214f45c799a84c22e345974ef939a3c79389162c426186454311295c514fc02656e434b009834a14bc61610c947914ac1d293140ff00991b214b802603f85421818cc286b40ff009854214b853e03fa8d600985ee088a32686b996624a894e2e4a2b20b0815214a97ca1e9977914ac52e03f853e340822286b996617b894e0b0a8d6015852a1468d3e23799a6887865a31a8d7a2cf82f28248aba0c98a4914fc53e0098543abb92f914fc52e03f822217b81be009853e86b996624a894e0b082f2416a88e1ec95c65628816724453f14b822217b8d02147847a131a9166c4452f00991b2009aa3a55340ff00980fe26495b911dd96608885ee34082f229fa11262882c10d2c5ba55342f334085ee9c3427b31a886d009c47609e802618190e20bc8cc29388ba60d28cea25f852ea2743375788b2a57942f30d28056190a5b233a8eda1be9f3600c803e00882fa0c082f24418c260cd402711d802609e40370c082fa008803e0a4813a2e340271818026330a4e22e98bb633a897e00d852f87f9f368d680562438212a72858a217908900dccea87f8606330a4e22e98bb6442a5b224392ae00d80320088bc203e826d00ddf363098c162b1805616285b20cb852e0da8a8622140271818cea96c9f3600d80260a1a89e1948eda0c082fa4418dca3058c2616f89360da452f772836900dc97ea72a71a3b6402796c8cea87f852e35180261508ed9009c60600d80263d88f7a0b880fa034853e65c45433d785ba972452f2438eae33aa1fe7cda5b27038eda00c803e00882fa0c0852e1a88bb69388dda03e894693282ae92d87c204f8c2e30e8b8e0da452f7038eda0c082fa008803e00c820a33aa1fe7cda5b2243897e2329582248893a9388c163098c224e9833704f80fa2e3950509ec47609e833614ba5ea44285b6190834a23fa77a93b8c6a)) (q (packedGroup 6 0x44c026063803203d801207e860600d816619086fa17e826609e81120b78d2a31a82910b7c5ce2b1866e81f968a10f87fe1979f4630ea03509ec5ce86daa127a68c6a0e9837a34a99d29b29e81099c026063803203d801207e860600d8166099827a81f941509ec60600d86421bea4fe31a827a0a4e07e4fd968909ee0865a742670048026063803203d81fa1818036898816500dc90e3ab8ca68e0a51600d416719086fa0599b5a43da38a31a8a8e86d92a64e388c24de41679e1816610f8615059c6421be81664a9938e4dea4fe235865e09e4167059a7824a641fb03d801200c80261a8801200c8026181a78607e82de09986560a4a0860fc842618543f3883940d0b7c1fa00c8012063a5161958267898801107ec032009a78618185fa03d801206382661958ca62b4a38294590320a48ce62b68ac607ea2ea4ce93329ea9335099c60635b803200985fa9e182e216a9d61044c642567401303d80320638026004811209986421be9b5a43da38a31a8a8e0b785be0a3962250088c258c42df4ca93922bb937d099c11233c860687f90f631a83f207fc8d25f18875044c1fe19086fa317811282182dd07fe78618185fa0b885a2758411318185fa4ca905e4d14013009818e00c80f624386060048ca62b4a38294590328e582923398ada2b185fa9e181fa04480379dd895a20c8c2e30ea26a015803659c41138e5811207fa0865afa7aa5a341ff82196a107ec95e7358b7294a803e00882fa0c0813a3e54113181a5160a4a3964d1858a4aa401303d80260638032243853e19086fa07e826608490f68e28c6a2a38fde06c826e03080125df86ca5ec401319086fa24381fa0999b5a08490f631a8fde06c826e78d81b6071a6ae9c6a9ca33ca1221408bda00493f6a2096ae20c87262ea869d004cd4a16f8afe25c90ca431891a0048112164401325c891a8798ace07f8156004426719086fa155a086099455719086fa93f8c6a150a0864fd968d150e4ba5a841fb19086fa4e4937e07e8b924aa444382095c10fcd6469cb97690b7d6a25a38aee57d426750696a22e4968d07ec6424e486fa4df865e1ff890e3ab8fa23e78ade93fa45288aa0ce4e8883290e40f70638032009860603d8b9a0b782660fc844217381fa8838cf287f8542456856e07791d207285566f3456f33ca1fe48c8f2e3cc860632990326308ec634a829249293ce2b1865e19b9a4e761855b619800d150e51693f8dae26491d107ec2660fc86062e6a08207e44430fc86062e68612234888234a86aa2b6925a9ea92410fceaee099c6062e682de09985c2a3d42671818b9a44e82661848442163426744eaa3a4d141fb82191f5057c10646a403300c818e05781fa08282ca102892e0acaa9a20ca5c21b0826694783f107ec20a0b2840a24b82b2970890e2efa4ca028a6aa93f84e275e415f8208c4d013c20a260a55e05781fa013453f8208026570423307a804d00cc982063802608c88fe19080f68afa776256883214f855a33c9b62088803231a856e150896e18681ca7c4906e48b456f48aa72e472455b9dd88328af8642156856e150996e8e1861b25b906e473456f156a77620c805623f895a8af8ca69458a3ea5691ba15b91ea45385c2186456f15b8b06451456f172858a3bba3c5156e77620c805623f895a190925a47b8f228e198964724543490a8021e788d621c453f063823203da77620c88fe256898214f8cf2088950e00cc0568c58d262b18c2e367893e8cf80323f4453f009818e14fa77620ca2be150aa3a06f9f12ab487065a0454306fa2be1908542a8e967e57880ce1568239150e2be190a516a8e967e3ef940914fe2be190853e6d89b5a150856e156886d14fc1be8af8642283aa3a5a840f70638232190802614f91ba1be80f66d6864223f8cf234b8d3631a8a8e86d925648f88c245840f719086fa23f80f62bc920245885ca9724af386d8c6a34b8cca170a3f903dc0f62bc4b071ff8b0514fc8fe51a818e0bd818e8db8c6a190853d2e4c7fe10f8b0703481912bcc6421be86422bc816648f8aee4774167059a1b52bcd25689e91c903dc64223f8ade93f8c6a32a8d363ab80f62c1a1b63cf923e19787fe8338af24994b0786d92552bcc832653456f919962114fc18e93f81bea8e853e7c4940615b94e914fc53e5024a0fa8e9f125a342f719086f908cc18e009823282082f646a499331a8d528d4887e8b1a9b6a6f488331a8ca61e788751aac95e3d18f428c68d5a3b742f782082f5163d50e33c88de93fa3aa53985435128fbe5d144435438b7225788de8c68946669865a930877910dcc6a98842f70bd8436077860616881be0b99bd110dc44233c81be1818ca693f98c28ea82921509f1210d9439150d73a3ef9445110c8de18184421508b72a8e95ea168a2de8d44543237aa3a57a9696ab499a62bb870619696865a98ada241a24d110c606329a4fe0a4aa3a5038437170856e109860d0bdea3a8db96be31a8cf28eaa4fe1504233) (packedGroup 6 0x51934e6b58b4e1d287d611a934a87a9351217c836208934a4d488d61a08b9621c86b693747a3004a2be190934a7c4934d14ac01214a930a89e935d14ac5b200485ba14a879f0518b866c186c31b08b4a2d396f91b0d7222d496f114ac5b216e82ca08288fe004a8ce14aa3d22da86c116ec64288c452b16e8d4aa5885291a8c6a209946c318487a11a8c6c21e786a11e8cbce6c2479f00482ca4c2a32a4d646c300485b21b48cba75d80120b2930a4d6a2ce4d7403309086c200c95c11b2c5ae75e403311286ca0b480321e6e75699145bf2d49b4500cc2d24ac890216f965e5968c7a00ca8de4ae96511e5dbea696875f5d9a6551b8c15606246cb11291e21b286e24a490be1bec30a87546e347881ca323a38e9f2924282d92591b2c6ca47846c300486c259191e2584932a4ac82d208285ae1b887ea2da9b111b8c01258492b2597a5d259646c309086c2570412704982bd1b0c44a1b881ca1b092b215c85ae3179fd27209fa6128849a80ca3c278e46c323f913a1b0aad64a446e311286ca16fd2b232e92b216f85ae80c46cb8ca928d1b0d13a0b3aada9d587ca4968b529eb46ab8ca956d1a8c9028e9403358c80322ca997a58e469f0848cf294ca716504a38919bdf125b8447b004847a86d46572ca970907fc22e07f461f1549305186c0ce032941d185c0ca50d461355a8b96558460f8e196c5182c01255c45ff333896e2a4868294d45ef004956916fcc8e32197e516ec012583a38659d459b178a90a2608dc115dc01254545730b48eceaa0455f004956d151c012559452b0048aba581447b3239605112c01255d443f0b39d79099d19a004c44a00441cf34190d9004c242073801215da7b107fc1de06f9c81073c44a07385be30341cf07f92f2099843d06bc1ce11e81ad10fc44a182860e1668432151857210f855e8c98529157c432260852a355801207f843214a860611885fe184452b181855d10fc60610fa32616a8d0217b820a374894e0b09b120518f5a94f8826226852910fc43e07f85fe004443f07f954616e843d15cc1fe10c857200446137c5989e6af8146619aac2257a5e604e96b227a808270d8d927c7886a7ca43df3b2811697983dd151c60a183804a10ca1ae00481fe151861d183c44a090457318785724f7455f11885aa7d04547157854657a460b07f95c117fc546551459b11281fe46a458f47a865e47b458b20c859915bcdba2ad41ff07f85be27041ff21781fd140e04a9489b3509eccae4f38d9d07fc1fe162827a8b285b6270427b16281fe09ea3324b889c110fc432183427b15b843e07f895a0048606163a2ca8c985b60b5827a4859b661408afa768458f004858ea8e8fc6552458f1d7919515bc1fe15b8606163a8d60158d56256a326a16859a2eb8ba63068d9e31aa36e4458ee632b458fa3581fe8af8a3e10c89c216e953a550818e465458b16281fe8cc9301162e872004858a46e41ff099858e17f81fe0a18606576a86aa35816ea3c95ae6db82d624092ba2ca959d163d93a07f450315d860d07fc50217f92fe1638012a1a81fe46d80b20b2a8f907fc01206f85768ef8fae07f958e2109fe9163c58e02c8f92554458f16391b517fe5d200445cf2d88779140d5da140801210f8c7a4c0890208282ca76b9d7a8da8cb9163c012162c5761874503576850246e42b3240820a0b2840a697892e0ac9ade932456f8ca8011155e2766428d0255242930a4a18114fc606582452f2808a090e2c38aa8843a3179a1b9016c05a0e845038ab8011017c05e410408f020808d112e39e004443f3438011109cbae2e98bb601589fd0fcc732a7443a71a9a83d04ac12a1b8433733b994d081c8ba08142df3978da10a4cd0e83f428f294899d09ec44a4bd42678b0801107fc18218741fb1e58e85063c0ce1f98191059c0ce06440f720188e903cccea23f86761ee40ab1a6a0ed00dc0ca03394426d6968d00cd652977963100bcc2a806402784b8b7d004c01200985c214b402700480265754013063803203d801200d80f21908166173802e821828e89e8c6a43d827605480aa8afa77620c81b22bb8b2a5a041b33b4969102ae0865a78b2a2bb96aa830968900bc1661908976243802e9dd883207e8cf208490f63ab8c6a3f781b209b80aa23288666238fa507ee0860cd402f059a08600b888a57c4167190896e05981fa8afa77620c81fe43d8c6a35485c28d4887a21f88d624693664da87a21e68dbd07fe2be8e193362bb933107ec166072864289e938e7c486fa4de41671909312059a2be9dd860a1f288328339315059d3269e0930600bdb5a9c5802d03cc03600480f600c818e03ca20e03c85ce18181660a38c6a43d88f1059c60623390f631a97c666740f3181816643d8c6a07f816643d8c6a33ca1fe03c4167820931a044e3864ce40f34c6a72e4db402f2438eae0848cf200b403700480f600c818e009860607e8036059811208490f631a8fde06ca4d26d6890e33c82121818eae17f80f1))) (q (q (packedGroup 6 0x4bf48cb78984167b3485f7b4841678a46df2cba491097c17a6df42530978252232468f2998a7634d46479ba832a0cc8caa34a405b01699c205f993d0adc2b60fb45cb296889a524459722a893e3734583226889e2a2a59114bcb0207e450f63d98e221a98450e2e12aa4943772859e2e335405b06081766e6402f2988ba29a4400300088f2673a68626440030009e3a2a19ee2280802e673a6860f39e7a847a00e1178bda30aa01a1ab80920a3402f0009e3a1cc802e79e8376806805a7f443771cc87660c4d062803405b0258a560e286ba3a48e963a88e163988dfe98a8e02083850a8039c827e984ce8fa402f0eda0926ea817a00b845d000ca867b88b0a1cc841601699ce9a19e7a0dda68679e8a562a19ee21058b0a280a1526ea80a21a387b28068bf62d68eaa3ac8e163828e9a3cd83122a880024f4a3e1016ca021cc805a3838e1239a8df23808b5a8038bf61d9a0190d0e02a9c7885e9c79e3a2a19ee21058a162998c260d09baa26e8e063358316673a00e0f686de16543439c79e3a7f4833e67383da4f2433f7978e06385809675e85827ff850e0cf431b29499ce1cc876a1dca01a803aa322fa8a064288e010baca1e019837202586b2a86a2ed027c09e2858b028bb8e1a0baa00e0d087662f8a0190baca620ba86460198e720c68c763128496888a0310eac2ee0d0c7660d0a01a07e9ba90d0c08294f42ef67389c2803428f3b29ba901ce02a80887321d980720a38a863d2428f2809f422fe87322609e7a0e08a562ae8a0d01ce00e80aa0227d0a02e01c9e7a0ea83820bb8a522c086462808bfa14b8eaa3ac8df23858e8239e8e9a39083422e78d4e2a8844e172a42101cc07280a9f4202983ba03e86a60a383ab3ce8f490a3c3aa0a348d31b988d10dec37a7f44abb2c292b638c4a4f1da9b11270ea32380a9522704a13060a019283ca867b8499379e83867f448f30ec9fd1234cc2223c40072c3800681c48cf2a1a02d0eac3aa7f446db7d0806a80a86da8038a1298f9ee223386a61b98a0e8089baa2fe903a0248e2e79e8e9a2a98a4e42948cf01aa63e7b89f4280a885a21287922649baa234903a8088c4238b8bb237990a623348d32f683d62ae8c2202988d280b4abb01aa6d92acc9c60d64a0f01fa411282ca562a98e7e38c49c32f7a601267ca3a8aa438f0e39fd1264c072028a63a0f580f9260c3ba9a048f329983d645a48d379e8b023a148cf42b9e79230c7b260648830328881222ea3280847fb23e8e651f8c7e25d287fa5e04883033943921fc31678e487b197937921bd34e2d1935d170d5a217685c24d3485f7f49e3aab3839a9a199cd1f5d256922938d1f1cb4a2d497a51e8c00e2ac479b3e094d6103951d1e5e6d24d346cb0039be11aac1f62aa823e65a9436030a3065b9464b31e921d14ac0128878c7a876935911ec012887973107fc06aacc403306a81fe00c42b701aa49d06ac24206a85ae03a857506ac03208b81ba16885ae0c29981044c0ea16b4033044a1da00c4113192852a0ad81aa1b28112166931a072847a0c298d1044c2b61b2852a06a80321aa811208282c61fa8c5e2da8f8a6ba9afa1269a851b2c1aa40f95211aac1aa548464b1b2803206a82b614aa1da0b192f114ac1aa46a447b6c4875e72042b715181ab00c824211e81aa0ad852a03aa23214a80ea4aca0b64718fe2475881680688223f291cd14ad2b207790be072830a6fb42b706a82b60b4879a14a45ff2d39b4514ac52a17f460f2d483f117fc2d2991452b14a82d224089564aea1e2a3389a61f287d6641961e58d85fe595452b0b4a6460b489024ae852a32e9466072879514ad9060b4890225589a61f2a8ce81f843a1b899025aa42b70ad87c6190a0b64358faa14a99061b8926514ac6424a0a07e86d991255242b7192919106ac60e4ac81aa23fa1d6ab5830a42f911506ac60e4ac81aa44580ea10f41ab18392b206a81de07287a106ac6aa4ac895a25d81de42f81ca0c2a3a65cd88a2208843a68a9c4a1da8752188852a0ada1b2253a5e68c381aa3f946ab4ac81de07286aa1e8c14668a46ab4ac90be0c294aa46b460f1aa87c60b489029d5a8ce183885e64187a1217c60e0b489024aea7561f5d46686d964d183c2d29d581ca89e860e0a4a68e4ef460f07282d2240a8ce015a7563b59e6e18347a3595860258d46ab1e886a91e7c79e4a08b5249347a31e887c705185ae6c447a39d586420b39136641912d1e7cb4a2d392551aac64a477a87a476464b32e81de16ec1ca7298c8e321928916cc49a6ae452b44c8602449447b00c824214a847a16c85ba9dd87ca8758286004864220d88220b5864a581960205587c1192c64a004a07e1b8966a5b4a32243d464b00496da81f864a9cb45bb05185a26c445b3004951600486a911ec5b21e8847a00485ba1e7447b1e886420049572350a96211e47a316c80121f146a31f99b9914ac03209080121a8826614aa1d69dd82ca1f2930a07287a24d5843a064885e) (packedGroup 6 0x120425f80499c21ada001065c8021f8414f1daa4ae28da4a5052dc7621aa01d03ed9f66b0817e6c040bb00a8d15029cade2b680f9027da166bf886a6c34093214805e2498946053407332582dd017cb822c78851002d3f28258145001ca3297640030008072001800a01780021e39f420ee99ce027863e0248631027c006002805e0efa02280a80021e38c427d08bfa17b405f00186da0004007000a66a001800a0009e3a80a9f42106805e027a02e2f980a63109475029df420f2863e18c99ce024c1760249ba9027de3a80a80067d0841a029405f78ea02a0019f4210693ca78e838e7d04007017800501cca866c4405f00283c68088366000819680a4007000a02a01c8006065a021001c00a0179b11000e02a63f98fa00280062f6809e0009f422fea0220ef828d000c09e0018bda80a98fe63e800a0ed80ba80b8a7e0a3835a000a02102ec3b62f698fe63e8bde0a3a021027c0062f69ee2004a02a0029e3a105809e7d08bfe2fe8be6518a01a808a02e02e83ca18c99ce0de9baa85685e6a5b40bb0e393c9027c00680a800a09783c6027a021029c012518407378e814a002400700280ba01c80060ed83ba02b400701c836602ea02a7b88b0a004800a78e841628582ee7d0831653b800680b833e0fb80a618ca3f64fb85e64b3a20e540433f0f280af18f8632673837a6ea80ae6c440071138e3e38d8e0a1bf80050c5c00a80a9ee22c280ba01c9e3a10582ee7d083160cf83ee0299fd218f86328fd85124fb9fa60b6849a09584ea516433f0f28c2228499cd0c5df4280a8a1610583660048c420f2844e6738e3e38283910bbc3660f099ce0dd873288c40036c480029bd40730028072097428f28b807701da6e501cc0726c4425f7b89e3a80a841600293ca052dfd20e6839e05240bb004800a09780ba0ed8381097c0121158381052e0229a899cd04ac17a80640bb80a9ee200483aa78e40b78db928102bc0ae0aba82d024c2aea36408f016825e66a407729ca69e02e80b501ce5e6605802a2ac405f0f1a69e005c016acb400b0dc805e01c800a6c49e7a01d885e0f840777d0a02a01d8be623340777d0836601d9baa2179e3a0c5812a673400b6c480723d29f420049e7a80a83720d9800a8088bfa1ae8b0e0a399cd002c0723d29ee27d09e7a80a83720028bfe806808e80380920f79ba9024cf4a7b883660de89ba6738e060f5887d002cb0a0048366113807638f8e3638e9baa3828de61bf8e5a3b281160fd99ce0028cd60d19e3a26d807e1cc814901cc05e80a837201ca0220249ee20d981976c48a022a1814683aa02e1cc808201a82ed024de7a024809f2f7a02e14b9b11024ca02114836651d841678e9b120f3807e065a53e0249ba901cc37279ea02a0d983d20f69e3a6739fd20279ee201c9b11027ca1610583420cf9ba901ce02a2a181462b4a02e9df809e6ea405f6c4805e808a02a0e29f422fe9e7a0dc83662328a5a01c8c468068ace217a02a7d08bfa2808a567b88f4a2c28aba1fd8a09296c05e0e283e20dc48cb017838a0fa83711aee02a7d08bfa0048f4a2bf438b6c4805e004a02a0dc838a0f3806a83a9e3a7b883ab10594610e2e0222809e7a0d9838a01fa53e6ea81960ea8bde80b852f00081450eaca560248aa67b88e922a18e16961a02d065d9cea8c86ba065a0190e2d9ce8089e7a0d99e3a0e28bde2fda02e8068a8600090767b883426ea438b28083660518732000a02e2c083a90dec1767d0405f6c4805e0de885e00483833d294610dee02a7d0801278e841a518431710680120e2a02e060a01a308838101dc36601d9e3a0f581766734077004841a285844e38f8e3a3828de63969e5e0c5a35e673a00e26d873201d405f6c4805e2f684610d0c4160de405f79e83720f699ce025801214b9baa0178ace051834226596d61fb881e5c1405f04583da67383d2004a02a0d98c3a518a53e911a77e020805d14bc37279ea02a0d985ee30e8c26806852e80b48c36e884126de485f047a5e5097c25e7cc438329988c10dec9ba3818cd5017ca5a21788ca29886b20179e0608343730dc9e7a0dea0227d083822c18b260e093c92c9cf4a1b6db1252b98150dec3720de9e790e2cbe60e2407301c86d92c3e12a42b4b0780a9f4278e841a4f2437b0dea02a7d093ca1069b129ba9e390dec37a7d04aff84a8e8d2b4cad205143730dc9b112bec90638a4af324aa4752bbc1ca470484b2128c3d2b4c95e52f4acf00497150dcc45e2b39e7a2a1a02e80a811e051a5e604e873278e808201a8a1680399ce0dc82ee8088c3a0baa0192b3cace79ea11e803a71e808a02a051a5e61cc80024188c3e673883a78d4acf80a9ee278e841652340b702d94892b1ca2e84f4aa340998d92a2c06a9f44a772c98bc5298dc1e700841671e4a5b7ae9fca1059e11294c8162de4a0f914aadd232c8ca8024a07281a0061ae99bd281c6ae1ac99c5217c85e8054563159853e158921d270cb3237349932cc8dd5260e8f2)) (q (packedGroup 6 0x23f89aa0c2862e0b389a2524864282d949e10d866607c828a5a0a07e5d646674af864a4de44374dc97760ded4c655242a706082a6004a5ea466431326181a90a9c5a206088fe524864216a9b620a98012484921a48991e62e5831235482af3378dbd0a9c5aa06082a60048a3e25588fe26887ca82d843a0ab81665b942af82d895623f89a21f29b6228f82ae07d94928bc8cde00496d22e58d521758dbd0abc43a004816659842a723f864282d81be23780125b680ce51a954a07d823d060c1820ab9492226a0ee255882226b82ce1c6a0b606ee7b664341830aba0b606e82a6498923a060a48244c87e692ca4ba34091fd060e0b648e87e64a381824a2830a52a927e2e5a94e1e986aa44c41834a38d42461818252aa96249f41830b39132060a5090a9c1ba0ab82a6920843601281de8fc837a35b8c7a32e9ca6072911692e91bd0dec56e32e91de9f7837a0729c6d10dc2ae0a9a48206ea0b6167a5d20ddd23e49991361f9a2764808d0292c42a726181aa0ab81ba16782a60dd437f86d92690dde5d24a4926644d82e294242a7255a0b60b394aa26a8faa22882a60e5837e48b917a0dd925d0dfcc7a0b382be054837e10d8a92768a42a76b443786d92850dfd2361f08a3d0a9d2920df928106ec4360ab81ba92081be82d82a65d48e4e4e642a782d86b291c93764ec82a64b487e6199464b10e8b4a6b5916651744370ab81ba10d856f28fa32a03a4437015a0b615b843652a864910dc05615ba0b618b862610d864b8ab97565f08816192456f920a0b61ae94aa8ab856e28f46bb920a0b618b862610d86b91b2d326a0e92d91aec606031a2ae15bc56e1fc90fa06281564de456f91c93b510dc95682d92ba20f889e10d41bb0ab895615b859e0c28a3e26b80ea07781ba67f876a61986c915bc56e1aea0b65d480ce0ab81be1bf939a0b394aa1b646ff07c83451aec2ae15ba0b61ac81be1ae86d91aac1521aa418f10e818d1b6dbee983a42e66180ce5de976ea598a3d1aec6060b380c691c93b2a5993bd1acd4aa0b3a4724be456f0ab898615b861316781a915bc6120ab895682d856e52a89ae1f2a2ae192d7c228f975610e816515bc2ce15b80ce0d181f28ab939d184c2ae18486491aac2ce646464b192a0b68ab9772180977d15bc2ce15b464b82d94aa0b3861215be2ae9f9937910dcdd23768946358804a2eb93a60dc8b610abc95682d897616a843619285ca208871a52489ae27b8892226889e83b82ae0a7a2a62a7856d192c266004956e00484361aa864a558881643e46ab004a0b6556466710e8191192c0125c1861306f87e603388f68db823a344a36110dc5aa20f8956004919a2dc90568db865a10d42f3415920a488864aa29422b659822a41682f1164c1f60d1453b4d4853a4d5457b5bfa4265bd453b2e58c0914bcb4a2d49385144cd5216444eb4938cd2497445b06f9199113d66615294210fdcd123ec43e30c08b8d0f7cb8e28f43db00490790eec0124d243ab81f8fca00496690dee83a0de43931769a490e3c1de199438b8ab918d0e0d28a92293bd0dfc602499437b477853a48043772a4a9490dcc9d627e8cb213d435b23781be8db8c6a415865a0d6a2ea59d8b1a599435b1aa96790d1c8de8a343434a1a1da44b433f86d92410c6c61255d431317591e50bac20e9b39679083e6b208342e31769135060c18244c42a70339375083c5d64cb4183176928d053c4c6147414327689de35a412b5e3a1e25d540db15e92d9032d39a1f9937502bc7e65c2409703280d248e4093a60915d017d9ce04a9baa0008012024a01a5b59d7a6c482e60b882a6045a446834400300080ae0178c1e30ca02e808809602b80020178c3280888f2673405f02b845e02b805e0d983c6808818203680022c5a4f60d083468f28d020508b7e3749b120128116911a7b902bc0ae017d9ce0009e7a017814e3078c36114a02e806817a6ea820e6c4414f0179e7a67380027d0837e053a0220ba809680b42eb673805e7d080023068a11053c00230b8a11025c0966c4405f053805e117420f0009eee94f814678e80821cc82ea80341836739baa04ac09204a40db80b9b1200080970c68145017d9ce017814e025a02279ea2321cc8002418a00e1dc9b11025c0020d99e7a02598fa7f480da80ba6923889b1237f8116051a4461dc876a720a00e80686b208340db28880da0668a66600895e3948d56427a2da2788459053d9ce024a01a0609f41024c002293a231017d9ce6ea812a053835a79e99ce000805e808833e0c480922e1433f6739e7a0d6814e017a02200083120368a3a0f9405f0008a220cf8a4e017433f28880da299a956427414f6ea99ce04a80020019e7a673833e808814e01783131cc87620c4414f000814e6c4433f0008ae60cf9b110d6dbaa0de99cd0d1cb1629f8bc6179a4f5097ca0609743432c5a1990cfc76a2164317004971d0bbd74e5d797961f397b50a0d7660a042df9efa2290a3c97e372a66d069c1a6) (packedGroup 6 0x8e085fa08381468979b161e5865e81f966111ae1d60b58012055934e5b3846a57fa72e31a90f6a46446b00481566d8a9190f2c9860f281a9112c97633ca38a43d821295d86e61b3a0d24349086a0d980a601849a5ff43cb0c4823a8af801207181566d8a38217e820e0518ae650a846a6b14313071823a261831206a801205594628cc9b6211283ca004843606f9f125564437004921a4828b4e1d243cb8cc9b621128012945843618681be0f2444b004920e5b3966603385910c4c1c608e8312256a88e8afa3320559b62329844a004847a2379056196896a59a81f62aa8346a5f942511ec96e004906e484444b00496f25ba96662e58d5236c423b08e8449099c0c292f861508ec98606a81c6099823a14a8502055847a14e85560d6e07e0d6453b004935e9779355140c1560bd847a14ea07e00496622ca865e1ff966a20c8501155c01281f967514ec0128ba932d14ac5f6655447b004a91a4d343370049f12598423b08e826600483368ba91e5113d43215296750d6da325524337099801207181560d6423b099815600481c623f840a08e920a3c48f16483865e1ff84362b7a4fe32a8d36833921220c833510dd20a48387fe197810245280d2a6e921220c992e94899d508ed50e055a4fe004861a06f823a0f2df120048592598434b004866d08ec1be004844e08e426707188fe33c8d3634b84ca13882660848fba14883ca0d2426707188fe51a8265102c2f6071438300481be2bb42eb25a97c1071ca3e071840a05582d211e996205183820ba8d4a10d890235b8b5214a997aa03452b693865ea7f975111ec156071843610282d20e08d6e9708a3e2e1860d10dc1c610282ea05597ae0558b5e8769389102c1560519a5e0e081c605582ea10286065d880c5102c1465eb9252922938a0b39a5d0e4dbeea4e9dad0e0c2ea07183824ac97e605592b25ea82d2240814628f8b5e4ef8b2a0e497ca188997a98b95c50e0c1c60ba81560e081de102830a0518a3e03a81ca67f440b4a297aa59581be2379f125de91728db88725b1865a10282920b385e28819499102c1be7c4977a2ca86fea1f97c90e0c1c6055859e4a297e65ea83820b38d52919977aa7f87fa5f243ab97088324df8b2a5d642eb07182ea0b4838b055a6450bac1c615b82ea0718156051840a10d8c7a0ea838910dc98600c929210d8a3d102c15605182ea1028156071898600c814628f843669782ce18982e26c94437055814606f9a2a69784e2136862e6d29a866be9ad6344840e5309b3e6ad8a2296a440b31e8a3e0eac1560ea42eb071898618481560ba97b28ab92590bac2ea0a1815697487d50bac1c605582ae0acd1228ab938d0abc1560b3a645071c55e0ab890205580120ac96fe42490960baa33246293621f28b2a5c4858a20a97265b981b72a488ee1979f128d293f61d2874207181b61a1868a3208c6e2d0870d0bad73231e84790acc2ae0ac801205594620518902462a332102843687687966cb8672906a4263ee82e910de2be20aa1da14e440b17085790acc2ae004957214a81560ac43ab2d49b4a6d1a7fa86742af00482ae5cb8d5248781565bd83aa0fde4665b743ab25b921e415891aa7f865a1cd970a830a456a1d42af004919a00482ae0ea946205596fe051a4668db96e623ea2be6be918a5c98d121f2a8310eac0120ab81820558146518896e23d8d520ea83f606fa36e21c891aa7f87366be96d26cd8d1220c8fb255a43f7033865e64ca41a6cb43ab35481560519462256a2bea23a36ea7f9afa0fd97050abc012062e2ae55c4183004955e055c012060995e240949255882ae060890225589a21f2815633aa4b206241570048156060995e55b42af0048156255818224094924ae840a657a0b617b82ae5c4970a4d496d20ea843681f966910dc01243da72231aa72e58043ab4d4971216985560ea42af060995e25589024ae89a21f285ee00482ae1b894610abc18265789561028156004a0b624092ba17b84360ee93622e58d5218088d6192820e0ab932d192c01243da72231aa3524c246034d885a68ba932e155d0f633c8212a3b44375cb8ed24d6434333c821214841570558342355818a0048956060890226887ca52492ba657a0b6518843600486e255844375b685565c14343060995e0bfc0129749571062c0120608956102995e4b941570d08956060995e10289024ae94920bf801226887ca518818a055a1da5c443430608902524995e4ae80125c1895610282fe0048ed25c942ff00493524d586024d842a700497290a2c0125c3418f004935d060c95682d818223f8642268949226a82a60b3862e0c2862606380560bf828a0d087ca10d864a49a86e2463464b1928fca45e44374a48ed2499434344d864a443428b01582fe0d0418f255818223f89aa0a98626190a0b6524805618b82fe10d828a033895623f89aa0c2862e0b389a2524864219986fe06392c6192939d063c18e28f46670338592552443752781810a2c956)))) (q (q (q (packedGroup 6 0x4ac2f6060a2ae04a8c7a00d8156352a4ba35f838a003905254f438b055837b0b491a104ac18200da48204a435b00d8357a3580560c4c8fe2bd42f70608156167959d0bae88e4d442e310e9f7d0abc03683c999a903892a308a4e1071c9762568d5626fa8d68dd81c6224889e00f80468f9872e7d4410f00d8d563409052043a8590a5c356969427b99a899108fcb8e1379b4108ec8faa23a0c294b869220a8bba24aa7b6244a77e010a14637480c6766a2b60c98b8d083e82203141ef8ac892a00d884223ea8d601582d218b86260dc8dd214688be2b28661043ca3e00d8d56256a84230a810e36741c7355895a8dd889e8f9a8a22eb8ba63b1827906cd99a9398ca68698d9d061c8fe6648035043c4de2e3403700d8186043865e1a98295043c20e0618156071810e0ab93920ba925a15c8541061c03628f81b2055810e071a40e06182ae0ea8b860fc87c62d397e106cc1c600da40e1f2810e0ab81564e4974610287fa5e986e25e4403700d86a6083862618b82d204382ae07186060558146031823a06c865e7c49b166b281be44e8b2a174831231941b300d820e0b4810e05582ea496403706c820e18b82d204381860ab81c618188fe055814603180362e181eea08928651a820392e954907bd3c69e2a81e4ee40370bd937e49081061bf85d200d41b3083862e0438186055974610297a65ec94da0518b861f1a81d04ac1564bb410f06c810e04a865e07b81c5043c38a04381b306c812a06181c623f820208f82e281f835a89f8c6a8db837a87184e21a7423f06c812a06181565cf9742350a96228f420306c812a06182ae071820e23f82d2080823e81f835a89f8c6a8db837b48f9a3248d435b0d6968908fd3729779379080c12a0ab81c623f81564d9823e48a41ef055823a0519b2d06cc1b207b8202197812a0a5c1c6055823a65d420307b81b204a81c608382d20a58b2a81f82020c4c7fe23f93f631aa27e93f91f2040914620c89610a5c20e0b481ee06c81860ab820244d87fe181865e0a580c5080c1ee91981b107bc1b204a82ae071820231f81ee0b88b2a81f922e78c96810b8c12a0ab92e907bc8fe237a36e31aa27e93f81ee2ca94c65a0420308386260b481b204a896e06182ae07188fe055814608e8202447923e2ca85da48b9b1620ca5521cd9b19080c8de8db8c6a89fa4fe92281ef4cc8aaa4a841b306182ae07181560b8831231f88d60ba81b24bb837a52e91ca5899e3208095e106cc2e207183120ba8c7e05581ee0f29e3281f81b10f2ced2491437b31f978e495820278c969d07bc15607182e20c482ea2358c7e25b82ae448938278c86824cd8cde223820e071a40e1f288fe07b9db209c84e20308d2a2a386c50c4c2e2043c20e189862e0b4896e06182ae0718606343815623582ea495912252e814603185da6bb9ac610aa55216182763b485122c4810e1c542eb0ab81c623f815603386fe0d1a36e07d8c6a89f93350b8c12a0ab81c608381564d982e248a82d278ca07e59f42e304a81560ab936607188fe08fd4c68db991e59f418708386fa071412b04a823e977823e0b887fa04a8186102896e071820e0ba8b2a0d6aa8249742eb1fe840a0ab837908fc1c60b8a40e06182ae23f8156261803208fa1da44842e304a818610282ae08381c60b486260b8a5de44b8b2a0d6925e33ca576830a52e824815293585250b8c20e0b4812a35081861028606055924ea5880c504ac40a0ab81c605582e287587fa04a82ea2ca95ad0bac2ae0b881c6875818690388fe261913608f81a904ae40e1f287fa87586a65e8938e37a81290b8c186102820e0ab81c623f81560b4830a18992564a091362028b2a49982e2830869220aa6426c6423fa7584e234a8d2e1b9a4cd061c1c606187fa0ba840a25b82ae23fa36e31aa27e08f9a320d6837908fc1c606187fa87582ea10281560518b8608f8a3d061c2ea10281c623f81560f2a88e830a52e1a4882a054831299081be415865aa1d86ea03080a22b981867b5873e68843cb0ba83ca083862e0c2840a05581462e1a82228f43cb0ba820e0c2840a0ab81c623f83360f2946a0d643cb0ab840a0ba820e0c2833625b837b4e5870695443375f08b2a4ed431300187b90bac1560ab840a07182ea87587fa0cd88fe0c48a3d0cdd7a25e38fca4e342eb0ab820e055830a0baa0c20548336901938d0bac2ea0cdc20e071822e10282ae18188fe05580c60c4cd428db8c6a89fa9620de93850bac20e0c282ae055978e91c938d0abc2ae08342671e79b4508fda562d382e908ee54a8978d29083c012083823e4d881565bf823a2568b2a5c4858aa2397265b9874a2d3946108fc98606a8156004820e5bf81c608ea3324899b6232981be59e9f1207d88de21c96e6099823d083c20e071823a0c483ca11aa1d60b5833643d8c6a004847a0729f12357934911ec0124fd95f90cdc0120cd81ca577a07e4c243370049f120cda07e4d2420f071823a0c483ca11a80120559b62) (packedGroup 6 0x8fc8182061818e16e9191063c2f60c441870778cba0a4818644da5de44b418707b93be8969321060c22e58a97aa8969251054c182061822a054818d08ac15604381462e1826628f420f04a810e055879e5eea821071c15604a814600da48200487fa18b862608e4153919a406054a0c2563a2ae5624187060815604a81460438b8600da482061818e44d85be443418f060815604a81460438b8600da48206381c6a248a3d071c10e00d812a920818e06081560518b86004862e083418f4eca2ae4ed4187060810e055812a2e18036920818606383760de418f055810e213814620b9055061c182055812a051810e2e18012061818e18b80c6a0884ea4a0418f2e18a3e1e79a55061c8fa055814600d810606f86fe16d80c2415865a0618dd237588aa22f86ee063899a28f81b399a8569063c12a0048976526a67218b80c62e384da0ab418725c8d3e246873a6d1418304a815600da48206081b61bf80c2415865a061a87606c418704a81560438036920818606081b61bfa4060d7817a06341b7494a5d249541b306f81f265a9579063c6e25e3a2ae5e2418749397a28ab979d060c2b24e2412b060803604a81560438186063838e44285f204a815600d810e060818606388fe0128cea676a7769caa9ca43d8576325829a112884d063e1d623f804a33a99da9dda4e2442895a00489760b5a1ae3b882a20aa81de06381b220a87aa10189520e08862612829a197907106cc18e213857600481ca07787ca44285b633a804a54d84728a289162cf8d9e31598421b3a4ed063c01257f920e59988de45c4183169812b04a818600d8d56256815606c412b060812a0438036055818e157999a06d81c69de8c6a08a801220293f65b88b4691f422b00493f65b641c751ba77a2a38cea0a185eeaa58abe071a52e8308bba010891288a41c701580122ca880a0a290825098b46401844630141b79de8c9a51b8cea240801241f83da5be81b6071a56693890062ab869a9f59665071d6ce21396ea268892a64241b741f96f233a8abe88a90062ee96ea1fca4b1063c182240810e004803605581866668a5e9de946e31a84e22ef93564d3886e06393f60ee418f3da8f724d58ceaaa58abe4a7a22a40184462ee846605ba6ba6e0418704a855d060c12a00d815606082860b580120638186a4785b60419199061c2860b581c61fe8185063c01248396f604185b6a47418700483f6487418306081b697781b604a801200d818e0a99222666818606f96760d281f62b9844e8bf41b704a801200d8156483a5ea5bd418304a810e00480360c5a5ea486412b0438012055812a2408182256918a28f87ca557956a2d3874a1d18706558a88e5564183060860a31e810e17b8b463604183004815697496f904ac12a0a1810e004803605582d6060895aa4a949a28f85b604184364834183004835a0608c7a8dba5de48641830a182d6004922291c81be0a287fa0d2412b0438012055812a4d5934e3db8f6620281822568a3e06da8660ee87060ba4183004934e977818d04ac12a8cc82fd04ac12a00da32625683aa004822aa238182466422b04a80368c983aa004919a28f810e06088fa46287ca004a49a552966a1c1a86104ac22a00483aa343803604aa1ae24aa88e0bc865e27d83cb8ab920908ac3aa043803608a812b043801204a921a97792210eac01200d8156483a36e31e96fa8c9a49a59942f78de82f507bcd0e06f81ee1879c6d08bc8da08b91ca52e92550e3e332169435f4b094ca91c9175043c10e28f435b00496fa8ab920d04ac0128db8c7a9269675043c10e04a85ad0c4d2da8dba5fe14d95290bde2ae1b2412b00d810e04a81564ac830a5cd80ea3fc835e3068146077a66a07282af57b9a0508be37a8ab962d07bc22e32e838d04ac5a2043c036a35812a04381ee0bd999a0ab835a2a38ada0b48f1a1af8f290bdc3120bd810e167812a00da8d60e28f1e56a438b2ca97c90ded2623c792890c4c1ee00d810e92083120ab835a0b48ee50c4c2f6043859e00da48204aa8d64ef8f1e4e641ef0bd810e167812a00da8d60c4a36e9198c6a9de81ee5dea76a5d443130438036920812aa358312666835a2a38ada3dd86be3e143130bd810e00da48204a81ee91993750bdc10e167812a00da8d60558d0e07b82f60c4837a0b481460e28c7a4fd8f1e55f438b00da8d6920816e167a8f267c437ba35919e7b691a50ddc37631e8b2a4fd922d0c4c2f6920a8d60c482d265881460de8c7a4fd92e90dec87a69343134499eda44742f7919a2ae56341ef16781ee970410f04a8036a35801204385aa8af99965b79eda5c241c70048655043c15616a80360bd812aa3580120c48286071890246281460438b2a92e96690c4e2bea358012466a3324d48796a2142f704a8036055822e16aa2be071a326060c012919a49a598412b060812a055803692082f60c4a4ba0e2837a0ab438b494aa7a5a643138db8c6a9de95990bdc036a358056055938a3df8311)) (q (packedGroup 6 0x820818217981ee969a3f211d819a299893e414829613184ca19f80769a98a2a08e818e003a7fe46a418f00d82d9060e082054816a060803646a803606396ba51394a64ea418f00d95b6351818e2d2842e54380b6063a34e34a890606d819a2b1845e07c41b72a380b6a98a4e263581b6359a23d07cc0367c99dee152839a1bf9339063c03645f818e5284183820815202d8cea05a803697c85ea359827a07c862e031818208b84ca137a416770893627a8506551422f18b85eaa988cea97c894e251892a8d38d2a8c78906066a13e2b182c22e38a2a1ec822d08ec0c60e441f317a845e18e418317aaa6233aa5f22cc8d662538bca29999fa34a8d3613788a297e82c218b8f5a2e340d707c8182035834508bc77a051422b34087d28c7a79d083e66a635420310a99b105ac16a340815202d85e6a428dd23588d6607181ef1798d0234a8d36132a809071c1ea9364153423815106dc03646a86260618e4600384da65f418718986220ae416b00da08206180b656f9cce13d8d2a2b08ad605a81b300d954600da4ba4bc418f00da5ce4b2418700d817b820956505accea97c815707aa245054c036559410f043947e9749479043c0b6054810e43f9102055aa864ef4157054810e055a4ba5b14157054810e00d97da02d815652197dd043c15202d816a05e815604388e6061a39a263937a20187ee4e3a9464e7418792e9551055c5e60e8a90a0558cb68fca5a641484c211f810e194862e24a89462eb842606181462658b621f293a5061cb8e2dba616567417b05a815252195c905ac1520634157242897e0e88d0217782128fc84c624fa89a2924153820a5d204a410f17a82460b1820a0afa24a18e894e93384523758bb605a40f70039da502dc03602d8732051810e51f80f645f817a46140f703d815200d94f2352a9fe5379afa2ed855296994a1054c03603da5de53b410f02d8036043818649c928a5398d4a2598156238a9fe48e8152498418704380b600d976249d817b23994e5055c0b61cc810e00d8d72a59899649b410f02d80f65d8818d02dc10e02d8036055817a49ca39a48ea946a68926105ee39e00d91a9055d24a8e79251043e3b2043415395487023b0410f00d95ba00da2ae56f40b702d947e04394fa8ab9181043e5d6262803652540b700d80b605495ca043a39e571410f00da2ae5f340b702d810e05e8036a59815505ec98a06180365f6817a4ea98ce92696b905ec0365f6843a06c8b3e8db92da1bfa406344817a30441b3769855a69741872d281862069da6697876a765418700da2ae56e40b718180c600d80b60618156262818f00d95bd061c0b600d92828ec97d1055d48649d40b702d8b3e971412b00d95b902dc03604a80b6054d26e8e7927d02dc10e04a80360b6862618b80b65d9803618ba2ae5f388ea1fb88125ef976e207a0be2a18116a45a5e606f879902dc0b655295c6154827a798412b18b8185043cb8600d812a0558152043983504ad47e534a2ae45d410f2e1814618180360318156063812a18180c6189862e136810e2e38bba264418f00d860603181560dc862618b8b86051805604a84da0438b8e2728b2e99241575e694865e8412b2e1812a054e5d25e7412b06d8b4a652410f18180c618b84da9978b8d02de5a6171a47900dc03604a815223f80b60c2a1bd02dc5ae054815623f810e00d8a5e04aa34e13780b6a8b82d224aa91e051a4e2188a66a0f740b7054812a23f80368d38c6a055810e2978cea920897605181b228f80b6071818e2d38df60809a55071e5ea49541b3055812a05488fe043803629781468d384de326946e33aa48225d81b20638df6080a0f2903a91e071892a2138622938a56699a8b8e3f5418f054815623f810e00d8a5e04a818e3f681ed080c15204a88fe00da34e137801218b862603183e296641b300d815223f812a055810e297a34e13881b22d1a5ea08083f1071c15200d812a83c892a938a91e188815605188fe8d384de666810e0718abe28f981a2e342030558146054803623f810e297801208380c507bc15604a814605488fe00da34e1328c6a666801296985e6145a66aa4782960f1823e03141b323fa48207ba5ea06c8f223c9a59d07bc14644892c214b81be68841b397aa4ba47b418f179a90a967418348fa5ce5a2415304a8156054830a991415316b812a05482d224089b204381562e18146060882a658818e28f85fe0fc9a4e2d4865e5dc418f043815628f959600d812a054aa2e24a8156051810e2e182d2063862206c8dd5060c15604a81460438b8605482d224089b21f280369208a3e07b81826958b522d3838a4ed4183060938907bc12a043815628f81462e1803692081ee6d18b522d3833507bc12a05482d2043815600d8cb692081ee080938507bc12a05482d2043815624089b22138a3ea8b892a00d818e1888dd2933a51a1b984e2a3a418f051a62d061cb4a0b841835e7978a1b894d1054c03604aa4820438156054804a32e81de) (packedGroup 6 0x8a142170858e56120449b680824107acb2e0e940a707a80a5002c1ea00242df07a82dd11fc1ea160447b07a900511dc1ea173404f07a804d11cc1ea895446f07a8c9104ac1ea04a429b07a829911ac1ea2f4446707a8b55113c1ea37e420707a8205112c1ea9c1444707a8ef5110c1ea966443707a96c110bc1ea959442b07aa33d109c1ea870440b07aa2b5101c1ea31643f707aa0950e9c1ea27f42ef16d82ed0e7c3a60e743f34c382410f8c49600c43df15a82410a4c2920f784b233e43df75684be72e42930a49be90f0e07641143bb159853e50b43ab62a98ba60f43a70908eea1039e5a792886a704431f6d2831e6cb439f7bf985270b406728780660e786ae95aaa450e8c64e090439b0ed98150dec1ea67e8b7e27c8b16401416b05a9ab26a9886a681416b1048711003c16a028987a0d782420038379049c39a6a5849e0499c150e6d5ee104849e6ae438f7989ae612783190dec35e0de9da50d7c30a06c431b57b9c2505ac16a044c112090416b05a831a02884d684596165ad416b0de81690c6c37a090835e0e3831a2e3438f02896163f9435f2cc81320e883a6090837a0e6a77e99a83ba0ea862e0e380360fe83fe04b81b23658952229aa2a214835e61b43ab22e88b614783a90eed85671743ab8ae88b10e9c13200da77e99aa7ce214835e79343a30e3837a090862206c8d96362839a0e898660e4da6a0e49c110e8c242188839a04c985652c97fe590439b0e698565fc85b26af439b20384a50e4c49e69b438f14c80a262183f90e2cefe3fd8ea66bd84aa69b437b2e1824203a8d9296280a20de848ea0a801e53f96b50dec2422e180ea3649046028870a08683770728d090dccd92411436b2ce963d0d7c36a0d787da1fb97950dac7f2202881a5e0435f5ed88065e1435b03d82410c1c0120c18ffd0d4ddca09043070d4835a09080ea0c082fa0c19046364835e10886221eb836a7839eb61059fbd0dac3020be87b50d7c35a0d4824203a82fa0c190463648302574933e770849a613a67d0d6c1b20d4c3523fa82420c082fa0c19e3a7e98d1a126aaad0d4c3020c18f510d2c92a989400707a8da2001895a23f8a6905ac16a0cdc62e697416b05a82410c6c62e15a431740482410c4c76a4f640df03782410bfdd4273242438208241061c422061827d0bdc0125bb42eb1fc87e65b642870a19f5e7da8be27db42870a18bf62fa9f750a1c2867d8427f8158bf22ffa061061cbee300a05d00ec112061803a00382ba7309d7e11482e900ec186619821e1148039061c62209f81850a4c2926f342f3108862aa9042ef732aa421039d0d0bac30e91842e308782e20ae417328b81710b8c11e91142c732194550b0e28204d416305882c1010c9120108ddd0b0ca525d787fe5e542bf2b0a99506ddb6a34d41a307481a206d42b357085d655142af82080310a9d9ee677886a65642972a593fa5928a9a586429312d9bb90a2c3060be81b50a1cbde7d9428334694be6c4427baae9fd1099cbda0c64247046828108fc366158423b01f864504dc0a204d422f028a795065c1960bb4113028811106ac0a206a422b00d8de1082c3c22a242030288ebd07cc0363f841ef02884f9074c0a213f41b702884ed06cc0a216b419b0288f55063c0a24214183028a665057c03688d4153028a7bd053c0a263f412b22d8e25049d022402405701584f1035c0a29d940c700d9f4102dcae628340a300da082015859e1514057015803682095bd015e08200d8056570a0820288d4235d8129028c0a204340a708281268f540a3035a08202d80a600d80a2551a07e4bc40b782080c6035810e00d80b6922917d031e082031828600d8056430815d043e08204340b700d92ca02da2ea52840c782080d600d85aa031912a0b6950e93f8d2a0e98ada4db40c702d8036053a4fe34a80c62b6862e8ba810247d940e2208201053c036543a2ea47d40c793f8d2a2b6810215340b700d822217880c633c950aaa4814e18b84ca130a4fe04094e245681be2209959029c0b63b340a308282c61fa80a602881822da82be1888151060c20a166818202880a62b782be1888369029c4de1368d2a8c7a6e293440a31faa1d206080a207480a5060df3634a84e294641530548eba05ad4c26b541536b5980e6a140d700da08256f80d60158036110410f00d8545035e08200d80d656d40c708885e203140d7820990609040c733c8526aa484ca0afaaf218e40b718990f61328cc1015c01201585aa043a082900989a06c40773ae821d015c16a05480b601d805619480c608a85e61328295031c15202d8076015816a00d818246a818202d8cea87f8036031944e03593a9060e3b202d865200d8cea87fa2c60608af6226919e26387de1fd91a620991a1060cee692e8f09031c65203192d616da36e31aaa6e34a846e890a1c9031d50e13d40570838cea97c85ea253aa622ed80564b582fa9be93f20d482c218b80c62288b8e305a4ed01dc15202d816a25f8036))) (q (q (packedGroup 6 0x6074063090a71e0788e2a22a8892060818e8f08d3264598da63898ea63d8d1208282165fa86b6018943e0ed9881085c18e0e5420b0ec83865fa820a620418301f81e238a818242eaafa0ea41830ea80360608216a9a862e0b943ab9c781e238a88aa22b98da14398e263298ea290a84a0e6aa6a5fa8aa214898821ad850a47a43a342c81e3078839f63e80a28fa439740b98690e3d80a5fb84ba60a437f003810d0dcd7ee60a84ae60141e30be88662298892090837260b807e1c2966e84ea58e28b86f61a5a66603b8232078811e62490ba10483a90dcc0a263e434f0f48d350d2d8fa044819a06396b50cfe6460d7a23103ad4fe03a4337091a1710a5c336a45a37207486f20a5430f074830d0cdc49664aa16e2ba430f2ba81650b7d9fa2c5909e1c690f10b1ca3a02183310acdb12619a9750a7cb2228e8b890a2c05a092c146040423f04c8b3259041f33468f4a1c29b11059c242092952610e8012545823e059814607c424b08f81f2016814508fe08254841f30448576820952207c91920b49a4507cc57682095220449a460b392de92e810654492965204167657a0b6464951a205816507acd660ac416b2728169062c4960d3415b0ff8351054c30207a40fb0a28305034c1520c140cf02882dd02bc886090405b52a805a07c818a182815a03e823e108a0b60168642062904a034801246680ce8ab80ae06440d303480120f2423f83b889a4ae40fb20f805a412815a82d803603e81fe02341ef62498a610498ed056c24201681ee0a7815a062904a00da53ea898012076845a68541ef016829e056841d06ec3169798351056c05a056883e1c6998a062895600d81ba008823e979a4460208476218a2da3188c5207b9dfe15d423f1c6895620f80368eb877e092866a38aa44e30785c906ec71a255883e94fa0b693e418b0b394a9016c95620f805a1c6a0b64ae889a06ea0ed034c0125b7405b07c805a260816e255883e56ba2b26eb87e6563405b255864220f8036268a0b6240805a04291b2034a4064dd40d3042816e03386a21bf9399016c95620f89a2240a0b605b805a8ab80ca31e9bae0df87e60cf405b0048059032e896444405b4ae8902190805a46c805a4ae8902255a2b2a35864220f803603296de5c280ce1f99b0207f99c1032c9568aca8d6190883e00da48205b810a90180ca6e6405b255a2b207c805a06f80d2920a2ae5638e4e4bf40d301681f2062405b4ae890246692ba240a48244492ba240a8d607ca89646da8d692092ba05b890220f89568ac803631e99f66e981fe944805a03484526df40d34ae890225580d2227883e52a803604093f25d9a9160b18b6e113823d0b1c77a0d28722374a5e618a83f108fdeee08b410300d9b11036e07a97940d30908372255864207c803608f94aa8ac82ce0778cba03481ca7009c7e0c382c5034c102036833606f91da45091c631e80d26724337654833671f40db4c993fe47780da595423f19081f232e81de00486d208f437320fa13684ea65a1e0414b41881490cdcc7a840432f61c98ee10698a50cad89263b841661c423f08f838271b42e3651993621a994108fc23e3c0412706c8126abe801a028966e044a3c23648eb60fe838d049c32a2cf82e2028966e044a3c22908eb6049432babe801a37b82e2028966e8f081126ba849e68a431b62c98b625442ff6ad84126d142e3028966e6be41eb29981e908fc49608f83b90aee30e58542b325fa0d693842933188d690a1d046044427f0558951087c0a207742171568241044c1120288575017c05e8aa9f41075ca3a85741ab300a021061c2860618bfa09f416b276871e10d40eb8fa8779027c5ee820809756d803602780966c49766a459c8206fa1da4a1409f02580366c49766a459c8206f843e44b409700d9b126578145024d892629840e61c403b007803a29098166c4403b00e8a3a0cca11e0219eee007809d01dc096024403b368801f028830a00e807605a803a007830a028824208581aa617985a72d80ea087983219340eb0c2985a617824203a814609181d60809bbaa948d92362a81a0ae42170908486120976619341ab09080ea00e801e0c29d420c2824206a8d8e36681d619397fa5fd9b8d075c30a06a8d8e0908146091818e868986285c41ab0b8824105ac0a24a5a08206a4077090a65a84e8d1eabd403b0cd80a284e830a09080ea5d9803a01e829284582fd00ec45e028a13a3fc801e0c282425c6803a5c680a25d980163be86220c2824212087a1007c30a00780a205a8622075a13a090807603a416b00781460c29866028a13a394824200d816a0e581d60858d921dc839d085c2b224d416b0c280a21788e5501dc2160bf401f0c2801e1888bd6007830a0288622085824201d80ea0dc830a0f7407709080ea0288e9ea4c8375007c24203a80a201da11e996832e0caa93247e8d1e273801e123816a561831901dc30a0e8807609043a30c283a10ace0820ac41d75d9807a911a53e075811a) (packedGroup 6 0xc180363488d961098d92079819e835816a310885a033415734a83d6411407b06caa962438d2e943a50602b80a20c18d961098d923629886055a656063807a081819e056a0a60c2816f846816a81b415b98182568b6871e2158779055ea962438d2e9438d92365a50600d89d280981530589b35052c8b622a80a20c181b611c842a1ca40732d98072329846d04fcab260540db01880d904dcb720cf401f00781b1042c26a08481a5040c1021294107028875d03cc42253082fe6c480a204481266d281060ce89cea8080f1041c112021900e0dd41035fc839103cdafa1289ae9037da7a6cc84166aa40d30b980f5033c18602740bb028a3d902bc90e0af409300486c101dc2ea5c188165b440476e99b9621a9b51010c07e979a53e7e8402b047a4460c3402300d8022227802a0cf83126c4402b01080222278d0233f88be22a88c6920803e00d897e00a93f20518016091995e016895682d93da0d881fe8268752831840618c8a420f9845d00ac03e0088cf6010820a00d8029010c0460088d0233d8041011c022227824a25589aa22a803625f823e011862a371831681e81b9011c24a008a482227949205b805a33f803e00d8632089827a0429ba9010c03604d818a059402b9fe8cb20ff8a42037402300d802227283fe920803e00a804608a8dd201280922908a2e291832601d814609e8042a35816e04299f5010c04600889ca0ff802a374804201280920c9845d01dc03682d8af207f99ce09e8075024c24200da975011c022010862a00a89ca0ff8359010c02a00d802227283fe273824200f897e18c863e0d4831607b85e60b48a429799766124814605780ce255804a81e402b3ae802228c833e82d805a6578a2228e8a36090803e00d802a6c4848a00597661da82b60a5402b0088a3a0cf89562dd995e920803e00a833e25f97661d6834a091a91625480d6012402b0cf895601680222dd89ca27180ae18a8dda2f288220b7402300a802201180d20cf995e076402b0a280428a985b60bc8042256803e00da7ea0cfa0b66d9a3e60908eba8f292b2355a48225f802a024a5e66c4409392a80920cd402b090802a02ea3f60fa803a024aac26c44043090803625f80f2010863218f85e60b4810299a8dca0c581ee06e8146255a079040c03e00d8dce2708d62012831606e976612480cf9948055010c0f20cf89560338042376810618a839a9c7847e26a4043033a2aa0cfa0b6657a48200f803605c813e3588156040842e29f8042979873238a8cb2994827a04282e26e5814a6dc413f0cf80ce018895600d897e374862a0369a45041e0b63738e2a2bc40cf77880f200d80ce03740f32dfa15e3598dcd033c33e82d89566579de20908036033862a26b876aa5d40cf3748dda35881561128a7e11781fe0f940af00d9a4500fc03623f8cea066803e02b80ce111845e083834e51b84420de862a037a75605140cf066846202be77a00f819a33a88fe00d80f202b892a255a4e20338c9a32a842e34d86de0518315033e77a03391fa23f8cea34d80ce0ef8ae602b80ce9de80f20828fce24aa30a0708c6a041aa9e00483828809199041c5b617c8342004919a04192e5033c0f202b892a938803605640af03c8036033815a03c8036033835202b811e9388d6610040cf23f8cea34da77a290821683c88fe26880f2070803e066803625f846616d80ce2b08ae611e8156054831601fa07a04f884e1d489520a880129ae82764b9413f524813d054c6de1ea828d033c0ce47ea779033e77a00f8a42326803623f81c203ca0f2268821613981520e9846629980ce25f835629b415311989da35981ea11e82a223481520c5807e0b5820609b421703ca77a00d8862165999a289815207b8241082c03608240f303c88fe33a86769de803e06694922978c960a640f308588fe03ca0f233a8676070803e25f8d36110827e0558a6e0aa83574ab82d509fc8fe33a8d36066a4e2873909903cc19a24a80f2938421723fa77a00f85961a390a9070c03e0668cea23f844607086760de41c3090803e23f820e920a77a33a803625f83f20c581ee06e8a4208e8146091812234d8ac2255827d056c1c2056420b256a7e9070cb2e2c58351033c97e0aa815a29b8a2e11e403f0c1999606688fe00d830627c83020be803e27989d68d3837a033a446037419b004819a00d820aaa781c2016819a082a482aa783563c483da9199071082e8d6082a6ba05b80366ea420b016833d070d0be059419b33aa1fd060d81e609873e608406363e8062060819a0e84183018821a63e4063219806206081e238a81c2248850e24f806236a8fcd070c06202890d1060c08613381e5018c06206083b663e811244f8e9e0dc4183219818202181c202881e5070c062604418306083ce0e88a429b74183018893a24881e238a878aa9a88aa22b8522060811260281c2601849e1429839070c1e238a981e5fb81c21634183a9a88aa22b852262098ca636850a2a881e238a858e)) (q (packedGroup 6 0x5d9a915006c1320148169005c01a005823a007401b005800203d8016011803a006804a84781860b194720c7401b02280020b48016011803a049845e847801a0c7808699483322728021006c03a290a7fa0cc801a008404b005845e011c28a0004043051801d008c40206140170008016007807e008898625d80ce0c9804a0b482ce94fa5e60518122046895682d805a99481fe19e8096010876a0c480aa22485ca009804603280fe7f882360a94043090801e005885e028401700080ce0c980be017862a0078976114806201fa53e9798146046895626a80da228804200540bf0338326017862a0ed84520f480220bea3a65cd833e04b882205840230088001009c9523618025017c002033805e0c983220f483ce11483b602f801d02ac2fa0758bce4d080aa0fd40bf017806200080be0b382d200889760bea53e5d982460518956036801610a81da03c876a0c4810605840f300080be82d802202782ce0b48ab62f380f2044813667a9bb608d80c904dc09e06f80ca04d8bde6ec40170008956008809e25d8026005814229d85ca26096ca6ed400f003825d011c00e01140730038071068c00e0cb419f0038329023c00e023419b00394bd065c00e22240070038005063c00e09e418b0038f51061c00e0c54183003a93d05fc00e6224173003987505bc00e36a416b0039e39059c00e639413f00399a904dc00e6e7410f00399a102fc00e18d40bb0039e7902bc00e80c40670039ba9017c00e18c40531068129012c00e18f401702e8241000c00e01282420008f4a61980ad000c04a017800e007807e94fa71e04a80026eaa022a1283ce2808016117813e2f69fd209e805279e405f003804a0ac8241012ceba003805e63e98fe00084960cf824207c9b128cd899e1dd80be046a07a84b804aa01829264a405f017810e003833e1cc800263f98fa6c4a33626787721da87760469e3a803810a84b9fd2019a02230ca23d043ceba003833e0909b12346807e1daa53e7d09baa05fa019017c00e0cf895e09081660a0805e54b90b607c405f00381660cf895e090828218c803a18f8b7604d9b121da98fa017810e027405f0038002017a01a0f581a9059c00e108833e2dd8136017833e3ae800904bc00e257842a04b8c9e369412f003842a0fda2f5043c00e00e83260be895e25f8d569fa85ea3698b66327840a0e98dce8738a7e29e83ea09482d9002c00e75e800e6c4800e02f812e053895e002976608b82c2361810e5ac400b056812e2dc80be3b1800a059814e0438335002c00e17893ee088800a073845d059c0be3b1815a090812e2dd814e24f8d8606880fa074846aa45800e341824e0968a82346862a14941632f394cd056c00e05582421188d19055c00e0908b72a5d41071c6a97902fc16602fa0820f840bf05580be041824218a82ed041c10609041570908106003a93e1184153003987d052c00e80b41330039f4104bc00ea5d824104ac00e80a41270a7805a85241130039fd1043c00e63e410b003a019041c00e346410300388c26df40f70088146016809e003805a090843a1179f4102ec00ea5740a30038f4900ac00ea5d800e00a801d022c00e75e407b003a97500dc00e673401f6c4800f003835e043400f697810e0d79766028a656090800e04480a203d870a663400f0908eba00d813299aa77e043807a0ff83fa6198b3204b800e114801d003c62e003820295187862258fb61d389da27280a21b5a61e0528d3501ec0ba028987a0a140370438eba00d98660408126044808a072849900dd86604080360288306044813206c801e247807a93f8d2a077800e2b58ac20e38435040c1b202883fe8f68b3261ea61e044853202882ba0e24033261803e00c40f37279ca22f79c95039c89e94e40df2408271033c0220ab40af03c9f41022c21e00dc10e00d801d01ec92e36d4037243811200d807a34aa31e09b83d65ad407b043803601e862e8d083ad01ec24200d890e04480a204981b23648d8a0c2810a88482629e8810222e80e6ab1403701e803606c407b01e811202890f68d68d2a33983d20f040370288d963648fee0418036252819e83681e61e2808601b808a941837d022c0ae33c8d2263c40373658d8a0418d9202b80a20c1842600d871e1e2a50e022aa9632fa75d00dcd9636281060288d9202b8306109803634e8a1a0338ade00380de25e872625489d206082f60588995037ca1a00d88460659b35033ca1a365890e36281063288d9202b80a20c1842600d8d3622a88b604a89522cd872603388460658242a6480dd033c036212407b02b80a20c1807a22a88b606c81560548d2210983ee02181e6067816a39b80cd054c1b201e8ce60288cf281d80ae0c1811234a8ad6071842a054892e0678d9e99582420868b220da41530288d2a2b9830601e8ce602b81b22b5846a62181c693f815693388aa0c280a20c1803605b885a054415706c807a33980a233ca07602b811203b80e605580cf33a88b622a80a2) (packedGroup 5 0x22801a004a2ae01e401b00d801224082ca02c802e01580a616d801a909806100ac01e00e401b00d80b200482ca0158222240802e02985b600a80de09a806e06b8cf2013801a76a40370048049008c0e600889a5002c03604a4003002800100dc00a2e1402f00480cd00ac90278ca3a6022a3fe00e4027543815d008c836017401f0028241006c08e027400b006800a00b801e06680a1007c02a002c01e868800e01a801a00b81460088b720028b761da87721d6a6e23f09eee02e803604e811aab080720098d56022809e10e836d00de6e222981e240d87be017803610c80760594037250893e62a98ae1ab831900ac01a00b8036061401b032801a014802a00b80662cc816e30d8109019c15601040372cc816d00ac03600a805a014402b00d80aa01787e6205881200b95b62dc802a82c806500dc0aa017803602a805e205828a02d40ab01087ca01480ca2dc802a2b88f9a1e086f21c8a33500dc8121ff80e100bc95e010401b0f3800f006801e02a802e003805200d814500bc01a03283c60d9802e01440ab007801a051802a014408f00480d9019c01202a401b006801e019808e045a5e6054407f82d805d019c01a8a7801d006c01e006807e217a53e04a8066040817604c40bb24c814e03a406704f8412043403720e8196017402f00d80ba309814a30e810a2f68c3204a8b0207e8066007802e1e48f59003c6f200340af32e80ad039c8fa01740b71ff801202d40930048081003c00e0174003000809101dc00201d40e300082f5036c00209940d700086d1034c0023fe40cf0008ffd032c00211540bf00082d502dc0025bc40ab0009701020c002557407b0009199015c00255d402b00a801e020811a04e402b00787721d9805a01e8a46847802a21780a29c7a2aa01580aa02da51102acd320398e29015c002022818e8f090ea034402b01e885e1dc80a201e8afa9c7802a063808900ac07a8478afa8fa802a8f08c52134805606080020eda81617d818901ec772020a0ea01e402b00087721d58766020876e22580aa22988660e781a20678302047802a115823294480e283740ab1dc87561db8952053a3ea020817283a817d025c0ee017408b0048061021c2ca022403b0048039018c00255b400732980fa001405f004800255640530008461012c00205e4047000953500ec00255c402300082fa0c08159005c5ee000c002005824201e9866007400300780020cf8016868800a1da8776033995e90280d6))))) (q (packedGroup 3 0x8036004803200780d602b400300d824200380c20008042016801610e881606440030908036001828a0004007090800e00180360168956008801602f843a02580ca03140030008009001c02a024802e0068036004804a034804607d80260158cde00f803a8bf8552001808900fc8de06f887631c8c8a350896e237888e2468346026a45d009c03600f8026022a2ae00e402f00a802e004807a919808100ac02a0138242205800e10e98dd013c07e00d404b00b801201e402f021803500ac0160a28035006c03600a8012006857e543807900ac02a) (packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s14763 : Store4 := (N (N (N (N (L 67642374 60134085 13237654830231608 114784) (L 48050839 126681 215327 34157427836) (L 23800925833 120551 216433 12114506833940) (L 16257413687 15195754063 8879676339552280 16257413687)) (N (L 52252295 104011 66451187 34139077686) (L 14864921995400 31765065 201017 8879680366084150) (L 63005352 64869095 219517 25543343160) (L 16541227 12955628752379952 33327476766 16541227)) (N (L 27824823943 8389164117101710 13449173914926142 34154282096) (L 30249665183 128735 214345 8883529998987328) (L 15717386773 33481412265 22588444696 15964957601828) (L 16543263 31779429 7893827524258846 16543263)) (N (L 12821 32405562057 222127 33870641206) (L 15829951401606 130783 207763 108192) (L 8470687255 62773995 32252157976 49373232) (L 21998972989488 33354359 24203257896 21998972989488))) (N (N (L 75399 27038279 33484826840 130174) (L 48049799 126663 207147 8949361647578164) (L 15966585310372 30726757 199029 25271758868) (L 8739121705 32409245391 22590017566 8739121705)) (N (L 9808654857 16247379039428 129661 33875359816) (L 81439 65389273 220475 8880642438765622) (L 91699 62770855 213375 96416) (L 34007775925 16593399697584 24469072926 34007775925)) (N (L 7689 25469519 34291445439 24474840116) (L 15418974878872 104091 209227 8881881805275208) (L 25414690453 33483510473 24467500056 12942927487014) (L 25954184863 6705727369736931380 8879677144858654 25954184863)) (N (L 24199113362 45664481348 213273 33873262656) (L 7661178405 24202299617360 217441 55409726) (L 5588619561984091158 121453 6767789364766744 13081980206130) (L 42966741040 33353271 6415947788740648 42966741040))) (N (N (L 43324037 5912387943877872648 128635 32259498036) (L 9857679021583380 111193 207155 8741141631516724) (L 87690 61196997 214393 32787982356) (L 16255314473 34288293583 80926 16255314473)) (N (L 13766479907972 31733159108 17419646130396 33876932686) (L 10069198377856014 65385113 215361 8883528656810038) (L 32662973107 16270021193 221567 64045172) (L 66157236 64874163 33327476766 66157236)) (N (L 18702447680520 29663817 17557083503806 32259498036) (L 30645766788 66437853 214357 8883531072729160) (L 32932981413 8460291869348008 32252157976 43544614) (L 25819966622 34022484709 8880639217540126 25819966622)) (N (L 14430743 45591 211229 32271032416) (L 14107824679 15491736383696 197987 23657996296) (L 16930540709014 66444011 8949220450527256 96312) (L 25953657505 65400503 7895065817026600 25953657505))) (N (N (L 43848327 31329723081 33355379 30112530486) (L 11015690987656 45593 213303 8953897133076532) (L 29655601 29151847 201607 25279152176) (L 16257413657 15195757161 26885001246 16257413657)) (N (L 44899979 28105870991 17418838718652 33881651296) (L 7824008820894862 113363 222127 8950600208781376) (L 32528492178 6489413298765219880 6414433812757528 22323153956) (L 33325631 31779443 7893690085304350 33325631)) (N (L 47003283 30253883081 203659 25817546806) (L 31052354215 65119 214359 8742247048732768) (L 93751 28628523 24199063576 13080339181616) (L 17480567057566 17350658483380 8883525435584542 17480567057566)) (N (L 14433815 12041176792206358 218397 33348972656) (L 7661177353 15491735330976 216423 21513662484) (L 7664855577 66444005 8878989144779800 31188373566) (L 25953919136 66973367 93238 25953919136)))) (N (N (N (L 69253 30654171780 13237654827085880 122992) (L 41758355 111255 218399 7893830477048884) (L 31319216807 124647 218023 12942922768404) (L 7664849433 17075330639 8950045084254232 7664849433)) (N (L 70153 44319677515 66451179 30117249096) (L 41760403 23368217 210235 8950049110786102) (L 63013041 61198023 221565 31180509240) (L 42176379954 32409246441 33864349726 42176379954)) (N (L 27686409350 107089 13449173378055230 33887942776) (L 30249665177 128723 216393 8458432386473032) (L 10840642020722708 33483510501 7892864646271000 43020324) (L 33324599 31779381 8738252460682270 33324599)) (N (L 13906453 124627 216337 34139077686) (L 30917873286 114335 211297 14523743888422) (L 15988453943 65920747 33862776856 25547537456) (L 42966744120 31780407 24471694376 42966744120))) (N (N (L 75403 54366919 17144231350488 24474840116) (L 78361 102039 208171 8738942608244788) (L 15966585310344 30722629 203659 16787446984724) (L 8739121689 34288819943 6344753068134430 8739121689)) (N (L 22722974343 29582529732 26130210416748 34143796296) (L 19666394950670 59093657 209815 8741141899952182) (L 14445107 64868007 215423 49889342) (L 50428596 30729779 26885001246 50428596)) (N (L 25103 29663823 34291441343 25817022516) (L 30115185310 128667 210255 8952250549977160) (L 32932981427 33483510441 26883428376 8174891259944998) (L 34276212407 34022484723 8950045889560606 34276212407)) (N (L 24198325380 45657131028 214297 30117249096) (L 14103629349 47270116440 218465 58555454) (L 5588619561984085014 16806894187 7893689279997976 49374258) (L 25954187953 65400563 7893691427481640 25954187953))) (N (N (L 51712645 5912387943877871624 33356411 34138553396) (L 5047131659050690568 49753 211253 8952247865622580) (L 90673 61196965 215971 43073572) (L 16255314457 34288291535 24200636446 16255314457)) (N (L 13766483841670 31733162180 17419646130364 34145369166) (L 25677872783 63051 217409 8953897401511990) (L 24474904210 16270021161 21246262296 6203878945082404) (L 97855 65922739 33864349726 97855)) (N (L 13380115 29672017 17556546632894 33333243956) (L 30648912516 129757 218453 8741145121177678) (L 32932981397 8742248285573288 33325903896 49368102) (L 34141732534 34022484661 8741138678726686 34141732534)) (N (L 8138259 60999 212253 33344778336) (L 7663276581 7931769028452512 200035 35680264) (L 16929599868054 34020383461 6767926803721240 49839160) (L 13288409751712 66973427 8741140020903976 13288409751712))) (N (N (L 43851399 31327621769 33355371 32260022326) (L 14864921996436 25473609 214327 7261199237939254) (L 32397157033 27577927 211325 15966582919216) (L 16255308313 15195230801 27690310686 16255308313)) (N (L 73231 32132402831 130687 34150087776) (L 7824008685366414 113355 200005 8880643780942912) (L 92725 33483510503 7892177451498520 12116654317604) (L 8740695583 32828019 8738115021727774 8740695583)) (N (L 76309 59089609 206083 30112530486) (L 24471752326 48671 218455 8882984538136672) (L 8470687283 29152843 24467500056 15966568214576) (L 34141465758 17350255036596 86056 34141465758)) (N (L 14429703 111315 220445 33885845616) (L 14107824677 24342023425124 201065 25274951700) (L 16255315509 122479 7050088977301528 31193092176) (L 25953394848 64868023 98368 25953394848)))) (N (N (N (L 75397 101959 17144231350488 127096) (L 41758343 126675 220447 8738255413472308) (L 31317118601 32542149860 219505 12943191204884) (L 16255315497 17074802255 7895063669542936 16255315497)) (N (L 10760713 106187 66975475 32264740936) (L 41760395 31765017 212283 7895067696074806) (L 32262677160 61197991 210303 81976) (L 42176379946 32409244337 34132786206 42176379946)) (N (L 27690344074 13040393801 6885977045520137278 34156379256) (L 25812090008 108187 203083 8880644854684744) (L 10844765592773652 33481411273 77848 25544391716) (L 33324575 32828005 8878989950086174 33324575)) (N (L 27157 108179 220433 30115151936) (L 86569 115297 213345 28369313840) (L 7664848407 62772939 34131213336 31184703536) (L 42966744112 33353331 30108860456 42966744112))) (N (N (L 19632032900 60661447 33484820696 25817022516) (L 9855475836790792 126615 197939 8879680097648692) (L 15966585309320 62247653 211321 16792824113172) (L 16257413685 32409243343 6415121812836382 16257413685)) (N (L 22722974341 31730013380 51035567220 30118821966) (L 19666403081750 65385161 211265 8881879389356086) (L 30174771 60657319 217471 51462212) (L 33873296052 31254067 30106239006 33873296052)) (N (L 41481 15192072777 17557085609182 26890768436) (L 30115185304 8811378329097370 211285 8742243827507272) (L 32930883221 33481396905 27688737816 23665860646) (L 34276212383 33484564149 7895064474849310 34276212383)) (N (L 24199113348 45664481300 217369 32266313806) (L 7663276583 47270116432 220075 19899885576) (L 13081309170838 25028950545508 8738114216421400 25548061746) (L 25954187937 66974455 7893828866436136 25954187937))) (N (N (L 18619911 31327621831 32831083 26891292726) (L 9857679021583368 45641 219445 8742241143152692) (L 17064489 62245573 219513 43597862) (L 8739115545 16524813913294 24469072926 8739115545)) (N (L 13766483841668 6020685853485732934 17419646122172 32271032416) (L 7821947101064334 46471363658 219457 8954172279420982) (L 32528492723 15194165801 21246262296 11429459545124) (L 17071671 8813030826419378 34132786206 17071671)) (N (L 40708755 59089615 8989227831901374 33870116916) (L 85543 49759 221525 8882982122217550) (L 16792832795796 8742248285049000 33862776856 25544916006) (L 17480567057566 33484556981 8881876168130590 17480567057566)) (N (L 14429715 36375 215325 33881651296) (L 6587435529 15491736383648 202083 23659569166) (L 16930540702870 63298277 7893826718952472 49903678) (L 25953925296 64874167 8952246255009832 25953925296))) (N (N (L 52240007 8177644761352328 65147 33333768246) (L 14863981684872 31769177 220471 7894517940256822) (L 50422440 6453313995429153830 212349 46219312) (L 5624718865320142888 6633282059200667696 30106239006 5624718865320142888)) (N (L 20725263 8389164252632262 13449173917031518 33348972656) (L 25946308249 128733 211273 8881880731533376) (L 15718443571 32407670441 8736602387921944 8174890991509540) (L 17062723127 32830069 8878852511131678 17062723127)) (N (L 10771 63283913 208131 32260022326) (L 30917873831 115423 210267 8954177916565600) (L 7664854567 29152811 25809682456 46166064) (L 98881 17350658476212 24203257896 98881)) (N (L 41759383 114393 210207 34154282096) (L 7663276553 118501 199021 42018836) (L 8739122729 17075330667 7894513913724952 8739122729) (L 100933 127609 102472 100933)))) (N (N (N (L 71303 20746823 33484826856 129148) (L 48053911 126687 203051 8878992902876212) (L 31317117577 27576901 221553 8597238751192084) (L 16255315481 34288819947 8881875362824216 16255315481)) (N (L 19149321 120523 66975467 33338486856) (L 145428 59093705 219451 8880230121902134) (L 32262677160 62770887 211867 25550733374) (L 42176373802 32408720081 24200636446 42176373802)) (N (L 27690344070 21274185 34291445487 34157427836) (L 30107057304 128715 206155 8741144315871304) (L 25414690469 33481411241 24199063576 12116922753062) (L 17062194719 32827957 8949358694788126 17062194719)) (N (L 24333593221 30706197 211225 33336389696) (L 6587436581 24202299617360 215393 16795918460976) (L 5588619561984091174 8812479994762410 6415945641256984 13080607617074) (L 21998972989488 33353319 34135407656 21998972989488))) (N (N (L 39129733 15833181032070 33484296408 30112006196) (L 9857674860046344 8670640303869078 202035 8459666652708916) (L 78173227 64344805 213369 49358868) (L 7664325145 34288819919 7892865451577374 7664325145)) (N (L 27022144137 31733162186 51035567212 33340059726) (L 19666403081742 56988313 213313 8952248134058038) (L 10774259140945426 119401 219519 60899432) (L 66158781 64349875 32253730846 66158781)) (N (L 41521 25469513 17557085600958 30112006196) (L 30648914085 115421 212309 8882981316911176) (L 25414683285 8742248285587624 30104666136 15965226037286) (L 34275683999 34021435061 8880226900676638 34275683999)) (N (L 8139287 61017 220441 33876932686) (L 14105727527 30255981217 221537 22047377416) (L 16930540709030 34020383467 8878851705825304 25550683192) (L 25954181793 65400551 8949360036965416 25954181793))) (N (N (L 37556871 31325522569 64123 27696602166) (L 9857679021582344 62041 220469 8882978632556596) (L 15183667753 64342693 199555 44646442) (L 16257413673 123505 25811255326 16257413673)) (N (L 40705675 6020685853485730830 17419644025020 33344778336) (L 7824008820896918 114397 220481 8880231464079424) (L 32527967890 16267907625 6344065068055576 8174203796737060) (L 17071647 125557 6415946446563358 17071647)) (N (L 47000211 63283919 201987 34138553396) (L 24606232199 48719 210263 8883531878035534) (L 16791892478100 28628555 34131213336 25279098928) (L 34141732510 34021427893 8882975679766558 34141732510)) (N (L 8138247 60951 217373 34150087776) (L 14105727525 15491736379552 207203 49355790) (L 8739122741 66446061 8738251655375896 64059508) (L 25953925280 66973415 92212 25953925280))) (N (N (L 43855495 8177645701663880 66976507 33870641206) (L 14864921996424 25473561 198969 8738942876680246) (L 32262677160 62771943 213919 46743602) (L 5624718383880622104 12955629020815408 32253730846 5624718383880622104)) (N (L 27824823947 7825252091006094 13449173917023294 33885845616) (L 30241275545 113307 213321 8953348987871296) (L 15717393941 33481412297 8877339877325848 23665336356) (L 17062723103 16808995381 6767927609027614 17062723103)) (N (L 13906453 63292113 209815 33333768246) (L 30914203270 114383 212315 8883536441438320) (L 8470687271 28087851 30104666136 16792831453232) (L 21998972989488 126583 33330098216 21998972989488)) (N (L 40185479 111303 213279 34156379256) (L 14107828777 124645 209261 11289873106964) (L 8739122713 17075330663 8738938850148376 8739122713) (L 43512795205 13237654830239832 105550 43512795205)))))
set_option maxRecDepth 524288 in
private def p14763 : Prog := (q (q (q (packedGroup 6 0x466c0be1e18fb9465c5ba06285e9464c32e0ca8aa5463c0c23ee518b16d83ce25689622938a2623e8a2205684ee20151873e0895d38dcbb631e822e1aa823e38d4ecb2ed832e44985fa3b28c4a19b8eb53b2c6663b25183103842145fc76e3ea517b158881145dc81a191851d45cc76e45bc0ca3ea516b1f68811459c0ca053516309f814d248c92222dc00227088b5242c5b6242515f0c483c5456c0de04847471d188653bfc5b60e38efd269c9da2694b2f2d08b2e16e8bb615585e208a84be2cf824e1998eca3c885f9232c97223251430ca83122a34997293899508ec23a4508eb1455cbb608a8eb9454c5a204bc5ba05f855617a411b04b84e2046514f20290623e5514b14b80ca451c78613651432fc837a304513f2818a0144ec506146881144dc5a61bb886144cc7de19d880944bc0e241c512b17087da227512708b8c05448c22a447c3d2446c96a27689d62bf511714c90bd444d0b6443c9d6276896a0f44a3b030814d0b7c8020b78a39442c36e0378f7b0f18f7a3f551073f6895d440c83a0e28f1316c8f113f9c5b23f950ff03090e943ec77e3e650f71db886542bc5aa20990ad43cc0ca1e18fa90b7ca3e28742db0b6851a0b7473320987c214b877a1cc50ef20b877e2164f133c48159432c7f217090c93ecc83a3ec50eb1de84d9408c54a1de9045267c7c20dc8fe515bc57e15b90211ccc4da26789a628f89da2878a5229087fe21e873221550e73cb8a1d3efc7c23ef4f9b16a853a3e650e30d18932437ca3e25250db2878801435cffe28649af29389ae13c50d31f987ee18244c316e84c215385e1433c97225b50cb20f889d431c04e04a50c31db82a942fc0c2048414316d838e0504f071f182f63c150bb0d483f542dc53a17550b316a87c620e838642bc87e40085d542ac36a0f150a70958345428c54219888053ecc38a3ec45cf14d849a173509f1f88811426c59e425c4be17846df1a186de182509302f814d423c4ea047508b013811d1b7c6de2118861421c6260674f5b209838a0538f5a3ec50830538f5a292507f1718392409865a0518019050c8260508efd41ec53612785d141dc2520b85057256896a29389da23e89d64158159242cfea03789de05689722424937289893541cc53e3fa81222738fef28988d5050c1423fb4f773dd8a4941bc35e394506b170839a05b8596227502b40a88f9419c84e2128609418c4c62128769241c90640283c9417c9da275505b02b82653d8c14e3e088d13c7c0de3d8815901acf1e0484067019800601a4f971a18f95415c4e2175505325c89dd413c2563b5504b1e687aa182503b1f685c21e587a220f9039411c0c23ea504318787b540fc82e216503b22690371c387161825033158813540bc2f20b4501f16c901d40aca4e2714fb316c8fb1409c5c60e49023043816d407c5d62718a4e3ecc8fa2928fb1406c5623e44fbb14c8fb924ec97224e50172bf90130f1900f275900b2768969401c55a1a48819400c9c63ffca4e2924ffb16986ee21b4ff716c87d20de887d3fcc0ca3f14fef16c87d20e3887d3fac53e1754fe721f8a4a293895a0f14fe320b8fdf16d80f209583820d1894a28f88fe0564fdb28f8a393f5c5b60db81593f4c9a62768a422164fcf2168f262bf4fa31588fa1268ca262684fcb0d787a60d54fc71498fc31368f322bf4fbf16c88263db887e28e8a3e2944fbb13681223edc99e28f88d13ecc15a13b887d3ebc99e28f88fd3eac4da3e9c9a228988ea0534fa305e80fa04d4f9f18f88993e6c85a1758f273c98a393e5c7da1708676182884e1c388993e4c10204d4f8f1e587a21824d3f25a8d3e3e2c9da2414f873ca814d3e0ca3e2394f7f16885e928ac9d62768a293dec8fa3ddca4e2564f7304087f20b84f6f20988593dac2ae205802218981a13d9cf0a3d8c14e3d7c8fa3d6ca4e238465b052816d195c65a195851d3d5c7f222746031808f5300c81bd306c55a1474bbb3068c160be8bb93d3c36e2c84f4b192820624f4bbf02b829a26149ff1f8855a1a6881527ec36e0da8b6d207c61e1a8480f203850220748df1698869230c8c2237491f2478a162434867219857a21c49eb010851d24fc03606f48bf22f89fd246c9fa1b6403b00e8476193841d15dc1120ba44672468a2e24f445b119857611649871d7826d22cc8b227a85f5023c26609a800a17f81a5022ca4e23e400f022800e02346ab2ef866a31346a7281898517ec6aa17e86a53d1c2322b04f4316e855217a444b16e84aa112847d3cfcf0e05d814a0064f3b15781393cdc55e04f4f332728f2f28f899d3cac8e63c9ca3e2724f2316e84b616785e11d9c76609b4f1f23e8a4e2334f1b1fc83ad3c5c56204f4f1321f814324189da2974133050850604c4f0f041814605d46f31b886f21824f0b16d8d3d3c1c2560b44f03095828934fc3763bf4aff16a85261754aef2bb8f0234f82f23454aef2bf8aee0bb8ad93c0c3160bf8d093bfc0f20564efb16a84a614f85cd) (q (packedGroup 6 0xf0c32e30242cf16a9111029c23a2fd8bb602983c212c8522154855a0b3892512ccbb62fd823a02983c24508bf60298bb608e84fa12c8aad13ec83a0dc84f608b83be3f9896213b84de28988d642f8a8913dcaa212cc04a3d343c346483c23228c822ab822e199854a0f489622898a22235880613b90bd0f0d19220e83722678c7a2a9822e0ef8fe625884ee1378a2623590bd029cbf62ed80a60f08562155855e19b43c3029823a2fd8bb60f084b20be831213d9152449824e47b83723b18ec20ea87e20a144f72ed8c6a31d8c32307822e20e83721f881021e983ca256895e2938a3e25188e60d1814e09480b63da813912ccbf608e80a60f08bb613d8c8231d822e4548b4a09385b60db84b20ef8d3e31044f72ed8bf608e80a60f083723009152449824e12c83aa3ac44b31f882863ab43c308e8bf62ed83c20cb82fa4768c8a31e8c3a0dc822e04083ca256895e2938a3e3ec88e62d0814e05f80b604d43c32fd80a608e8bb613d83c23228c8231d822e1998ff605f8b4a0db8f7a13891890f0c5b220e837226783c231e85ba168822e0f48fe625684ee2938f7a2928b42220817e1c185e612c8c5d13dcbb617e866e13d8c8a3208c5608b866615083d225689622938a2623e8a2220184ee3f58b4a05f8e4513dc5fa20e83722678fe613b8f7a2d0817e38d43c316c8c6e31a87c208b887e3dd83c1029c23a2fd8bb602985624758c8a0cb84f5029cbf6172823a2ed84fa0cb82fa0c491da173866a02991d63208c4208b87e20408afe20589ca275867e28f89da239896a05383ca02d83663ce82e210b843609886f211640a716a8c22309822e20e837202983ca137896e21f8972298466b1e991d630945cf2fd823a13e8bb60be8312172832e47685aa14980a63208c563108c2608b849a19a85ce1f881021e989ca27589ce28f89da28988e625a898205383ca02d836e04e8b4a01185c60938422109840a1338dce147475b211884218244fb2fd823a2ed9172320822e44744f716a90b627589da25a91720f4822e320423b2fd8bb61d6823a15884f60ca8a8913dc75a08e85221588bf61548bb615689260b3883e14084fa226870e1c58f8e24c8bb6158883e14084fa2268a8a1c387163e38746203850213e889a13d874a3e5876a0a4828e0308f4e37f81ea380494b289898124cc3561d1c74620349273118a9e014832a3d342cf45f832a0298aad08ec75a08e883e1f685c222688121e587a240d42873f2881108ec23a477875a1a48bf62ed91a246a8bba4028c763078c320dc80ca1f491a6095894a2518a3e293895e24c89260ef82ce07382852eecbb60c48bb9402c69246891aa45c8c2631080ca0da814e23c900a08a83bd08ec75a2fd8bb608e914245f8bf61d68bb6471919616885c642551c74508c464578a9d450c2fa0ca914246d8a9145fd1ca45cc372474423b1d68bf62ed917208e82fa4718c4645f8c3108ecbb62fd875a45c823a4718c7508ecbf61d6837247c823945fc7e246d881230780ca14a917d08ecbb60eb91ea08a823947ccbf62ed875a45c9152300517345c82fa0c4852602991ef31091b6309517345c91d230451eb46d8edf0d58edd45cc3720da8c5631085361f891b6204917230951d320e80a61378fe528ad1860ef475b2ed8bf628a875a20f850213e889a20f85a6474475b148875a153855e46491ee16a80a63228aae42d91e70308f8523dc97223d475b1d69192472899e2a9915e31351cb2ab8c56457c0523d3c0c23d881191d6c522155875a19b4a2b2fd8bb64728a2a47991ea302883e3d38f5645751eb477919247a91ef31d899e31b51eb46491ea2a98c8a14f80a547ac5aa42d899e2728aae478ca3e2398a39465c5a2465466f19b8c45472cbf62ed8a2a47291e2479d1de30051e33028f4f16a832e42d89d6276896a3d383c5472d1523008bf628a91ca20f8f562ed8c0a457c5aa42d89d6276896a457836a2fc51cb2ed91ca477c5a213051cb47291db31b8c8a475c52602951cb0cb91ca2678c75472c32e16a90b627589da25a822a0f451c302d814d28ad1ca17091c22ed8bf628a8c01474c6ee3fe88620d591cf1e787ae40d51cb2ed8bf628a91ca3138c560cb899f16c899d472cbb62fd866e471c5ba470c5a2425499f20e899d19bcc6e31d866e150832e1f0883a0dc91bf2018a1a46eca4e16c8a4a21f4ff716e8f7d28acff620f8bfa16a853646e87be46f832e42d866e28a51bf46e87f230e836a16a915e25a89da275907946ec5c2227889a0d9871e46e89d6276896a45751bb14d85aa42d85d21228c5d457cc0a0cb83c53fdcff63138c5614e80a53fdc5361d6cc12029c5aa20e837217589c627289d62938a3e276894629288e625a83460d28ff621f8882053915e029875a1ae821e247c91e0974a2b28a880546dc7e21e9881146cc83a16c83861f4887d46bc83a407c38a40784e21378f1146ac7e220651a720e838642951a31e9880d467c30a1f188053d5c5c60e78f55) (packedGroup 6 0x25d89422d08c6741c8c3925dcc420538b4a03887ba238494315485320308fa6136876e45a43ff167873a16f8c5612a804e28b8c650cec04a013833a0ff897625050d72a2907e30048fb22c88f9432c4ea2a450bf3228d3e31050b721c83da20f88dd0fac64a21983ea18682061a8508342091b11d0c65e089874142ccfa60a1443b03880c2053904623a876e3fb89a2445811e1358306011804e0fe8bb610e8c45426caa6425c77a08f508f0c38a0141fc0c20538f2b3ca82cd41ec0c241cc38226d474720f903a1f6887222683da1d150632018c11415c2f2048505308d83e9403c71e11e500b40a8afd3d3c83e1f6887222683da45a881a21b87a21e5863e3d34ff71e3903d3fac3660ca4fe702284e93f2c7e245a8396206889e22987aa3ecc63e4194f9f1f684ea2a483963dfc89e229916a206884e2128f7b18f861e1824f77047804e31447bb02287b93dacafe0e089c602288e53d3c6c21824f3f0e5906622741eb07a8eb91c9c5321498a9d1c8c7261c8860901fc14a01f8169107c41e14749f303c89f13c8d0e61ff4f1f20b8569254c3462548a453c5d05e09348631d688613c4cf8205340ff41785d9015c05603f8e01146c51a04d4f0f01e815d3b2c5621a5881918ac696203445f101862a117491b17d89191abc6ae15a4ec71f688193acc83e3abc7da226451713f851604e4e471f489d538dc68e1824e03158813937fc51a04f4dcf03e813d13ac382239446f11b84ea25c4483144848134fc0e20c39115317c39e05b4c230e28329249c5b203887d22498a5e21e4a2f037807a0478fee28b4bbb146816d15dc57613644231098422133908d2cbc58e1184a4f1fc839e22a4a4b037815701e815528fc512206412b15280e20c3812a3ee88d21db8f2e21884d616383fa1144a331fa826217a47131c4847928bc90205549f720e895b1f0887d04ac0e20c3812919cc67225689f5287ca1e2664a2715485bd288c0de25c4a1f0228971285d0020934a0b27285d1281c7c2275c82621f443b156869a27584391eec38205647b3197881517fc7ba17f87b1280c5321de84da3ee8f2e13b90d927cc83a0e08f1127bc5d23cc84d9279c8b625b49e31fc889d276c54a030828615dcfb604741af06b8575275c51220546df19d86dd055c5ae05549c315883c126fc10e41f49bb16a907126dc5b63c749b316a9055264c5c63cf498f14e90b1262c5aa41e498316a90b5057c5b605745db16a85d921fc5b221f497316d8155058c5b6058488316c888121ec5b221e488b16c888911bc5ae11b446b16b8469254c972254492f25c892d249c9da24948f327688f122bca1622b495b28c895925dca3225d463b2818639231ca0623144f328984f1255ca26288493328f893115aca4e15a4947293894522ec95622e4447270844517dca2e17d463b27c863917dc9e217d496f27b85f5256c9e617d456b26e856924cc9be15a44f326c84f1249c9b613c4447263844523ec98a11148bb2648445000c8ba00048af22b8001239c0f2056c5b605645d316a85d1221c0fa05b476b16c888519bc5c219b465b15891a917bc5c619645eb131876916ec5ba17b45e316e85e916fc5ba178447f16f847d17cc5ba17c447b16f8479120c5be12048ab17088a9226c5c222648a317088a1235c1023c54173171817105ac5c605a416f171816d227c5c222748a717088a5179c54e179487320f9129201c39643248031f990611cec54e3c846f31718f0d1b9c84e21287163e5904a203417717181751aad0d62004127011812519bc7ee3e7466b20f8f5517ec6e61eb8871105c5be105851d179c5ba16784b617945d716a830644b45cf1e3916d150c9a629044fb1db880d13dc5ba42643c31f68812206879a3e542cf16a8fe90a1c54a43f424f16a85d508fc82e3e6423b28787fd029cbb62fd82860b3824e02985521568925029c23a029883e093912a1f685c2226823e1bd83660a18bf62ed914213d822e0ef89662818a020f085a2178848612c8fca3ab44b3202886219786d21ce43c32ed8bf609380a60a1914220f912a0d9823a0b384f608b83be2578a3e2398a3a2a7432b16d80de056424f2ed8bf608e8286464824e45542cf0a180a620f823a2fd8bb617282ce44a836608f83c2148855a12c82fa0ca8a922a88f5608b819238e44b316a84b208b83be40385d512ccaa24578c490f0c83e0b3912a0d99142449911a0ef42cf46482ce0f08c790b3d19216a822e0b383d22a9896e4148fe90a1c0a608e8bf62ed82861408522158855615785fa12c8c6e31a832e199822e0938eb512cc83e1708bb616a84b208b85d627589da25a8a0a0f283d20d9832e22a8c4e1aa86f6126c49a1cf44b331e832e0f0d1260b3428708e80a60f087da08f8bf62ed828612c822e3b044b308e8c050f0cbf62ed83c22fd80a612c85c22ed84fa08b8c021688f7e05f8b2e0db83be2568a4e23e8fd61388c0a199918913ecbf608e84b231e8c6a0938f223b244b32ed9122))) (q (packedGroup 6 0x45280ca17747bb14b90f11dfc58e228475346990de29491b11b9c2560e090e21b9474f1d385e2140850641a474f15f857a0e68bba1d1c39a22744bf16784bd1c9c0c237e4713038918d1b9c0f21b946eb1df823d1b9c3823c146ab1de86473f484d9177c5de3c042df1df82dd10cc62e069432b0e1838a2d4406b037806a0ca442b10c842a14746431918642147467b149853214a8b09186c4a6036c0da17443b717185c20ed45fb24e8a61177c9a624a44bf12f85b9110c54e17843ff342877a34342df0b790ed0f0c7c61aa91b10cdc4a6176412b01781023cd412302f89b9046c0be41540532a28bf6014818204880c214c844217785a2477812a201848a0f08b4a2d08b321f0804e1bb83fe136899a26a8ffe230811a0c983362c98bb60d485fa08d905221b875a0d9882219e888a1bd87510ffc76e1e1892621943c3418897e0ff412b47785a203081820f0848a1fe8b2a2d08b3201384be1bb81290f0c5a203081820f0861a2d28b2a2d0883e038830e3ee876e44d461b030886a1db8c661e18d3e3108c1620f8c2d0f0c5a2060855228983c221a876e44c880e1a1874e21845df12284fb14c9046302877a303448b15484f5110c53203081822cf80de1108c222408fee047804e1ce8c49110c1822cf844231f8c8220187b9110c86a1db89da31e8552287916a30d814232040530148a890a1c7e240140db46e89c5034c8f2253405301487262fd848a0a1907e0348c6e03084420d48c1e00287860c98e15034c0c21c984fa1db87a613685de307400b036800a034428b13689aa24b8289175d11647888d113ec80e19d86861d69135122c122301445341f8c75112c83e44d44431bb88650f0c7462d242871db9045014c1222fd82862a283c230380c213e882603085b21c9844a1f8900641f8c4605385ce41188e223a8c1e1db808a15a894a3fb880e2048c22110865e1a586761a184fe1418b3a2ed839201482e21088262121848e1828712316444b30080c22bf89ca2738f2e2528fee136876e203865e1a586922ed85d630a849e01284210f0c0c228042871c981222fd82862a78aaa2a88aae42687da20b85ce2a383c240184fe2a5843a0e68a661128396432444b16a88fe022893227184421748486122900e2a6443b1f6889e1b988a50a1c7260488bf6030843a11282861868c7232387f20e5889e229857a163884a1c7903631886ea17484861228c52100c40211446eb2728f2e13583fa1ba8461186c0c213ed07e42c8c6d114c6ea114444b030872611287e2030907e31d8396227884a3e584fa3ea444b1f88c6a320839622788a6053857a1638faa23a8f821db89a2272880e13585d218f83fa1218f3e186845110ec72610e84490a1c28631e443b41f843a30c4a0331a89773e18afd0a1cc6a0a18c7d112cc0a1128c320a18c3d112c0e20c384490a1cafe3cc8285112c0c228089ba31c43eb40f8fda23f41232fd90d60488a8a0fa818211289762c8897f1f080de440497725d8a662a9855246d8a8e287876e45b84e2137910125dc0c214c83fe2d0855228791b61db8b2613685df26a88f642443ff14c80c2037886a1db8a1e1ce8c22313897624043eb11288060608aae2d280c214c886a2868c8a1e18c260d4876e06088062d280de1cb873a0ff8c56140850617784a201386623bd811e0fa88ce0228fe90fac3ea0ba41232a28bf6435844a06080c214c812216c8a2e2d187322d085521f891e2206897e197859e1ce85be2cc848612a804e4608b3528bc0de28b87c24404a2f030844a21a876e2878f5a3214a1f154909d21ac0de14c80c221a412314c8bf60488b462d285ce4088b262d085523f249773fb9089048cbf6037853203081222768c8e1fc839622986f61ce8c52128804e198811e23388da022913e25c80961cf433b15a88e1048c0de14c80c20ac897632185ce053904623a878a3fb89a204781220ce84d525dc0de14c80c215487e2204876e21ac57625d84d9112c44a21a8a89249c3522c9486b06087ba1fe8b2a03090811fec53203080de1fe8a2e30a804e0478fee2408c211fec0c20e389b51eec1821ee8b2a2d287fa34f8b411fec5a224947bb0378a1e1fe886a20f8c4242f87ba233486b037853203085a234f8a2e30a804e15d876e1e1886a0d48c1528bc54e28b4d3f0308f6234f4c2f0d48869287c0de14c80c22868c3a1ce8c4e013811e3f988cd286c0de14c80c215483fe21c90b60d9876e0568fae13649271548f4d112c1822498a922998aaa0508aae1ce8a961128a1e2a9444b16d80f214b877a1f186621ff8a1a02289ae25c815610280761128a99287c5523e7916a23f882e1db8fda216492703081822498a1e2d1908e2ca4a1f30389db037828627689770248a1d249c18225d89263218b420508c39249c5321548c2e2d18b2a209859e1ce85be2cc84aa2cd8706103892530bc55214c80c20378a2e0508efe240873a3fb8f7528bc59e1ce85be30a84aa0138a2e30b49770308182) (q (packedGroup 6 0x301824608c8de90cccc020cc8c0a15484b60388bf21f8881216bc76e2cf44b70cc8c0a15484b615dc59e16f44b70cc8c0a12d8bfa013848615484aa2ff840e16b85460308576047876e23388da26b86a61ef87b2460433304584420cc85bb0ee80510cccbf616e85e630483322fc866a4088c0d0ccc33242a86a3478895d179c99e2fd45bb2fd83324428b21110c6a22a285e61678bfa15184be30185e216e855212184aa0138c0a2ff8662460897a0228a4a2c884422fd824608c8e391a8c556314469f1a8869e1f88c19150c77a40f854227850130f583de39447370e587f21cd8f71403c42e1878bb93c1c4e23c188e111bc49611b45f315887da03e85c605f847a15c857a15f851e3ab803a05a446705f85f10cfc33e119825d3aac7e20b840d704082e1007d01a235801e035406f140806d159c56605c4dd3035813931ac25631a91b106dcdd206d8ea9402c82e0d1496b25a83c90abd03e02d82521db82ad3c4c37a3c44fbb3e5884a3ab412702d8125254c53e25a8fb90b7c7c60b7460b20b8951180c8d6406810215887da20f916a3ab865a1e587a22ef863e18282e608286013fac53a2858c59267c33226748b722d89113f9c7da22945f315585f1097c7560974e573948e560f58e393f4c10e390859605d4fbb0bf90a93e9c546431487706184790d0ce560d08e3d005c01200580851ccc8761cc8fa627b8ca614e817a1468faf02d89293e9c17a03e906927bc17a03e87da41a4733327874e32b4567158806f04f813600b801e01b44db1d78269058c0f20e08161042c56627b810a05d44431d38182304844212f8c05110c52e1f080c21cc8c0e16884422fe866220e84da1e18bee0d48f622fc830e0e18f1d361c4923614f9f271894641d83453d8c3920fb4cb332c8afd3a0c7de1f5860a3e38f6139dce763a081de39a441f195841d0b5c7d20b54f8b02f89b5390c7f222a4907124846e27185d90ddc37603c8905281c7da3b2485708c910e0cd42df14e82dd1d9c4ea40a898100cc03208081bd1cdc76622740db14e87c228180da2158a561cd8e413e1c05a006411304482e13dfc0c226d446302a84610efc2ee0ef468b40e844919fc68a19f906511bc996022846d3ddc5261344423151842115dc53215d4d87129849e361448312088a51b3c44e1b34f0332c824d28fc75e1ed49bb13f8a3d1e4cf02277420708182490f4c3120f445f7209885d139c5f61e4446b1da84e611a40ff03f8a5d25bd04a26e478b1dd878a25b4f631a1880d3c3c08a3c34f5b14e91453c9c1022824d373c9885d01ec07a34d4f4f011813911bc07a11b4f231fc8396229430b0c28e49136cf221364803200903537fc50237f4f3f199919d3cec83e11291ce2264f3303084d93cac0de0c991991f9c7e62274f1738981ce38a4f133c483c5126c662126496b3c589693c7c7c246f4f133c4895d3c1c08a3f54e4325587fd117c3b239044571178455284c05a033813117dc5f62844f0343383c93bfc2320f24ef71de903d241c9060564c7720b8c762164e370ee835a3944acf0308ab10c6c3020c683322b34e2f1e18ca934bc2323384963040805e3ce46471e1877a34b43cf25883cd031c0c61914e231de8859254c95240f4d9b3d4813d1fac2ea0b687ea09b4d3f02b826d06dc1b606e803e19549e314b90e9141c50214182e1215c826215421b0e589e1084c21231f8219215c856281486f20f886d346c04e3534cb33c9903d323c2362f14c870e289f531fc0320714c7744183c931cc77a1e18d19146c5021464b8f0db8b8d31aca5243783452e3c36a0dc8b8d046c0e204648670d48865266c59e266416f03e816d01cc0720884c671549169317c10e317473316c87311d3c1821d34c631688a25316c83a0dc8959228c52e173446b1c1846a22047ef032897513bc34625390de3e28a5213b47e71fb87e641990362284c5716d8f1d219c7a621946471e386451aac5261aa48572948fda2154c5316785e1313c7da10b44ef0e2887e13b815930fc2361a5821530dc52a45b4c2f1fc81021474c2303e9031307c0ca3d94c171e98bbb15891692d1c68238d4b3f14c90451b1c63e1b186092cdc5521f68f7d2c9c07a2ff42cf0b38b0b40091b12aac5da40a815d189c64a06e420f0a98811068c626083802206841c308281c12a6c3822e541c3192803207046b31ac821d2a5d1ae2d94a6319481b90e3c37e0e38cb128bc032286c64a06f49f31f489f1282c3ae0b84a0320b901d1c6c20200c865206f4537194893d11ec556178442f1588819106c53a14d8d99101c71a106847902ac42e1888026101406f02a806e00649ef00d8565276d01209349bb1a3881526ac52627b416f05e816d266c4aa16f497f0e08b4d24ec53a43c492f3e08a0924acf8609343430d08e2d249cf2a42448e72dd82562e148c3230830e0bd8ab1230cab60c98c91159c1c61fb865222a446b1598469222d00a23948631f490ad041c146041816d1fec78e38845df) (packedGroup 6 0x11c89fa0ee83a220f83ba0d68ee90c0c30214e89d90c6c47219c8c9219c831a0bf8ab10c6c6720c6836a0f3855b4058ad50f3c6720c68952327431b11c883e0ee835a0f3831a3b843cf156847219c883e0ee835a193872e2ac873a0f386663ba43cf0d98c921e083ce32646670da8c91193c6721228ca1156c47220f83ba0d68aee3b84473156847219c8ca5156c47220f83ba0d685fe1de8eed11cc66619c87c219983663f9855a1fc884e165858615e85c2317810e05d87ea15485be147847219347eb0ee81991f0c36e2d3455b0ee85961618562040869a12a86fa05d8fe61568039199c83e0ee835a3ba86660ee88960e78642062478308c8ca1193c64e00e84c21ca41ff19581fd187c7da1548c6618788191dfc84a1f6883e2ee904210b40d305380d24024773458903d1c2c5fe3bb46fb2cd81951b8c10234f82e11a6c84a4068d3e3dc467319c916623d8a463fd467320f8c0d199c83e38d4643212884e16185c20408562196855a2de8b461908811179c4ca17946631318f790ecc3b2206463b3c683a10ecc7e21f683b1181c6f61cf865e3b1440f149840d17ec102292458314c8699139c7da40342df0bd82dd036c7da03644bf14c8f310facc0232783ea0e58c9227b8b4e0d988890fac7da4038bfa31343b70fa84e907fc3b6071803e27a41f705e83f107bc0c22b840b30a580b226141d707b81d639d81da0788e7907bc1fe07b81e607d8e9507fce6a39981fe39b41d707381d61df4223052822111ac10e1fa4443158817a37344130e08f89103c0c23f043f718386710f0c39a05b431f05388f6291903d0c3c39e3f4423b2168fda08e430b15887e240688de2ff909d0b5cf8245942d31db91790b2c25638242170c584e506acc66059c76e40f4127095836a3b340c714c80c5048c0020fb40ff02d901903dc52a17340eb161858214740db1548809000c166003839a304839204880da0008cba33c91b20b38a522b08f8203e91c240c40030008366129882e16a85da27189ca2518ffe11a8fda40289d6220903e21787561f386fa18488fa24c40db000839a0d980ea0038c1220b877a03640eb110839a048839233880ea32e400311081220e4839a0008ce232e8cfa33d80ea33c8752328835242e88661e9880e1b882421818b4503ac98e33e4003000839a30440030e48366000800e03d80ea33040f70e480f612980fe0498cbd03fc0fe46c412717687a6274913e0fd40f70e4836603d8c9203ac83a1f480e903dc3920d98bf220e8c6903ac526186400311083920d987c20c2852e00080ea32d901246c80e20c385fa20e8a560f08f1e3278fee24d876e19786660d482d60b48bca06a825208581260aa40eb0d989f64008ef9000c52e0d989f62958956110839200084a61288cb62af8cd63cf80fa1918bc9000c36627d8a5e4178a562558a524378a5a20e87c216c84420e485d232d8abe3cf80fa2f28646335866242889321ff87821dc834a1af831e13c80ea03d82ca00089e622e870a18e431f103841223e430b1f08cea20e853a18641831678f41048c12206084bd048c122059c1660f783da3b0809637b412304883920e683660c28cb633b901233985de327874242e8ce90c2c3920e6831e0d98c0a14f8cc64258d0242e82360c28bcd14fc83a14f431f0d9831e3318cfe1778cad0c7c83a0c78cbe14fc95a40089810c7c98e30241230038e520e4839a0d98c4630881222a2853e2fc4123314831e0488aca1d48ab1314c3523034c470e6839202d814e2388ffe2fc91b230441230b380e232b82f2048453f304853e218431f3248ab614f800a02f916e37c876e0c7862a2f14c2f0798e9917ec7d217e91b11dfc1d23ad46171e7877d139cf321a68616139499701c834117ec5fa038825640b43d308a83d111acffe26587061258469306c5464224c03167887528bc5ca003441f27a841d1c4c2fe1c449ab03289a905ac14e3d78159005c01605a450f143850a1138599082c20a28b4bff0408bbe0b948df0408d991fdc7de19d88191e1cfa6311460721088dd09bc6061fd826e0b845df1e182f617745d70bf80e217543cf03882fe0f38fa5156c7da156867e20641ef3a781ee3a34bfb1f68fe63ec889d2dec7da3ee842d2c9c4ce39649b73d2880d207c0c20db89b5204c7e2158865a2078811292c7f20ba4a3f1f6914d278c30242a477f2108a311a6c0c213544831df848110fc69a10f433b16c8a3a20e8339267c08a056497b05388e23e08ffe272887e137824d0cbc9820cb910d236cf4e02847b301d809605d83660f243cf3fb83cd10fc55a10f433f09e833d1d0c77a3ef46a71f8856219688121878a3d191c05e3cd4093024811d0fdc352219880e0fd86d21d0455713d8555179c4c609b45571de8b7913dc7861e38bb112dc36e0da8b5112ac5c230b433331c8d821e38d15091c64636f878e34a41871de8e2d05fc10203e83a1003cc020cc8a8a1558576110818605f85562c884aa0038b2613d8bf6)))) (q (q (packedGroup 6 0x2a0426b0e08f0a23f90de40282523f68f6602d90c240f424709a84da1d8917908fc82a1ab885d07fc7e245e418702883ca01d8366264415f0578e0105bc00205b415f04c80fa065412710782e5046c2ee04940f70da8301031c79617a40bf332809b2d68c9e3078cb501ac09a046847601a409b03d800a046806a0268186057883e2af80c617f80ca1fe409b03d811a01e80be0268abe1d380c61ee8a79026c09a04640bf03d800a046807a0268abe212826a20f874e02f8a7203282ca15e8f420f68b35046c07a046874e327907e03d8a8d046c0f60468b4e2ac83663df411b04681fe03d807a08f806a03d8ab24088ca508fc0c606383f1046c23e03d811a0638b3632988c23b9411b01e883e046423f25f8c9107fc83e0d8807a07f83660f78226395807907fc1fe0fb807907fc0f607f805106ac8e2138899d061c3ce3f88ab5057c78e2cf40bf17f84f602f8a7a1778a7102fc0be3838e160c988e5047cad64258ad903dc24606a811e03d859601e83c201a823e05782de0618b61057c23e16583c2212831a057423f2088fde43e818632f41ab01a807a16583c204783ea20f824606a8b76155823d06ac3ea06a8766329424701e80f620f83963c8873617e871600481be0d8905106ad096342411f04780ca01e80f615e8876061814e23a89a24528ce5061c84a0c6415f1ba8b85047c11e01e40f701a807a06180f612980f61df883e05740f706a857a21d877e03d87ba36c41ab061857a21d877e06a80f634741ab20f84a60574187212883e0b5857a21d818603d8db21ee8d1d03dc57a21d85960f0858606a8d222e98fe235587f20408f2217380f645986f61488d8e238846e1058da506ac8a2327418720f85da2728fda40f818611d8ca5057c24608f847634a411f15e8876327407b01e84020cc81aa01a81fe104811e11d8d3901ec4020cc81aa20f835a01a81fe01e83320d98b3501ec84a10888fe09f894e25188f228d814e057807a0ac826a3b5407b15e812e158811e01e427f15e812e20890a60478b7e05684e2173415f09f903d01ecb7e057899a01e44232088f824378fda1dc8345047c11e19088963dc41ab07f81aa2b48332250842106ac06a07f81aa11c8afa11dc526173447307f81aa2498cc906ac33201a847242488f629181a911cc06a07f80f61ce8af5108c40207f8cca2498ab9104c40221282b209a883e0d6904d100c1fe325433320f835a07f83321c243cf1e388690c6cf9631342f334d85d10b5cbba4108c4d047c84a20f86a609a411b0d883ed031c84a20f8a1e18787b5026c06a20880c501ac83e02681fe01a8cd220f857a21d8ce9026c7ee0c6406b01a84020f3406b20f811e33a82d6026811a0c683ce02f806a3f983da0028e1d01acf2202f883e20882f2152832601a8412037915a233808a25c8076120815611d441320f85de2e2406b20f836601a8b650bccbb21048d610b5c09a3c8811a0f3831a20f857a3d085e200285fe140852222983660b583260bc8d610b5c0be01a84f6385411b07f811a0c683ce249874e0b543cf20f8ac5026c3ce20f809a2b143cf0f38c4e18f84e641943cf0c683ce108883e33a8896165816e032883e1bd8472053852623a8f8226889ca17484a63d68dbe1c78dad11dcdae35486e62e8447312489062ec853a24b814d108c3ce02688960c681fe20f859635e8b021088b9203e817611c883e22385861708562147803a11d867e35d880a124876e26a44230c681fe20f809a2c083ce35e835a225884a054842211e86fa1a6447b20f847324e8d810f3c09a22388960c681fe212883e15e83ce0d68b0204b847a2e484221be86e20328471108c26a35082560e08ed10f3c57a20f809a21d8ac50b5c83e33a409b026883e1008ce9047c1fe046c83e334409b20f831a225809a045800a02f81fe0468b3611c411b1d3811e20f85324598b3e23a876e2528fee28780da046865e19f8d4e3468421047c83e047873a368853243c411f151811e43c8bb1047c0be0378c1a0b588d1026c40220f857a12183ce026811e16f854e125848e367447317f8471047c83e1258db5026c3ce100883e33a84860c680be04581fe20f857a16f855200285fe13f8522153847212180be20f858e1d384c211f80760268bae1288b9d026c0de25c89023fb809a04744c336a84a236243cf20f871e337848e0f344730d6833238643cf12184020c681fe0f3864e121883e15e874e1308a2611c8f2a36843cf212883e163857a0f38d91193c83e15e8d6e1308d7911cc83e15e8baa130848e2e7440324983190f3c40240d431b20f8ca907fc83e19c81fe32a42bb16a90de3f689320d2885a21786b60878756184890e244891622c844622f87021b641ff193883e0ee835a19c84720f3857a0c6812e327884a09a8ed603e85861708c92328836a0c08eea329889215881fe21582ba3a9464f19c84720f3857a0c6812e327884a09a8c920da8302329856228f8a061db8bc208a8c750f3c672) (q (packedGroup 6 0x1a18f964198a3100cc3de007c082007806a01f8cba07f876e00c80ea0b283660368ca101fc03206280e900cc0320ee8c66187879a01f87221f6856220683ba00c80ea01f863e187872a1b086ca2fe836605f859e04288e23c38cd9042c14e02d846238040eb00c8b5d01ac08200780321f683ba01a807a0b2889a03a85a20e8865a07f827e3e386c20d5886d03ac2321f683ba01a82ca00c835a0e8817e19686a60b982063b040db45981aa45b40af08b8b1101ac032319879a1f68562206861e0ee806a01fc7da2298eae19083a101ac65e15887da01a83661b1889d01ac2321bd83ca259913e1cf848615d403315887da17080fa17c846604b8572147842a26e401f3018032149808215883ba09389d244f806a065807e08c84a600788723ac86f61cf865e0ec401f036901a00780ae3dc8366049407f08c85621f683ba049836612d8f72040901a0a682920ba88160818e3101ac032149824e274913e020856201f8232129806a1818eb101ac4a608c80fa149824e274913e27788ca27385621f680ea01a818101fc08200c852609389ca3e089de433810a129823203e89d244f88ca15887da0ee88560498366057824a01f814e2f180b605d88da22a85961ec407f03e85c201f41771bd8a621cf865e078881607582a23a4415f0208032149824e2728f8227790ce129823203e88ca05380b63808056061410b03e852609389ce15887da03ac2b216a85c221581260ad82c60b082be0d984f210280ea14784ca131858a09c810a371407f05d82e900cc032338403b3f682ad00cc08215887da17083ba00e8d2e01f8196057810200788d6406860213280ae0b986560d6803238c415f026807f34b83ba01e85621f680fa01f839e3908f720ba887206c82061c688162ef815d06cc3ba0d68c9e0328e062ef8ebe1e38c0d01fc07e32d41af14a8d4901fcd2e01f8c9d045c2fa0bb8bd501fc36a0c7403b02081160ee8c1600e819634b82d240680b633a807e2d6403b0b480fa15887da17083ba0e782ea34b803a05dc176293830e161865624f41770e780fa194853606f8176010858a12a403b1f680fa0e782ea15881b200e8a4e213896e419403b15881ae0e78f7209887da03e82ea170803a1ea82962ef872238089621078202372403b1f682ea3dc856220581f227f82060a4803a37284a90b4ccb634b8c161f68cea0da82d231d418b3078ca1036c52609389c602280da3c28183324847633040db2d384762d940d32dc814e3c18fa901fc37601f408302080d22b083ba036818a06040db0348f460368c621218eb21bd88720d985a220f85521f683ca25789663e0913e12c87a605391662b340db0348f460cf80da0d98c661db8c762b140db3d185521f688a622786f615e85be12180da197873e0cc8a0d036c5523b140d30ee80c2036818a03440db0cf80da1758cb90cfc39e2cd40db03683661a88efd036c5521f688a622786f615e85be121823228e88ee2cf913e1db80da1cf4083020833e2af836f0258a690cfc0820ee819a02c8abe3d1852609389de0ccd0ce2ad836a0f2431f45991860ef408341f80822078b59020c3ba06680b202040d337e800a39482a6319408341f85d632d407f0db814e0c780d22388f82022895e3f583c60f280e608b833d006c07e02080190abd00a0ab814d0bcc3920f9420b20b82f1004c10200441f3158881604e820a0ba40b331785963d540130a085a615887e20c987f63b2917a211844e3fe80b20b9833200481bd049c1f20cd409f1a98125025c36e26c83ca02780962aa430b196869615887f60c243eb2718ffe20e837221f87be3e7428316986161e98281088c44a1e787ae20f85c21bb85a63ce87e640d850a434863a11386ce08885990f7c7a611243cf172815205380ff06580fd061c046016818506bc39e1fc81ae03e8176264858a01680ce14584a901ac39e3dc85621fc80fa01a8e421bd873e19788162618bbe1bc807623643c30e585623f282c90ccc5621fd8eca0cc405f12e805e10f433306f8f520018dd10a0c6de20341fb272824d07cc2321e440db19780d9073c1ce07541e70738bb5076ce2638f84da4168e620a08df9073c1da07981c207c8eba0738ea107cc1d230b41db3a18e7e07e81da37781c239c41eb0798e8639f81fa37741e707a8de60798de107ac1f207a41df2ed8e3a38a8332077908639743333c58e390c9c5621fd8f8e3a091790c6c00a1c9402300881a210c880d0c0c38a3df42df1f8913a0ba42d70e18c9106ec5621db909d02cc5e602c8599044c2da19481ba06f87f2044426f041810e05c846a09b893d0b2c7da01a889d09fc06a19b425b184891908ecfa2058c0b625d414305e80fa159888500ac02a2c440f30e1886100acbc6050827e2f987c60e0882e03c85b614b877a150903e08e860a02e8a36290825a022894631589ae26981620d286be00a8636134860e279427f3da8bc5050cbc609f82ca3da81422fa42cb2ee876e0ed427f0e08f7e) (packedGroup 6 0x9389c6272808a3e08a3a2a484ea29940d31f690661d140332bf803227240cb28b8cc9031cc0e302909600340bf02d86a902cc77a3e640af28b8c0e13e909a2a740a728b8ce5026c1123c8409737e8b2639840830208a9a35140830e383862df40630a482e1010c6961a4806100fc6261928a1a010803d013c00a2fd403f00f869d012c04a0138be101fd1b230e8c862ca405f46c838602c403b0e48141007ccca002c00e00291e6017400b025800e01789d244f89ca3e089c63ff800a029801e316807e05380b60268b6a2d78b521fc80822588b5602b836622986f600e849902bc0a6003809a0498b5d020c0a60268b5e00380ae0208b11026c09a003805e272800a2718ffe3168fda02983ba02f8b6a0888b65026c09a025c096003409b029809a2d340bf3bd8009029c0a60038fea00240b300c8a51029c00e30480a619a805e2728fda0028ef630340a701f8bf1007c01e02f8009007c01e0db80a5007c01e28b83ba06680b22ab40bf3fa80a5007c01e029ca2e2af401f002898227790ce007409b1ee8009020c32e002407f03d800901ec7d6031405f2608009015cdd606d403b08c8b5d007c9e22ad4017053816a3e084e207e40133ff89d5002c07a002883a0dc80ca05388e225183463e0895e3ff887e0f184de09e916d002c07a00282b20038afe2728f822718ffe251883a0dc834a0d1814e21f88821ae821e02e87ca247400b003807a2bf89c63ff800a46c8cbd002c12e122805e015800a004812e005801e46b801e0df83ba00e80da1db81fe02f403b0ee809a07f876e03f80d1007c3ba00781fe1db80e600781fe1db87e240183ba01f8082040815e00e40832c78b1620e8372032897901fc7e215886963c988161d78d3e029401f2e3801e01f90160c482fa2db407f2dc87522e0403b2dc8b9a032831214a8289007c01e2c6803a2c5401f0ee8eca18a876e065851a02d8fc62dc801e2e082ee117405f04b848a00280560048016017810a0058012002805e01583ba0eb81022d683ea2bf405f00483ba015812e017808203a405f0ee885200480160ea8b8e065835e3934057002801204b8016017848a01f87e20ee900607f876e01580e714980fe3ea40a7065901901fc48a2e383ba0ea81960d58e4d017c12e0ee808204b848a0058012002805e01f8cee0ee8afe2728f820f3407f2e3807e2bf888a27189ca35a808a2518fda20b8fd60d2885e03b80e622d86b101fcdba35783ba0d78269017c0120058b49015cd2630d8d95007c37a0df8b81004c12e002807e1718012005812e002807e00780a645483ba09183a6015805e1498afe27189de3ff90ce061818a3b98eda032827a3f1405f0ee83720458edd015c01604b800a01f83ba0e980a600791521cb81ca1a58eca18a87be1db81820158afe3bc89c62728ffe3cb887e1da8f7620d883218c83f5015ceca18a805e454876e015875206b916d017c51201740574548c9d007c5c600480a645483ba09183a633b805605f8cae032813a007811a0c48bdd04ec36a3314057149862a1db916e18a87a21db85621fd915203e8d26149875a3ea817602d814a051813a0158f85062c372062822a25a418b46c8bd1061c37a32483d22f141170458bda0c48d05060c37a32d8ff2324417f08a8bcd05dceca0c985a6143407f01e800e3038afe27289c63ff894620983720d182ba220407b0058c11002c12e122812e01e800a05f8afe2728f8201f87a605d407f0ee807d05fc00a2af401f28a814d002c0c225d801e00283ba0d580c20668df5007c28214c83ba02986ee0078d060d590f645b401f169871203882fe1db801e44d83fa2cb40a70ee80831e9807f18a80a501ec01604b817e16c872e01f85262bf89c62728fda0208ac63db85f61dd837208f807a42b408341f807f005812e05f807e0208b0d01fcabe16c872e2cf87760dc807e28e417f1148ac904bcc06003801604b8c11035c7e203541774598ab1057c252282408328e833a0dc883a2cf88e223a8f822518ffe268895e0d280820d1415303281ed04bc372049410b1f8883a0dc83ba13b82523c940eb03a91ae27c8d5903acbaa2e2809f2c28afd020c6be1d5853221f83c61f3821501fc8e223d8ffe29189d617d823e01ec7ce096403b03282ee3c440333e090de00e40170058c09007d1163ed8581005c01e00583ba270807a3ab870e1c787da1708032401842e45e85620408326198809d00cc7da0ee807a3ab8a0610b874a1a1819e0794017007848a007803204283ba066801602c80e9005c3ba01e8eae1c7819a01f831a020913a20386862008266051801500cc3ba066803241b410b00282ca0d983ba05481921c98ab203280da37d876e112835903ac3ba064831a29d8a6e11d868a29f40831db87da401867a0b2836640e83ba0d6808203a810a11d82ee2bc410b3c08add03acad60bb8ae9020c00a38480ca156407f00283ba064807e29c8a6e03282ee37c407f0308df20c582fe2db406b2038676))) (q (packedGroup 6 0x271808a13a87ee0ff8cb234340070d9839624280162bc400301380fe00080121fb8731000c0fe05e8002392801200780060068c260bd8c41006c98e14f83660b583f20c88c8d001c0fe00780020048022001817a0068d32359825638f808e00b401b03f801e00080120088006006852600a400705e8dc203e85c61588442091803200980060278c7e39483d6077402303f817a00e8e51006c75232f400300080fe03e802205e864605c8076010822600d8046016805223189d2006824e0cd8419014c0a2129849e312401b03f8fa202d801900dc0fe05e8035010c1f603f401b03f817a03e8172041814e3e089ca176801a361403703f80fa04f81321488fad008c00203f817a039401303f817a0048121007c7ee03f817a0e48022007826e05e839203540232fb80fe0088035007c17a007402305e80fa0e48042033802100dc17a40980fa0e485ee05c81060068035008c51a04c82ea0808241001c62a1a58236084862e069802200181c630f402b00a8d09012c012394404300482f100fc0120aa403b004836100cc84201e402f09d81d9009c7de45d401f3d8801300280120d48bf5004c01e28b8cea00c80120078d01004c00a004801e2a54013004801e149802a33040130078cd200980fa004817a0e49026021856e17b8172164803900aca1646c4027026801f0098a2e00c8cee007802a0098a2e00b8b3a31b838a1d0402f004802600a802e05e80fa28b80a61d083660e1816e05c85ee32d857e164806e00ec0d200d402f28b8ce64088abd00ac01e00b8012010802a0098a2e0178c3100bc026004801e28b802e0c08a9d007c026007402f28b8a9e2ce802e30c85ae46c80e218a880e2958bb61a48fee0c1878500bca2e043839202587e20a18eaa01883e20a5828e18a806607a8a86030804a376402b0208309009c35e00c802600a817a00b8b4a4258c8a02a80420148c4100bc17a20b91ae00b80b2031402f05e8082010805e2ca402b16e80270048032032802600a81621469096322830a03a8eca45e806a2ed402b20b802a031802e01f8a523f68e2100bc82e02f8f921578e2200b8a42417898900ac5620c280ea00a80421a583d62ed832a015402f2808b3100ac30a00a4027032801200c802600b803d009c52600b802600e80f230e403b03e882e02f8e2204d8a36290855e3ff905e46c85da1278c2900bc0fa00e80ea00b80421a581720f581e5032c0320328c1246b8b21032c0ca00c8c11032c0ca425907e2a940cb0258afe2718ffe46c80c9015cee601581d23a240430a8829e203913a0688e0100bc4423e880ea00b80ce010402b28b80da03a869606881c2073802903ac42e20382a614640db1588dfe083813101cc82e01c40d708d83f1034c4ae101893e284812a11540870b682ea0a4851900dc08600d806d02bd07e29a401f28b801d01bc06e0ba409704383920254013004800d025c7e20ba8eaa0a58095004c012303409f041817209c8995026cafe2728f8228e8ac5025c17226d83f1020c3da07f82960354013020809602680fe07f876e0a58f6e3c080d628d84de0d98011025c00a026808203f809e20991ae009807302c8b41009c1020e4817a05c80720d082920a58132025802e00989bd027c09a20980b2333409b020809a02780ab06e8cb1026c03200f408300280ae02080aa034809a03691ae2d4409b0268cba46c8a522978f2e3f6905e17d80ea3e880b614985da13584860fe86d211640eb0b38aa1026c23a02640db149882e1f48386186409b02680cb41f8a9102ac03202a8c423da8b4902ac23a027c03241f8aad020c03202a808202791ae2df40830208d462228b9502ac03202b80aa03280d30278cb9032c0aa20b85aa027907e2b985260cd84a63c089c6082876e3ff856a1b5917a1ef887a1c186fe111878902acd7e41f8b0603e8336129852627289ce0828f023e0894a1b4876e053880e02d84ce1978e0201180aa109845a10d8d71031d1ae2d040af20b80ae02c8c3902bc03202b8c822638c7902bc03e026d1b2297905e0cd403f20b80b23224033002803e0d780c600c8a2e27b83c22ee876e3038b3a0ed8c3100cc03e0318bba0a884e63138bfa0d980323034017005824e3c089c6022894602e815a402825e03b892101ac2a60a881323898e4a07081d238a40530e0803100fc0d203280ae00f805201a83960a58099014c0ca02b803e01480fe03a40530e6843900fc0ca02b80d2170803e03f80f603a403f0e580da086858602682920a582de00f8622014809503fd07e2a240f703280d2014839a039c2420fc40d303487f203280ae0e5889e212884e2d180db0e587f2203881a0a58505032c0ca41f8ab9034ca2e03680e602b8cea034876e28b903e29089a612f8abd034c80e1a0868e03480eb28b8abe28b8cb628b907a2ce40e728b8cca036c0da1db80e632c840e29f8f6a2bc40e70d780ae036876e1f68746039840e2b140e72088fcd036c35e02b880e1a0868e0348526) (q (packedGroup 3 0x1fb801a32a8016006852609389c6022800646b8cb213a876e00780122ee8d11007c01642591ae006800632b83c2329401b303801a149824e2728fda271894602285aa32c892a20b8c561db80b602e823e00f82520d3821e243891222b844603b8155006c0022d98017005800201c4017149824e27280063f680160598bb9005c00602a852609389c63ff80022da832a008400700785261728afe009801a2b78016001811d009c9ce3fb89c602280c2037809228840233918b51007c00202b401b17280020638049001c2ca0d9852622287ee001401714991ae0548929004cafe) (packedGroup 1 0x3800a2fd8002149824e271808a13a91ae0018c122018bf1000c0022c84007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14763 : (runProg 6 (evenMask 217) (s14763,get4 s14763 0) p14763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h14 h16 h23 h29 h30 h42 h64 h72 h78 h86 h87 h92 h93 h106 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zc 2 (by decide)
  have Xab:=zc 5 (by decide)
  have Xac:=zu 27 0 [26,31,59] (by decide)
  have Xad:=zu 28 0 [30,24,20] (by decide)
  have Xae:=zu 30 0 [28,26,14] (by decide)
  have Xaf:=zu 27 0 [25,31,19] (by decide)
  have Xag:=zu 29 1 [31,25,61] (by decide)
  have Xah:=zu 30 1 [31,26,14] (by decide)
  have Xai:=zl 31 0 [29,27,23,15,63] (by decide)
  have Xaj:=zu 27 0 [25,19,59] (by decide)
  have Xak:=zl 29 1 [28,25,21,13,61] (by decide)
  have Xal:=zl 30 1 [31,28,26,22,14] (by decide)
  have Xam:=zu 31 1 [29,23,15] (by decide)
  have Xan:=zu 27 0 [31,11,59] (by decide)
  have Xao:=zu 30 0 [31,28,62] (by decide)
  have Xap:=zl 31 1 [30,27,23,15,63] (by decide)
  have Xaq:=zu 27 0 [26,19,11] (by decide)
  have Xar:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xas:=zu 30 0 [28,26,62] (by decide)
  have Xat:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xau:=zu 27 0 [25,31,11] (by decide)
  have Xav:=zl 29 1 [28,31,25,21,13] (by decide)
  have Xaw:=zu 30 1 [31,26,62] (by decide)
  have Xax:=zu 31 1 [30,29,23] (by decide)
  have Xay:=zu 27 0 [25,11,59] (by decide)
  have Xaz:=zs 30 (by decide)
  have XaA:=zl 30 1 [31,28,26,22,62] (by decide)
  have XaB:=zu 27 0 [19,11,59] (by decide)
  have XaC:=zu 30 0 [31,26,14] (by decide)
  have XaD:=zl 30 1 [28,26,22,14,62] (by decide)
  have XaE:=zl 31 1 [29,27,23,15,63] (by decide)
  have XaF:=zu 27 0 [26,19,59] (by decide)
  have XaG:=zl 28 0 [29,30,20,12,60] (by decide)
  have XaH:=zu 30 0 [28,14,62] (by decide)
  have XaI:=zl 31 0 [30,29,23,15,63] (by decide)
  have XaJ:=zu 27 0 [25,31,59] (by decide)
  have XaK:=zl 29 1 [28,31,25,13,61] (by decide)
  have XaL:=zu 30 1 [31,14,62] (by decide)
  have XaM:=zu 31 1 [30,29,15] (by decide)
  have XaN:=zu 27 0 [31,19,11] (by decide)
  have XaO:=zu 30 0 [31,28,26] (by decide)
  have XaP:=zl 30 1 [31,28,26,14,62] (by decide)
  have XaQ:=zl 31 1 [30,29,27,23,63] (by decide)
  have XaR:=zl 27 0 [26,25,31,19,59] (by decide)
  have XaS:=zu 30 0 [31,26,62] (by decide)
  have XaT:=zs 31 (by decide)
  have XaU:=zu 27 0 [26,31,19] (by decide)
  have XaV:=zs 33 (by decide)
  have XaW:=zu 27 0 [26,11,59] (by decide)
  have XaX:=zl 28 0 [29,24,20,12,60] (by decide)
  have XaY:=zu 30 0 [26,14,62] (by decide)
  have XaZ:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xba:=zu 27 0 [25,19,11] (by decide)
  have Xbb:=zl 29 1 [28,31,21,13,61] (by decide)
  have Xbc:=zu 30 1 [26,14,62] (by decide)
  have Xbd:=zu 31 1 [30,23,15] (by decide)
  have Xbe:=zu 27 0 [31,19,59] (by decide)
  have Xbf:=zu 30 0 [31,28,14] (by decide)
  have Xbg:=zl 30 1 [31,28,22,14,62] (by decide)
  have Xbh:=zl 31 1 [30,29,27,15,63] (by decide)
  have Xbi:=zl 27 0 [26,25,19,11,59] (by decide)
  have Xbj:=zu 30 0 [31,14,62] (by decide)
  have Xbk:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xbl:=zu 27 0 [26,31,11] (by decide)
  have Xbm:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xbn:=zp true [21,22] [32] 0 1 (by decide)
  have Xbo:=zu 33 1 [35,37,49] (by decide)
  have Xbp:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xbs:=zu 19 1 [18,23,3] (by decide)
  have Xbv:=zs 36 (by decide)
  have Xbx:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xbz:=zb 27 1 (by decide)
  have XbA:=zl 23 1 [22,21,19,7,55] (by decide)
  have XbC:=zl 55 0 [53,51,63,39,23] (by decide)
  have XbD:=zu 6 1 [2,14,38] (by decide)
  have XbE:=zl 38 1 [36,34,46,54,6] (by decide)
  have XbF:=zl 62 0 [63,60,54,46,30] (by decide)
  have XbG:=zu 15 1 [14,31,47] (by decide)
  have XbI:=zu 25 0 [17,9,57] (by decide)
  have XbJ:=zu 51 1 [50,59,19] (by decide)
  have XbK:=zu 57 0 [59,49,41] (by decide)
  have XbL:=zu 9 0 [11,13,41] (by decide)
  have XbM:=zu 39 1 [35,47,55] (by decide)
  have XbN:=zl 18 1 [19,16,26,2,50] (by decide)
  have XbP:=zc 4 (by decide)
  have XbT:=zl 59 1 [58,57,63,43,27] (by decide)
  have XbW:=zl 19 1 [18,17,23,27,51] (by decide)
  have XbY:=zb 57 0 (by decide)
  have XbZ:=zu 54 1 [55,52,38] (by decide)
  have Xca:=zu 3 0 [11,19,35] (by decide)
  have Xcb:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xcc:=zs 61 (by decide)
  have Xcd:=zs 14 (by decide)
  have Xcf:=zs 24 (by decide)
  have Xch:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xci:=zu 39 0 [38,47,7] (by decide)
  have Xcj:=zu 62 1 [60,58,30] (by decide)
  have Xck:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xcm:=zb 36 5 (by decide)
  have Xcn:=zu 25 1 [24,29,9] (by decide)
  have Xco:=zu 51 1 [55,59,35] (by decide)
  have Xcp:=zl 57 0 [56,59,61,49,25] (by decide)
  have Xcq:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xcr:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xcs:=zu 19 0 [18,17,27] (by decide)
  have Xct:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xcu:=zs 53 (by decide)
  have Xcx:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xcy:=zs 60 (by decide)
  have Xcz:=zl 11 0 [10,9,15,27,43] (by decide)
  have XcA:=zs 43 (by decide)
  have XcB:=zl 20 1 [21,22,16,28,4] (by decide)
  have XcD:=zu 54 1 [52,62,38] (by decide)
  have XcE:=zl 3 1 [2,1,7,19,35] (by decide)
  have XcF:=zl 37 1 [36,33,45,53,5] (by decide)
  have XcG:=zl 61 1 [60,63,57,53,45] (by decide)
  have XcH:=zl 14 0 [15,10,6,30,46] (by decide)
  have XcJ:=zu 24 1 [25,26,56] (by decide)
  have XcK:=zu 51 0 [55,59,35] (by decide)
  have XcM:=zl 7 0 [6,3,15,23,39] (by decide)
  have XcN:=zu 39 0 [35,55,7] (by decide)
  have XcO:=zl 62 1 [63,60,54,46,30] (by decide)
  have XcP:=zl 17 1 [16,19,21,1,49] (by decide)
  have XcR:=zu 25 1 [29,17,57] (by decide)
  have XcS:=zl 51 1 [50,49,55,35,19] (by decide)
  have XcT:=zu 57 1 [59,61,49] (by decide)
  have XcW:=zu 19 0 [18,27,51] (by decide)
  have XcX:=zl 47 1 [46,45,43,39,63] (by decide)
  have XcY:=zb 48 0 (by decide)
  have XcZ:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xda:=zu 53 1 [52,61,37] (by decide)
  have Xdd:=zu 35 1 [39,43,51] (by decide)
  have Xdf:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xdg:=zu 43 0 [42,41,11] (by decide)
  have Xdh:=zu 23 0 [31,7,55] (by decide)
  have Xdj:=zc 1 (by decide)
  have Xdk:=zu 55 0 [54,53,51] (by decide)
  have Xdm:=zu 38 1 [39,34,6] (by decide)
  have Xdn:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xdo:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xdq:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xdr:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xds:=zu 57 0 [56,59,41] (by decide)
  have Xdu:=zu 39 1 [38,35,47] (by decide)
  have Xdv:=zu 18 1 [19,26,50] (by decide)
  have Xdx:=zs 26 (by decide)
  have Xdz:=zl 57 1 [56,59,61,41,25] (by decide)
  have XdB:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XdC:=zu 19 0 [17,27,3] (by decide)
  have XdD:=zl 47 1 [46,43,39,63,15] (by decide)
  have XdE:=zu 27 0 [26,25,11] (by decide)
  have XdF:=zu 53 1 [49,61,37] (by decide)
  have XdH:=zl 33 1 [32,35,41,49,1] (by decide)
  have XdI:=zl 59 0 [58,63,51,43,27] (by decide)
  have XdL:=zu 19 1 [18,23,51] (by decide)
  have XdN:=zu 54 0 [55,62,38] (by decide)
  have XdO:=zs 3 (by decide)
  have XdP:=zl 36 0 [37,38,32,52,4] (by decide)
  have XdT:=zl 23 1 [22,21,31,7,55] (by decide)
  have XdV:=zu 55 1 [54,53,51] (by decide)
  have XdW:=zl 6 1 [7,4,2,22,38] (by decide)
  have XdX:=zs 39 (by decide)
  have XdY:=zu 15 1 [11,31,47] (by decide)
  have Xea:=zu 51 1 [49,55,59] (by decide)
  have Xeb:=zu 57 0 [59,41,25] (by decide)
  have Xec:=zu 9 0 [11,25,41] (by decide)
  have Xee:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xej:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xek:=zs 11 (by decide)
  have Xem:=zb 20 5 (by decide)
  have Xen:=zl 19 1 [18,23,27,3,51] (by decide)
  have Xep:=zu 54 1 [55,50,62] (by decide)
  have Xeq:=zu 3 1 [2,11,19] (by decide)
  have Xer:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xes:=zl 61 0 [60,63,57,53,45] (by decide)
  have Xet:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xev:=zu 24 0 [25,26,28] (by decide)
  have Xey:=zu 39 0 [38,55,7] (by decide)
  have Xez:=zu 62 1 [60,54,30] (by decide)
  have XeA:=zl 15 1 [14,13,7,31,47] (by decide)
  have XeC:=zu 25 1 [24,29,57] (by decide)
  have XeD:=zu 51 1 [55,59,19] (by decide)
  have XeE:=zu 57 1 [56,59,61] (by decide)
  have XeF:=zl 9 1 [8,13,1,25,41] (by decide)
  have XeG:=zl 41 0 [40,43,45,33,9] (by decide)
  have XeH:=zu 19 0 [18,17,51] (by decide)
  have XeI:=zl 47 0 [46,45,43,63,15] (by decide)
  have XeL:=zl 35 0 [33,39,43,51,3] (by decide)
  have XeN:=zu 43 0 [42,41,47] (by decide)
  have XeO:=zs 23 (by decide)
  have XeQ:=zu 54 1 [50,62,38] (by decide)
  have XeR:=zl 3 1 [2,7,11,19,35] (by decide)
  have XeS:=zl 37 1 [39,33,45,53,5] (by decide)
  have XeT:=zl 61 1 [60,63,57,53,29] (by decide)
  have XeU:=zu 14 1 [15,6,30] (by decide)
  have XeW:=zl 24 1 [25,26,28,16,8] (by decide)
  have XeX:=zu 51 0 [55,59,19] (by decide)
  have Xfa:=zu 39 0 [47,55,7] (by decide)
  have Xfb:=zl 62 1 [63,58,54,46,30] (by decide)
  have Xfc:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xfd:=zu 25 1 [29,9,57] (by decide)
  have Xfe:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xff:=zu 57 1 [59,61,25] (by decide)
  have Xfh:=zu 19 0 [17,23,27] (by decide)
  have Xfi:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xfj:=zb 48 1 (by decide)
  have Xfk:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xfl:=zu 53 1 [55,49,61] (by decide)
  have Xfo:=zu 35 1 [39,51,3] (by decide)
  have Xfp:=zl 11 1 [10,9,15,27,43] (by decide)
  have Xfr:=zu 23 1 [19,31,55] (by decide)
  have Xfs:=zu 55 0 [53,51,39] (by decide)
  have Xft:=zs 6 (by decide)
  have Xfu:=zu 38 1 [34,54,6] (by decide)
  have Xfv:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xfx:=zb 33 1 (by decide)
  have Xfy:=zs 25 (by decide)
  have Xfz:=zu 51 1 [50,55,59] (by decide)
  have XfA:=zu 57 0 [56,61,41] (by decide)
  have XfB:=zs 9 (by decide)
  have XfC:=zu 39 1 [37,35,47] (by decide)
  have XfD:=zb 0 4 (by decide)
  have XfE:=zl 18 1 [19,16,22,26,2] (by decide)
  have XfG:=zu 26 0 [27,24,30] (by decide)
  have XfH:=zl 57 1 [56,61,49,41,25] (by decide)
  have XfJ:=zu 19 0 [17,27,51] (by decide)
  have XfK:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XfL:=zb 51 1 (by decide)
  have XfM:=zu 27 0 [26,25,59] (by decide)
  have XfN:=zs 54 (by decide)
  have XfP:=zl 59 1 [58,57,63,51,43] (by decide)
  have XfS:=zu 19 1 [18,3,51] (by decide)
  have XfT:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XfU:=zu 54 0 [50,62,38] (by decide)
  have XfV:=zu 3 0 [7,11,19] (by decide)
  have XfZ:=zl 23 1 [22,19,31,7,55] (by decide)
  have Xgb:=zu 55 1 [54,51,23] (by decide)
  have Xgc:=zl 6 1 [7,4,14,22,38] (by decide)
  have Xgd:=zu 39 0 [38,35,47] (by decide)
  have Xge:=zl 62 0 [60,58,54,46,30] (by decide)
  have Xgf:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xgh:=zb 36 2 (by decide)
  have Xgi:=zu 51 1 [49,59,35] (by decide)
  have Xgj:=zu 57 0 [61,49,41] (by decide)
  have Xgk:=zu 9 0 [13,25,41] (by decide)
  have Xgm:=zs 19 (by decide)
  have Xgn:=zs 47 (by decide)
  have Xgr:=zl 59 1 [58,63,51,43,27] (by decide)
  have Xgs:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xgu:=zb 24 0 (by decide)
  have Xgv:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xgx:=zu 54 1 [55,50,38] (by decide)
  have Xgy:=zu 3 1 [1,11,19] (by decide)
  have Xgz:=zl 37 1 [36,39,33,53,5] (by decide)
  have XgA:=zl 61 0 [60,63,57,45,29] (by decide)
  have XgB:=zl 14 0 [15,12,10,30,46] (by decide)
  have XgE:=zu 39 0 [35,47,55] (by decide)
  have XgF:=zl 62 1 [63,60,58,54,46] (by decide)
  have XgG:=zl 15 1 [13,11,7,31,47] (by decide)
  have XgH:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XgI:=zu 25 1 [24,9,57] (by decide)
  have XgJ:=zu 51 1 [59,35,19] (by decide)
  have XgK:=zu 57 1 [56,59,25] (by decide)
  have XgL:=zl 9 1 [11,13,1,25,41] (by decide)
  have XgM:=zl 41 0 [40,43,45,57,9] (by decide)
  have XgN:=zu 19 0 [18,23,27] (by decide)
  have XgO:=zl 47 0 [46,45,39,63,15] (by decide)
  have XgP:=zl 26 1 [27,24,30,18,10] (by decide)
  have XgQ:=zl 53 0 [52,55,49,37,21] (by decide)
  have XgS:=zu 35 1 [34,39,51] (by decide)
  have XgU:=zl 11 0 [10,15,3,27,43] (by decide)
  have XgV:=zu 43 0 [42,41,35] (by decide)
  have XgW:=zu 23 0 [19,31,7] (by decide)
  have XgY:=zl 54 1 [55,52,50,38,22] (by decide)
  have XgZ:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xha:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xhb:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xhc:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xhd:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xhe:=zl 24 1 [25,26,28,16,56] (by decide)
  have Xhf:=zu 51 0 [55,35,19] (by decide)
  have Xhg:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xhi:=zu 39 1 [38,37,47] (by decide)
  have Xhj:=zl 62 1 [60,58,54,46,30] (by decide)
  have Xhl:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xhm:=zl 51 1 [49,55,59,35,19] (by decide)
  have Xhn:=zu 57 1 [59,49,25] (by decide)
  have Xhp:=zu 19 0 [17,23,3] (by decide)
  have Xhq:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xhr:=zl 26 1 [27,30,18,10,58] (by decide)
  have Xhs:=zu 53 1 [55,49,37] (by decide)
  have Xhv:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xhw:=zu 60 0 [62,44,28] (by decide)
  have Xhx:=zl 11 1 [10,9,3,27,43] (by decide)
  have Xhz:=zl 23 1 [22,21,19,31,7] (by decide)
  have XhA:=zl 55 0 [54,53,51,39,23] (by decide)
  have XhB:=zu 6 0 [7,14,38] (by decide)
  have XhC:=zl 38 1 [39,36,34,46,54] (by decide)
  have XhD:=zl 62 0 [63,60,58,54,46] (by decide)
  have XhE:=zu 15 1 [14,11,31] (by decide)
  have XhG:=zu 25 0 [24,27,57] (by decide)
  have XhH:=zu 51 1 [50,55,19] (by decide)
  have XhI:=zu 57 0 [59,61,41] (by decide)
  have XhJ:=zu 9 0 [8,13,41] (by decide)
  have XhK:=zu 39 1 [37,35,55] (by decide)
  have XhL:=zb 0 5 (by decide)
  have XhM:=zl 18 1 [19,16,22,26,50] (by decide)
  have XhO:=zu 26 0 [27,24,18] (by decide)
  have XhQ:=zl 57 1 [59,61,49,41,25] (by decide)
  have XhT:=zu 19 0 [23,27,3] (by decide)
  have XhV:=zb 53 0 (by decide)
  have XhW:=zs 59 (by decide)
  have XhY:=zl 59 1 [58,57,63,51,27] (by decide)
  have Xib:=zb 20 2 (by decide)
  have Xic:=zu 19 1 [17,3,51] (by decide)
  have Xie:=zu 54 1 [55,52,62] (by decide)
  have Xif:=zu 3 0 [7,11,35] (by decide)
  have Xii:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xik:=zu 55 1 [53,51,39] (by decide)
  have Xil:=zl 6 1 [7,2,14,22,38] (by decide)
  have Xim:=zu 39 0 [38,35,7] (by decide)
  have Xin:=zu 62 1 [60,58,54] (by decide)
  have Xio:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xiq:=zu 25 1 [24,29,17] (by decide)
  have Xir:=zu 51 1 [49,59,19] (by decide)
  have Xis:=zu 57 0 [61,41,25] (by decide)
  have Xit:=zu 9 1 [11,1,25] (by decide)
  have Xiu:=zu 41 0 [33,57,9] (by decide)
  have Xiv:=zu 19 0 [18,17,23] (by decide)
  have Xiw:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xix:=zl 52 1 [53,54,60,36,20] (by decide)
  have XiA:=zl 34 1 [35,32,38,50,2] (by decide)
  have XiB:=zl 59 1 [57,63,51,43,27] (by decide)
  have XiC:=zl 11 0 [10,9,15,3,43] (by decide)
  have XiD:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XiE:=zl 20 0 [21,22,16,4,52] (by decide)
  have XiG:=zu 54 1 [55,62,38] (by decide)
  have XiH:=zu 3 1 [11,19,35] (by decide)
  have XiI:=zl 37 1 [36,39,45,53,5] (by decide)
  have XiJ:=zl 61 0 [60,63,53,45,29] (by decide)
  have XiK:=zl 14 0 [15,12,6,30,46] (by decide)
  have XiM:=zl 24 0 [25,26,16,8,56] (by decide)
  have XiN:=zs 51 (by decide)
  have XiP:=zu 39 0 [35,47,7] (by decide)
  have XiQ:=zl 62 1 [63,60,58,46,30] (by decide)
  have XiR:=zl 17 1 [16,19,21,25,49] (by decide)
  have XiS:=zu 25 1 [29,17,9] (by decide)
  have XiT:=zl 51 1 [50,49,55,59,19] (by decide)
  have XiU:=zu 57 1 [56,61,25] (by decide)
  have XiX:=zu 19 0 [18,23,51] (by decide)
  have XiY:=zu 47 1 [43,39,15] (by decide)
  have XiZ:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xja:=zu 53 1 [52,55,61] (by decide)
  have Xjd:=zu 35 1 [33,51,3] (by decide)
  have Xje:=zu 60 0 [61,44,28] (by decide)
  have Xjf:=zl 11 0 [9,15,3,27,43] (by decide)
  have Xjg:=zu 43 0 [42,41,59] (by decide)
  have Xjh:=zu 23 0 [19,31,55] (by decide)
  have Xjj:=zc 0 (by decide)
  have Xjk:=zs 55 (by decide)
  have Xjm:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xjn:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xjo:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xjq:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xjr:=zu 51 0 [59,35,19] (by decide)
  have Xjs:=zs 57 (by decide)
  have Xju:=zu 39 1 [38,37,55] (by decide)
  have Xjw:=zl 25 1 [24,27,17,9,57] (by decide)
  have Xjy:=zu 57 1 [61,49,25] (by decide)
  have XjB:=zu 19 0 [17,23,51] (by decide)
  have XjC:=zl 47 1 [46,45,39,63,15] (by decide)
  have XjD:=zb 48 4 (by decide)
  have XjE:=zu 27 0 [26,25,31] (by decide)
  have XjF:=zu 53 1 [55,61,37] (by decide)
  have XjI:=zl 35 1 [34,39,43,51,3] (by decide)
  have XjK:=zl 11 1 [10,15,3,27,43] (by decide)
  have XjM:=zb 27 0 (by decide)
  have XjN:=zl 23 1 [22,21,19,31,55] (by decide)
  have XjP:=zl 55 0 [54,51,63,39,23] (by decide)
  have XjQ:=zu 6 1 [4,14,38] (by decide)
  have XjR:=zl 38 1 [39,36,34,46,6] (by decide)
  have XjS:=zl 62 0 [63,60,58,46,30] (by decide)
  have XjT:=zu 15 1 [14,11,47] (by decide)
  have XjV:=zu 25 0 [24,9,57] (by decide)
  have XjW:=zu 51 1 [50,59,35] (by decide)
  have XjX:=zu 57 0 [59,61,25] (by decide)
  have XjY:=zu 9 0 [11,13,25] (by decide)
  have XjZ:=zu 39 1 [37,47,55] (by decide)
  have Xka:=zl 18 1 [19,16,22,2,50] (by decide)
  have Xkc:=zu 26 0 [27,30,18] (by decide)
  have Xke:=zs 58 (by decide)
  have Xkh:=zu 19 0 [23,27,51] (by decide)
  have Xkj:=zb 53 5 (by decide)
  have Xkk:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xkl:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xkm:=zc 11 (by decide)
  have Xkr:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xkt:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xku:=zu 39 0 [37,47,55] (by decide)
  have Xkv:=zu 55 0 [51,39,23] (by decide)
  have Xkx:=zb 3 5 (by decide)
  have XkA:=zp true [11,22] [32] 0 1 (by decide)
  have XkB:=zl 5 1 [4,7,1,21,37] (by decide)
  have XkC:=zs 32 (by decide)
  have XkD:=zb 23 5 (by decide)
  have XkE:=zl 18 0 [19,16,22,26,50] (by decide)
  have XkF:=zl 37 0 [36,39,33,45,5] (by decide)
  have XkG:=zu 53 0 [52,55,37] (by decide)
  have XkH:=zp true [11,62] [16] 1 0 (by decide)
  have XkJ:=zu 7 0 [3,23,39] (by decide)
  have XkK:=zl 61 0 [63,57,53,45,29] (by decide)
  have XkL:=zl 12 1 [13,14,8,4,28] (by decide)
  have XkM:=zl 53 1 [52,55,49,37,21] (by decide)
  have XkN:=zp true [14,37] [32] 0 1 (by decide)
  have XkO:=zl 35 0 [34,33,39,43,3] (by decide)
  have XkP:=zb 54 5 (by decide)
  have XkQ:=zl 38 1 [39,36,46,54,6] (by decide)
  have XkR:=zl 54 1 [55,52,50,62,38] (by decide)
  have XkS:=zp true [21,35] [32] 0 1 (by decide)
  have XkT:=zu 21 0 [20,23,53] (by decide)
  have XkV:=zu 26 1 [24,30,18] (by decide)
  have XkX:=zu 59 0 [57,51,27] (by decide)
  have XkZ:=zb 17 5 (by decide)
  have Xla:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xlc:=zp true [11,31] [16] 1 0 (by decide)
  have Xld:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xlf:=zu 11 1 [10,15,3] (by decide)
  have Xlh:=zb 27 2 (by decide)
  have Xli:=zu 37 1 [36,39,5] (by decide)
  have Xlj:=zu 53 0 [61,37,21] (by decide)
  have Xlk:=zp true [14,22] [16] 1 0 (by decide)
  have Xlm:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xln:=zu 61 1 [57,53,29] (by decide)
  have Xlo:=zb 51 0 (by decide)
  have Xlp:=zs 38 (by decide)
  have Xlq:=zp true [14,59] [32] 0 1 (by decide)
  have Xlr:=zu 3 0 [7,19,35] (by decide)
  have Xls:=zu 25 1 [24,17,57] (by decide)
  have Xlu:=zu 35 1 [34,39,3] (by decide)
  have Xlv:=zu 19 1 [17,23,51] (by decide)
  have Xlw:=zu 39 0 [38,37,47] (by decide)
  have Xlx:=zl 54 1 [55,50,62,38,22] (by decide)
  have Xly:=zp true [21,47] [32] 0 1 (by decide)
  have Xlz:=zu 55 1 [54,51,39] (by decide)
  have XlB:=zu 59 1 [58,57,51] (by decide)
  have XlC:=zb 18 4 (by decide)
  have XlD:=zu 17 1 [19,25,1] (by decide)
  have XlG:=zp true [11,37] [16] 1 0 (by decide)
  have XlH:=zl 6 1 [7,4,2,14,22] (by decide)
  have XlI:=zl 45 1 [47,41,37,61,13] (by decide)
  have XlK:=zu 37 1 [39,33,53] (by decide)
  have XlL:=zu 53 1 [52,55,37] (by decide)
  have XlM:=zp true [14,26] [32] 0 1 (by decide)
  have XlN:=zu 14 1 [15,12,30] (by decide)
  have XlO:=zb 51 4 (by decide)
  have XlP:=zu 19 0 [17,3,51] (by decide)
  have XlQ:=zl 38 0 [39,36,34,46,6] (by decide)
  have XlR:=zl 54 0 [55,52,50,38,22] (by decide)
  have XlS:=zp true [14,62] [32] 0 1 (by decide)
  have XlT:=zu 3 1 [2,19,35] (by decide)
  have XlU:=zl 58 0 [59,56,62,50,26] (by decide)
  have XlV:=zl 9 1 [8,11,1,25,41] (by decide)
  have XlX:=zb 0 0 (by decide)
  have XlY:=zu 51 1 [55,35,19] (by decide)
  have XlZ:=zp true [14] [16,32] 0 1 (by decide)
  have Xma:=zu 39 0 [38,35,55] (by decide)
  have Xmb:=zu 55 0 [54,53,39] (by decide)
  have Xmc:=zp true [21,62] [16] 1 0 (by decide)
  have Xmd:=zu 23 0 [21,31,7] (by decide)
  have Xme:=zu 39 1 [38,47,55] (by decide)
  have Xmf:=zu 55 1 [53,51,23] (by decide)
  have Xmh:=zu 27 0 [26,25,19] (by decide)
  have Xmj:=zu 11 0 [10,3,27] (by decide)
  have Xml:=zs 37 (by decide)
  have Xmn:=zp true [11,47] [32] 0 1 (by decide)
  have Xmo:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xmp:=zb 34 4 (by decide)
  have Xmq:=zu 19 0 [18,17,3] (by decide)
  have Xmr:=zu 37 1 [33,53,5] (by decide)
  have Xms:=zp true [14,31] [32] 0 1 (by decide)
  have Xmt:=zu 25 0 [27,17,9] (by decide)
  have Xmv:=zl 57 1 [56,59,61,49,41] (by decide)
  have Xmw:=zl 29 1 [31,25,21,13,61] (by decide)
  have Xmx:=zu 35 0 [33,39,3] (by decide)
  have Xmy:=zl 51 0 [49,55,59,35,19] (by decide)
  have Xmz:=zb 53 2 (by decide)
  have XmA:=zu 19 0 [27,3,51] (by decide)
  have XmB:=zu 38 1 [39,54,6] (by decide)
  have XmC:=zp true [19,47] [32] 0 1 (by decide)
  have XmD:=zl 3 1 [2,1,7,11,19] (by decide)
  have XmG:=zl 35 1 [34,33,39,51,3] (by decide)
  have XmH:=zp true [11,19] [32] 0 1 (by decide)
  have XmI:=zs 20 (by decide)
  have XmJ:=zu 55 0 [54,39,23] (by decide)
  have XmK:=zp true [22,26] [16] 1 0 (by decide)
  have XmL:=zl 20 1 [21,16,28,4,52] (by decide)
  have XmM:=zu 39 0 [37,47,7] (by decide)
  have XmO:=zb 17 0 (by decide)
  have XmR:=zp true [11,25] [16] 1 0 (by decide)
  have XmS:=zu 23 0 [19,7,55] (by decide)
  have XmT:=zl 39 1 [38,37,35,47,55] (by decide)
  have XmU:=zl 55 1 [53,51,63,39,23] (by decide)
  have XmV:=zl 5 1 [4,7,13,21,37] (by decide)
  have XmY:=zl 18 0 [19,16,22,2,50] (by decide)
  have XmZ:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xna:=zu 53 0 [55,61,37] (by decide)
  have Xnb:=zp true [11,62] [32] 0 1 (by decide)
  have Xnd:=zl 7 0 [6,5,3,15,39] (by decide)
  have Xne:=zl 27 0 [25,31,19,11,59] (by decide)
  have Xnf:=zu 61 1 [60,57,53] (by decide)
  have Xng:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xnh:=zp true [14,38] [16] 1 0 (by decide)
  have Xni:=zu 3 0 [1,7,11] (by decide)
  have Xnj:=zu 9 0 [13,1,41] (by decide)
  have Xnk:=zl 54 1 [55,52,50,62,22] (by decide)
  have Xnl:=zp true [21,37] [32] 0 1 (by decide)
  have Xnm:=zu 21 0 [20,17,53] (by decide)
  have Xnp:=zb 18 0 (by decide)
  have Xnq:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xnr:=zp true [11,31] [32] 0 1 (by decide)
  have Xns:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xnu:=zu 11 1 [9,15,3] (by decide)
  have Xnx:=zb 27 3 (by decide)
  have Xny:=zu 37 1 [36,33,5] (by decide)
  have Xnz:=zl 53 0 [52,55,49,61,37] (by decide)
  have XnA:=zp true [14,22] [32] 0 1 (by decide)
  have XnC:=zs 8 (by decide)
  have XnD:=zu 61 1 [57,45,29] (by decide)
  have XnF:=zu 38 0 [39,54,6] (by decide)
  have XnG:=zp true [14,61] [16] 1 0 (by decide)
  have XnH:=zl 9 1 [8,11,13,1,25] (by decide)
  have XnJ:=zu 35 1 [33,39,51] (by decide)
  have XnK:=zb 58 3 (by decide)
  have XnL:=zu 39 0 [38,37,55] (by decide)
  have XnM:=zl 54 1 [52,50,62,38,22] (by decide)
  have XnN:=zp true [21,55] [16] 1 0 (by decide)
  have XnO:=zu 23 0 [21,19,31] (by decide)
  have XnP:=zb 18 5 (by decide)
  have XnQ:=zu 17 1 [19,25,49] (by decide)
  have XnS:=zp true [11,37] [32] 0 1 (by decide)
  have XnT:=zl 6 1 [7,4,2,14,38] (by decide)
  have XnU:=zl 11 1 [10,9,15,3,43] (by decide)
  have XnV:=zb 33 3 (by decide)
  have XnW:=zu 37 1 [39,33,5] (by decide)
  have XnX:=zp true [14,31] [16] 0 0 (by decide)
  have XnY:=zu 25 0 [24,17,9] (by decide)
  have Xob:=zu 14 1 [15,10,6] (by decide)
  have Xoc:=zs 35 (by decide)
  have Xod:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xoe:=zb 51 5 (by decide)
  have Xof:=zp true [19,22] [32] 0 1 (by decide)
  have Xog:=zu 25 1 [17,9,57] (by decide)
  have Xoi:=zp true [11,14] [16] 1 0 (by decide)
  have Xoj:=zl 19 1 [18,17,27,3,51] (by decide)
  have Xok:=zu 55 0 [54,53,23] (by decide)
  have Xol:=zp true [21,62] [32] 0 1 (by decide)
  have Xom:=zu 23 0 [21,31,55] (by decide)
  have Xon:=zu 55 1 [53,39,23] (by decide)
  have Xoo:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xop:=zu 11 0 [9,3,27] (by decide)
  have Xoq:=zb 23 0 (by decide)
  have Xor:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xos:=zu 37 0 [36,39,33] (by decide)
  have Xou:=zp true [11,55] [32] 0 1 (by decide)
  have Xov:=zu 57 0 [56,41,25] (by decide)
  have Xow:=zu 7 0 [6,3,23] (by decide)
  have Xox:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xoz:=zu 37 1 [45,53,5] (by decide)
  have XoA:=zp true [14,35] [16] 1 0 (by decide)
  have XoB:=zu 25 0 [27,17,57] (by decide)
  have XoC:=zl 57 1 [56,59,61,49,25] (by decide)
  have XoE:=zu 35 0 [33,51,3] (by decide)
  have XoF:=zu 19 1 [18,17,23] (by decide)
  have XoG:=zl 3 1 [2,1,7,11,35] (by decide)
  have XoI:=zb 3 0 (by decide)
  have XoK:=zp true [11,21] [16] 1 0 (by decide)
  have XoL:=zu 39 0 [37,35,47] (by decide)
  have XoM:=zp true [22,26] [32] 0 1 (by decide)
  have XoN:=zl 20 1 [22,16,28,4,52] (by decide)
  have XoO:=zu 39 0 [37,55,7] (by decide)
  have XoP:=zl 55 0 [54,53,63,39,23] (by decide)
  have XoR:=zl 58 1 [59,56,62,50,26] (by decide)
  have XoS:=zu 31 0 [30,27,23] (by decide)
  have XoU:=zb 17 2 (by decide)
  have XoV:=zs 17 (by decide)
  have XoX:=zp true [11,26] [16] 1 0 (by decide)
  have XoY:=zl 39 1 [38,37,35,47,7] (by decide)
  have XoZ:=zs 56 (by decide)
  have Xpa:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xpc:=zl 49 1 [51,53,57,33,17] (by decide)
  have Xpd:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xpe:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xpf:=zu 53 0 [55,61,21] (by decide)
  have Xpg:=zp true [14,21] [16] 1 0 (by decide)
  have Xpi:=zl 24 1 [25,26,16,8,56] (by decide)
  have Xpj:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xpk:=zu 61 1 [60,57,29] (by decide)
  have Xpm:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xpn:=zb 48 3 (by decide)
  have Xpo:=zu 19 0 [18,3,51] (by decide)
  have Xpp:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xpq:=zp true [14,47] [32] 0 1 (by decide)
  have Xps:=zu 51 1 [49,55,35] (by decide)
  have Xpt:=zb 57 1 (by decide)
  have Xpu:=zp true [21,38] [32] 0 1 (by decide)
  have Xpv:=zu 21 0 [23,17,53] (by decide)
  have Xpw:=zu 55 1 [54,53,39] (by decide)
  have Xpz:=zb 18 1 (by decide)
  have XpA:=zl 17 0 [16,19,25,1,49] (by decide)
  have XpD:=zp true [11,35] [16] 1 0 (by decide)
  have XpE:=zl 39 1 [37,35,47,55,7] (by decide)
  have XpG:=zu 11 1 [9,15,43] (by decide)
  have XpI:=zu 37 1 [36,53,5] (by decide)
  have XpJ:=zp true [14,25] [16] 1 0 (by decide)
  have XpL:=zu 25 0 [24,27,17] (by decide)
  have XpM:=zl 28 0 [30,24,20,12,60] (by decide)
  have XpN:=zu 47 1 [45,39,15] (by decide)
  have XpO:=zu 61 1 [53,45,29] (by decide)
  have XpP:=zu 14 1 [15,12,10] (by decide)
  have XpQ:=zb 51 2 (by decide)
  have XpR:=zu 38 0 [36,54,6] (by decide)
  have XpS:=zp true [14,61] [32] 0 1 (by decide)
  have XpT:=zl 3 0 [2,1,11,19,35] (by decide)
  have XpU:=zl 9 1 [8,11,13,1,41] (by decide)
  have XpV:=zu 35 1 [33,39,3] (by decide)
  have XpW:=zu 19 1 [23,3,51] (by decide)
  have XpX:=zu 39 0 [38,37,7] (by decide)
  have XpY:=zp true [21,55] [32] 0 1 (by decide)
  have XpZ:=zu 23 0 [21,19,7] (by decide)
  have Xqa:=zu 55 1 [54,39,23] (by decide)
  have Xqb:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xqc:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xqd:=zb 20 0 (by decide)
  have Xqe:=zl 17 1 [16,19,21,25,1] (by decide)
  have Xqg:=zp true [11,38] [16] 1 0 (by decide)
  have Xqh:=zl 60 1 [61,62,56,52,28] (by decide)
  have Xqi:=zu 33 1 [35,37,1] (by decide)
  have Xqj:=zb 33 4 (by decide)
  have Xqk:=zu 37 1 [39,53,5] (by decide)
  have Xql:=zp true [14,31] [16] 1 0 (by decide)
  have Xqn:=zu 25 0 [24,17,57] (by decide)
  have Xqo:=zu 14 1 [15,10,30] (by decide)
  have Xqp:=zu 35 0 [34,33,3] (by decide)
  have Xqq:=zl 51 0 [50,49,59,35,19] (by decide)
  have Xqr:=zu 38 1 [39,36,54] (by decide)
  have Xqs:=zp true [19,31] [32] 0 1 (by decide)
  have Xqt:=zu 3 1 [1,11,35] (by decide)
  have Xqu:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xqx:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xqy:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xqz:=zp true [11,14] [32] 0 1 (by decide)
  have XqA:=zu 39 0 [38,47,55] (by decide)
  have XqB:=zu 55 0 [54,51,39] (by decide)
  have XqC:=zp true [22,25] [16] 1 0 (by decide)
  have XqD:=zu 23 0 [21,7,55] (by decide)
  have XqE:=zu 55 1 [51,39,23] (by decide)
  have XqF:=zl 5 1 [4,7,1,13,21] (by decide)
  have XqI:=zb 23 1 (by decide)
  have XqJ:=zu 37 0 [36,33,53] (by decide)
  have XqK:=zp true [11,59] [32] 0 1 (by decide)
  have XqM:=zu 24 1 [25,26,8] (by decide)
  have XqO:=zu 7 0 [6,3,39] (by decide)
  have XqP:=zl 53 1 [52,55,49,61,37] (by decide)
  have XqQ:=zp true [14,35] [32] 0 1 (by decide)
  have XqR:=zu 25 0 [27,9,57] (by decide)
  have XqU:=zl 14 1 [15,12,6,30,46] (by decide)
  have XqV:=zu 35 0 [39,51,3] (by decide)
  have XqW:=zb 54 0 (by decide)
  have XqX:=zu 19 1 [18,17,3] (by decide)
  have XqY:=zp true [21,25] [16] 1 0 (by decide)
  have XqZ:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xrb:=zb 3 1 (by decide)
  have Xrd:=zp true [11,21] [32] 0 1 (by decide)
  have Xre:=zu 39 0 [37,35,55] (by decide)
  have Xrf:=zu 55 0 [53,51,23] (by decide)
  have Xrg:=zp true [22,31] [16] 0 0 (by decide)
  have Xrh:=zu 21 0 [20,23,17] (by decide)
  have Xrj:=zb 17 4 (by decide)
  have Xrk:=zu 17 0 [19,21,25] (by decide)
  have Xrm:=zp true [11,26] [32] 0 1 (by decide)
  have Xrn:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xro:=zl 39 1 [38,37,35,55,7] (by decide)
  have Xrp:=zl 5 1 [7,1,13,21,37] (by decide)
  have Xrq:=zu 11 1 [10,9,15] (by decide)
  have Xrs:=zs 50 (by decide)
  have Xrt:=zu 37 1 [36,39,33] (by decide)
  have Xru:=zu 53 0 [55,37,21] (by decide)
  have Xrv:=zp true [14,21] [32] 0 1 (by decide)
  have Xrx:=zu 61 1 [60,53,29] (by decide)
  have Xry:=zl 34 0 [35,32,38,50,2] (by decide)
  have Xrz:=zl 53 1 [55,49,61,37,21] (by decide)
  have XrA:=zp true [14,55] [32] 0 1 (by decide)
  have XrB:=zu 25 1 [24,17,9] (by decide)
  have XrC:=zu 9 1 [8,11,25] (by decide)
  have XrD:=zu 51 1 [49,55,19] (by decide)
  have XrE:=zb 57 3 (by decide)
  have XrF:=zu 19 1 [17,23,3] (by decide)
  have XrG:=zu 39 0 [38,37,35] (by decide)
  have XrH:=zl 54 1 [55,52,62,38,22] (by decide)
  have XrI:=zp true [21,47] [16] 1 0 (by decide)
  have XrJ:=zl 21 0 [23,17,29,5,53] (by decide)
  have XrK:=zu 39 1 [38,37,35] (by decide)
  have XrL:=zu 55 1 [54,53,23] (by decide)
  have XrO:=zb 18 2 (by decide)
  have XrP:=zl 17 0 [16,21,25,1,49] (by decide)
  have XrS:=zp true [11,35] [32] 0 1 (by decide)
  have XrV:=zu 11 1 [15,3,43] (by decide)
  have XrW:=zu 33 0 [35,37,41] (by decide)
  have XrY:=zb 33 0 (by decide)
  have XrZ:=zu 37 1 [39,33,45] (by decide)
  have Xsa:=zp true [14,26] [16] 1 0 (by decide)
  have Xsc:=zu 25 0 [24,27,9] (by decide)
  have Xsd:=zu 14 1 [15,12,6] (by decide)
  have Xsf:=zb 51 3 (by decide)
  have Xsg:=zl 54 0 [55,52,50,62,22] (by decide)
  have Xsh:=zp true [14,62] [16] 1 0 (by decide)
  have Xsi:=zl 19 1 [18,17,23,27,3] (by decide)
  have Xsj:=zp true [21,61] [32] 0 1 (by decide)
  have Xsk:=zu 23 0 [21,19,55] (by decide)
  have Xsl:=zu 39 1 [38,35,55] (by decide)
  have Xsn:=zl 36 1 [37,38,32,52,4] (by decide)
  have Xsp:=zp true [11,47] [16] 1 0 (by decide)
  have Xsq:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xsr:=zb 33 5 (by decide)
  have Xss:=zu 37 1 [33,45,5] (by decide)
  have Xst:=zp true [14,31] [32] 0 0 (by decide)
  have Xsv:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xsw:=zu 35 0 [33,39,51] (by decide)
  have Xsx:=zl 51 0 [50,55,59,35,19] (by decide)
  have Xsy:=zb 53 1 (by decide)
  have Xsz:=zu 19 0 [23,3,51] (by decide)
  have XsA:=zp true [19,35] [32] 0 1 (by decide)
  have XsB:=zl 25 1 [24,27,29,17,57] (by decide)
  have XsC:=zs 10 (by decide)
  have XsF:=zl 35 1 [34,33,39,43,3] (by decide)
  have XsG:=zp true [11,19] [16] 1 0 (by decide)
  have XsH:=zu 55 0 [54,51,23] (by decide)
  have XsI:=zp true [22,25] [32] 0 1 (by decide)
  have XsJ:=zl 55 1 [54,53,51,63,39] (by decide)
  have XsK:=zl 5 1 [4,7,1,13,37] (by decide)
  have XsM:=zb 23 2 (by decide)
  have XsN:=zl 18 0 [19,16,22,26,2] (by decide)
  have XsO:=zu 37 0 [39,33,53] (by decide)
  have XsP:=zp true [11,61] [32] 0 1 (by decide)
  have XsR:=zu 7 0 [6,23,39] (by decide)
  have XsS:=zl 61 0 [60,57,53,45,29] (by decide)
  have XsT:=zl 33 1 [32,37,41,49,1] (by decide)
  have XsU:=zu 19 0 [18,23,3] (by decide)
  have XsV:=zl 53 1 [52,55,49,61,21] (by decide)
  have XsW:=zp true [14,37] [16] 1 0 (by decide)
  have XsX:=zl 2 1 [3,6,10,18,34] (by decide)
  have XsY:=zl 57 1 [56,59,49,41,25] (by decide)
  have Xta:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xtb:=zc 3 (by decide)
  have Xtc:=zu 19 1 [18,17,51] (by decide)
  have Xtd:=zp true [21,25] [32] 0 1 (by decide)
  have Xte:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xtf:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xtg:=zb 3 4 (by decide)
  have Xti:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xtj:=zs 52 (by decide)
  have Xtk:=zp true [11,22] [16] 1 0 (by decide)
  have Xtl:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xtm:=zu 39 0 [37,35,7] (by decide)
  have Xtn:=zu 55 0 [53,39,23] (by decide)
  have Xto:=zp true [22,31] [16] 1 0 (by decide)
  have Xtp:=zp true [21,22,37] [] 0 0 (by decide)
  have Xtq:=zp true [21,22,47] [] 0 0 (by decide)
  have Xtr:=zp true [22,61,62] [] 0 0 (by decide)
  have Xts:=zp false [9,23,27] [] 0 0 (by decide)
  have Xtt:=zp true [11,31,61] [] 0 0 (by decide)
  have Xtu:=zp true [21,26,62] [] 0 0 (by decide)
  have Xtv:=zp true [26,31,61] [] 0 0 (by decide)
  have Xtw:=zb 61 4 (by decide)
  have Xtx:=zp false [15,27,30] [] 0 0 (by decide)
  have Xty:=zp true [14,21,59] [] 0 0 (by decide)
  have Xtz:=zp true [21,55,62] [] 0 0 (by decide)
  have XtA:=zp true [31,59,61] [] 0 0 (by decide)
  have XtB:=zp true [11,19,22] [] 0 0 (by decide)
  have XtC:=zp true [14,26,47] [] 0 0 (by decide)
  have XtD:=zp true [22,26,61] [] 0 0 (by decide)
  have XtE:=zp true [11,22,55] [] 0 0 (by decide)
  have XtF:=zp false [23,29,63] [] 0 0 (by decide)
  have XtG:=zl 31 0 [30,29,27,23,63] (by decide)
  have XtH:=zp true [19,22,25] [] 0 0 (by decide)
  have XtI:=zp true [21,22,62] [] 0 0 (by decide)
  have XtJ:=zp true [25,26,62] [] 0 0 (by decide)
  have XtK:=zp false [9,27,29] [] 0 0 (by decide)
  have XtL:=zp true [14,19,22] [] 0 0 (by decide)
  have XtM:=zp true [21,35,61] [] 0 0 (by decide)
  have XtN:=zp true [26,38,61] [] 0 0 (by decide)
  have XtO:=zb 62 1 (by decide)
  have XtP:=zp false [15,29,63] [] 0 0 (by decide)
  have XtQ:=zp true [14,22,26] [] 0 0 (by decide)
  have XtR:=zp true [22,25,26] [] 0 0 (by decide)
  have XtS:=zp true [35,47,61] [] 0 0 (by decide)
  have XtT:=zp true [11,21,26] [] 0 0 (by decide)
  have XtU:=zp true [14,31,61] [] 0 0 (by decide)
  have XtV:=zb 11 1 (by decide)
  have XtW:=zp true [22,31,61] [] 0 0 (by decide)
  have XtX:=zp true [11,25,31] [] 0 0 (by decide)
  have XtY:=zp false [24,29,30] [] 0 0 (by decide)
  have XtZ:=zp true [25,47,59] [] 0 0 (by decide)
  have Xua:=zp false [9,57,63] [] 0 0 (by decide)
  have Xub:=zp true [14,21,22] [] 0 0 (by decide)
  have Xuc:=zp true [21,38,61] [] 0 0 (by decide)
  have Xud:=zp true [26,59,61] [] 0 0 (by decide)
  have Xue:=zp false [15,57,63] [] 0 0 (by decide)
  have Xuf:=zp true [14,22,59] [] 0 0 (by decide)
  have Xug:=zp true [22,25,55] [] 0 0 (by decide)
  have Xuh:=zp true [35,59,61] [] 0 0 (by decide)
  have Xui:=zp true [11,21,55] [] 0 0 (by decide)
  have Xuj:=zp false [18,27,63] [] 0 0 (by decide)
  have Xuk:=zp true [14,38,61] [] 0 0 (by decide)
  have Xul:=zb 13 0 (by decide)
  have Xum:=zp true [22,47,55] [] 0 0 (by decide)
  have Xun:=zp false [3,23,63] [] 0 0 (by decide)
  have Xuo:=zp true [11,25,62] [] 0 0 (by decide)
  have Xup:=zp false [27,29,63] [] 0 0 (by decide)
  have Xuq:=zp true [19,35,47] [] 0 0 (by decide)
  have Xur:=zp true [21,26,47] [] 0 0 (by decide)
  have Xus:=zp true [25,59,62] [] 0 0 (by decide)
  have Xut:=zp false [15,23,29] [] 0 0 (by decide)
  have Xuu:=zp true [14,21,35] [] 0 0 (by decide)
  have Xuv:=zp true [31,35,62] [] 0 0 (by decide)
  have Xuw:=zp true [11,14,26] [] 0 0 (by decide)
  have Xux:=zp false [17,18,63] [] 0 0 (by decide)
  have Xuy:=zp true [14,25,47] [] 0 0 (by decide)
  have Xuz:=zp true [22,26,31] [] 0 0 (by decide)
  have XuA:=zp true [47,55,59] [] 0 0 (by decide)
  have XuB:=zp true [11,22,25] [] 0 0 (by decide)
  have XuC:=zp false [23,27,30] [] 0 0 (by decide)
  have XuD:=zl 30 1 [31,26,22,14,62] (by decide)
  have XuE:=zp true [14,59,61] [] 0 0 (by decide)
  have XuF:=zb 13 4 (by decide)
  have XuG:=zp true [22,55,59] [] 0 0 (by decide)
  have XuH:=zp false [9,15,27] [] 0 0 (by decide)
  have XuI:=zp true [11,26,61] [] 0 0 (by decide)
  have XuJ:=zp true [21,22,26] [] 0 0 (by decide)
  have XuK:=zp true [21,22,55] [] 0 0 (by decide)
  have XuL:=zp true [25,26,47] [] 0 0 (by decide)
  have XuM:=zc 9 (by decide)
  have XuN:=zp false [9,23,29] [] 0 0 (by decide)
  have XuO:=zp true [11,31,62] [] 0 0 (by decide)
  have XuP:=zp true [21,35,47] [] 0 0 (by decide)
  have XuQ:=zb 28 0 (by decide)
  have XuR:=zp true [26,31,62] [] 0 0 (by decide)
  have XuS:=zp false [15,27,51] [] 0 0 (by decide)
  have XuT:=zp true [14,21,61] [] 0 0 (by decide)
  have XuU:=zp true [21,59,61] [] 0 0 (by decide)
  have XuV:=zp true [35,38,55] [] 0 0 (by decide)
  have XuW:=zp true [11,19,47] [] 0 0 (by decide)
  have XuX:=zp false [17,27,63] [] 0 0 (by decide)
  have XuY:=zp true [14,26,59] [] 0 0 (by decide)
  have XuZ:=zp true [22,26,62] [] 0 0 (by decide)
  have Xva:=zp true [11,22,61] [] 0 0 (by decide)
  have Xvb:=zp false [23,30,63] [] 0 0 (by decide)
  have Xvc:=zp true [19,22,26] [] 0 0 (by decide)
  have Xvd:=zp true [21,25,26] [] 0 0 (by decide)
  have Xve:=zp true [25,31,59] [] 0 0 (by decide)
  have Xvf:=zp false [9,27,57] [] 0 0 (by decide)
  have Xvg:=zp true [21,35,62] [] 0 0 (by decide)
  have Xvh:=zp true [26,47,59] [] 0 0 (by decide)
  have Xvi:=zp false [15,30,63] [] 0 0 (by decide)
  have Xvj:=zp true [14,22,35] [] 0 0 (by decide)
  have Xvk:=zp true [22,25,31] [] 0 0 (by decide)
  have Xvl:=zp true [35,47,62] [] 0 0 (by decide)
  have Xvm:=zp true [11,21,35] [] 0 0 (by decide)
  have Xvn:=zp false [18,23,51] [] 0 0 (by decide)
  have Xvo:=zp true [14,31,62] [] 0 0 (by decide)
  have Xvp:=zp true [22,35,47] [] 0 0 (by decide)
  have Xvq:=zp false [30,63] [46] 0 1 (by decide)
  have Xvr:=zp true [11,25,47] [] 0 0 (by decide)
  have Xvs:=zp false [24,29,63] [] 0 0 (by decide)
  have Xvt:=zp true [21,25,62] [] 0 0 (by decide)
  have Xvu:=zp true [25,47,62] [] 0 0 (by decide)
  have Xvv:=zp false [15,17,63] [] 0 0 (by decide)
  have Xvw:=zp true [14,21,25] [] 0 0 (by decide)
  have Xvx:=zp true [21,38,62] [] 0 0 (by decide)
  have Xvy:=zp true [26,59,62] [] 0 0 (by decide)
  have Xvz:=zp true [11,14,21] [] 0 0 (by decide)
  have XvA:=zp false [17,18,23] [] 0 0 (by decide)
  have XvB:=zp true [14,22,61] [] 0 0 (by decide)
  have XvC:=zp true [22,25,59] [] 0 0 (by decide)
  have XvD:=zp true [38,47,59] [] 0 0 (by decide)
  have XvE:=zp true [11,21,59] [] 0 0 (by decide)
  have XvF:=zp false [18,29,63] [] 0 0 (by decide)
  have XvG:=zp true [14,47,59] [] 0 0 (by decide)
  have XvH:=zb 13 1 (by decide)
  have XvI:=zp true [22,47,59] [] 0 0 (by decide)
  have XvJ:=zp false [3,27,63] [] 0 0 (by decide)
  have XvK:=zp true [11,26,31] [] 0 0 (by decide)
  have XvL:=zp false [27,30,63] [] 0 0 (by decide)
  have XvM:=zl 31 1 [30,29,27,23,15] (by decide)
  have XvN:=zp true [21,26,55] [] 0 0 (by decide)
  have XvO:=zp true [26,31,38] [] 0 0 (by decide)
  have XvP:=zp false [15,23,51] [] 0 0 (by decide)
  have XvQ:=zp true [14,21,38] [] 0 0 (by decide)
  have XvR:=zp true [21,47,62] [] 0 0 (by decide)
  have XvS:=zp true [31,38,61] [] 0 0 (by decide)
  have XvT:=zp true [11,14,47] [] 0 0 (by decide)
  have XvU:=zp false [17,23,27] [] 0 0 (by decide)
  have XvV:=zp true [14,25,59] [] 0 0 (by decide)
  have XvW:=zp true [22,26,47] [] 0 0 (by decide)
  have XvX:=zp true [47,55,61] [] 0 0 (by decide)
  have XvY:=zp true [11,22,26] [] 0 0 (by decide)
  have XvZ:=zp false [23,27,51] [] 0 0 (by decide)
  have Xwa:=zp true [19,21,22] [] 0 0 (by decide)
  have Xwb:=zb 13 5 (by decide)
  have Xwc:=zp true [22,55,61] [] 0 0 (by decide)
  have Xwd:=zp false [9,15,29] [] 0 0 (by decide)
  have Xwe:=zp true [11,31,35] [] 0 0 (by decide)
  have Xwf:=zp true [21,22,31] [] 0 0 (by decide)
  have Xwg:=zp true [21,22,59] [] 0 0 (by decide)
  have Xwh:=zp true [25,26,59] [] 0 0 (by decide)
  have Xwi:=zb 55 4 (by decide)
  have Xwj:=zp false [9,24,29] [] 0 0 (by decide)
  have Xwk:=zp true [11,35,47] [] 0 0 (by decide)
  have Xwl:=zp true [21,35,55] [] 0 0 (by decide)
  have Xwm:=zp true [26,35,47] [] 0 0 (by decide)
  have Xwn:=zp false [15,27,63] [] 0 0 (by decide)
  have Xwo:=zp true [14,21,62] [] 0 0 (by decide)
  have Xwp:=zp true [21,59,62] [] 0 0 (by decide)
  have Xwq:=zp true [35,38,61] [] 0 0 (by decide)
  have Xwr:=zp true [11,21,22] [] 0 0 (by decide)
  have Xws:=zp false [17,30,63] [] 0 0 (by decide)
  have Xwt:=zp true [22,31,47] [] 0 0 (by decide)
  have Xwu:=zp false [23,29] [40] 1 0 (by decide)
  have Xwv:=zp true [11,22,62] [] 0 0 (by decide)
  have Xww:=zp false [23,51,63] [] 0 0 (by decide)
  have Xwx:=zp true [19,22,47] [] 0 0 (by decide)
  have Xwy:=zp true [21,25,31] [] 0 0 (by decide)
  have Xwz:=zp true [25,31,61] [] 0 0 (by decide)
  have XwA:=zp false [9,29,57] [] 0 0 (by decide)
  have XwB:=zp true [14,19,26] [] 0 0 (by decide)
  have XwC:=zp true [21,38,47] [] 0 0 (by decide)
  have XwD:=zp true [26,47,61] [] 0 0 (by decide)
  have XwE:=zp false [15,33,63] [] 0 0 (by decide)
  have XwF:=zp true [14,22,47] [] 0 0 (by decide)
  have XwG:=zp true [22,25,35] [] 0 0 (by decide)
  have XwH:=zp true [35,55,59] [] 0 0 (by decide)
  have XwI:=zp true [11,21,38] [] 0 0 (by decide)
  have XwJ:=zp false [18,23,63] [] 0 0 (by decide)
  have XwK:=zp true [14,35,47] [] 0 0 (by decide)
  have XwL:=zp true [22,38,55] [] 0 0 (by decide)
  have XwM:=zc 10 (by decide)
  have XwN:=zp false [3,9,63] [] 0 0 (by decide)
  have XwO:=zp true [11,25,59] [] 0 0 (by decide)
  have XwP:=zp false [24,30,63] [] 0 0 (by decide)
  have XwQ:=zp true [19,26,47] [] 0 0 (by decide)
  have XwR:=zp true [21,26,35] [] 0 0 (by decide)
  have XwS:=zp true [25,55,59] [] 0 0 (by decide)
  have XwT:=zb 59 4 (by decide)
  have XwU:=zp true [14,21,26] [] 0 0 (by decide)
  have XwV:=zp true [21,47,55] [] 0 0 (by decide)
  have XwW:=zp true [11,14,22] [] 0 0 (by decide)
  have XwX:=zp true [14,22,62] [] 0 0 (by decide)
  have XwY:=zp true [22,25,61] [] 0 0 (by decide)
  have XwZ:=zb 41 5 (by decide)
  have Xxa:=zp true [38,55,61] [] 0 0 (by decide)
  have Xxb:=zp true [11,21,61] [] 0 0 (by decide)
  have Xxc:=zp false [18,30,63] [] 0 0 (by decide)
  have Xxd:=zp true [14,47,61] [] 0 0 (by decide)
  have Xxe:=zp true [22,47,61] [] 0 0 (by decide)
  have Xxf:=zp false [6,23,63] [] 0 0 (by decide)
  have Xxg:=zp true [11,26,47] [] 0 0 (by decide)
  have Xxh:=zp false [29,30,63] [] 0 0 (by decide)
  have Xxi:=zp true [19,47,62] [] 0 0 (by decide)
  have Xxj:=zp true [21,26,59] [] 0 0 (by decide)
  have Xxk:=zp true [26,31,47] [] 0 0 (by decide)
  have Xxl:=zp false [15,23,63] [] 0 0 (by decide)
  have Xxm:=zp true [14,21,47] [] 0 0 (by decide)
  have Xxn:=zp true [21,55,59] [] 0 0 (by decide)
  have Xxo:=zp true [31,47,61] [] 0 0 (by decide)
  have Xxp:=zp true [11,14,59] [] 0 0 (by decide)
  have Xxq:=zp false [17,23,51] [] 0 0 (by decide)
  have Xxr:=zp true [14,25,61] [] 0 0 (by decide)
  have Xxs:=zp true [22,26,55] [] 0 0 (by decide)
  have Xxt:=zp true [11,22,31] [] 0 0 (by decide)
  have Xxu:=zp false [23,27,63] [] 0 0 (by decide)
  have Xxv:=zp true [19,21,25] [] 0 0 (by decide)
  have Xxw:=zb 14 0 (by decide)
  have Xxx:=zp true [22,55,62] [] 0 0 (by decide)
  have Xxy:=zp false [9,15,63] [] 0 0 (by decide)
  have Xxz:=zp true [11,31,47] [] 0 0 (by decide)
  have XxA:=zp true [21,22,35] [] 0 0 (by decide)
  have XxB:=zp true [21,22,61] [] 0 0 (by decide)
  have XxC:=zp true [25,26,61] [] 0 0 (by decide)
  have XxD:=zp false [9,24,57] [] 0 0 (by decide)
  have XxE:=zp true [11,47,61] [] 0 0 (by decide)
  have XxF:=zp true [21,35,59] [] 0 0 (by decide)
  have XxG:=zp true [26,35,61] [] 0 0 (by decide)
  have XxH:=zc 6 (by decide)
  have XxI:=zp false [15,29,30] [] 0 0 (by decide)
  have XxJ:=zp true [14,22,25] [] 0 0 (by decide)
  have XxK:=zp true [21,61,62] [] 0 0 (by decide)
  have XxL:=zp true [35,47,59] [] 0 0 (by decide)
  have XxM:=zp true [11,21,25] [] 0 0 (by decide)
  have XxN:=zp true [14,26,62] [] 0 0 (by decide)
  have XxO:=zp true [22,31,59] [] 0 0 (by decide)
  have XxP:=zp false [23,57] [40] 1 0 (by decide)
  have XxQ:=zp true [11,25,26] [] 0 0 (by decide)
  have XxR:=zp false [24,27,30] [] 0 0 (by decide)
  have XxS:=zp true [19,22,62] [] 0 0 (by decide)
  have XxT:=zp true [21,25,47] [] 0 0 (by decide)
  have XxU:=zp true [25,47,55] [] 0 0 (by decide)
  have XxV:=zp false [9,29,63] [] 0 0 (by decide)
  have XxW:=zp true [21,38,59] [] 0 0 (by decide)
  have XxX:=zb 31 1 (by decide)
  have XxY:=zp true [26,47,62] [] 0 0 (by decide)
  have XxZ:=zp false [15,51,63] [] 0 0 (by decide)
  have Xya:=zp true [14,22,55] [] 0 0 (by decide)
  have Xyb:=zp true [22,25,47] [] 0 0 (by decide)
  have Xyc:=zp true [35,55,61] [] 0 0 (by decide)
  have Xyd:=zp true [11,21,47] [] 0 0 (by decide)
  have Xye:=zp true [14,35,61] [] 0 0 (by decide)
  have Xyf:=zp true [22,38,61] [] 0 0 (by decide)
  have Xyg:=zb 47 5 (by decide)
  have Xyh:=zp false [3,17,63] [] 0 0 (by decide)
  have Xyi:=zp true [11,25,61] [] 0 0 (by decide)
  have Xyj:=zp false [27,29,30] [] 0 0 (by decide)
  have Xyk:=zp true [19,26,62] [] 0 0 (by decide)
  have Xyl:=zp true [21,26,38] [] 0 0 (by decide)
  have Xym:=zp true [25,55,61] [] 0 0 (by decide)
  have Xyn:=zp false [15,20,63] [] 0 0 (by decide)
  have Xyo:=zp true [14,21,31] [] 0 0 (by decide)
  have Xyp:=zp true [21,47,59] [] 0 0 (by decide)
  have Xyq:=zp true [31,35,61] [] 0 0 (by decide)
  have Xyr:=zp true [11,14,25] [] 0 0 (by decide)
  have Xys:=zp false [17,18,51] [] 0 0 (by decide)
  have Xyt:=zp true [14,25,26] [] 0 0 (by decide)
  have Xyu:=zp true [22,25,62] [] 0 0 (by decide)
  have Xyv:=zp true [38,59,61] [] 0 0 (by decide)
  have Xyw:=zp true [11,21,62] [] 0 0 (by decide)
  have Xyx:=zp false [23,27,29] [] 0 0 (by decide)
  have Xyy:=zp true [14,55,61] [] 0 0 (by decide)
  have Xyz:=zb 13 3 (by decide)
  have XyA:=zp true [22,47,62] [] 0 0 (by decide)
  have XyB:=zp false [6,29,63] [] 0 0 (by decide)
  have XyC:=zp true [11,26,59] [] 0 0 (by decide)
  have XyD:=zp false [29,57,63] [] 0 0 (by decide)
  have XyE:=zp true [21,22,25] [] 0 0 (by decide)
  have XyF:=zp true [21,26,61] [] 0 0 (by decide)
  have XyG:=zp true [26,31,59] [] 0 0 (by decide)
  have XyH:=zc 7 (by decide)
  have XyI:=zp false [15,24,63] [] 0 0 (by decide)
  have XyJ:=zp true [14,21,55] [] 0 0 (by decide)
  have XyK:=zp true [21,55,61] [] 0 0 (by decide)
  have XyL:=zp true [31,55,62] [] 0 0 (by decide)
  have XyM:=zp true [11,14,61] [] 0 0 (by decide)
  have XyN:=zp false [17,23,63] [] 0 0 (by decide)
  have XyO:=zp true [14,26,31] [] 0 0 (by decide)
  have XyP:=zp true [22,26,59] [] 0 0 (by decide)
  have XyQ:=zp true [55,59,61] [] 0 0 (by decide)
  have XyR:=zp true [11,22,47] [] 0 0 (by decide)
  have XyS:=zp false [23,29,57] [] 0 0 (by decide)
  have XyT:=zp true [22,59,62] [] 0 0 (by decide)
  have XyU:=zp false [9,17,27] [] 0 0 (by decide)
  have XyV:=zp true [11,31,59] [] 0 0 (by decide)
  have XyW:=zp true [21,22,38] [] 0 0 (by decide)
  have XyZ:=zs 1 (by decide)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u46 := (R u45 (R u42 (R u14 (zu 45 0 [44,41,13] (by decide)) 14) 42) 45)
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u13 := (R u45 (R u29 (R u14 (zu 12 0 [13,28,44] (by decide)) 14) 29) 45)
  have u41 := (R u45 (R u43 (R u42 (zu 40 0 [41,42,44] (by decide)) 42) 43) 45)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xbq:=bk107.1.1.1.1.2.2
  have Xbr:=bk107.2.1.1.1.1
  have Xbt:=bk113.1.1.2.1.2.2
  have Xbu:=bk65.2.1.1.1.2.2
  have Xbw:=bk109.2.2.2.1.2.1
  have Xby:=bk43.2.1.1.2.2.2
  have XbB:=bk113.2.1.2.2.1
  have XbH:=bk109.2.1.1.2.2.2
  have XbO:=bk107.2.2.1.2.1.1
  have XbQ:=bk113.2.2.1.2.1
  have XbR:=bk43.2.2.2.2.1.2
  have XbS:=bk43.1.1.2.2.1.2
  have XbU:=bk107.1.1.1.2.2.2
  have XbV:=bk107.1.2.1.2.2.2
  have XbX:=bk49.1.2.2.2.1
  have Xce:=bk107.2.1.2.2.2.2
  have Xcg:=bk113.2.1.1.1.2.2
  have Xcl:=bk109.1.2.1.1.2
  have Xcv:=bk43.2.2.2.2.2.1
  have Xcw:=bk65.1.2.1.1.2.2
  have XcC:=bk113.1.2.1.2.2.2
  have XcI:=bk107.2.2.1.1.1
  have XcL:=bk113.2.2.2.2.1.2
  have XcQ:=bk109.2.2.1.1.2
  have XcU:=bk43.1.1.1.1.2.2
  have XcV:=bk43.1.2.2.2.1.1
  have Xdb:=bk107.2.2.2.1.2.1
  have Xdc:=bk65.2.1.2.1.1
  have Xde:=bk45.2.2.2.2.2.2
  have Xdi:=bk49.2.1.2.1.2.1
  have Xdl:=bk65.2.2.1.2.2.2
  have Xdp:=bk109.1.2.2.2.2.1
  have Xdt:=bk65.2.2.2.2.1.1
  have Xdw:=bk43.2.2.1.2.1.1
  have Xdy:=bk49.2.1.2.2.2.2
  have XdA:=bk43.1.1.1.2.2.1
  have XdG:=bk107.2.2.2.2.2.1
  have XdJ:=bk107.1.1.2.1.1
  have XdK:=bk107.1.2.2.2.1.1
  have XdM:=bk113.1.1.2.2.1
  have XdQ:=bk109.2.2.2.1.1
  have XdR:=bk109.1.1.1.2.1
  have XdS:=bk43.2.1.1.2.2.1
  have XdU:=bk113.2.1.2.1.2.1
  have XdZ:=bk109.1.2.2.1.1
  have Xed:=bk107.1.2.1.2.1.1
  have Xef:=bk107.2.2.1.1.2.1
  have Xeg:=bk113.2.2.2.1.1
  have Xeh:=bk43.2.2.2.1.2.1
  have Xei:=bk107.1.1.2.1.2.2
  have Xel:=bk107.1.2.1.2.2.1
  have Xeo:=bk49.1.2.2.2.2.2
  have Xeu:=bk107.2.1.2.2.1.2
  have Xew:=bk113.2.1.1.2.2.2
  have Xex:=bk49.2.2.2.1.1
  have XeB:=bk109.2.1.2.1.1
  have XeJ:=bk107.2.2.2.2.1.1
  have XeK:=bk65.1.2.1.2.1.1
  have XeM:=bk45.2.2.2.2.1.1
  have XeP:=bk113.1.2.1.2.2.1
  have XeV:=bk45.1.2.1.2.2.1
  have XeY:=bk113.2.2.2.2.2.2
  have XeZ:=bk1.2.2.2.2.1.2
  have Xfg:=bk43.1.1.2.1.1
  have Xfm:=bk107.2.2.2.1.1
  have Xfn:=bk65.2.1.1.2.1.2
  have Xfq:=bk43.2.1.2.2.2.1
  have Xfw:=bk109.1.2.2.2.1
  have XfF:=bk43.2.2.1.1.2.1
  have XfI:=bk107.1.2.2.2.2.1
  have XfO:=bk107.2.2.1.2.2.1
  have XfQ:=bk107.1.1.1.2.1.2
  have XfR:=bk107.1.2.2.1.2.2
  have XfW:=bk109.2.2.2.2.2.2
  have XfX:=bk109.1.1.1.1.2
  have XfY:=bk43.2.2.1.1.1
  have Xga:=bk113.2.1.2.1.1
  have Xgg:=bk109.1.2.1.2.2.1
  have Xgl:=bk107.1.2.1.2.1.2
  have Xgo:=bk113.2.2.1.2.2.2
  have Xgp:=bk43.2.2.2.1.1
  have Xgq:=bk107.1.1.2.2.2.2
  have Xgt:=bk107.2.1.1.2.1.2
  have Xgw:=bk113.1.2.2.1.1
  have XgC:=bk107.2.1.1.2.2.2
  have XgD:=bk113.2.1.1.1.2.1
  have XgR:=bk107.2.2.2.2.1.2
  have XgT:=bk45.2.2.2.1.2.1
  have XgX:=bk113.1.2.2.2.1
  have Xhh:=bk65.2.2.2.2.2.2
  have Xhk:=bk43.2.2.1.2.1.2
  have Xho:=bk43.1.2.1.2.2.1
  have Xht:=bk107.2.2.1.2.2.2
  have Xhu:=bk65.2.1.1.2.2.1
  have Xhy:=bk43.2.1.2.2.2.2
  have XhF:=bk109.2.1.1.1.1
  have XhN:=bk107.2.2.1.2.1.2
  have XhP:=bk49.2.2.1.2.1
  have XhR:=bk107.1.1.1.1.1
  have XhS:=bk107.1.2.2.2.2.2
  have XhU:=bk113.1.1.1.2.1
  have XhX:=bk43.1.1.2.1.2.2
  have XhZ:=bk107.1.1.1.2.2.1
  have Xia:=bk107.2.1.1.2.1.1
  have Xid:=bk49.1.2.1.2.2.1
  have Xig:=bk109.2.2.2.2.2.1
  have Xih:=bk107.2.1.2.2.2.1
  have Xij:=bk113.2.1.1.2.1
  have Xip:=bk109.1.2.1.2.1
  have Xiy:=bk43.2.2.2.2.2.2
  have Xiz:=bk65.1.2.1.2.2.1
  have XiF:=bk113.1.2.2.1.2.1
  have XiL:=bk107.2.1.1.2.2.1
  have XiO:=bk113.2.2.2.1.2.1
  have XiV:=bk43.1.1.1.1.1
  have XiW:=bk43.2.1.1.1.1
  have Xjb:=bk107.2.2.2.1.2.2
  have Xjc:=bk65.2.1.2.1.2.2
  have Xji:=bk113.1.2.2.2.2.2
  have Xjl:=bk65.2.2.1.2.2.1
  have Xjp:=bk109.1.2.2.2.2.2
  have Xjt:=bk65.2.2.2.2.1.2
  have Xjv:=bk43.2.2.1.1.2.2
  have Xjx:=bk49.2.2.1.1.1
  have Xjz:=bk43.1.1.1.2.1.2
  have XjA:=bk43.2.1.1.2.1.2
  have XjG:=bk107.2.2.2.2.2.2
  have XjH:=bk65.2.1.1.1.2.1
  have XjJ:=bk109.2.2.2.1.2.2
  have XjL:=bk43.2.1.2.2.1.2
  have XjO:=bk113.2.1.2.1.2.2
  have XjU:=bk109.1.2.2.1.2
  have Xkb:=bk107.2.2.1.1.2.2
  have Xkd:=bk49.2.1.2.2.1
  have Xkf:=bk107.1.1.1.1.2.1
  have Xkg:=bk107.1.2.2.2.1.2
  have Xki:=bk113.1.1.1.2.2.2
  have Xkn:=bk65.1.1.2.1.2.2
  have Xko:=bk65.1.1.1.1.2.1
  have Xkp:=bk65.1.1.2.2.2.1
  have Xkq:=bk65.1.1.1.2.2.1
  have Xks:=bk65.1.1.2.1.2.1
  have Xkw:=bk49.1.2.1.2.2.2
  have Xky:=bk65.1.2.2.2.2.2
  have Xkz:=bk49.2.2.1.1.2.2
  have XkI:=bk65.1.2.2.1.1
  have XkU:=bk1.2.2.1.1.1
  have XkW:=bk45.2.1.1.1.2.2
  have XkY:=bk49.1.2.2.1.2.2
  have Xlb:=bk45.1.2.1.1.2.1
  have Xle:=bk113.2.2.2.2.1.1
  have Xlg:=bk65.2.1.2.2.1.2
  have Xll:=bk1.2.1.2.1.2.2
  have Xlt:=bk113.1.1.1.1.2.2
  have XlA:=bk65.2.2.1.2.1.1
  have XlE:=bk109.1.1.2.1.2
  have XlF:=bk113.2.2.1.1.1
  have XlJ:=bk49.2.1.1.1.2.1
  have XlW:=bk113.1.1.2.1.2.1
  have Xmg:=bk65.2.2.1.1.1
  have Xmi:=bk109.2.1.1.2.1
  have Xmk:=bk113.1.2.2.2.2.1
  have Xmm:=bk113.2.1.2.2.2.2
  have Xmu:=bk107.2.1.1.1.2.2
  have XmE:=bk113.1.1.2.2.2.1
  have XmF:=bk1.1.2.2.2.2.2
  have XmN:=bk107.1.1.1.2.1.1
  have XmP:=bk65.2.1.1.1.1
  have XmQ:=bk45.1.1.2.2.1
  have XmW:=bk1.2.1.2.2.1.1
  have XmX:=bk113.1.2.1.2.1
  have Xnc:=bk65.1.2.2.1.2.2
  have Xnn:=bk65.2.2.1.2.1.2
  have Xno:=bk49.1.2.2.1.2.1
  have Xnt:=bk109.2.1.2.2.2.2
  have Xnv:=bk65.2.1.2.2.2.1
  have Xnw:=bk49.2.1.1.2.2.2
  have XnB:=bk1.2.1.2.1.1
  have XnE:=bk107.1.1.2.2.1.1
  have XnI:=bk113.1.1.1.1.2.1
  have XnR:=bk109.1.1.2.2.2.2
  have XnZ:=bk107.1.2.2.1.2.1
  have Xoa:=bk65.2.2.2.1.2.1
  have Xoh:=bk113.1.1.2.1.1
  have Xot:=bk113.2.1.2.2.2.1
  have Xoy:=bk113.2.1.1.2.2.1
  have XoD:=bk49.1.1.1.1.2.2
  have XoH:=bk113.1.2.1.1.2.2
  have XoJ:=bk1.2.1.1.1.1
  have XoQ:=bk1.2.2.1.2.2.2
  have XoT:=bk49.1.2.1.2.1
  have XoW:=bk45.1.1.2.2.2.2
  have Xpb:=bk1.2.1.2.2.2.1
  have Xph:=bk65.1.2.2.2.1.1
  have Xpl:=bk43.1.1.2.2.1.1
  have Xpr:=bk113.1.1.1.2.2.1
  have Xpx:=bk65.2.2.1.1.2.1
  have Xpy:=bk107.1.1.2.1.2.1
  have XpB:=bk109.1.1.2.1.1
  have XpC:=bk113.2.2.1.1.2.2
  have XpF:=bk113.2.2.2.2.2.1
  have XpH:=bk49.2.1.1.2.1
  have XpK:=bk1.2.1.2.1.2.1
  have Xqf:=bk109.1.2.1.1.1
  have Xqm:=bk65.2.1.2.1.2.1
  have Xqv:=bk113.1.2.1.1.1
  have Xqw:=bk1.1.2.2.2.1.2
  have XqG:=bk109.1.2.1.2.2.2
  have XqH:=bk113.1.2.2.1.2.2
  have XqL:=bk65.1.2.2.1.2.1
  have XqN:=bk43.1.2.2.2.1.2
  have XqS:=bk107.2.1.1.1.2.1
  have XqT:=bk49.1.1.2.1.2.1
  have Xra:=bk113.1.2.1.1.2.1
  have Xrc:=bk65.1.2.2.2.1.2
  have Xri:=bk1.2.2.2.1.1
  have Xrl:=bk45.1.1.2.2.2.1
  have Xrr:=bk65.2.1.2.2.1.1
  have Xrw:=bk65.1.2.1.1.2.1
  have XrM:=bk65.2.2.1.1.2.2
  have XrN:=bk49.1.2.1.1.2.2
  have XrQ:=bk109.1.1.2.2.1
  have XrR:=bk113.2.2.1.1.2.1
  have XrT:=bk107.1.2.1.1.2.2
  have XrU:=bk109.2.1.2.1.2
  have XrX:=bk49.2.1.1.1.2.2
  have Xsb:=bk1.2.1.1.2.1.2
  have Xse:=bk107.1.1.2.2.2.1
  have Xsm:=bk65.2.1.2.2.2.2
  have Xso:=bk113.2.2.1.2.2.1
  have Xsu:=bk107.1.2.2.1.1
  have XsD:=bk113.1.1.2.2.2.2
  have XsE:=bk1.1.2.2.2.2.1
  have XsL:=bk113.2.1.1.1.1
  have XsQ:=bk65.1.2.1.2.2.2
  have XsZ:=bk49.1.1.2.1.2.2
  have Xth:=bk65.1.2.2.2.2.1
  by_cases h6 : (∃ i, (z i).2.val=5 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
    have u70 := (R u6 (zs 5 (by decide)) 6)
    have u5 := (R u14 (R u8 (R u6 (zu 5 0 [4,7,13] (by decide)) 6) 8) 14)
    have u2 := (R u14 (R u8 (R u6 (zu 5 0 [7,1,13] (by decide)) 6) 8) 14)
    have u22 := (R u14 (R u8 (R u6 (zu 5 0 [7,13,21] (by decide)) 6) 8) 14)
    have u38 := (R u14 (R u8 (R u6 (zu 5 0 [7,13,37] (by decide)) 6) 8) 14)
    have u17 := (R (R (R (R (zp true [21,22] [16] 0 0 (by decide)) u22 22) u23 23) u86 86) u87 87)
    have u81 := (R (R (R (R (zp true [21,22] [16] 1 0 (by decide)) u22 22) u23 23) u86 86) u87 87)
    have u33 := (R (R (R (R (zp true [21,22] [32] 0 0 (by decide)) u22 22) u23 23) u86 86) u87 87)
    have u97 := (R (R (R (R Xbn u22 22) u23 23) u86 86) u87 87)
    have u102 := (R (R (R (R (R Xtp u22 22) u23 23) u38 38) u86 86) u87 87)
    have good : Claims4 f s14763 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Xkl 1) u2 2) u5 5) u17 17) u33 33),(R u102 Xbo 102),(R Xbp u64 64),(R (R (R (R Xtq u22 22) u23 23) u86 86) u87 87)⟩,⟨Xbq,Xbr,(zb 14 2 (by decide)),(R (R Xtr u23 23) u87 87)⟩,⟨Xbs,Xbt,(zb 55 3 (by decide)),(R Xts u92 92)⟩,⟨Xac,(zu 54 0 [55,50,38] (by decide)),Xtt,Xac⟩⟩,⟨⟨Xbu,Xbv,Xbw,(R (R Xtu u22 22) u86 86)⟩,⟨(R Xbx u92 92),Xby,Xbz,Xtv⟩,⟨(R (R (R XbA u72 72) u86 86) u87 87),XbB,Xtw,(R (R Xtx u16 16) u92 92)⟩,⟨(R u29 Xad 29),(R XbC u64 64),(R (R Xty u22 22) u86 86),(R u29 Xad 29)⟩⟩,⟨⟨XbD,XbE,(R XbF u64 64),(R (R Xtz u22 22) u86 86)⟩,⟨XbG,XbH,(zb 35 2 (by decide)),XtA⟩,⟨XbI,XbJ,(R (R XtB u23 23) u87 87),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92)⟩,⟨(R u29 Xae 29),(R u42 XbK 42),XtC,(R u29 Xae 29)⟩⟩,⟨⟨(R u42 (R u14 XbL 14) 42),XbM,Xkm,(R (R XtD u23 23) u87 87)⟩,⟨(R XbN u81 81),(R u109 XbO 109),XbP,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u128 128)⟩,⟨(zu 26 0 [27,30,10] (by decide)),XbQ,(R (R XtE u23 23) u87 87),(R (R (R XtF u30 30) u64 64) u128 128)⟩,⟨(R (R XtG u30 30) u64 64),XbR,(R (R XtH u23 23) u87 87),(R (R XtG u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Xkn,XbS,(R (R XbT u92 92) u128 128),(R (R (R (R XtI u22 22) u23 23) u86 86) u87 87)⟩,⟨XbU,XbV,(zb 20 4 (by decide)),XtJ⟩,⟨(R XbW u92 92),XbX,XbY,(R (R XtK u30 30) u92 92)⟩,⟨Xaf,XbZ,(R (R XtL u23 23) u87 87),Xaf⟩⟩,⟨⟨Xca,(R u102 Xcb 102),Xcc,(R (R XtM u22 22) u86 86)⟩,⟨Xcd,Xce,(zb 28 5 (by decide)),XtN⟩,⟨Xcf,Xcg,XtO,(R (R (R (R XtP u16 16) u30 30) u64 64) u128 128)⟩,⟨Xag,(R Xch u128 128),(R (R XtQ u23 23) u87 87),Xag⟩⟩,⟨⟨(R u8 (R u6 (zu 7 0 [6,5,3] (by decide)) 6) 8),(R u8 Xci 8),Xcj,(R (R XtR u23 23) u87 87)⟩,⟨(R Xck u78 78),Xcl,Xcm,XtS⟩,⟨Xcn,Xco,(R (R XtT u22 22) u86 86),(R (zp false [18,23,29] [] 0 0 (by decide)) u30 30)⟩,⟨Xah,Xcp,XtU,Xah⟩⟩,⟨⟨(R (R Xcq u78 78) u106 106),(R (R u42 (R Xcr u41 41) 42) u46 46),XtV,(R (R XtW u23 23) u87 87)⟩,⟨Xcs,(R (R Xct u16 16) u46 46),(zb 47 3 (by decide)),(R (R (zp false [30,63] [40] 1 0 (by decide)) u64 64) u128 128)⟩,⟨(zl 26 0 [27,24,30,10,58] (by decide)),Xcu,XtX,(R XtY u30 30)⟩,⟨(R (R (R Xai u16 16) u30 30) u64 64),Xcv,(zp true [19,25,26] [] 0 0 (by decide)),(R (R (R Xai u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Xcw,Xcx,Xcy,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨(R Xcz u16 16),XcA,(zb 24 4 (by decide)),XtZ⟩,⟨(R (R (R (R XcB u81 81) u86 86) u87 87) u93 93),XcC,(zb 59 2 (by decide)),(R (R Xua u64 64) u128 128)⟩,⟨Xaj,XcD,(R (R (R (R Xub u22 22) u23 23) u86 86) u87 87),Xaj⟩⟩,⟨⟨(R XcE u72 72),(R u102 (R XcF u70 70) 102),(R XcG u128 128),(R (R Xuc u22 22) u86 86)⟩,⟨(R XcH u16 16),XcI,(zb 31 2 (by decide)),Xud⟩,⟨XcJ,XcK,(zb 62 5 (by decide)),(R (R (R Xue u16 16) u64 64) u128 128)⟩,⟨(R (R (R Xak u78 78) u86 86) u93 93),XcL,(R (R Xuf u23 23) u87 87),(R (R (R Xak u78 78) u86 86) u93 93)⟩⟩,⟨⟨(R (R u8 XcM 8) u16 16),(R u8 XcN 8),(R XcO u128 128),(R (R Xug u23 23) u87 87)⟩,⟨(R (R XcP u81 81) u86 86),XcQ,(zb 41 2 (by decide)),Xuh⟩,⟨XcR,XcS,(R (R Xui u22 22) u86 86),(R (R (R Xuj u64 64) u92 92) u128 128)⟩,⟨(R (R Xal u87 87) u93 93),XcT,Xuk,(R (R Xal u87 87) u93 93)⟩⟩,⟨⟨XcU,XcV,Xul,(R (R Xum u23 23) u87 87)⟩,⟨XcW,(R XcX u128 128),XcY,(R (R Xun u64 64) u128 128)⟩,⟨(R XcZ u92 92),(R u102 Xda 102),Xuo,(R (R (R (R Xup u30 30) u64 64) u92 92) u128 128)⟩,⟨Xam,Xdb,Xuq,Xam⟩⟩⟩,⟨⟨⟨Xdc,Xdd,Xde,(R (R Xur u22 22) u86 86)⟩,⟨(R Xdf u92 92),(R u43 (R u42 Xdg 42) 43),(zb 26 1 (by decide)),Xus⟩,⟨(R u8 Xdh 8),Xdi,Xdj,(R (R Xut u16 16) u30 30)⟩,⟨Xan,Xdk,(R (R Xuu u22 22) u86 86),Xan⟩⟩,⟨⟨Xdl,Xdm,(R Xdn u128 128),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u86 86)⟩,⟨Xdo,Xdp,Xkm,Xuv⟩,⟨(R (R Xdq u81 81) u93 93),Xdr,Xuw,(R (R Xux u64 64) u128 128)⟩,⟨(R u29 Xao 29),(R u42 Xds 42),Xuy,(R u29 Xao 29)⟩⟩,⟨⟨Xdt,Xdu,Xaa,(R (R Xuz u23 23) u87 87)⟩,⟨Xdv,(R u45 Xdw 45),(zb 42 2 (by decide)),XuA⟩,⟨Xdx,Xdy,(R (R XuB u23 23) u87 87),(R XuC u92 92)⟩,⟨(R XuD u87 87),(R Xdz u106 106),XuE,(R XuD u87 87)⟩⟩,⟨⟨XdA,(R u43 (R XdB u41 41) 43),XuF,(R (R XuG u23 23) u87 87)⟩,⟨XdC,(R XdD u128 128),(zb 50 3 (by decide)),(R (R XuH u16 16) u92 92)⟩,⟨XdE,(R u102 XdF 102),XuI,(R (R (zp false [30,51,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨(R (R Xap u92 92) u128 128),XdG,(R (R (R (R XuJ u22 22) u23 23) u86 86) u87 87),(R (R Xap u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨Xko,(R (R XdH u97 97) u106 106),(R XdI u64 64),(R (R (R (R XuK u22 22) u23 23) u86 86) u87 87)⟩,⟨XdJ,XdK,(zb 14 4 (by decide)),XuL⟩,⟨XdL,XdM,XuM,(R XuN u30 30)⟩,⟨Xaq,XdN,XuO,Xaq⟩⟩,⟨⟨XdO,(R (R (R XdP u5 5) u33 33) u38 38),XdQ,(R (R XuP u22 22) u86 86)⟩,⟨XdR,XdS,XuQ,XuR⟩,⟨(R (R (R XdT u72 72) u86 86) u87 87),XdU,(zb 61 5 (by decide)),(R (R XuS u16 16) u92 92)⟩,⟨(R (R u29 (R Xar u13 13) 29) u30 30),XdV,(R (R XuT u22 22) u86 86),(R (R u29 (R Xar u13 13) 29) u30 30)⟩⟩,⟨⟨(R (R XdW u72 72) u87 87),XdX,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),(R (R XuU u22 22) u86 86)⟩,⟨XdY,XdZ,(zb 35 3 (by decide)),XuV⟩,⟨(R (zl 25 0 [24,27,29,17,9] (by decide)) u30 30),Xea,XuW,(R (R (R XuX u64 64) u92 92) u128 128)⟩,⟨(R u29 Xas 29),(R u42 Xeb 42),XuY,(R u29 Xas 29)⟩⟩,⟨⟨(R u42 Xec 42),(R u109 Xed 109),(zb 7 3 (by decide)),(R (R XuZ u23 23) u87 87)⟩,⟨(R (R Xee u81 81) u87 87),(R u109 Xef 109),(zb 47 0 (by decide)),(zp false [18,24] [40] 1 0 (by decide))⟩,⟨(zu 26 0 [27,30,58] (by decide)),Xeg,(R (R Xva u23 23) u87 87),(R (R Xvb u64 64) u128 128)⟩,⟨(R (R (R Xat u16 16) u30 30) u64 64),Xeh,(R (R Xvc u23 23) u87 87),(R (R (R Xat u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Xkp,Xei,(R Xej u92 92),(R (R Xvd u22 22) u86 86)⟩,⟨Xek,Xel,Xem,Xve⟩,⟨(R Xen u92 92),Xeo,Xaa,(R Xvf u92 92)⟩,⟨Xau,Xep,(zp true [14,19,25] [] 0 0 (by decide)),Xau⟩⟩,⟨⟨Xeq,(R u102 (R Xer u70 70) 102),(R (R Xes u46 46) u64 64),(R (R Xvg u22 22) u86 86)⟩,⟨(R (R Xet u13 13) u16 16),Xeu,Xab,Xvh⟩,⟨(R u29 Xev 29),Xew,(zb 62 2 (by decide)),(R (R (R Xvi u16 16) u64 64) u128 128)⟩,⟨(R (R (R Xav u78 78) u86 86) u93 93),Xex,(R (R Xvj u23 23) u87 87),(R (R (R Xav u78 78) u86 86) u93 93)⟩⟩,⟨⟨(R u8 (R u6 (zu 7 0 [6,5,23] (by decide)) 6) 8),(R u8 Xey 8),Xez,(R (R Xvk u23 23) u87 87)⟩,⟨(R (R XeA u72 72) u78 78),XeB,(zb 38 0 (by decide)),Xvl⟩,⟨XeC,XeD,(R (R Xvm u22 22) u86 86),Xvn⟩,⟨Xaw,XeE,Xvo,Xaw⟩⟩,⟨⟨(R (R XeF u78 78) u106 106),(R (R u42 (R XeG u41 41) 42) u46 46),(zb 11 2 (by decide)),(R (R Xvp u23 23) u87 87)⟩,⟨XeH,(R (R (R XeI u16 16) u46 46) u64 64),(zb 47 4 (by decide)),(R (R Xvq u64 64) u128 128)⟩,⟨(zl 26 0 [27,30,18,10,58] (by decide)),(zu 53 0 [52,55,61] (by decide)),Xvr,(R (R (R Xvs u30 30) u64 64) u128 128)⟩,⟨Xax,XeJ,(zp true [19,25,47] [] 0 0 (by decide)),Xax⟩⟩⟩,⟨⟨⟨XeK,XeL,XeM,(R (R Xvt u22 22) u86 86)⟩,⟨(zl 11 0 [10,9,3,27,43] (by decide)),(R u43 (R u42 XeN 42) 43),(zb 25 0 (by decide)),Xvu⟩,⟨XeO,XeP,(zc 8 (by decide)),(R (R (R Xvv u16 16) u64 64) u128 128)⟩,⟨Xay,XeQ,(R (R Xvw u22 22) u86 86),Xay⟩⟩,⟨⟨(R XeR u72 72),(R u102 (R XeS u70 70) 102),(R XeT u128 128),(R (R Xvx u22 22) u86 86)⟩,⟨XeU,XeV,(zb 31 3 (by decide)),Xvy⟩,⟨(R (R XeW u81 81) u93 93),XeX,(R (R Xvz u22 22) u86 86),XvA⟩,⟨Xaz,XeY,(R (R XvB u23 23) u87 87),Xaz⟩⟩,⟨⟨XeZ,(R u8 Xfa 8),(R Xfb u128 128),(R (R XvC u23 23) u87 87)⟩,⟨(R (R Xfc u81 81) u86 86),(R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109),(zb 41 4 (by decide)),XvD⟩,⟨Xfd,Xfe,(R (R XvE u22 22) u86 86),(R (R (R XvF u30 30) u64 64) u128 128)⟩,⟨(R (R XaA u87 87) u93 93),Xff,XvG,(R (R XaA u87 87) u93 93)⟩⟩,⟨⟨Xfg,bk43.1.2.1.2.2.2,XvH,(R (R XvI u23 23) u87 87)⟩,⟨Xfh,Xfi,Xfj,(R (R (R XvJ u64 64) u92 92) u128 128)⟩,⟨(R Xfk u92 92),Xfl,XvK,(R (R (R XvL u64 64) u92 92) u128 128)⟩,⟨(R XvM u92 92),Xfm,(zp true [19,47,59] [] 0 0 (by decide)),(R XvM u92 92)⟩⟩⟩,⟨⟨⟨Xfn,Xfo,bk45.2.2.2.2.2.1,(R (R XvN u22 22) u86 86)⟩,⟨(R Xfp u92 92),Xfq,(zb 26 2 (by decide)),XvO⟩,⟨Xfr,bk49.2.1.2.1.1,(zb 61 0 (by decide)),(R XvP u16 16)⟩,⟨XaB,Xfs,(R (R XvQ u22 22) u86 86),XaB⟩⟩,⟨⟨Xft,Xfu,(zs 62 (by decide)),(R (R XvR u22 22) u86 86)⟩,⟨Xfv,Xfw,Xfx,XvS⟩,⟨Xfy,Xfz,XvT,(R XvU u92 92)⟩,⟨XaC,(R u42 XfA 42),XvV,XaC⟩⟩,⟨⟨XfB,(R u102 XfC 102),XfD,(R (R XvW u23 23) u87 87)⟩,⟨(R (R XfE u81 81) u87 87),(R u45 XfF 45),(zb 42 4 (by decide)),XvX⟩,⟨XfG,bk49.2.2.1.2.2.1,(R (R XvY u23 23) u87 87),(R XvZ u92 92)⟩,⟨(R (R XaD u87 87) u93 93),(R XfH u106 106),(R (R (R (R Xwa u22 22) u23 23) u86 86) u87 87),(R (R XaD u87 87) u93 93)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,XfI,Xwb,(R (R Xwc u23 23) u87 87)⟩,⟨XfJ,(R u49 (R (R XfK u17 17) u33 33) 49),XfL,(R (R Xwd u16 16) u30 30)⟩,⟨XfM,XfN,Xwe,(R (R (zp false [39,51,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨(R (R XaE u92 92) u128 128),XfO,(R (R (R (R Xwf u22 22) u23 23) u86 86) u87 87),(R (R XaE u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨Xkq,(zs 34 (by decide)),(R XfP u128 128),(R (R (R (R Xwg u22 22) u23 23) u86 86) u87 87)⟩,⟨XfQ,XfR,(zb 14 5 (by decide)),Xwh⟩,⟨XfS,(R u113 (R (R XfT u81 81) u97 97) 113),Xwi,(R Xwj u30 30)⟩,⟨XaF,XfU,Xwk,XaF⟩⟩,⟨⟨(R u8 XfV 8),(R u109 (R u102 (zu 36 1 [37,38,44] (by decide)) 102) 109),XfW,(R (R Xwl u22 22) u86 86)⟩,⟨XfX,XfY,(zb 28 1 (by decide)),Xwm⟩,⟨(R (R XfZ u72 72) u87 87),Xga,(zb 62 0 (by decide)),(R (R (R (R Xwn u16 16) u64 64) u92 92) u128 128)⟩,⟨(R (R u29 (R XaG u13 13) 29) u30 30),Xgb,(R (R Xwo u22 22) u86 86),(R (R u29 (R XaG u13 13) 29) u30 30)⟩⟩,⟨⟨(R (R Xgc u72 72) u87 87),Xgd,Xge,(R (R Xwp u22 22) u86 86)⟩,⟨(R (R Xgf u72 72) u78 78),Xgg,Xgh,Xwq⟩,⟨(R (zl 25 0 [24,27,29,9,57] (by decide)) u30 30),Xgi,(R (R (R (R Xwr u22 22) u23 23) u86 86) u87 87),(R (R Xws u64 64) u128 128)⟩,⟨(R u29 XaH 29),(R u42 Xgj 42),(zp true [14,26,61] [] 0 0 (by decide)),(R u29 XaH 29)⟩⟩,⟨⟨(R u42 (R u14 Xgk 14) 42),(R u109 Xgl 109),(zb 7 5 (by decide)),(R (R Xwt u23 23) u87 87)⟩,⟨Xgm,Xgn,(zb 47 1 (by decide)),(R Xwu u30 30)⟩,⟨(zu 26 0 [27,18,10] (by decide)),Xgo,(R (R Xwv u23 23) u87 87),(R (R Xww u64 64) u128 128)⟩,⟨(R (R (R XaI u16 16) u30 30) u64 64),Xgp,(R (R Xwx u23 23) u87 87),(R (R (R XaI u16 16) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Xkr 65) u81 81) u97 97),Xgq,(R (R Xgr u92 92) u128 128),(R (R Xwy u22 22) u86 86)⟩,⟨(R Xgs u16 16),Xgt,Xgu,Xwz⟩,⟨(R Xgv u92 92),Xgw,(zb 59 0 (by decide)),(R XwA u30 30)⟩,⟨XaJ,Xgx,XwB,XaJ⟩⟩,⟨⟨Xgy,(R u102 (R Xgz u70 70) 102),(R (R (R XgA u30 30) u46 46) u64 64),(R (R XwC u22 22) u86 86)⟩,⟨(R (R XgB u13 13) u16 16),XgC,(zb 31 0 (by decide)),XwD⟩,⟨(R u29 (zu 24 0 [26,28,56] (by decide)) 29),XgD,(zb 62 3 (by decide)),(R (R (R XwE u16 16) u64 64) u128 128)⟩,⟨(R (R XaK u78 78) u93 93),bk49.2.2.2.2.1,(R (R XwF u23 23) u87 87),(R (R XaK u78 78) u93 93)⟩⟩,⟨⟨(R u8 (R u6 (zu 7 0 [5,3,39] (by decide)) 6) 8),XgE,(R XgF u128 128),(R (R XwG u23 23) u87 87)⟩,⟨(R (R XgG u72 72) u78 78),(R u109 XgH 109),(zb 41 0 (by decide)),XwH⟩,⟨XgI,XgJ,(R (R XwI u22 22) u86 86),(R (R XwJ u64 64) u128 128)⟩,⟨XaL,XgK,XwK,XaL⟩⟩,⟨⟨(R (R XgL u78 78) u106 106),(R (R u42 (R XgM u41 41) 42) u46 46),(zb 11 3 (by decide)),(R (R XwL u23 23) u87 87)⟩,⟨XgN,(R (R (R XgO u16 16) u46 46) u64 64),XwM,(R (R XwN u64 64) u128 128)⟩,⟨(R XgP u92 92),(R (R XgQ u22 22) u38 38),XwO,(R (R XwP u64 64) u128 128)⟩,⟨XaM,XgR,XwQ,XaM⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,XgS,XgT,(R (R XwR u22 22) u86 86)⟩,⟨(R XgU u16 16),(R u43 (R u42 XgV 42) 43),(zb 25 4 (by decide)),XwS⟩,⟨(R u8 XgW 8),XgX,XwT,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128)⟩,⟨XaN,(R XgY u87 87),(R (R XwU u22 22) u86 86),XaN⟩⟩,⟨⟨(R XgZ u72 72),Xha,(R Xhb u128 128),(R (R XwV u22 22) u86 86)⟩,⟨Xhc,(R (R u45 (R (R Xhd u13 13) u41 41) 45) u46 46),(zb 31 4 (by decide)),(zp true [26,61,62] [] 0 0 (by decide))⟩,⟨(R (R Xhe u81 81) u93 93),Xhf,(R (R XwW u23 23) u87 87),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92)⟩,⟨(R u29 XaO 29),Xhg,(R (R XwX u23 23) u87 87),(R u29 XaO 29)⟩⟩,⟨⟨Xhh,(R u102 Xhi 102),Xhj,(R (R XwY u23 23) u87 87)⟩,⟨(zs 18 (by decide)),(R u45 Xhk 45),XwZ,Xxa⟩,⟨(R Xhl u92 92),Xhm,(R (R Xxb u22 22) u86 86),(R (R Xxc u64 64) u128 128)⟩,⟨(R XaP u93 93),Xhn,Xxd,(R XaP u93 93)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,Xho,(zb 13 2 (by decide)),(R (R Xxe u23 23) u87 87)⟩,⟨Xhp,(R Xhq u128 128),(zb 48 2 (by decide)),(R (R Xxf u64 64) u128 128)⟩,⟨(R Xhr u92 92),(R u102 Xhs 102),Xxg,(R (R (R Xxh u30 30) u64 64) u128 128)⟩,⟨(R (R XaQ u92 92) u128 128),Xht,Xxi,(R (R XaQ u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Xhu,Xhv,(R u45 (R u29 Xhw 29) 45),(R (R Xxj u22 22) u86 86)⟩,⟨(R Xhx u92 92),Xhy,(zb 26 5 (by decide)),Xxk⟩,⟨(R (R (R Xhz u72 72) u86 86) u87 87),(zl 50 0 [51,54,58,34,18] (by decide)),(zb 61 1 (by decide)),(R (R (R Xxl u16 16) u64 64) u128 128)⟩,⟨XaR,XhA,(R (R Xxm u22 22) u86 86),XaR⟩⟩,⟨⟨(R u8 XhB 8),XhC,(R XhD u64 64),(R (R Xxn u22 22) u86 86)⟩,⟨XhE,XhF,(zb 35 0 (by decide)),Xxo⟩,⟨XhG,XhH,Xxp,Xxq⟩,⟨XaS,(R u42 XhI 42),Xxr,XaS⟩⟩,⟨⟨(R u42 (R u14 XhJ 14) 42),(R u102 XhK 102),XhL,(R (R Xxs u23 23) u87 87)⟩,⟨(R (R XhM u81 81) u87 87),(R u109 XhN 109),(zb 44 0 (by decide)),(zp true [47,61,62] [] 0 0 (by decide))⟩,⟨XhO,XhP,(R (R Xxt u23 23) u87 87),(R (R (R Xxu u64 64) u92 92) u128 128)⟩,⟨XaT,(R XhQ u106 106),(R (R Xxv u22 22) u86 86),XaT⟩⟩,⟨⟨XhR,XhS,Xxw,(R (R Xxx u23 23) u87 87)⟩,⟨XhT,XhU,XhV,(R (R (R Xxy u16 16) u64 64) u128 128)⟩,⟨XaU,(zu 54 0 [55,52,62] (by decide)),Xxz,XaU⟩,⟨XaV,XhW,(R (R (R (R XxA u22 22) u23 23) u86 86) u87 87),XaV⟩⟩⟩⟩,⟨⟨⟨⟨Xks,XhX,(R (R XhY u92 92) u128 128),(R (R (R (R XxB u22 22) u23 23) u86 86) u87 87)⟩,⟨XhZ,Xia,Xib,XxC⟩,⟨Xic,Xid,(zb 55 5 (by decide)),XxD⟩,⟨XaW,Xie,XxE,XaW⟩⟩,⟨⟨(R u8 Xif 8),(R u109 (R u102 (zu 36 1 [37,44,52] (by decide)) 102) 109),Xig,(R (R XxF u22 22) u86 86)⟩,⟨(R (R (R (R u14 (R (zl 13 0 [12,15,9,29,45] (by decide)) u13 13) 14) u16 16) u30 30) u46 46),Xih,(zb 28 4 (by decide)),XxG⟩,⟨(R (R Xii u72 72) u86 86),Xij,XxH,(R (R XxI u16 16) u30 30)⟩,⟨(R (R u29 (R XaX u13 13) 29) u30 30),Xik,(R (R XxJ u23 23) u87 87),(R (R u29 (R XaX u13 13) 29) u30 30)⟩⟩,⟨⟨(R (R Xil u72 72) u87 87),(R u8 Xim 8),Xin,(R (R XxK u22 22) u86 86)⟩,⟨(R (R Xio u72 72) u78 78),Xip,(zb 36 4 (by decide)),XxL⟩,⟨Xiq,Xir,(R (R XxM u22 22) u86 86),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92)⟩,⟨XaY,(R u42 Xis 42),XxN,XaY⟩⟩,⟨⟨Xit,(R u42 Xiu 42),(zb 11 0 (by decide)),(R (R XxO u23 23) u87 87)⟩,⟨Xiv,(R (R Xiw u46 46) u64 64),(zb 47 2 (by decide)),XxP⟩,⟨(zl 26 0 [27,24,30,18,58] (by decide)),Xix,XxQ,(R XxR u92 92)⟩,⟨(R (R XaZ u16 16) u64 64),Xiy,(R (R XxS u23 23) u87 87),(R (R XaZ u16 16) u64 64)⟩⟩⟩,⟨⟨⟨Xiz,(R XiA u97 97),(R (R XiB u92 92) u128 128),(R (R XxT u22 22) u86 86)⟩,⟨(R XiC u16 16),(R u107 XiD 107),(zb 24 2 (by decide)),XxU⟩,⟨(R (R (R (R XiE u5 5) u17 17) u22 22) u23 23),XiF,(zb 59 1 (by decide)),(R (R (R XxV u30 30) u64 64) u128 128)⟩,⟨Xba,XiG,(zp true [14,19,47] [] 0 0 (by decide)),Xba⟩⟩,⟨⟨XiH,(R u102 (R XiI u70 70) 102),(R (R (R XiJ u30 30) u46 46) u64 64),(R (R XxW u22 22) u86 86)⟩,⟨(R (R XiK u13 13) u16 16),XiL,XxX,XxY⟩,⟨(R XiM u17 17),XiN,(zb 62 4 (by decide)),(R (R (R XxZ u16 16) u64 64) u128 128)⟩,⟨(R (R (R Xbb u78 78) u86 86) u93 93),XiO,(R (R Xya u23 23) u87 87),(R (R (R Xbb u78 78) u86 86) u93 93)⟩⟩,⟨⟨(R u8 (R u6 (zu 7 0 [5,23,39] (by decide)) 6) 8),(R u8 XiP 8),(R XiQ u128 128),(R (R Xyb u23 23) u87 87)⟩,⟨(R (R XiR u81 81) u86 86),(R u109 (R u102 (zu 45 1 [44,47,37] (by decide)) 102) 109),(zb 41 1 (by decide)),Xyc⟩,⟨XiS,XiT,(R (R Xyd u22 22) u86 86),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92)⟩,⟨Xbc,XiU,Xye,Xbc⟩⟩,⟨⟨XiV,XiW,(zb 11 5 (by decide)),(R (R Xyf u23 23) u87 87)⟩,⟨XiX,XiY,Xyg,(R (R Xyh u64 64) u128 128)⟩,⟨(R XiZ u92 92),Xja,Xyi,(R (R Xyj u30 30) u92 92)⟩,⟨Xbd,Xjb,Xyk,Xbd⟩⟩⟩,⟨⟨⟨Xjc,Xjd,(R u45 (R u29 Xje 29) 45),(R (R Xyl u22 22) u86 86)⟩,⟨(R Xjf u16 16),(R u43 (R u42 Xjg 42) 43),(zb 25 5 (by decide)),Xym⟩,⟨Xjh,Xji,Xjj,(R (R (R Xyn u16 16) u64 64) u128 128)⟩,⟨Xbe,Xjk,(R (R Xyo u22 22) u86 86),Xbe⟩⟩,⟨⟨Xjl,Xjm,(R Xjn u128 128),(R (R Xyp u22 22) u86 86)⟩,⟨Xjo,Xjp,(zb 31 5 (by decide)),Xyq⟩,⟨(R (R Xjq u81 81) u93 93),Xjr,Xyr,Xys⟩,⟨(R u29 Xbf 29),Xjs,Xyt,(R u29 Xbf 29)⟩⟩,⟨⟨Xjt,(R u102 Xju 102),(zb 0 2 (by decide)),(R (R Xyu u23 23) u87 87)⟩,⟨(zu 18 1 [19,26,2] (by decide)),(R u45 Xjv 45),(zb 42 0 (by decide)),Xyv⟩,⟨(R Xjw u92 92),Xjx,(R (R Xyw u22 22) u86 86),(R (R Xyx u30 30) u92 92)⟩,⟨(R (R Xbg u87 87) u93 93),Xjy,Xyy,(R (R Xbg u87 87) u93 93)⟩⟩,⟨⟨Xjz,XjA,Xyz,(R (R XyA u23 23) u87 87)⟩,⟨XjB,(R XjC u128 128),XjD,(R (R (R XyB u30 30) u64 64) u128 128)⟩,⟨XjE,(R u102 XjF 102),XyC,(R (R (R XyD u30 30) u64 64) u128 128)⟩,⟨(R (R Xbh u92 92) u128 128),XjG,(R (R (R (R XyE u22 22) u23 23) u86 86) u87 87),(R (R Xbh u92 92) u128 128)⟩⟩⟩,⟨⟨⟨XjH,XjI,XjJ,(R (R XyF u22 22) u86 86)⟩,⟨(R XjK u92 92),XjL,XjM,XyG⟩,⟨(R (R XjN u86 86) u87 87),XjO,XyH,(R (R (R XyI u16 16) u64 64) u128 128)⟩,⟨Xbi,(R XjP u64 64),(R (R XyJ u22 22) u86 86),Xbi⟩⟩,⟨⟨XjQ,XjR,(R XjS u64 64),(R (R XyK u22 22) u86 86)⟩,⟨XjT,XjU,(zb 35 1 (by decide)),XyL⟩,⟨XjV,XjW,XyM,(R (R XyN u64 64) u128 128)⟩,⟨Xbj,XjX,XyO,Xbj⟩⟩,⟨⟨(R u14 XjY 14),(R u102 XjZ 102),Xab,(R (R XyP u23 23) u87 87)⟩,⟨(R (R Xka u81 81) u87 87),(R u109 Xkb 109),(zb 44 1 (by decide)),XyQ⟩,⟨Xkc,Xkd,(R (R XyR u23 23) u87 87),(R XyS u30 30)⟩,⟨(R (R Xbk u16 16) u30 30),Xke,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u86 86),(R (R Xbk u16 16) u30 30)⟩⟩,⟨⟨Xkf,Xkg,(zb 14 1 (by decide)),(R (R XyT u23 23) u87 87)⟩,⟨Xkh,Xki,Xkj,(R XyU u92 92)⟩,⟨Xbl,(zu 54 0 [55,50,62] (by decide)),XyV,Xbl⟩,⟨(R (R (R Xbm u2 2) u33 33) u38 38),(R Xkk u64 64),(R (R (R (R XyW u22 22) u23 23) u86 86) u87 87),(R (R (R Xbm u2 2) u33 33) u38 38)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p14763 ok14763)
  · have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
    have u142 := (R (R (R (R u14 (R (R (zl 13 0 [12,15,5,29,45] (by decide)) u6 6) u13 13) 14) u16 16) u30 30) u46 46)
    have u206 := (R u142 Xul 142)
    have u207 := (R u142 XvH 142)
    have u212 := (R u142 Xyz 142)
    have u213 := (R u142 XuF 142)
    have u215 := (R u142 Xwb 142)
    have u216 := (R u215 Xkm 215)
    have u164 := (R (zb 35 5 (by decide)) u216 216)
    have u166 := (R (zb 37 5 (by decide)) u216 216)
    have u167 := (R (zb 38 5 (by decide)) u216 216)
    have u170 := (R XwZ u216 216)
    have u171 := (R (zb 42 5 (by decide)) u216 216)
    have u173 := (R (zb 44 5 (by decide)) u216 216)
    have u214 := (R u213 XwM 213)
    have u176 := (R Xyg u216 216)
    have u211 := (R u212 XuM 212)
    have u184 := (R Xwi u214 214)
    have u188 := (R XwT u214 214)
    have u208 := (R u207 XyH 207)
    have u190 := (R Xtw u214 214)
    have u205 := (R u206 XxH 206)
    have u191 := (R XtO u208 208)
    have u136 := (R (zb 7 1 (by decide)) u208 208)
    have u140 := (R XtV u208 208)
    have u143 := (R Xxw u205 205)
    have u150 := (R (zb 21 3 (by decide)) u211 211)
    have u157 := (R XuQ u205 205)
    have u160 := (R XxX u208 208)
    have good : Claims4 f s29648 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),bk1.1.1.1.1.2.1⟩,⟨(R (R Xkt u86 86) u87 87),(zp true [19,25,62] [] 0 0 (by decide)),(R (R Xkt u86 86) u87 87),(R (R Xkt u86 86) u87 87)⟩,⟨Xku,(R (zp false [5,17] [46] 0 1 (by decide)) u6 6),Xku,Xku⟩,⟨Xkv,(R (zp false [9,17,29] [] 0 0 (by decide)) u30 30),Xkv,Xkv⟩⟩,⟨⟨(R XeR u72 72),(zp true [59,61] [32] 0 1 (by decide)),(R XeR u72 72),(R XeR u72 72)⟩,⟨Xdx,(R Xtz u86 86),Xdx,Xdx⟩,⟨Xeu,(R (R Xvq u64 64) u128 128),Xeu,Xeu⟩,⟨XdG,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),XdG,XdG⟩⟩,⟨⟨XdA,XuI,XdA,XdA⟩,⟨(R (R XaD u87 87) u93 93),(zp true [25,31,38] [] 0 0 (by decide)),(R (R XaD u87 87) u93 93),(R (R XaD u87 87) u93 93)⟩,⟨Xkw,(R (zp false [5,9,17] [] 0 0 (by decide)) u6 6),Xkw,Xkw⟩,⟨Xkx,(zp false [17,24,30] [] 0 0 (by decide)),Xkx,Xkx⟩⟩,⟨⟨(R u113 Xky 113),(R (R XwX u23 23) u87 87),(R u113 Xky 113),(R u113 Xky 113)⟩,⟨Xbv,(zp true [31,38,47] [] 0 0 (by decide)),Xbv,Xbv⟩,⟨Xkz,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u6 6) u30 30),Xkz,Xkz⟩,⟨(R (R XkA u23 23) u87 87),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R (R XkA u23 23) u87 87),(R (R XkA u23 23) u87 87)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [25,55] [32] 0 1 (by decide)),(R (R (zp false [30,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk65.1.1.2.2.1.2⟩,⟨Xjh,(zp true [19,35,62] [] 0 0 (by decide)),Xjh,Xjh⟩,⟨XbM,(zp false [9,24] [40] 1 0 (by decide)),XbM,XbM⟩,⟨(R Xch u128 128),(zp false [9,23,53] [] 0 0 (by decide)),(R Xch u128 128),(R Xch u128 128)⟩⟩,⟨⟨(R (R XkB u72 72) u86 86),(zp true [11,19,25] [] 0 0 (by decide)),(R (R XkB u72 72) u86 86),(R (R XkB u72 72) u86 86)⟩,⟨Xbl,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),Xbl,Xbl⟩,⟨Xgg,(zp false [3,6,33] [] 0 0 (by decide)),Xgg,Xgg⟩,⟨XeM,(R (R (R XyI u16 16) u64 64) u128 128),XeM,XeM⟩⟩,⟨⟨(R (R Xcz u16 16) u140 140),(zp true [11,35,62] [] 0 0 (by decide)),(R (R Xcz u16 16) u140 140),(R (R Xcz u16 16) u140 140)⟩,⟨XkC,XtZ,XkC,XkC⟩,⟨Xji,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u6 6) u16 16) u92 92),Xji,Xji⟩,⟨XkD,(R (R Xws u64 64) u128 128),XkD,XkD⟩⟩,⟨⟨(R XkE u23 23),XuY,(R XkE u23 23),(R XkE u23 23)⟩,⟨(R (R (R XkF u6 6) u46 46) u166 166),(zp true [35,37,61] [] 0 0 (by decide)),(R (R (R XkF u6 6) u46 46) u166 166),(R (R (R XkF u6 6) u46 46) u166 166)⟩,⟨XkG,(R (zp false [5,53,57] [] 0 0 (by decide)) u6 6),XkG,XkG⟩,⟨XkH,(R (R (R XtF u30 30) u64 64) u128 128),XkH,XkH⟩⟩⟩,⟨⟨⟨XkI,(zp true [31,38] [16] 1 0 (by decide)),XkI,XkI⟩,⟨(R XeW u93 93),(R (R (R XtI u23 23) u86 86) u87 87),(R XeW u93 93),(R XeW u93 93)⟩,⟨XcV,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),XcV,XcV⟩,⟨(R u42 XbK 42),(R (R (R XxV u30 30) u64 64) u128 128),(R u42 XbK 42),(R u42 XbK 42)⟩⟩,⟨⟨(R u8 XkJ 8),(R Xui u86 86),(R u8 XkJ 8),(R u8 XkJ 8)⟩,⟨Xbi,(R (R Xvp u23 23) u87 87),Xbi,Xbi⟩,⟨(R u109 Xef 109),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u109 Xef 109),(R u109 Xef 109)⟩,⟨(R (R (R (R XkK u30 30) u46 46) u64 64) u190 190),(R (R (R Xvi u16 16) u64 64) u128 128),(R (R (R (R XkK u30 30) u46 46) u64 64) u190 190),(R (R (R (R XkK u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R (R XkL u78 78) u93 93),(zp true [11,55,61] [] 0 0 (by decide)),(R (R XkL u78 78) u93 93),(R (R XkL u78 78) u93 93)⟩,⟨XhX,(zp true [26,35,38] [] 0 0 (by decide)),XhX,XhX⟩,⟨Xew,(R (zp false [5,17,57] [] 0 0 (by decide)) u6 6),Xew,Xew⟩,⟨XcY,(R (R Xxc u64 64) u128 128),XcY,XcY⟩⟩,⟨⟨XiX,(zp true [14,37,38] [] 0 0 (by decide)),XiX,XiX⟩,⟨Xgz,(zp true [37,38,47] [] 0 0 (by decide)),Xgz,Xgz⟩,⟨(R XkM u86 86),(zp false [6,23,53] [] 0 0 (by decide)),(R XkM u86 86),(R XkM u86 86)⟩,⟨XkN,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u128 128),XkN,XkN⟩⟩⟩,⟨⟨⟨XdO,(zp true [37,61] [32] 0 1 (by decide)),XdO,XdO⟩,⟨Xiq,(R XtM u86 86),Xiq,Xiq⟩,⟨Xel,(R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u128 128),Xel,Xel⟩,⟨(R XfH u106 106),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R XfH u106 106),(R XfH u106 106)⟩⟩,⟨⟨(R u42 Xec 42),XtX,(R u42 Xec 42),(R u42 Xec 42)⟩,⟨(R u29 Xao 29),(R (R XyA u23 23) u87 87),(R u29 Xao 29),(R u29 Xao 29)⟩,⟨(R u49 XfK 49),(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),(R u49 XfK 49),(R u49 XfK 49)⟩,⟨Xin,(zp false [17,20,24] [] 0 0 (by decide)),Xin,Xin⟩⟩,⟨⟨Xfv,(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),Xfv,Xfv⟩,⟨(R XkO u164 164),(zp true [26,55,59] [] 0 0 (by decide)),(R XkO u164 164),(R XkO u164 164)⟩,⟨XbJ,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u6 6) u30 30),XbJ,XbJ⟩,⟨XkP,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),XkP,XkP⟩⟩,⟨⟨Xbs,(zp true [14,59,62] [] 0 0 (by decide)),Xbs,Xbs⟩,⟨XkQ,Xxa,XkQ,XkQ⟩,⟨XkR,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),XkR,XkR⟩,⟨(R XkS u86 86),(R (R (zp false [24,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R XkS u86 86),(R XkS u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xkl 1),(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),(R u1 Xkl 1)⟩,⟨XkT,(zp true [19,26,59] [] 0 0 (by decide)),XkT,XkT⟩,⟨(R u8 XiP 8),(R (R (zp false [5,29] [40] 1 0 (by decide)) u6 6) u30 30),(R u8 XiP 8),(R u8 XiP 8)⟩,⟨(R (R XbC u64 64) u184 184),(R (R (zp false [9,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R XbC u64 64) u184 184),(R (R XbC u64 64) u184 184)⟩⟩,⟨⟨XkU,(R (R XwW u23 23) u87 87),XkU,XkU⟩,⟨XkV,(R (R XtR u23 23) u87 87),XkV,XkV⟩,⟨XkW,(zp false [53,57] [40] 1 0 (by decide)),XkW,XkW⟩,⟨XkX,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),XkX,XkX⟩⟩,⟨⟨Xbq,(zp true [11,31,38] [] 0 0 (by decide)),Xbq,Xbq⟩,⟨(R (R (R (R Xat u16 16) u30 30) u64 64) u160 160),(zp true [25,31,62] [] 0 0 (by decide)),(R (R (R (R Xat u16 16) u30 30) u64 64) u160 160),(R (R (R (R Xat u16 16) u30 30) u64 64) u160 160)⟩,⟨XkY,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u6 6) u92 92),XkY,XkY⟩,⟨XkZ,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u92 92),XkZ,XkZ⟩⟩,⟨⟨Xla,(zp true [14,25,37] [] 0 0 (by decide)),Xla,Xla⟩,⟨Xlb,(zp true [31,38,62] [] 0 0 (by decide)),Xlb,Xlb⟩,⟨Xkd,(R (R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u6 6) u30 30) u64 64) u128 128),Xkd,Xkd⟩,⟨Xlc,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xlc,Xlc⟩⟩⟩,⟨⟨⟨XyZ,(zp true [26,37] [32] 0 1 (by decide)),(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),XyZ⟩,⟨Xfr,Xxi,Xfr,Xfr⟩,⟨(R Xld u72 72),(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u128 128),(R Xld u72 72),(R Xld u72 72)⟩,⟨Xle,(R Xwj u30 30),Xle,Xle⟩⟩,⟨⟨Xft,(zp true [11,19,37] [] 0 0 (by decide)),Xft,Xft⟩,⟨XaW,(R (R XtD u23 23) u87 87),XaW,XaW⟩,⟨(R u109 XgH 109),(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),(R u109 XgH 109),(R u109 XgH 109)⟩,⟨(R u45 (R u29 Xhw 29) 45),(R (R XuS u16 16) u92 92),(R u45 (R u29 Xhw 29) 45),(R u45 (R u29 Xhw 29) 45)⟩⟩,⟨⟨Xlf,(zp true [11,37,59] [] 0 0 (by decide)),Xlf,Xlf⟩,⟨(R u113 Xlg 113),(zp true [25,55,62] [] 0 0 (by decide)),(R u113 Xlg 113),(R u113 Xlg 113)⟩,⟨Xdi,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u6 6) u16 16),Xdi,Xdi⟩,⟨Xlh,(zp false [17,53,57] [] 0 0 (by decide)),Xlh,Xlh⟩⟩,⟨⟨(R XfE u87 87),(zp true [14,31,38] [] 0 0 (by decide)),(R XfE u87 87),(R XfE u87 87)⟩,⟨Xli,(zp true [35,38,59] [] 0 0 (by decide)),Xli,Xli⟩,⟨Xlj,(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),Xlj,Xlj⟩,⟨(R (R Xlk u23 23) u87 87),(R (R Xvb u64 64) u128 128),(R (R Xlk u23 23) u87 87),(R (R Xlk u23 23) u87 87)⟩⟩⟩,⟨⟨⟨Xll,(zp true [31,62] [16] 0 0 (by decide)),Xll,Xll⟩,⟨(R Xdq u93 93),(R (zp true [21,25,59] [] 0 0 (by decide)) u86 86),(R Xdq u93 93),(R Xdq u93 93)⟩,⟨XfI,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),XfI,XfI⟩,⟨Xcp,(R (R (zp false [9,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xcp,Xcp⟩⟩,⟨⟨(R (R (R u8 (R Xlm u6 6) 8) u16 16) u136 136),(R (R XuB u23 23) u87 87),(R (R (R u8 (R Xlm u6 6) 8) u16 16) u136 136),(R (R (R u8 (R Xlm u6 6) 8) u16 16) u136 136)⟩,⟨(R (R (R u29 (R XaG u13 13) 29) u30 30) u157 157),(R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R u29 (R XaG u13 13) 29) u30 30) u157 157),(R (R (R u29 (R XaG u13 13) 29) u30 30) u157 157)⟩,⟨(R (R (R (R XeI u16 16) u46 46) u64 64) u176 176),(zp false [3,17,51] [] 0 0 (by decide)),(R (R (R (R XeI u16 16) u46 46) u64 64) u176 176),(R (R (R (R XeI u16 16) u46 46) u64 64) u176 176)⟩,⟨Xln,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Xln,Xln⟩⟩,⟨⟨(R (R (R XiK u13 13) u16 16) u143 143),(zp true [11,61,62] [] 0 0 (by decide)),(R (R (R XiK u13 13) u16 16) u143 143),(R (R (R XiK u13 13) u16 16) u143 143)⟩,⟨Xei,(zp true [26,37,38] [] 0 0 (by decide)),Xei,Xei⟩,⟨XcK,(R (zp false [5,20,23] [] 0 0 (by decide)) u6 6),XcK,XcK⟩,⟨Xlo,(zp false [20,23,24] [] 0 0 (by decide)),Xlo,Xlo⟩⟩,⟨⟨Xhp,(zp true [14,37,62] [] 0 0 (by decide)),Xhp,Xhp⟩,⟨Xlp,(zp true [37,38,62] [] 0 0 (by decide)),Xlp,Xlp⟩,⟨XfN,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),XfN,XfN⟩,⟨Xlq,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Xlq,Xlq⟩⟩⟩,⟨⟨⟨(R u8 Xlr 8),(zp true [38,47] [32] 0 1 (by decide)),(R u8 Xlr 8),(R u8 Xlr 8)⟩,⟨Xls,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),Xls,Xls⟩,⟨(R u43 (R u42 XeN 42) 43),(R (R (zp false [24,63] [40] 1 0 (by decide)) u64 64) u128 128),(R u43 (R u42 XeN 42) 43),(R u43 (R u42 XeN 42) 43)⟩,⟨Xeh,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Xeh,Xeh⟩⟩,⟨⟨Xit,Xvr,Xit,Xit⟩,⟨(R u29 Xae 29),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u23 23) u87 87),(R u29 Xae 29),(R u29 Xae 29)⟩,⟨Xlt,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xlt,Xlt⟩,⟨(R XiQ u128 128),(zp false [17,20,57] [] 0 0 (by decide)),(R XiQ u128 128),(R XiQ u128 128)⟩⟩,⟨⟨XdY,(R Xty u86 86),XdY,XdY⟩,⟨Xlu,(zp true [31,35,38] [] 0 0 (by decide)),Xlu,Xlu⟩,⟨Xgi,(R (zp false [5,23,57] [] 0 0 (by decide)) u6 6),Xgi,Xgi⟩,⟨Xaa,(R (zp false [20,29,39] [] 0 0 (by decide)) u30 30),Xaa,Xaa⟩⟩,⟨⟨Xlv,(R (R XtH u23 23) u87 87),Xlv,Xlv⟩,⟨Xlw,XvX,Xlw,Xlw⟩,⟨(R Xlx u87 87),(R (R Xwd u16 16) u30 30),(R Xlx u87 87),(R Xlx u87 87)⟩,⟨(R Xly u86 86),(R (R (R (R Xup u30 30) u64 64) u92 92) u128 128),(R Xly u86 86),(R Xly u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),bk65.1.1.1.1.1⟩,⟨XeO,(zp true [19,31,37] [] 0 0 (by decide)),XeO,XeO⟩,⟨Xhi,(R (zp false [5,39] [40] 1 0 (by decide)) u6 6),Xhi,Xhi⟩,⟨Xlz,(zp false [9,20,30] [] 0 0 (by decide)),Xlz,Xlz⟩⟩,⟨⟨XlA,(zp true [11,14,37] [] 0 0 (by decide)),XlA,XlA⟩,⟨(R Xfk u92 92),(R (R Xyb u23 23) u87 87),(R Xfk u92 92),(R Xfk u92 92)⟩,⟨Xdp,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u6 6) u16 16),Xdp,Xdp⟩,⟨XlB,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),XlB,XlB⟩⟩,⟨⟨XhZ,Xtt,XhZ,XhZ⟩,⟨Xax,(zp true [25,35,62] [] 0 0 (by decide)),Xax,Xax⟩,⟨Xgw,(R (zp false [5,9,53] [] 0 0 (by decide)) u6 6),Xgw,Xgw⟩,⟨XlC,(R (R (R XuX u64 64) u92 92) u128 128),XlC,XlC⟩⟩,⟨⟨XlD,XvV,XlD,XlD⟩,⟨XlE,(zp true [31,55,61] [] 0 0 (by decide)),XlE,XlE⟩,⟨XlF,(R (zp false [5,30,57] [] 0 0 (by decide)) u6 6),XlF,XlF⟩,⟨XlG,(R XvZ u92 92),XlG,XlG⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [26,61] [32] 0 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R (R (R XdT u72 72) u86 86) u87 87),(R (R (R Xwf u23 23) u86 86) u87 87),(R (R (R XdT u72 72) u86 86) u87 87),(R (R (R XdT u72 72) u86 86) u87 87)⟩,⟨(R u109 Xed 109),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u109 Xed 109),(R u109 Xed 109)⟩,⟨XeY,(R (R XtK u30 30) u92 92),XeY,XeY⟩⟩,⟨⟨(R (R XlH u72 72) u87 87),(zp true [11,19,61] [] 0 0 (by decide)),(R (R XlH u72 72) u87 87),(R (R XlH u72 72) u87 87)⟩,⟨Xba,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),Xba,Xba⟩,⟨(R (R XlI u78 78) u106 106),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R (R XlI u78 78) u106 106),(R (R XlI u78 78) u106 106)⟩,⟨XfW,(R (R XxI u16 16) u30 30),XfW,XfW⟩⟩,⟨⟨(R Xdf u92 92),(zp true [11,38,59] [] 0 0 (by decide)),(R Xdf u92 92),(R Xdf u92 92)⟩,⟨Xbm,(zp true [26,31,35] [] 0 0 (by decide)),Xbm,Xbm⟩,⟨XlJ,(R (zp false [5,17,20] [] 0 0 (by decide)) u6 6),XlJ,XlJ⟩,⟨Xfx,Xvn,Xfx,Xfx⟩⟩,⟨⟨(R Xee u87 87),Xvo,(R Xee u87 87),(R Xee u87 87)⟩,⟨XlK,XxL,XlK,XlK⟩,⟨XlL,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),XlL,XlL⟩,⟨XlM,(zp false [23,39,53] [] 0 0 (by decide)),XlM,XlM⟩⟩⟩,⟨⟨⟨Xjc,(zp true [35,47] [32] 0 1 (by decide)),Xjc,Xjc⟩,⟨XhG,(R Xur u86 86),XhG,XhG⟩,⟨XdK,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),XdK,XdK⟩,⟨XcT,(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),XcT,XcT⟩⟩,⟨⟨Xjt,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u23 23) u87 87),Xjt,Xjt⟩,⟨(R (R (R Xav u78 78) u86 86) u93 93),(R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R Xav u78 78) u86 86) u93 93),(R (R (R Xav u78 78) u86 86) u93 93)⟩,⟨(R XcX u128 128),(R (zp false [3,20,29] [] 0 0 (by decide)) u30 30),(R XcX u128 128),(R XcX u128 128)⟩,⟨(R XeT u128 128),(R (R (R XxZ u16 16) u64 64) u128 128),(R XeT u128 128),(R XeT u128 128)⟩⟩,⟨⟨XlN,(zp true [14,19,35] [] 0 0 (by decide)),XlN,XlN⟩,⟨XiA,(zp true [26,37,62] [] 0 0 (by decide)),XiA,XiA⟩,⟨Xdr,(R (zp false [5,20,30] [] 0 0 (by decide)) u6 6),Xdr,Xdr⟩,⟨XlO,(zp false [20,23,57] [] 0 0 (by decide)),XlO,XlO⟩⟩,⟨⟨XlP,(zp true [14,38,62] [] 0 0 (by decide)),XlP,XlP⟩,⟨(R XlQ u167 167),(zp true [37,55,61] [] 0 0 (by decide)),(R XlQ u167 167),(R XlQ u167 167)⟩,⟨(R XlR u23 23),(R (zp false [6,29,53] [] 0 0 (by decide)) u30 30),(R XlR u23 23),(R XlR u23 23)⟩,⟨XlS,(R (zp false [24,29,57] [] 0 0 (by decide)) u30 30),XlS,XlS⟩⟩⟩,⟨⟨⟨XlT,(zp true [47,61] [16] 1 0 (by decide)),XlT,XlT⟩,⟨Xfd,(R XxW u86 86),Xfd,Xfd⟩,⟨Xfq,(R (zp false [29,33] [40] 1 0 (by decide)) u30 30),Xfq,Xfq⟩,⟨XlU,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),XlU,XlU⟩⟩,⟨⟨(R XlV u106 106),Xuo,(R XlV u106 106),(R XlV u106 106)⟩,⟨Xah,(zp true [25,26,37] [] 0 0 (by decide)),Xah,Xah⟩,⟨XlW,(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u128 128),XlW,XlW⟩,⟨XlX,(R (zp false [17,23,29] [] 0 0 (by decide)) u30 30),XlX,XlX⟩⟩,⟨⟨(R (R XeA u72 72) u78 78),(R (R XtQ u23 23) u87 87),(R (R XeA u72 72) u78 78),(R (R XeA u72 72) u78 78)⟩,⟨Xdd,Xyq,Xdd,Xdd⟩,⟨XlY,(R (zp false [5,24,30] [] 0 0 (by decide)) u6 6),XlY,XlY⟩,⟨XlZ,(R (R (R (zp false [20,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XlZ,XlZ⟩⟩,⟨⟨(R XbW u92 92),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R XbW u92 92),(R XbW u92 92)⟩,⟨Xma,(zp true [55,61,62] [] 0 0 (by decide)),Xma,Xma⟩,⟨Xmb,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Xmb,Xmb⟩,⟨(R Xmc u86 86),(R (R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R Xmc u86 86),(R Xmc u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [22,62] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (R XyD u30 30) u64 64) u128 128),bk65.1.1.1.2.2.2⟩,⟨(R u8 Xmd 8),(zp true [19,31,61] [] 0 0 (by decide)),(R u8 Xmd 8),(R u8 Xmd 8)⟩,⟨Xme,(zp false [6,39] [46] 0 1 (by decide)),Xme,Xme⟩,⟨Xmf,(zp false [9,23,24] [] 0 0 (by decide)),Xmf,Xmf⟩⟩,⟨⟨Xmg,Xxp,Xmg,Xmg⟩,⟨Xmh,(R (R Xyu u23 23) u87 87),Xmh,Xmh⟩,⟨Xmi,(R (R (R (zp false [3,5,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xmi,Xmi⟩,⟨(R Xej u92 92),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30),(R Xej u92 92),(R Xej u92 92)⟩⟩,⟨⟨Xmj,Xwk,Xmj,Xmj⟩,⟨(R (R XaQ u92 92) u128 128),(zp true [25,37,62] [] 0 0 (by decide)),(R (R XaQ u92 92) u128 128),(R (R XaQ u92 92) u128 128)⟩,⟨Xmk,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u6 6) u16 16),Xmk,Xmk⟩,⟨Xem,(R (zp false [17,29,53] [] 0 0 (by decide)) u30 30),Xem,Xem⟩⟩,⟨⟨(R XcP u86 86),(zp true [14,26,35] [] 0 0 (by decide)),(R XcP u86 86),(R XcP u86 86)⟩,⟨Xml,(zp true [31,61,62] [] 0 0 (by decide)),Xml,Xml⟩,⟨Xmm,(R (zp false [5,39,53] [] 0 0 (by decide)) u6 6),Xmm,Xmm⟩,⟨Xmn,(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),Xmn,Xmn⟩⟩⟩,⟨⟨⟨Xcw,(zp true [31,35] [16] 1 0 (by decide)),Xcw,Xcw⟩,⟨(R u29 Xev 29),(R (R (R Xtq u23 23) u86 86) u87 87),(R u29 Xev 29),(R u29 Xev 29)⟩,⟨(R (R (R u42 (R XeG u41 41) 42) u46 46) u170 170),(R (zp false [17,29] [40] 1 0 (by decide)) u30 30),(R (R (R u42 (R XeG u41 41) 42) u46 46) u170 170),(R (R (R u42 (R XeG u41 41) 42) u46 46) u170 170)⟩,⟨(R u42 XfA 42),(R (R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R u42 XfA 42),(R u42 XfA 42)⟩⟩,⟨⟨(R (R Xil u72 72) u87 87),(R Xvm u86 86),(R (R Xil u72 72) u87 87),(R (R Xil u72 72) u87 87)⟩,⟨Xbe,(R (R XtW u23 23) u87 87),Xbe,Xbe⟩,⟨(R u45 XfF 45),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u45 XfF 45),(R u45 XfF 45)⟩,⟨(R (R (R Xes u46 46) u64 64) u190 190),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),(R (R (R Xes u46 46) u64 64) u190 190),(R (R (R Xes u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R XjK u92 92),(zp true [11,47,59] [] 0 0 (by decide)),(R XjK u92 92),(R XjK u92 92)⟩,⟨(R Xmo u106 106),XyG,(R Xmo u106 106),(R Xmo u106 106)⟩,⟨Xga,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u6 6) u30 30),Xga,Xga⟩,⟨Xmp,(R (R (R Xuj u64 64) u92 92) u128 128),Xmp,Xmp⟩⟩,⟨⟨Xmq,(zp true [14,35,55] [] 0 0 (by decide)),Xmq,Xmq⟩,⟨Xmr,Xyc,Xmr,Xmr⟩,⟨XjF,(R (zp false [6,18,29] [] 0 0 (by decide)) u30 30),XjF,XjF⟩,⟨Xms,(R (R Xww u64 64) u128 128),Xms,Xms⟩⟩⟩,⟨⟨⟨Xhu,(zp true [35,62] [32] 0 1 (by decide)),Xhu,Xhu⟩,⟨Xmt,(R Xtu u86 86),Xmt,Xmt⟩,⟨Xmu,(zp false [23,51] [40] 1 0 (by decide)),Xmu,Xmu⟩,⟨(R Xmv u106 106),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R Xmv u106 106),(R Xmv u106 106)⟩⟩,⟨⟨XfB,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87),XfB,XfB⟩,⟨(R (R Xmw u78 78) u86 86),(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xmw u78 78) u86 86),(R (R Xmw u78 78) u86 86)⟩,⟨(R XdD u128 128),(R (R Xun u64 64) u128 128),(R XdD u128 128),(R XdD u128 128)⟩,⟨(R (R XhD u64 64) u191 191),XvA,(R (R XhD u64 64) u191 191),(R (R XhD u64 64) u191 191)⟩⟩,⟨⟨Xhc,(R Xvw u86 86),Xhc,Xhc⟩,⟨Xmx,(zp true [26,47,55] [] 0 0 (by decide)),Xmx,Xmx⟩,⟨Xmy,(R (zp false [5,20,57] [] 0 0 (by decide)) u6 6),Xmy,Xmy⟩,⟨Xmz,(zp false [20,24,53] [] 0 0 (by decide)),Xmz,Xmz⟩⟩,⟨⟨XmA,(zp true [14,55,59] [] 0 0 (by decide)),XmA,XmA⟩,⟨XmB,(zp true [37,61,62] [] 0 0 (by decide)),XmB,XmB⟩,⟨Xgx,(R (R (zp false [6,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xgx,Xgx⟩,⟨XmC,(zp false [24,30,54] [] 0 0 (by decide)),XmC,XmC⟩⟩⟩,⟨⟨⟨(R XmD u72 72),(zp true [55,59] [32] 0 1 (by decide)),(R XmD u72 72),(R XmD u72 72)⟩,⟨(R Xhl u92 92),(R Xyp u86 86),(R Xhl u92 92),(R Xhl u92 92)⟩,⟨XdS,(R (zp false [29,53] [46] 0 1 (by decide)) u30 30),XdS,XdS⟩,⟨Xdb,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Xdb,Xdb⟩⟩,⟨⟨XiV,(zp true [11,26,38] [] 0 0 (by decide)),XiV,XiV⟩,⟨(R (R Xal u87 87) u93 93),XxC,(R (R Xal u87 87) u93 93),(R (R Xal u87 87) u93 93)⟩,⟨XmE,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u6 6) u16 16),XmE,XmE⟩,⟨Xab,(zp false [17,23,57] [] 0 0 (by decide)),Xab,Xab⟩⟩,⟨⟨(R u49 XmF 49),(R (R XwF u23 23) u87 87),(R u49 XmF 49),(R u49 XmF 49)⟩,⟨XmG,(zp true [31,37,55] [] 0 0 (by decide)),XmG,XmG⟩,⟨XcS,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u6 6) u92 92),XcS,XcS⟩,⟨XmH,(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u128 128),XmH,XmH⟩⟩,⟨⟨XmI,(zp true [19,25,35] [] 0 0 (by decide)),XmI,XmI⟩,⟨(R u8 Xey 8),(R (zp false [5,9] [46] 0 1 (by decide)) u6 6),(R u8 Xey 8),(R u8 Xey 8)⟩,⟨XmJ,(zp false [9,17,20] [] 0 0 (by decide)),XmJ,XmJ⟩,⟨(R (R XmK u23 23) u87 87),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R (R XmK u23 23) u87 87),(R (R XmK u23 23) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),bk1.1.1.1.2.1⟩,⟨(R (R XmL u86 86) u93 93),(zp true [19,26,35] [] 0 0 (by decide)),(R (R XmL u86 86) u93 93),(R (R XmL u86 86) u93 93)⟩,⟨(R u8 XmM 8),(R (zp false [5,24] [40] 1 0 (by decide)) u6 6),(R u8 XmM 8),(R u8 XmM 8)⟩,⟨(R XhA u184 184),(zp false [9,17,39] [] 0 0 (by decide)),(R XhA u184 184),(R XhA u184 184)⟩⟩,⟨⟨(R XgZ u72 72),(zp true [59,62] [32] 0 1 (by decide)),(R XgZ u72 72),(R XgZ u72 72)⟩,⟨XfG,(R XuU u86 86),XfG,XfG⟩,⟨XgC,(zp false [33,53] [40] 1 0 (by decide)),XgC,XgC⟩,⟨XfO,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),XfO,XfO⟩⟩,⟨⟨XmN,(zp true [11,26,62] [] 0 0 (by decide)),XmN,XmN⟩,⟨XaT,(zp true [25,31,55] [] 0 0 (by decide)),XaT,XaT⟩,⟨Xid,(R (zp false [5,9,20] [] 0 0 (by decide)) u6 6),Xid,Xid⟩,⟨XmO,(zp false [17,24,53] [] 0 0 (by decide)),XmO,XmO⟩⟩,⟨⟨(R u113 XmP 113),Xyt,(R u113 XmP 113),(R u113 XmP 113)⟩,⟨XmQ,(zp true [31,38,55] [] 0 0 (by decide)),XmQ,XmQ⟩,⟨Xjx,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u6 6) u30 30),Xjx,Xjx⟩,⟨XmR,(zp false [23,24,30] [] 0 0 (by decide)),XmR,XmR⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [26,31] [16] 1 0 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u8 XmS 8),(zp true [19,37,47] [] 0 0 (by decide)),(R u8 XmS 8),(R u8 XmS 8)⟩,⟨XmT,(R (zp false [9,29] [40] 1 0 (by decide)) u30 30),XmT,XmT⟩,⟨(R XmU u128 128),(zp false [9,23,57] [] 0 0 (by decide)),(R XmU u128 128),(R XmU u128 128)⟩⟩,⟨⟨(R (R (R XmV u72 72) u78 78) u86 86),(zp true [11,19,26] [] 0 0 (by decide)),(R (R (R XmV u72 72) u78 78) u86 86),(R (R (R XmV u72 72) u78 78) u86 86)⟩,⟨Xac,(R (R XvW u23 23) u87 87),Xac,Xac⟩,⟨Xip,(zp false [3,6,57] [] 0 0 (by decide)),Xip,Xip⟩,⟨XgT,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u30 30) u92 92),XgT,XgT⟩⟩,⟨⟨(R (R XgU u16 16) u140 140),(zp true [11,37,38] [] 0 0 (by decide)),(R (R XgU u16 16) u140 140),(R (R XgU u16 16) u140 140)⟩,⟨(R u49 XmW 49),Xvu,(R u49 XmW 49),(R u49 XmW 49)⟩,⟨XmX,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u6 6) u16 16) u30 30),XmX,XmX⟩,⟨Xgu,(zp false [17,33,39] [] 0 0 (by decide)),Xgu,Xgu⟩⟩,⟨⟨(R XmY u23 23),XxN,(R XmY u23 23),(R XmY u23 23)⟩,⟨(R (R (R XmZ u6 6) u46 46) u166 166),(zp true [35,37,62] [] 0 0 (by decide)),(R (R (R XmZ u6 6) u46 46) u166 166),(R (R (R XmZ u6 6) u46 46) u166 166)⟩,⟨Xna,(R (R (R (zp false [5,53,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xna,Xna⟩,⟨Xnb,(zp false [23,30,33] [] 0 0 (by decide)),Xnb,Xnb⟩⟩⟩,⟨⟨⟨Xnc,(zp true [31,47] [32] 0 1 (by decide)),Xnc,Xnc⟩,⟨(R Xhe u93 93),(R Xvd u86 86),(R Xhe u93 93),(R Xhe u93 93)⟩,⟨Xho,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Xho,Xho⟩,⟨(R u42 Xeb 42),(zp false [9,30,53] [] 0 0 (by decide)),(R u42 Xeb 42),(R u42 Xeb 42)⟩⟩,⟨⟨(R (R (R u8 (R Xnd u6 6) 8) u16 16) u136 136),(R XvE u86 86),(R (R (R u8 (R Xnd u6 6) 8) u16 16) u136 136),(R (R (R u8 (R Xnd u6 6) 8) u16 16) u136 136)⟩,⟨Xne,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u23 23) u87 87),Xne,Xne⟩,⟨Xgn,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xgn,Xgn⟩,⟨Xnf,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Xnf,Xnf⟩⟩,⟨⟨Xcd,(zp true [11,55,62] [] 0 0 (by decide)),Xcd,Xcd⟩,⟨XbS,Xwm,XbS,XbS⟩,⟨XgD,(R (R (R (zp false [5,17,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),XgD,XgD⟩,⟨Xfj,(zp false [18,33,39] [] 0 0 (by decide)),Xfj,Xfj⟩⟩,⟨⟨XcW,(zp true [14,37,55] [] 0 0 (by decide)),XcW,XcW⟩,⟨XiI,(zp true [37,38,55] [] 0 0 (by decide)),XiI,XiI⟩,⟨(R Xng u86 86),(R (R Xxf u64 64) u128 128),(R Xng u86 86),(R Xng u86 86)⟩,⟨Xnh,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u92 92),Xnh,Xnh⟩⟩⟩,⟨⟨⟨(R u8 Xni 8),(zp true [37,62] [16] 0 0 (by decide)),(R u8 Xni 8),(R u8 Xni 8)⟩,⟨Xcn,(R Xvg u86 86),Xcn,Xcn⟩,⟨Xgt,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u128 128),Xgt,Xgt⟩,⟨(R XhQ u106 106),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R XhQ u106 106),(R XhQ u106 106)⟩⟩,⟨⟨(R u42 (R u14 Xnj 14) 42),(zp true [11,25,35] [] 0 0 (by decide)),(R u42 (R u14 Xnj 14) 42),(R u42 (R u14 Xnj 14) 42)⟩,⟨XaC,(R (R XuG u23 23) u87 87),XaC,XaC⟩,⟨XhU,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),XhU,XhU⟩,⟨Xcj,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Xcj,Xcj⟩⟩,⟨⟨XhE,(R XvQ u86 86),XhE,XhE⟩,⟨(R Xcx u164 164),Xud,(R Xcx u164 164),(R Xcx u164 164)⟩,⟨Xea,(R (zp false [5,23,30] [] 0 0 (by decide)) u6 6),Xea,Xea⟩,⟨XbY,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),XbY,XbY⟩⟩,⟨⟨XdL,(zp true [14,61,62] [] 0 0 (by decide)),XdL,XdL⟩,⟨XbE,(zp true [38,55,62] [] 0 0 (by decide)),XbE,XbE⟩,⟨(R Xnk u87 87),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R Xnk u87 87),(R Xnk u87 87)⟩,⟨(R Xnl u86 86),(R (R Xyj u30 30) u92 92),(R Xnl u86 86),(R Xnl u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨Xko,(R (R (zp true [22,55] [16] 0 0 (by decide)) u23 23) u87 87),(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),Xko⟩,⟨Xnm,(zp true [19,26,61] [] 0 0 (by decide)),Xnm,Xnm⟩,⟨(R u8 XcN 8),(R (zp false [5,30] [40] 1 0 (by decide)) u6 6),(R u8 XcN 8),(R u8 XcN 8)⟩,⟨XdV,(zp false [9,20,23] [] 0 0 (by decide)),XdV,XdV⟩⟩,⟨⟨Xnn,Xyr,Xnn,Xnn⟩,⟨(R XgP u92 92),(R (R Xvk u23 23) u87 87),(R XgP u92 92),(R XgP u92 92)⟩,⟨XeV,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),XeV,XeV⟩,⟨(R (R Xkk u64 64) u188 188),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Xkk u64 64) u188 188),(R (R Xkk u64 64) u188 188)⟩⟩,⟨⟨XdJ,Xxz,XdJ,XdJ⟩,⟨(R (R (R (R XaI u16 16) u30 30) u64 64) u160 160),(zp true [25,35,55] [] 0 0 (by decide)),(R (R (R (R XaI u16 16) u30 30) u64 64) u160 160),(R (R (R (R XaI u16 16) u30 30) u64 64) u160 160)⟩,⟨Xno,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u6 6) u30 30),Xno,Xno⟩,⟨Xnp,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Xnp,Xnp⟩⟩,⟨⟨Xnq,(zp true [14,25,38] [] 0 0 (by decide)),Xnq,Xnq⟩,⟨XdP,(zp true [31,47,55] [] 0 0 (by decide)),XdP,XdP⟩,⟨XbQ,(R (zp false [5,30,33] [] 0 0 (by decide)) u6 6),XbQ,XbQ⟩,⟨Xnr,(R (R Xyx u30 30) u92 92),Xnr,Xnr⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R (R (R Xhz u72 72) u86 86) u87 87),(zp true [19,59,61] [] 0 0 (by decide)),(R (R (R Xhz u72 72) u86 86) u87 87),(R (R (R Xhz u72 72) u86 86) u87 87)⟩,⟨(R Xns u72 72),(R (R (zp false [9,63] [46] 0 1 (by decide)) u64 64) u128 128),(R Xns u72 72),(R Xns u72 72)⟩,⟨XiO,(zp false [9,24,53] [] 0 0 (by decide)),XiO,XiO⟩⟩,⟨⟨(R u8 XhB 8),(zp true [11,19,38] [] 0 0 (by decide)),(R u8 XhB 8),(R u8 XhB 8)⟩,⟨Xaf,(R (R XuZ u23 23) u87 87),Xaf,Xaf⟩,⟨Xnt,(zp false [3,9,54] [] 0 0 (by decide)),Xnt,Xnt⟩,⟨XjJ,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),XjJ,XjJ⟩⟩,⟨⟨Xnu,(zp true [11,37,61] [] 0 0 (by decide)),Xnu,Xnu⟩,⟨(R u113 Xnv 113),(zp true [25,59,61] [] 0 0 (by decide)),(R u113 Xnv 113),(R u113 Xnv 113)⟩,⟨Xnw,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u6 6) u16 16),Xnw,Xnw⟩,⟨Xnx,(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xnx,Xnx⟩⟩,⟨⟨(R XhM u87 87),(zp true [14,31,55] [] 0 0 (by decide)),(R XhM u87 87),(R XhM u87 87)⟩,⟨Xny,Xwq,Xny,Xny⟩,⟨Xnz,(R (R (zp false [6,9,63] [] 0 0 (by decide)) u64 64) u128 128),Xnz,Xnz⟩,⟨(R (R XnA u23 23) u87 87),(zp false [23,33,39] [] 0 0 (by decide)),(R (R XnA u23 23) u87 87),(R (R XnA u23 23) u87 87)⟩⟩⟩,⟨⟨⟨XnB,(zp true [31,62] [32] 0 0 (by decide)),XnB,XnB⟩,⟨Xfy,(R Xvt u86 86),Xfy,Xfy⟩,⟨XhS,(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u128 128),XhS,XhS⟩,⟨XeE,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),XeE,XeE⟩⟩,⟨⟨XnC,(R (R XvY u23 23) u87 87),XnC,XnC⟩,⟨(R (R (R u29 (R XaX u13 13) 29) u30 30) u157 157),(R (R (zp true [22,37,55] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R u29 (R XaX u13 13) 29) u30 30) u157 157),(R (R (R u29 (R XaX u13 13) 29) u30 30) u157 157)⟩,⟨(R (R (R (R XgO u16 16) u46 46) u64 64) u176 176),(R (R Xyh u64 64) u128 128),(R (R (R (R XgO u16 16) u46 46) u64 64) u176 176),(R (R (R (R XgO u16 16) u46 46) u64 64) u176 176)⟩,⟨XnD,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XnD,XnD⟩⟩,⟨⟨(R (R XcH u16 16) u143 143),(R (R XtL u23 23) u87 87),(R (R XcH u16 16) u143 143),(R (R XcH u16 16) u143 143)⟩,⟨XnE,(zp true [26,37,47] [] 0 0 (by decide)),XnE,XnE⟩,⟨XeX,(R (zp false [5,20,24] [] 0 0 (by decide)) u6 6),XeX,XeX⟩,⟨XfL,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),XfL,XfL⟩⟩,⟨⟨XjB,(zp true [14,38,55] [] 0 0 (by decide)),XjB,XjB⟩,⟨XnF,(zp true [37,47,55] [] 0 0 (by decide)),XnF,XnF⟩,⟨XdN,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),XdN,XdN⟩,⟨XnG,(R (R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),XnG,XnG⟩⟩⟩,⟨⟨⟨Xca,(zp true [47,55] [32] 0 1 (by decide)),Xca,Xca⟩,⟨XgI,(R (zp true [21,37,61] [] 0 0 (by decide)) u86 86),XgI,XgI⟩,⟨(R u43 (R u42 XgV 42) 43),(R (R (zp false [24,63] [46] 0 1 (by decide)) u64 64) u128 128),(R u43 (R u42 XgV 42) 43),(R u43 (R u42 XgV 42) 43)⟩,⟨Xgp,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Xgp,Xgp⟩⟩,⟨⟨(R XnH u78 78),(zp true [11,25,55] [] 0 0 (by decide)),(R XnH u78 78),(R XnH u78 78)⟩,⟨(R u29 Xas 29),(R (R XyT u23 23) u87 87),(R u29 Xas 29),(R u29 Xas 29)⟩,⟨XnI,(zp false [3,33,39] [] 0 0 (by decide)),XnI,XnI⟩,⟨(R XcO u128 128),(R (R (zp false [17,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R XcO u128 128),(R XcO u128 128)⟩⟩,⟨⟨(R (R Xgf u72 72) u78 78),(R XuT u86 86),(R (R Xgf u72 72) u78 78),(R (R Xgf u72 72) u78 78)⟩,⟨XnJ,(zp true [31,35,47] [] 0 0 (by decide)),XnJ,XnJ⟩,⟨Xir,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xir,Xir⟩,⟨XnK,(R (zp false [20,29,51] [] 0 0 (by decide)) u30 30),XnK,XnK⟩⟩,⟨⟨Xic,(R (R Xvc u23 23) u87 87),Xic,Xic⟩,⟨XnL,(zp true [47,55,62] [] 0 0 (by decide)),XnL,XnL⟩,⟨(R XnM u87 87),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),(R XnM u87 87),(R XnM u87 87)⟩,⟨(R XnN u86 86),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),(R XnN u86 86),(R XnN u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [29,53,57] [] 0 0 (by decide)) u30 30),bk65.1.1.1.1.2.2⟩,⟨XnO,(zp true [19,31,38] [] 0 0 (by decide)),XnO,XnO⟩,⟨Xju,(R (zp false [5,53] [40] 1 0 (by decide)) u6 6),Xju,Xju⟩,⟨Xgb,(zp false [9,20,53] [] 0 0 (by decide)),Xgb,Xgb⟩⟩,⟨⟨Xjl,(zp true [11,14,38] [] 0 0 (by decide)),Xjl,Xjl⟩,⟨(R Xhr u92 92),(R (R Xug u23 23) u87 87),(R Xhr u92 92),(R Xhr u92 92)⟩,⟨Xfw,(R (zp false [3,5,23] [] 0 0 (by decide)) u6 6),Xfw,Xfw⟩,⟨(R XfP u128 128),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R XfP u128 128),(R XfP u128 128)⟩⟩,⟨⟨XbU,XuO,XbU,XbU⟩,⟨XaM,(zp true [25,37,38] [] 0 0 (by decide)),XaM,XaM⟩,⟨XiF,(R (zp false [5,9,57] [] 0 0 (by decide)) u6 6),XiF,XiF⟩,⟨XnP,(R (zp false [17,29,33] [] 0 0 (by decide)) u30 30),XnP,XnP⟩⟩,⟨⟨XnQ,Xxr,XnQ,XnQ⟩,⟨XnR,XyL,XnR,XnR⟩,⟨Xeg,(R (R (R (zp false [5,30,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xeg,Xeg⟩,⟨XnS,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),XnS,XnS⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [26,62] [16] 0 0 (by decide)),(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),bk1.1.2.1.1.2.1⟩,⟨(R (R XfZ u72 72) u87 87),(R (R (R XxA u23 23) u86 86) u87 87),(R (R XfZ u72 72) u87 87),(R (R XfZ u72 72) u87 87)⟩,⟨(R u109 Xgl 109),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u109 Xgl 109),(R u109 Xgl 109)⟩,⟨Xhg,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Xhg,Xhg⟩⟩,⟨⟨(R XnT u72 72),(R (R (R Xwr u23 23) u86 86) u87 87),(R XnT u72 72),(R XnT u72 72)⟩,⟨Xaj,(R (R Xwt u23 23) u87 87),Xaj,Xaj⟩,⟨(R u45 Xhk 45),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R u45 Xhk 45),(R u45 Xhk 45)⟩,⟨Xig,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),Xig,Xig⟩⟩,⟨⟨XnU,(zp true [11,38,61] [] 0 0 (by decide)),XnU,XnU⟩,⟨Xbo,(zp true [26,31,37] [] 0 0 (by decide)),Xbo,Xbo⟩,⟨XjO,(R (zp false [5,17,23] [] 0 0 (by decide)) u6 6),XjO,XjO⟩,⟨XnV,(R (R XwJ u64 64) u128 128),XnV,XnV⟩⟩,⟨⟨Xgm,(zp true [14,35,37] [] 0 0 (by decide)),Xgm,Xgm⟩,⟨XnW,XtS,XnW,XnW⟩,⟨Xda,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Xda,Xda⟩,⟨XnX,(zp false [23,39,54] [] 0 0 (by decide)),XnX,XnX⟩⟩⟩,⟨⟨⟨Xdc,(zp true [35,55] [32] 0 1 (by decide)),Xdc,Xdc⟩,⟨XnY,(R XvN u86 86),XnY,XnY⟩,⟨XnZ,(R Xwu u30 30),XnZ,XnZ⟩,⟨Xff,(R (R Xua u64 64) u128 128),Xff,Xff⟩⟩,⟨⟨Xoa,(R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u87 87),Xoa,Xoa⟩,⟨(R (R XaK u78 78) u93 93),(R (R XwL u23 23) u87 87),(R (R XaK u78 78) u93 93),(R (R XaK u78 78) u93 93)⟩,⟨Xfi,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Xfi,Xfi⟩,⟨(R Xhb u128 128),(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Xhb u128 128),(R Xhb u128 128)⟩⟩,⟨⟨Xob,(zp true [14,19,61] [] 0 0 (by decide)),Xob,Xob⟩,⟨Xoc,(zp true [26,38,47] [] 0 0 (by decide)),Xoc,Xoc⟩,⟨Xod,(R (zp false [5,20,33] [] 0 0 (by decide)) u6 6),Xod,Xod⟩,⟨Xoe,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xoe,Xoe⟩⟩,⟨⟨XhT,XvG,XhT,XhT⟩,⟨(R Xjm u167 167),(zp true [37,55,62] [] 0 0 (by decide)),(R Xjm u167 167),(R Xjm u167 167)⟩,⟨Xie,(R (zp false [6,29,57] [] 0 0 (by decide)) u30 30),Xie,Xie⟩,⟨(R (R Xof u23 23) u87 87),(R (R (R Xvs u30 30) u64 64) u128 128),(R (R Xof u23 23) u87 87),(R (R Xof u23 23) u87 87)⟩⟩⟩,⟨⟨⟨Xgy,(zp true [47,61] [32] 0 0 (by decide)),Xgy,Xgy⟩,⟨Xog,(R Xuc u86 86),Xog,Xog⟩,⟨Xhy,(R (zp false [29,39] [40] 1 0 (by decide)) u30 30),Xhy,Xhy⟩,⟨XeJ,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),XeJ,XeJ⟩⟩,⟨⟨(R (R XeF u78 78) u106 106),XvK,(R (R XeF u78 78) u106 106),(R (R XeF u78 78) u106 106)⟩,⟨Xaw,(zp true [25,26,38] [] 0 0 (by decide)),Xaw,Xaw⟩,⟨Xoh,(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xoh,Xoh⟩,⟨Xaa,(zp false [17,23,30] [] 0 0 (by decide)),Xaa,Xaa⟩⟩,⟨⟨(R (R XgG u72 72) u78 78),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),(R (R XgG u72 72) u78 78),(R (R XgG u72 72) u78 78)⟩,⟨Xfo,Xuv,Xfo,Xfo⟩,⟨XgJ,(R (zp false [5,24,53] [] 0 0 (by decide)) u6 6),XgJ,XgJ⟩,⟨Xoi,(zp false [20,30,53] [] 0 0 (by decide)),Xoi,Xoi⟩⟩,⟨⟨(R Xoj u92 92),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u87 87),(R Xoj u92 92),(R Xoj u92 92)⟩,⟨(R u8 Xim 8),(zp true [59,61,62] [] 0 0 (by decide)),(R u8 Xim 8),(R u8 Xim 8)⟩,⟨Xok,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Xok,Xok⟩,⟨(R Xol u86 86),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R Xol u86 86),(R Xol u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),(zp false [30,33,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Xom,(zp true [19,31,62] [] 0 0 (by decide)),Xom,Xom⟩,⟨XfC,(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u128 128),XfC,XfC⟩,⟨Xon,(R Xts u92 92),Xon,Xon⟩⟩,⟨⟨Xoo,XyM,Xoo,Xoo⟩,⟨XdE,(R (R Xuz u23 23) u87 87),XdE,XdE⟩,⟨XbH,(zp false [3,6,9] [] 0 0 (by decide)),XbH,XbH⟩,⟨(R (R Xgr u92 92) u128 128),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R (R Xgr u92 92) u128 128),(R (R Xgr u92 92) u128 128)⟩⟩,⟨⟨Xop,(zp true [11,35,55] [] 0 0 (by decide)),Xop,Xop⟩,⟨(R (R Xbh u92 92) u128 128),(zp true [25,38,61] [] 0 0 (by decide)),(R (R Xbh u92 92) u128 128),(R (R Xbh u92 92) u128 128)⟩,⟨XgX,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u6 6) u16 16),XgX,XgX⟩,⟨Xoq,(R (zp false [17,29,57] [] 0 0 (by decide)) u30 30),Xoq,Xoq⟩⟩,⟨⟨Xor,(zp true [14,26,37] [] 0 0 (by decide)),Xor,Xor⟩,⟨Xos,(zp true [35,37,38] [] 0 0 (by decide)),Xos,Xos⟩,⟨Xot,(R (R (R (zp false [5,39,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xot,Xot⟩,⟨Xou,(R (zp false [23,29,51] [] 0 0 (by decide)) u30 30),Xou,Xou⟩⟩⟩,⟨⟨⟨XeK,(zp true [31,35] [32] 0 1 (by decide)),XeK,XeK⟩,⟨XiM,(R (R (R XuK u23 23) u86 86) u87 87),XiM,XiM⟩,⟨(R (R (R u42 (R XgM u41 41) 42) u46 46) u170 170),(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),(R (R (R u42 (R XgM u41 41) 42) u46 46) u170 170),(R (R (R u42 (R XgM u41 41) 42) u46 46) u170 170)⟩,⟨(R u42 Xov 42),(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),(R u42 Xov 42),(R u42 Xov 42)⟩⟩,⟨⟨(R u8 Xow 8),(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),(R u8 Xow 8),(R u8 Xow 8)⟩,⟨Xan,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u23 23) u87 87),Xan,Xan⟩,⟨(R u109 XhN 109),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),(R u109 XhN 109),(R u109 XhN 109)⟩,⟨(R (R (R (R XgA u30 30) u46 46) u64 64) u190 190),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30),(R (R (R (R XgA u30 30) u46 46) u64 64) u190 190),(R (R (R (R XgA u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨(R Xbx u92 92),XxE,(R Xbx u92 92),(R Xbx u92 92)⟩,⟨Xox,Xtv,Xox,Xox⟩,⟨Xoy,(R (zp false [5,17,30] [] 0 0 (by decide)) u6 6),Xoy,Xoy⟩,⟨Xgh,(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),Xgh,Xgh⟩⟩,⟨⟨XeH,(zp true [14,35,59] [] 0 0 (by decide)),XeH,XeH⟩,⟨Xoz,(zp true [35,55,62] [] 0 0 (by decide)),Xoz,Xoz⟩,⟨XdF,(zp false [6,18,53] [] 0 0 (by decide)),XdF,XdF⟩,⟨XoA,(zp false [23,53,54] [] 0 0 (by decide)),XoA,XoA⟩⟩⟩,⟨⟨⟨XjH,(zp true [37,47] [32] 0 1 (by decide)),XjH,XjH⟩,⟨XoB,(R XuP u86 86),XoB,XoB⟩,⟨Xia,(zp false [23,51] [46] 0 1 (by decide)),Xia,Xia⟩,⟨XoC,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),XoC,XoC⟩⟩,⟨⟨(R u42 (R u14 XhJ 14) 42),(R (R Xva u23 23) u87 87),(R u42 (R u14 XhJ 14) 42),(R u42 (R u14 XhJ 14) 42)⟩,⟨Xaz,(R (R Xum u23 23) u87 87),Xaz,Xaz⟩,⟨XoD,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),XoD,XoD⟩,⟨(R (R XjS u64 64) u191 191),(zp false [17,18,30] [] 0 0 (by decide)),(R (R XjS u64 64) u191 191),(R (R XjS u64 64) u191 191)⟩⟩,⟨⟨Xjo,(R XwU u86 86),Xjo,Xjo⟩,⟨XoE,Xvh,XoE,XoE⟩,⟨Xfz,(R (R (R (zp false [5,20,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xfz,Xfz⟩,⟨Xkj,(R (R (zp false [20,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xkj,Xkj⟩⟩,⟨⟨XoF,Xyy,XoF,XoF⟩,⟨Xfu,(zp true [38,47,55] [] 0 0 (by decide)),Xfu,Xfu⟩,⟨XiG,(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),XiG,XiG⟩,⟨(R (R (R Xbn u23 23) u86 86) u87 87),(R (R XwP u64 64) u128 128),(R (R (R Xbn u23 23) u86 86) u87 87),(R (R (R Xbn u23 23) u86 86) u87 87)⟩⟩⟩,⟨⟨⟨(R XoG u72 72),(zp true [55,61] [32] 0 1 (by decide)),(R XoG u72 72),(R XoG u72 72)⟩,⟨(R Xjw u92 92),(R XvR u86 86),(R Xjw u92 92),(R Xjw u92 92)⟩,⟨XfY,(R (zp false [29,57] [40] 1 0 (by decide)) u30 30),XfY,XfY⟩,⟨Xfm,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Xfm,Xfm⟩⟩,⟨⟨XcU,Xxg,XcU,XcU⟩,⟨(R (R XaA u87 87) u93 93),XtJ,(R (R XaA u87 87) u93 93),(R (R XaA u87 87) u93 93)⟩,⟨XoH,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u6 6) u30 30),XoH,XoH⟩,⟨XoI,(R (R XyN u64 64) u128 128),XoI,XoI⟩⟩,⟨⟨(R u49 XoJ 49),(R (R Xya u23 23) u87 87),(R u49 XoJ 49),(R u49 XoJ 49)⟩,⟨Xhv,(zp true [31,37,59] [] 0 0 (by decide)),Xhv,Xhv⟩,⟨Xfe,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u6 6) u92 92),Xfe,Xfe⟩,⟨(R XoK u86 86),(zp false [20,53,57] [] 0 0 (by decide)),(R XoK u86 86),(R XoK u86 86)⟩⟩,⟨⟨(R XiE u23 23),(zp true [19,25,55] [] 0 0 (by decide)),(R XiE u23 23),(R XiE u23 23)⟩,⟨XoL,(R (R (zp false [5,15] [40] 1 0 (by decide)) u6 6) u16 16),XoL,XoL⟩,⟨Xfs,(zp false [9,17,23] [] 0 0 (by decide)),Xfs,Xfs⟩,⟨(R (R XoM u23 23) u87 87),(R (R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R XoM u23 23) u87 87),(R (R XoM u23 23) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [29,33,53] [] 0 0 (by decide)) u30 30),bk1.1.1.2.1.2.1⟩,⟨(R (R XoN u87 87) u93 93),(zp true [19,26,37] [] 0 0 (by decide)),(R (R XoN u87 87) u93 93),(R (R XoN u87 87) u93 93)⟩,⟨(R u8 XoO 8),(R (R (zp false [5,27] [40] 1 0 (by decide)) u6 6) u92 92),(R u8 XoO 8),(R u8 XoO 8)⟩,⟨(R (R XoP u64 64) u184 184),(zp false [9,17,53] [] 0 0 (by decide)),(R (R XoP u64 64) u184 184),(R (R XoP u64 64) u184 184)⟩⟩,⟨⟨XoQ,(zp true [61,62] [32] 0 1 (by decide)),XoQ,XoQ⟩,⟨XhO,(R Xwp u86 86),XhO,XhO⟩,⟨XiL,(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),XiL,XiL⟩,⟨XoR,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),XoR,XoR⟩⟩,⟨⟨XhR,Xwe,XhR,XhR⟩,⟨XoS,Xve,XoS,XoS⟩,⟨XoT,(R (zp false [5,9,23] [] 0 0 (by decide)) u6 6),XoT,XoT⟩,⟨XoU,(zp false [17,24,57] [] 0 0 (by decide)),XoU,XoU⟩⟩,⟨⟨XoV,(zp true [14,25,31] [] 0 0 (by decide)),XoV,XoV⟩,⟨XoW,(zp true [31,38,59] [] 0 0 (by decide)),XoW,XoW⟩,⟨Xdy,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u6 6) u30 30),Xdy,Xdy⟩,⟨XoX,(zp false [23,24,53] [] 0 0 (by decide)),XoX,XoX⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [26,31] [32] 0 1 (by decide)),(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk65.1.2.1.1.1⟩,⟨(R u8 Xdh 8),(zp true [19,37,62] [] 0 0 (by decide)),(R u8 Xdh 8),(R u8 Xdh 8)⟩,⟨(R XoY u72 72),(zp false [9,33] [40] 1 0 (by decide)),(R XoY u72 72),(R XoY u72 72)⟩,⟨XoZ,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u128 128),XoZ,XoZ⟩⟩,⟨⟨(R (R Xpa u78 78) u86 86),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Xpa u78 78) u86 86),(R (R Xpa u78 78) u86 86)⟩,⟨Xaq,(R (R Xxs u23 23) u87 87),Xaq,Xaq⟩,⟨Xcl,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),Xcl,Xcl⟩,⟨(R u45 (R u29 Xje 29) 45),(R (R Xtx u16 16) u92 92),(R u45 (R u29 Xje 29) 45),(R u45 (R u29 Xje 29) 45)⟩⟩,⟨⟨(R (R Xjf u16 16) u140 140),(zp true [11,37,47] [] 0 0 (by decide)),(R (R Xjf u16 16) u140 140),(R (R Xjf u16 16) u140 140)⟩,⟨(R u49 Xpb 49),XwS,(R u49 Xpb 49),(R u49 Xpb 49)⟩,⟨Xpc,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u6 6) u16 16),Xpc,Xpc⟩,⟨XjM,(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),XjM,XjM⟩⟩,⟨⟨Xpd,(zp true [14,31,35] [] 0 0 (by decide)),Xpd,Xpd⟩,⟨(R (R (R Xpe u6 6) u46 46) u166 166),(zp true [35,38,47] [] 0 0 (by decide)),(R (R (R Xpe u6 6) u46 46) u166 166),(R (R (R Xpe u6 6) u46 46) u166 166)⟩,⟨Xpf,(R (R (R (zp false [5,57,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xpf,Xpf⟩,⟨(R Xpg u86 86),(zp false [23,30,53] [] 0 0 (by decide)),(R Xpg u86 86),(R Xpg u86 86)⟩⟩⟩,⟨⟨⟨Xph,(zp true [31,61] [16] 1 0 (by decide)),Xph,Xph⟩,⟨Xpi,(R Xwy u86 86),Xpi,Xpi⟩,⟨XjA,(R (zp false [20,29] [46] 0 1 (by decide)) u30 30),XjA,XjA⟩,⟨(R u42 Xgj 42),(R (R (zp false [9,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u42 Xgj 42),(R u42 Xgj 42)⟩⟩,⟨⟨(R (R (R u8 (R Xpj u6 6) 8) u16 16) u136 136),(R Xxb u86 86),(R (R (R u8 (R Xpj u6 6) 8) u16 16) u136 136),(R (R (R u8 (R Xpj u6 6) 8) u16 16) u136 136)⟩,⟨(R u29 Xad 29),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),(R u29 Xad 29),(R u29 Xad 29)⟩,⟨(R (R (R Xiw u46 46) u64 64) u176 176),(zp false [3,17,18] [] 0 0 (by decide)),(R (R (R Xiw u46 46) u64 64) u176 176),(R (R (R Xiw u46 46) u64 64) u176 176)⟩,⟨Xpk,(R (R (R XwE u16 16) u64 64) u128 128),Xpk,Xpk⟩⟩,⟨⟨(R (R (R Xet u13 13) u16 16) u143 143),(zp true [11,59,61] [] 0 0 (by decide)),(R (R (R Xet u13 13) u16 16) u143 143),(R (R (R Xet u13 13) u16 16) u143 143)⟩,⟨Xpl,XxG,Xpl,Xpl⟩,⟨Xpm,(R (zp false [5,18,23] [] 0 0 (by decide)) u6 6),Xpm,Xpm⟩,⟨Xpn,(zp false [18,39,53] [] 0 0 (by decide)),Xpn,Xpn⟩⟩,⟨⟨Xpo,(zp true [14,37,59] [] 0 0 (by decide)),Xpo,Xpo⟩,⟨XcF,(zp true [37,38,59] [] 0 0 (by decide)),XcF,XcF⟩,⟨(R Xpp u86 86),(zp false [6,24,30] [] 0 0 (by decide)),(R Xpp u86 86),(R Xpp u86 86)⟩,⟨Xpq,(R XxR u92 92),Xpq,Xpq⟩⟩⟩,⟨⟨⟨(R u8 XfV 8),(zp true [37,62] [32] 0 0 (by decide)),(R u8 XfV 8),(R u8 XfV 8)⟩,⟨XeC,(R (zp true [21,37,38] [] 0 0 (by decide)) u86 86),XeC,XeC⟩,⟨(R u107 XiD 107),(R (zp false [24,29] [40] 1 0 (by decide)) u30 30),(R u107 XiD 107),(R u107 XiD 107)⟩,⟨Xke,(R (R (R Xvv u16 16) u64 64) u128 128),Xke,Xke⟩⟩,⟨⟨(R u42 (R u14 Xgk 14) 42),(zp true [11,25,37] [] 0 0 (by decide)),(R u42 (R u14 Xgk 14) 42),(R u42 (R u14 Xgk 14) 42)⟩,⟨XaS,(R (R Xwc u23 23) u87 87),XaS,XaS⟩,⟨Xpr,(R (zp false [3,29,57] [] 0 0 (by decide)) u30 30),Xpr,Xpr⟩,⟨Xez,(R (zp false [17,20,29] [] 0 0 (by decide)) u30 30),Xez,Xez⟩⟩,⟨⟨XjT,(R Xxm u86 86),XjT,XjT⟩,⟨(R XeL u164 164),Xvy,(R XeL u164 164),(R XeL u164 164)⟩,⟨Xps,(R (zp false [5,23,33] [] 0 0 (by decide)) u6 6),Xps,Xps⟩,⟨Xpt,(R (R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),Xpt,Xpt⟩⟩,⟨⟨XfS,(R (R (R Xwa u23 23) u86 86) u87 87),XfS,XfS⟩,⟨XdX,Xyv,XdX,XdX⟩,⟨(R XgY u87 87),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R XgY u87 87),(R XgY u87 87)⟩,⟨(R Xpu u86 86),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u92 92),(R Xpu u86 86),(R Xpu u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [22,55] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),bk65.1.1.1.2.1⟩,⟨Xpv,Xyk,Xpv,Xpv⟩,⟨(R u8 Xfa 8),(R (zp false [5,30] [46] 0 1 (by decide)) u6 6),(R u8 Xfa 8),(R u8 Xfa 8)⟩,⟨Xpw,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Xpw,Xpw⟩⟩,⟨⟨Xpx,Xuw,Xpx,Xpx⟩,⟨(R XiZ u92 92),(R (R XwG u23 23) u87 87),(R XiZ u92 92),(R XiZ u92 92)⟩,⟨(R (R (R u45 (R (R Xhd u13 13) u41 41) 45) u46 46) u173 173),(R (R (zp false [57,63] [40] 1 0 (by decide)) u64 64) u128 128),(R (R (R u45 (R (R Xhd u13 13) u41 41) 45) u46 46) u173 173),(R (R (R u45 (R (R Xhd u13 13) u41 41) 45) u46 46) u173 173)⟩,⟨(R (R Xbp u64 64) u188 188),(R (R Xut u16 16) u30 30),(R (R Xbp u64 64) u188 188),(R (R Xbp u64 64) u188 188)⟩⟩,⟨⟨Xpy,(zp true [11,31,55] [] 0 0 (by decide)),Xpy,Xpy⟩,⟨(R (R (R XaZ u16 16) u64 64) u160 160),(zp true [25,35,59] [] 0 0 (by decide)),(R (R (R XaZ u16 16) u64 64) u160 160),(R (R (R XaZ u16 16) u64 64) u160 160)⟩,⟨Xeo,(R (zp false [5,9,30] [] 0 0 (by decide)) u6 6),Xeo,Xeo⟩,⟨Xpz,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Xpz,Xpz⟩⟩,⟨⟨XpA,Xuy,XpA,XpA⟩,⟨XpB,Xxo,XpB,XpB⟩,⟨XpC,(R (zp false [5,30,39] [] 0 0 (by decide)) u6 6),XpC,XpC⟩,⟨XpD,(R XuC u92 92),XpD,XpD⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [26,59] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R (R XjN u86 86) u87 87),(R (R (R XyE u23 23) u86 86) u87 87),(R (R XjN u86 86) u87 87),(R (R XjN u86 86) u87 87)⟩,⟨(R XpE u72 72),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R XpE u72 72),(R XpE u72 72)⟩,⟨XpF,XxD,XpF,XpF⟩⟩,⟨⟨XjQ,XuW,XjQ,XjQ⟩,⟨Xau,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87),Xau,Xau⟩,⟨XcQ,(R (R XwN u64 64) u128 128),XcQ,XcQ⟩,⟨Xbw,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Xbw,Xbw⟩⟩,⟨⟨XpG,(zp true [11,37,62] [] 0 0 (by decide)),XpG,XpG⟩,⟨XaV,Xus,XaV,XaV⟩,⟨XpH,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u6 6) u16 16),XpH,XpH⟩,⟨Xab,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xab,Xab⟩⟩,⟨⟨(R Xka u87 87),(zp true [14,31,59] [] 0 0 (by decide)),(R Xka u87 87),(R Xka u87 87)⟩,⟨XpI,(zp true [35,38,62] [] 0 0 (by decide)),XpI,XpI⟩,⟨XgQ,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),XgQ,XgQ⟩,⟨XpJ,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),XpJ,XpJ⟩⟩⟩,⟨⟨⟨XpK,(zp true [31,62] [32] 0 1 (by decide)),XpK,XpK⟩,⟨XpL,(R XwR u86 86),XpL,XpL⟩,⟨Xkg,(zp false [23,24] [46] 0 1 (by decide)),Xkg,Xkg⟩,⟨XgK,(zp false [9,53,57] [] 0 0 (by decide)),XgK,XgK⟩⟩,⟨⟨XeZ,(R (R Xxt u23 23) u87 87),XeZ,XeZ⟩,⟨(R (R u29 (R XpM u13 13) 29) u157 157),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87),(R (R u29 (R XpM u13 13) 29) u157 157),(R (R u29 (R XpM u13 13) 29) u157 157)⟩,⟨XpN,(zp false [3,18,23] [] 0 0 (by decide)),XpN,XpN⟩,⟨XpO,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),XpO,XpO⟩⟩,⟨⟨XpP,XwB,XpP,XpP⟩,⟨Xgq,(zp true [26,37,59] [] 0 0 (by decide)),Xgq,Xgq⟩,⟨Xhf,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u6 6) u92 92),Xhf,Xhf⟩,⟨XpQ,(R (zp false [20,23,29] [] 0 0 (by decide)) u30 30),XpQ,XpQ⟩⟩,⟨⟨XdC,(zp true [14,38,59] [] 0 0 (by decide)),XdC,XdC⟩,⟨XpR,(zp true [37,47,61] [] 0 0 (by decide)),XpR,XpR⟩,⟨XfU,(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),XfU,XfU⟩,⟨XpS,(R XtY u30 30),XpS,XpS⟩⟩⟩,⟨⟨⟨XpT,(zp true [47,59] [32] 0 1 (by decide)),XpT,XpT⟩,⟨XiS,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),XiS,XiS⟩,⟨(R u43 (R u42 Xjg 42) 43),(R (R (zp false [27,29] [40] 1 0 (by decide)) u30 30) u92 92),(R u43 (R u42 Xjg 42) 43),(R u43 (R u42 Xjg 42) 43)⟩,⟨Xiy,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Xiy,Xiy⟩⟩,⟨⟨(R (R XpU u78 78) u106 106),XwO,(R (R XpU u78 78) u106 106),(R (R XpU u78 78) u106 106)⟩,⟨(R u29 XaH 29),(R (R Xtr u23 23) u87 87),(R u29 XaH 29),(R u29 XaH 29)⟩,⟨Xbt,(zp false [3,33,51] [] 0 0 (by decide)),Xbt,Xbt⟩,⟨(R Xfb u128 128),(zp false [17,23,24] [] 0 0 (by decide)),(R Xfb u128 128),(R Xfb u128 128)⟩⟩,⟨⟨(R (R Xio u72 72) u78 78),(R Xwo u86 86),(R (R Xio u72 72) u78 78),(R (R Xio u72 72) u78 78)⟩,⟨XpV,(zp true [31,35,55] [] 0 0 (by decide)),XpV,XpV⟩,⟨Xco,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u6 6) u92 92),Xco,Xco⟩,⟨Xjj,(R (zp false [20,29,53] [] 0 0 (by decide)) u30 30),Xjj,Xjj⟩⟩,⟨⟨XpW,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u87 87),XpW,XpW⟩,⟨(R u8 XpX 8),(zp true [47,59,61] [] 0 0 (by decide)),(R u8 XpX 8),(R u8 XpX 8)⟩,⟨Xjk,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Xjk,Xjk⟩,⟨(R XpY u86 86),(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),(R XpY u86 86),(R XpY u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨Xks,(R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xks⟩,⟨(R u8 XpZ 8),(zp true [19,31,55] [] 0 0 (by decide)),(R u8 XpZ 8),(R u8 XpZ 8)⟩,⟨Xdu,(R (zp false [5,57] [40] 1 0 (by decide)) u6 6),Xdu,Xdu⟩,⟨Xqa,(zp false [9,20,57] [] 0 0 (by decide)),Xqa,Xqa⟩⟩,⟨⟨Xdl,XvT,Xdl,Xdl⟩,⟨Xqb,(R (R XvC u23 23) u87 87),Xqb,Xqb⟩,⟨XhF,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u6 6) u92 92),XhF,XhF⟩,⟨(R (R XhY u92 92) u128 128),(R (R (R Xxl u16 16) u64 64) u128 128),(R (R XhY u92 92) u128 128),(R (R XhY u92 92) u128 128)⟩⟩,⟨⟨Xqc,(zp true [11,35,37] [] 0 0 (by decide)),Xqc,Xqc⟩,⟨Xbd,(zp true [25,37,59] [] 0 0 (by decide)),Xbd,Xbd⟩,⟨XcC,(R (R (R (zp false [5,9,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),XcC,XcC⟩,⟨Xqd,(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),Xqd,Xqd⟩⟩,⟨⟨(R Xqe u86 86),(zp true [14,25,62] [] 0 0 (by decide)),(R Xqe u86 86),(R Xqe u86 86)⟩,⟨Xqf,XtA,Xqf,Xqf⟩,⟨Xgo,(R (zp false [5,33,53] [] 0 0 (by decide)) u6 6),Xgo,Xgo⟩,⟨Xqg,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Xqg,Xqg⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [26,62] [32] 0 0 (by decide)),(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),bk65.1.2.1.2.1.2⟩,⟨(R (R Xii u72 72) u86 86),(R (R (R Xtp u23 23) u86 86) u87 87),(R (R Xii u72 72) u86 86),(R (R Xii u72 72) u86 86)⟩,⟨(R u42 Xiu 42),(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),(R u42 Xiu 42),(R u42 Xiu 42)⟩,⟨Xjs,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Xjs,Xjs⟩⟩,⟨⟨(R (R XdW u72 72) u87 87),(R XxM u86 86),(R (R XdW u72 72) u87 87),(R (R XdW u72 72) u87 87)⟩,⟨Xay,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u23 23) u87 87),Xay,Xay⟩,⟨(R u45 Xjv 45),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u45 Xjv 45),(R u45 Xjv 45)⟩,⟨(R Xqh u93 93),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30),(R Xqh u93 93),(R Xqh u93 93)⟩⟩,⟨⟨(R Xfp u92 92),(zp true [11,38,62] [] 0 0 (by decide)),(R Xfp u92 92),(R Xfp u92 92)⟩,⟨Xqi,XvO,Xqi,Xqi⟩,⟨XbB,(R (zp false [5,17,24] [] 0 0 (by decide)) u6 6),XbB,XbB⟩,⟨Xqj,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Xqj,Xqj⟩⟩,⟨⟨Xiv,(zp true [14,35,38] [] 0 0 (by decide)),Xiv,Xiv⟩,⟨Xqk,Xvl,Xqk,Xqk⟩,⟨Xfl,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Xfl,Xfl⟩,⟨Xql,(zp false [23,51,53] [] 0 0 (by decide)),Xql,Xql⟩⟩⟩,⟨⟨⟨Xqm,(zp true [35,59] [32] 0 1 (by decide)),Xqm,Xqm⟩,⟨Xqn,(R Xxj u86 86),Xqn,Xqn⟩,⟨XfR,(zp false [23,33] [40] 1 0 (by decide)),XfR,XfR⟩,⟨Xhn,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Xhn,Xhn⟩⟩,⟨⟨Xdt,(R (R XyR u23 23) u87 87),Xdt,Xdt⟩,⟨(R (R (R Xbb u78 78) u86 86) u93 93),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R Xbb u78 78) u86 86) u93 93),(R (R (R Xbb u78 78) u86 86) u93 93)⟩,⟨(R Xhq u128 128),(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),(R Xhq u128 128),(R Xhq u128 128)⟩,⟨(R Xjn u128 128),(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Xjn u128 128),(R Xjn u128 128)⟩⟩,⟨⟨Xqo,(zp true [14,19,62] [] 0 0 (by decide)),Xqo,Xqo⟩,⟨Xqp,XtN,Xqp,Xqp⟩,⟨Xqq,(R (zp false [5,20,39] [] 0 0 (by decide)) u6 6),Xqq,Xqq⟩,⟨XhV,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),XhV,XhV⟩⟩,⟨⟨Xkh,Xxd,Xkh,Xkh⟩,⟨Xqr,(zp true [37,59,61] [] 0 0 (by decide)),Xqr,Xqr⟩,⟨XbZ,(R (R (R XyB u30 30) u64 64) u128 128),XbZ,XbZ⟩,⟨Xqs,(zp false [24,30,39] [] 0 0 (by decide)),Xqs,Xqs⟩⟩⟩,⟨⟨⟨Xqt,(zp true [47,61] [32] 0 1 (by decide)),Xqt,Xqt⟩,⟨(R Xqu u92 92),(R Xvx u86 86),(R Xqu u92 92),(R Xqu u92 92)⟩,⟨XjL,(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),XjL,XjL⟩,⟨XgR,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),XgR,XgR⟩⟩,⟨⟨(R (R XgL u78 78) u106 106),(zp true [11,26,35] [] 0 0 (by decide)),(R (R XgL u78 78) u106 106),(R (R XgL u78 78) u106 106)⟩,⟨XaL,XuL,XaL,XaL⟩,⟨Xqv,(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xqv,Xqv⟩,⟨XfD,Xxq,XfD,XfD⟩⟩,⟨⟨(R u49 Xqw 49),(R (R Xvj u23 23) u87 87),(R u49 Xqw 49),(R u49 Xqw 49)⟩,⟨Xqx,(zp true [31,37,38] [] 0 0 (by decide)),Xqx,Xqx⟩,⟨Xqy,(R (R (R (zp false [5,24,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xqy,Xqy⟩,⟨Xqz,(zp false [20,30,57] [] 0 0 (by decide)),Xqz,Xqz⟩⟩,⟨⟨(R Xen u92 92),(R (R XxS u23 23) u87 87),(R Xen u92 92),(R Xen u92 92)⟩,⟨XqA,(R (zp false [3,29] [40] 1 0 (by decide)) u30 30),XqA,XqA⟩,⟨XqB,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),XqB,XqB⟩,⟨(R (R XqC u23 23) u87 87),(R (R (R (zp false [27,39,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R XqC u23 23) u87 87),(R (R XqC u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨Xkp,(zp true [25,37] [32] 0 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Xkp⟩,⟨(R u8 XqD 8),Xuq,(R u8 XqD 8),(R u8 XqD 8)⟩,⟨XhK,(zp false [9,18] [40] 1 0 (by decide)),XhK,XhK⟩,⟨XqE,(R XuN u30 30),XqE,XqE⟩⟩,⟨⟨(R (R (R XqF u72 72) u78 78) u86 86),(zp true [11,14,62] [] 0 0 (by decide)),(R (R (R XqF u72 72) u78 78) u86 86),(R (R (R XqF u72 72) u78 78) u86 86)⟩,⟨XfM,(R (R (zp true [22,26,35] [] 0 0 (by decide)) u23 23) u87 87),XfM,XfM⟩,⟨XqG,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),XqG,XqG⟩,⟨(R (R XiB u92 92) u128 128),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R (R XiB u92 92) u128 128),(R (R XiB u92 92) u128 128)⟩⟩,⟨⟨(R (R Xgs u16 16) u140 140),(zp true [11,35,59] [] 0 0 (by decide)),(R (R Xgs u16 16) u140 140),(R (R Xgs u16 16) u140 140)⟩,⟨(R (R Xap u92 92) u128 128),(zp true [25,38,62] [] 0 0 (by decide)),(R (R Xap u92 92) u128 128),(R (R Xap u92 92) u128 128)⟩,⟨XqH,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u6 6) u16 16),XqH,XqH⟩,⟨XqI,(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),XqI,XqI⟩⟩,⟨⟨(R Xfc u86 86),XtC,(R Xfc u86 86),(R Xfc u86 86)⟩,⟨XqJ,(zp true [35,37,47] [] 0 0 (by decide)),XqJ,XqJ⟩,⟨Xix,(R (zp false [5,51,53] [] 0 0 (by decide)) u6 6),Xix,Xix⟩,⟨XqK,(R (zp false [23,29,53] [] 0 0 (by decide)) u30 30),XqK,XqK⟩⟩⟩,⟨⟨⟨XqL,(zp true [31,37] [16] 1 0 (by decide)),XqL,XqL⟩,⟨XqM,(R (R (R Xwg u23 23) u86 86) u87 87),XqM,XqM⟩,⟨XqN,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),XqN,XqN⟩,⟨(R u42 XhI 42),(R (zp false [9,29,53] [] 0 0 (by decide)) u30 30),(R u42 XhI 42),(R u42 XhI 42)⟩⟩,⟨⟨(R u8 XqO 8),(R XwI u86 86),(R u8 XqO 8),(R u8 XqO 8)⟩,⟨XaB,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u23 23) u87 87),XaB,XaB⟩,⟨(R u109 Xkb 109),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u109 Xkb 109),(R u109 Xkb 109)⟩,⟨(R (R (R (R XiJ u30 30) u46 46) u64 64) u190 190),(R (R (R (R XtP u16 16) u30 30) u64 64) u128 128),(R (R (R (R XiJ u30 30) u46 46) u64 64) u190 190),(R (R (R (R XiJ u30 30) u46 46) u64 64) u190 190)⟩⟩,⟨⟨XdR,(zp true [11,47,62] [] 0 0 (by decide)),XdR,XdR⟩,⟨(R XdH u106 106),XuR,(R XdH u106 106),(R XdH u106 106)⟩,⟨Xij,(R (zp false [5,17,39] [] 0 0 (by decide)) u6 6),Xij,Xij⟩,⟨Xcm,(R (R (R XvF u30 30) u64 64) u128 128),Xcm,Xcm⟩⟩,⟨⟨XgN,Xye,XgN,XgN⟩,⟨Xcb,Xuh,Xcb,Xcb⟩,⟨XqP,(R (zp false [6,20,29] [] 0 0 (by decide)) u30 30),XqP,XqP⟩,⟨XqQ,(zp false [23,53,57] [] 0 0 (by decide)),XqQ,XqQ⟩⟩⟩,⟨⟨⟨Xbu,(zp true [37,55] [32] 0 1 (by decide)),Xbu,Xbu⟩,⟨XqR,(R Xwl u86 86),XqR,XqR⟩,⟨XqS,XxP,XqS,XqS⟩,⟨(R Xdz u106 106),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R Xdz u106 106),(R Xdz u106 106)⟩⟩,⟨⟨(R u14 XjY 14),(R (R Xwv u23 23) u87 87),(R u14 XjY 14),(R u14 XjY 14)⟩,⟨(R u29 XaO 29),(R (R XvI u23 23) u87 87),(R u29 XaO 29),(R u29 XaO 29)⟩,⟨XqT,(R (R (R XvJ u64 64) u92 92) u128 128),XqT,XqT⟩,⟨(R (R XbF u64 64) u191 191),Xys,(R (R XbF u64 64) u191 191),(R (R XbF u64 64) u191 191)⟩⟩,⟨⟨XqU,(R Xyo u86 86),XqU,XqU⟩,⟨XqV,XwD,XqV,XqV⟩,⟨XhH,(R (zp false [5,23,24] [] 0 0 (by decide)) u6 6),XhH,XhH⟩,⟨XqW,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u92 92),XqW,XqW⟩⟩,⟨⟨XqX,(zp true [14,55,62] [] 0 0 (by decide)),XqX,XqX⟩,⟨XhC,XvD,XhC,XhC⟩,⟨XcD,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),XcD,XcD⟩,⟨(R XqY u86 86),(zp false [24,53,57] [] 0 0 (by decide)),(R XqY u86 86),(R XqY u86 86)⟩⟩⟩,⟨⟨⟨(R XcE u72 72),(zp true [55,62] [32] 0 1 (by decide)),(R XcE u72 72),(R XcE u72 72)⟩,⟨XqZ,(R Xxn u86 86),XqZ,XqZ⟩,⟨Xih,(R (R (R (zp false [29,63] [40] 1 0 (by decide)) u30 30) u64 64) u128 128),Xih,Xih⟩,⟨Xht,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),Xht,Xht⟩⟩,⟨⟨Xfg,(zp true [11,26,55] [] 0 0 (by decide)),Xfg,Xfg⟩,⟨(R XaP u93 93),(zp true [25,31,35] [] 0 0 (by decide)),(R XaP u93 93),(R XaP u93 93)⟩,⟨Xra,(R (R (R (zp false [5,6,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xra,Xra⟩,⟨Xrb,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Xrb,Xrb⟩⟩,⟨⟨(R u113 Xrc 113),(R (R Xuf u23 23) u87 87),(R u113 Xrc 113),(R u113 Xrc 113)⟩,⟨XjI,(zp true [31,37,61] [] 0 0 (by decide)),XjI,XjI⟩,⟨Xhm,(R (R (R (R (zp false [5,27,63] [] 0 0 (by decide)) u6 6) u64 64) u92 92) u128 128),Xhm,Xhm⟩,⟨(R Xrd u86 86),(R (R (zp false [20,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xrd u86 86),(R Xrd u86 86)⟩⟩,⟨⟨(R (R (R XcB u86 86) u87 87) u93 93),(zp true [19,25,59] [] 0 0 (by decide)),(R (R (R XcB u86 86) u87 87) u93 93),(R (R (R XcB u86 86) u87 87) u93 93)⟩,⟨Xre,(R (R (zp false [5,15] [46] 0 1 (by decide)) u6 6) u16 16),Xre,Xre⟩,⟨Xrf,(zp false [9,17,24] [] 0 0 (by decide)),Xrf,Xrf⟩,⟨(R (R Xrg u23 23) u87 87),(R (R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R Xrg u23 23) u87 87),(R (R Xrg u23 23) u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R (zp false [29,33,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),bk1.1.1.2.1.2.2⟩,⟨Xrh,XwQ,Xrh,Xrh⟩,⟨XgE,(R (R (zp false [5,27] [46] 0 1 (by decide)) u6 6) u92 92),XgE,XgE⟩,⟨(R (R XjP u64 64) u184 184),(zp false [9,17,57] [] 0 0 (by decide)),(R (R XjP u64 64) u184 184),(R (R XjP u64 64) u184 184)⟩⟩,⟨⟨Xri,(R Xvz u86 86),Xri,Xri⟩,⟨Xkc,(R XxK u86 86),Xkc,Xkc⟩,⟨XcI,(zp false [39,54] [46] 0 1 (by decide)),XcI,XcI⟩,⟨XhW,(R (R (R Xyn u16 16) u64 64) u128 128),XhW,XhW⟩⟩,⟨⟨Xkf,(zp true [11,31,37] [] 0 0 (by decide)),Xkf,Xkf⟩,⟨(R (R (R Xbk u16 16) u30 30) u160 160),Xwz,(R (R (R Xbk u16 16) u30 30) u160 160),(R (R (R Xbk u16 16) u30 30) u160 160)⟩,⟨XbX,(R (zp false [5,9,24] [] 0 0 (by decide)) u6 6),XbX,XbX⟩,⟨Xrj,(R (R (zp false [17,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xrj,Xrj⟩⟩,⟨⟨Xrk,(zp true [14,25,35] [] 0 0 (by decide)),Xrk,Xrk⟩,⟨Xrl,XvS,Xrl,Xrl⟩,⟨XhP,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u6 6) u30 30),XhP,XhP⟩,⟨Xrm,(zp false [23,24,57] [] 0 0 (by decide)),Xrm,Xrm⟩⟩⟩,⟨⟨⟨(R u65 Xkr 65),(zp true [26,35] [32] 0 1 (by decide)),(R (R (zp false [33,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u65 Xkr 65)⟩,⟨(R Xrn u23 23),(zp true [19,47,61] [] 0 0 (by decide)),(R Xrn u23 23),(R Xrn u23 23)⟩,⟨(R Xro u72 72),(zp false [9,53] [40] 1 0 (by decide)),(R Xro u72 72),(R Xro u72 72)⟩,⟨Xex,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Xex,Xex⟩⟩,⟨⟨(R (R (R Xrp u72 72) u78 78) u86 86),(zp true [11,19,35] [] 0 0 (by decide)),(R (R (R Xrp u72 72) u78 78) u86 86),(R (R (R Xrp u72 72) u78 78) u86 86)⟩,⟨XaF,(R (R XyP u23 23) u87 87),XaF,XaF⟩,⟨XeB,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),XeB,XeB⟩,⟨Xde,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),Xde,Xde⟩⟩,⟨⟨Xrq,(zp true [11,37,55] [] 0 0 (by decide)),Xrq,Xrq⟩,⟨(R u113 Xrr 113),Xym,(R u113 Xrr 113),(R u113 Xrr 113)⟩,⟨Xrs,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u6 6) u16 16),Xrs,Xrs⟩,⟨Xbz,(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xbz,Xbz⟩⟩,⟨⟨Xdv,(zp true [14,31,37] [] 0 0 (by decide)),Xdv,Xdv⟩,⟨Xrt,XuV,Xrt,Xrt⟩,⟨Xru,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Xru,Xru⟩,⟨(R Xrv u86 86),(zp false [23,30,57] [] 0 0 (by decide)),(R Xrv u86 86),(R Xrv u86 86)⟩⟩⟩,⟨⟨⟨Xrw,(zp true [31,61] [32] 0 1 (by decide)),Xrw,Xrw⟩,⟨(R Xjq u93 93),(R XxT u86 86),(R Xjq u93 93),(R Xjq u93 93)⟩,⟨(R (R u43 (R XdB u41 41) 43) u171 171),(zp false [20,57] [46] 0 1 (by decide)),(R (R u43 (R XdB u41 41) 43) u171 171),(R (R u43 (R XdB u41 41) 43) u171 171)⟩,⟨(R u42 Xis 42),(zp false [9,39,57] [] 0 0 (by decide)),(R u42 Xis 42),(R u42 Xis 42)⟩⟩,⟨⟨(R (R (R u8 XcM 8) u16 16) u136 136),(R Xyw u86 86),(R (R (R u8 XcM 8) u16 16) u136 136),(R (R (R u8 XcM 8) u16 16) u136 136)⟩,⟨(R (R (R u29 (R Xar u13 13) 29) u30 30) u157 157),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R u29 (R Xar u13 13) 29) u30 30) u157 157),(R (R (R u29 (R Xar u13 13) 29) u30 30) u157 157)⟩,⟨(R (R (R Xct u16 16) u46 46) u176 176),(zp false [3,17,23] [] 0 0 (by decide)),(R (R (R Xct u16 16) u46 46) u176 176),(R (R (R Xct u16 16) u46 46) u176 176)⟩,⟨Xrx,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Xrx,Xrx⟩⟩,⟨⟨(R (R (R XgB u13 13) u16 16) u143 143),(zp true [11,59,62] [] 0 0 (by decide)),(R (R (R XgB u13 13) u16 16) u143 143),(R (R (R XgB u13 13) u16 16) u143 143)⟩,⟨Xry,(zp true [26,35,62] [] 0 0 (by decide)),Xry,Xry⟩,⟨XiN,(R (zp false [5,18,30] [] 0 0 (by decide)) u6 6),XiN,XiN⟩,⟨XjD,(zp false [18,53,54] [] 0 0 (by decide)),XjD,XjD⟩⟩,⟨⟨Xfh,(zp true [14,37,61] [] 0 0 (by decide)),Xfh,Xfh⟩,⟨XeS,(zp true [37,38,61] [] 0 0 (by decide)),XeS,XeS⟩,⟨(R Xrz u86 86),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R Xrz u86 86),(R Xrz u86 86)⟩,⟨XrA,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),XrA,XrA⟩⟩⟩,⟨⟨⟨(R u8 Xif 8),(zp true [37,62] [32] 0 1 (by decide)),(R u8 Xif 8),(R u8 Xif 8)⟩,⟨XrB,(R (zp true [21,37,47] [] 0 0 (by decide)) u86 86),XrB,XrB⟩,⟨XcA,(zp false [24,53] [46] 0 1 (by decide)),XcA,XcA⟩,⟨XbR,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),XbR,XbR⟩⟩,⟨⟨XrC,(zp true [11,25,38] [] 0 0 (by decide)),XrC,XrC⟩,⟨Xbj,(R (R Xxx u23 23) u87 87),Xbj,Xbj⟩,⟨Xki,(R (R (R (zp false [3,29,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xki,Xki⟩,⟨(R XgF u128 128),(zp false [17,20,30] [] 0 0 (by decide)),(R XgF u128 128),(R XgF u128 128)⟩⟩,⟨⟨XbG,(R XyJ u86 86),XbG,XbG⟩,⟨XgS,(zp true [31,35,37] [] 0 0 (by decide)),XgS,XgS⟩,⟨XrD,(R (zp false [5,23,53] [] 0 0 (by decide)) u6 6),XrD,XrD⟩,⟨XrE,(R (zp false [20,29,33] [] 0 0 (by decide)) u30 30),XrE,XrE⟩⟩,⟨⟨XrF,(R Xxv u86 86),XrF,XrF⟩,⟨XrG,XuA,XrG,XrG⟩,⟨(R XrH u87 87),(R (R XuH u16 16) u92 92),(R XrH u87 87),(R XrH u87 87)⟩,⟨(R XrI u86 86),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u92 92),(R XrI u86 86),(R XrI u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨Xkq,(R (R (zp true [22,55] [32] 0 0 (by decide)) u23 23) u87 87),(R (zp false [29,51,57] [] 0 0 (by decide)) u30 30),Xkq⟩,⟨(R (R (R XrJ u6 6) u30 30) u150 150),(zp true [19,31,35] [] 0 0 (by decide)),(R (R (R XrJ u6 6) u30 30) u150 150),(R (R (R XrJ u6 6) u30 30) u150 150)⟩,⟨XrK,(R (zp false [5,33] [40] 1 0 (by decide)) u6 6),XrK,XrK⟩,⟨XrL,(R (zp false [9,20,29] [] 0 0 (by decide)) u30 30),XrL,XrL⟩⟩,⟨⟨XrM,(zp true [11,14,35] [] 0 0 (by decide)),XrM,XrM⟩,⟨(R XcZ u92 92),(R (R (zp true [22,25,37] [] 0 0 (by decide)) u23 23) u87 87),(R XcZ u92 92),(R XcZ u92 92)⟩,⟨Xjp,(R (zp false [3,5,9] [] 0 0 (by decide)) u6 6),Xjp,Xjp⟩,⟨(R (R XdI u64 64) u188 188),(R XvP u16 16),(R (R XdI u64 64) u188 188),(R (R XdI u64 64) u188 188)⟩⟩,⟨⟨XfQ,XyV,XfQ,XfQ⟩,⟨(R (R (R (R Xai u16 16) u30 30) u64 64) u160 160),(zp true [25,35,61] [] 0 0 (by decide)),(R (R (R (R Xai u16 16) u30 30) u64 64) u160 160),(R (R (R (R Xai u16 16) u30 30) u64 64) u160 160)⟩,⟨XrN,(R (zp false [5,9,39] [] 0 0 (by decide)) u6 6),XrN,XrN⟩,⟨XrO,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),XrO,XrO⟩⟩,⟨⟨XrP,(zp true [14,25,55] [] 0 0 (by decide)),XrP,XrP⟩,⟨XrQ,(zp true [31,55,59] [] 0 0 (by decide)),XrQ,XrQ⟩,⟨XrR,(R (zp false [5,30,53] [] 0 0 (by decide)) u6 6),XrR,XrR⟩,⟨XrS,(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),XrS,XrS⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [26,61] [16] 1 0 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R (R (R XbA u72 72) u86 86) u87 87),(R (R (R XuJ u23 23) u86 86) u87 87),(R (R (R XbA u72 72) u86 86) u87 87),(R (R (R XbA u72 72) u86 86) u87 87)⟩,⟨(R u109 XrT 109),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u109 XrT 109),(R u109 XrT 109)⟩,⟨XcL,(R (R (zp false [9,24,63] [] 0 0 (by decide)) u64 64) u128 128),XcL,XcL⟩⟩,⟨⟨XbD,(zp true [11,19,59] [] 0 0 (by decide)),XbD,XbD⟩,⟨XaJ,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87),XaJ,XaJ⟩,⟨XrU,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),XrU,XrU⟩,⟨XdQ,(R (R (R (R Xwn u16 16) u64 64) u92 92) u128 128),XdQ,XdQ⟩⟩,⟨⟨XrV,(zp true [11,38,55] [] 0 0 (by decide)),XrV,XrV⟩,⟨(R u42 XrW 42),(zp true [25,61,62] [] 0 0 (by decide)),(R u42 XrW 42),(R u42 XrW 42)⟩,⟨XrX,(R (R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u6 6) u16 16) u64 64) u128 128),XrX,XrX⟩,⟨XrY,(zp false [18,20,24] [] 0 0 (by decide)),XrY,XrY⟩⟩,⟨⟨XbN,XtU,XbN,XbN⟩,⟨XrZ,(zp true [35,47,55] [] 0 0 (by decide)),XrZ,XrZ⟩,⟨Xja,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Xja,Xja⟩,⟨Xsa,(zp false [23,39,51] [] 0 0 (by decide)),Xsa,Xsa⟩⟩⟩,⟨⟨⟨Xsb,(zp true [35,37] [32] 0 1 (by decide)),Xsb,Xsb⟩,⟨Xsc,(R Xyl u86 86),Xsc,Xsc⟩,⟨Xbr,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),Xbr,Xbr⟩,⟨XiU,(R (R (zp false [9,53,63] [] 0 0 (by decide)) u64 64) u128 128),XiU,XiU⟩⟩,⟨⟨Xhh,(R (R (zp true [11,22,35] [] 0 0 (by decide)) u23 23) u87 87),Xhh,Xhh⟩,⟨Xag,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u87 87),Xag,Xag⟩,⟨XiY,(zp false [3,18,51] [] 0 0 (by decide)),XiY,XiY⟩,⟨(R XcG u128 128),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R XcG u128 128),(R XcG u128 128)⟩⟩,⟨⟨Xsd,(zp true [14,19,31] [] 0 0 (by decide)),Xsd,Xsd⟩,⟨Xse,(zp true [26,37,61] [] 0 0 (by decide)),Xse,Xse⟩,⟨Xjr,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u6 6) u30 30),Xjr,Xjr⟩,⟨Xsf,(zp false [20,23,30] [] 0 0 (by decide)),Xsf,Xsf⟩⟩,⟨⟨XfJ,Xuk,XfJ,XfJ⟩,⟨(R Xha u167 167),(zp true [37,55,59] [] 0 0 (by decide)),(R Xha u167 167),(R Xha u167 167)⟩,⟨(R Xsg u23 23),(R (zp false [6,29,51] [] 0 0 (by decide)) u30 30),(R Xsg u23 23),(R Xsg u23 23)⟩,⟨Xsh,(R (zp false [24,29,39] [] 0 0 (by decide)) u30 30),Xsh,Xsh⟩⟩⟩,⟨⟨⟨Xeq,(zp true [47,61] [16] 0 0 (by decide)),Xeq,Xeq⟩,⟨XcR,(R XwC u86 86),XcR,XcR⟩,⟨(R u43 (R u42 Xdg 42) 43),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u43 (R u42 Xdg 42) 43),(R u43 (R u42 Xdg 42) 43)⟩,⟨Xcv,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30),Xcv,Xcv⟩⟩,⟨⟨(R (R Xcq u78 78) u106 106),Xyi,(R (R Xcq u78 78) u106 106),(R (R Xcq u78 78) u106 106)⟩,⟨XaY,(zp true [25,26,31] [] 0 0 (by decide)),XaY,XaY⟩,⟨XdM,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u128 128),XdM,XdM⟩,⟨Xhj,(R XvU u92 92),Xhj,Xhj⟩⟩,⟨⟨(R Xck u78 78),(R (R XxJ u23 23) u87 87),(R Xck u78 78),(R Xck u78 78)⟩,⟨Xjd,(zp true [31,35,59] [] 0 0 (by decide)),Xjd,Xjd⟩,⟨XeD,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u6 6) u30 30),XeD,XeD⟩,⟨Xdj,(R (zp false [20,29,57] [] 0 0 (by decide)) u30 30),Xdj,Xdj⟩⟩,⟨⟨(R Xsi u92 92),(R (R Xwx u23 23) u87 87),(R Xsi u92 92),(R Xsi u92 92)⟩,⟨Xgd,XyQ,Xgd,Xgd⟩,⟨Xdk,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Xdk,Xdk⟩,⟨(R Xsj u86 86),(R (R (R XvL u64 64) u92 92) u128 128),(R Xsj u86 86),(R Xsj u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨Xkn,(R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R (zp false [29,54,63] [] 0 0 (by decide)) u30 30) u64 64) u128 128),Xkn⟩,⟨Xsk,(zp true [19,31,59] [] 0 0 (by decide)),Xsk,Xsk⟩,⟨Xsl,(R (R (R (zp false [5,63] [40] 1 0 (by decide)) u6 6) u64 64) u128 128),Xsl,Xsl⟩,⟨Xik,(R (R (zp false [9,20,63] [] 0 0 (by decide)) u64 64) u128 128),Xik,Xik⟩⟩,⟨⟨Xsm,(zp true [11,14,55] [] 0 0 (by decide)),Xsm,Xsm⟩,⟨XjE,(R (R XwY u23 23) u87 87),XjE,XjE⟩,⟨XjU,(R (zp false [3,5,39] [] 0 0 (by decide)) u6 6),XjU,XjU⟩,⟨(R (R XbT u92 92) u128 128),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R XbT u92 92) u128 128),(R (R XbT u92 92) u128 128)⟩⟩,⟨⟨Xek,(zp true [11,35,38] [] 0 0 (by decide)),Xek,Xek⟩,⟨Xam,(zp true [25,37,61] [] 0 0 (by decide)),Xam,Xam⟩,⟨XeP,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u6 6) u16 16),XeP,XeP⟩,⟨Xib,(R (zp false [17,29,51] [] 0 0 (by decide)) u30 30),Xib,Xib⟩⟩,⟨⟨(R XiR u86 86),XyO,(R XiR u86 86),(R XiR u86 86)⟩,⟨Xsn,(zp true [31,59,62] [] 0 0 (by decide)),Xsn,Xsn⟩,⟨Xso,(R (R (R (zp false [5,33,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xso,Xso⟩,⟨Xsp,(R (R (R Xxu u64 64) u92 92) u128 128),Xsp,Xsp⟩⟩⟩,⟨⟨⟨Xiz,(zp true [26,62] [32] 0 1 (by decide)),Xiz,Xiz⟩,⟨Xcf,(R (R (R XyW u23 23) u86 86) u87 87),Xcf,Xcf⟩,⟨(R (R (R u42 (R Xcr u41 41) 42) u46 46) u170 170),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R (R (R u42 (R Xcr u41 41) 42) u46 46) u170 170),(R (R (R u42 (R Xcr u41 41) 42) u46 46) u170 170)⟩,⟨(R u42 Xds 42),(R Xvf u92 92),(R u42 Xds 42),(R u42 Xds 42)⟩⟩,⟨⟨(R (R Xgc u72 72) u87 87),(R XtT u86 86),(R (R Xgc u72 72) u87 87),(R (R Xgc u72 72) u87 87)⟩,⟨XaN,(R (R XxO u23 23) u87 87),XaN,XaN⟩,⟨(R u45 Xdw 45),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u45 Xdw 45),(R u45 Xdw 45)⟩,⟨Xcc,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30),Xcc,Xcc⟩⟩,⟨⟨(R Xhx u92 92),(zp true [11,47,55] [] 0 0 (by decide)),(R Xhx u92 92),(R Xhx u92 92)⟩,⟨(R Xsq u106 106),Xxk,(R Xsq u106 106),(R Xsq u106 106)⟩,⟨XdU,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u6 6) u92 92),XdU,XdU⟩,⟨Xsr,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Xsr,Xsr⟩⟩,⟨⟨Xcs,XwK,Xcs,Xcs⟩,⟨Xss,XwH,Xss,Xss⟩,⟨Xhs,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xhs,Xhs⟩,⟨Xst,(zp false [23,51,54] [] 0 0 (by decide)),Xst,Xst⟩⟩⟩,⟨⟨⟨Xfn,(zp true [35,61] [32] 0 1 (by decide)),Xfn,Xfn⟩,⟨XjV,(R XyF u86 86),XjV,XjV⟩,⟨Xsu,(zp false [23,39] [40] 1 0 (by decide)),Xsu,Xsu⟩,⟨Xjy,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Xjy,Xjy⟩⟩,⟨⟨Xsv,(R (R XtE u23 23) u87 87),Xsv,Xsv⟩,⟨(R (R (R Xak u78 78) u86 86) u93 93),(R (R Xyf u23 23) u87 87),(R (R (R Xak u78 78) u86 86) u93 93),(R (R (R Xak u78 78) u86 86) u93 93)⟩,⟨(R XjC u128 128),(zp false [3,23,51] [] 0 0 (by decide)),(R XjC u128 128),(R XjC u128 128)⟩,⟨(R Xdn u128 128),(R (R (R Xue u16 16) u64 64) u128 128),(R Xdn u128 128),(R Xdn u128 128)⟩⟩,⟨⟨XeU,(R (R (R Xub u23 23) u86 86) u87 87),XeU,XeU⟩,⟨Xsw,(zp true [26,38,62] [] 0 0 (by decide)),Xsw,Xsw⟩,⟨Xsx,(R (zp false [5,20,53] [] 0 0 (by decide)) u6 6),Xsx,Xsx⟩,⟨Xsy,(zp false [20,24,30] [] 0 0 (by decide)),Xsy,Xsy⟩⟩,⟨⟨Xsz,(zp true [14,47,62] [] 0 0 (by decide)),Xsz,Xsz⟩,⟨Xdm,(zp true [37,59,62] [] 0 0 (by decide)),Xdm,Xdm⟩,⟨Xep,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xep,Xep⟩,⟨XsA,(zp false [24,30,53] [] 0 0 (by decide)),XsA,XsA⟩⟩⟩,⟨⟨⟨XiH,(zp true [47,62] [32] 0 1 (by decide)),XiH,XiH⟩,⟨(R XsB u92 92),(R XwV u86 86),(R XsB u92 92),(R XsB u92 92)⟩,⟨Xby,(R (zp false [29,53] [40] 1 0 (by decide)) u30 30),Xby,Xby⟩,⟨Xjb,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Xjb,Xjb⟩⟩,⟨⟨XsC,(zp true [11,26,37] [] 0 0 (by decide)),XsC,XsC⟩,⟨Xbc,Xwh,Xbc,Xbc⟩,⟨XsD,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u64 64) u128 128),XsD,XsD⟩,⟨XhL,(zp false [17,23,53] [] 0 0 (by decide)),XhL,XhL⟩⟩,⟨⟨(R u49 XsE 49),(R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R u49 XsE 49),(R u49 XsE 49)⟩,⟨XsF,(zp true [31,37,47] [] 0 0 (by decide)),XsF,XsF⟩,⟨XiT,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u6 6) u92 92),XiT,XiT⟩,⟨XsG,(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u128 128),XsG,XsG⟩⟩,⟨⟨(R Xgv u92 92),(zp true [19,25,31] [] 0 0 (by decide)),(R Xgv u92 92),(R Xgv u92 92)⟩,⟨(R u8 Xci 8),(R (zp false [5,9] [40] 1 0 (by decide)) u6 6),(R u8 Xci 8),(R u8 Xci 8)⟩,⟨XsH,(R (R (R Xxy u16 16) u64 64) u128 128),XsH,XsH⟩,⟨(R (R XsI u23 23) u87 87),(R (R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92) u128 128),(R (R XsI u23 23) u87 87),(R (R XsI u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [25,47] [32] 0 1 (by decide)),(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u128 128),bk65.1.1.2.2.1.1⟩,⟨(R u8 XgW 8),(zp true [19,35,59] [] 0 0 (by decide)),(R u8 XgW 8),(R u8 XgW 8)⟩,⟨XjZ,(zp false [9,23] [40] 1 0 (by decide)),XjZ,XjZ⟩,⟨(R XsJ u128 128),(zp false [9,23,30] [] 0 0 (by decide)),(R XsJ u128 128),(R XsJ u128 128)⟩⟩,⟨⟨(R (R XsK u72 72) u78 78),(R (R XtB u23 23) u87 87),(R (R XsK u72 72) u78 78),(R (R XsK u72 72) u78 78)⟩,⟨XaU,(R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u87 87),XaU,XaU⟩,⟨XdZ,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),XdZ,XdZ⟩,⟨Xcy,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Xcy,Xcy⟩⟩,⟨⟨(R (R XiC u16 16) u140 140),(zp true [11,35,61] [] 0 0 (by decide)),(R (R XiC u16 16) u140 140),(R (R XiC u16 16) u140 140)⟩,⟨(R (R XaE u92 92) u128 128),XxU,(R (R XaE u92 92) u128 128),(R (R XaE u92 92) u128 128)⟩,⟨XsL,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u6 6) u16 16),XsL,XsL⟩,⟨XsM,(zp false [17,30,53] [] 0 0 (by decide)),XsM,XsM⟩⟩,⟨⟨(R XsN u23 23),(zp true [14,26,55] [] 0 0 (by decide)),(R XsN u23 23),(R XsN u23 23)⟩,⟨XsO,(zp true [35,37,55] [] 0 0 (by decide)),XsO,XsO⟩,⟨Xcu,(R (R (R (zp false [5,51,63] [] 0 0 (by decide)) u6 6) u64 64) u128 128),Xcu,Xcu⟩,⟨XsP,(R XyS u30 30),XsP,XsP⟩⟩⟩,⟨⟨⟨XsQ,(zp true [31,37] [32] 0 1 (by decide)),XsQ,XsQ⟩,⟨XcJ,(R (R (R XxB u23 23) u86 86) u87 87),XcJ,XcJ⟩,⟨XiW,(R (R (zp false [17,63] [46] 0 1 (by decide)) u64 64) u128 128),XiW,XiW⟩,⟨XjX,(R XwA u30 30),XjX,XjX⟩⟩,⟨⟨(R u8 XsR 8),(R Xyd u86 86),(R u8 XsR 8),(R u8 XsR 8)⟩,⟨XaR,(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),XaR,XaR⟩,⟨(R u109 XbO 109),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u109 XbO 109),(R u109 XbO 109)⟩,⟨(R (R (R XsS u30 30) u46 46) u190 190),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R (R (R XsS u30 30) u46 46) u190 190),(R (R (R XsS u30 30) u46 46) u190 190)⟩⟩,⟨⟨XfX,(zp true [11,55,59] [] 0 0 (by decide)),XfX,XfX⟩,⟨(R XsT u106 106),(zp true [26,35,37] [] 0 0 (by decide)),(R XsT u106 106),(R XsT u106 106)⟩,⟨Xcg,(R (zp false [5,17,53] [] 0 0 (by decide)) u6 6),Xcg,Xcg⟩,⟨XbP,(zp false [18,30,54] [] 0 0 (by decide)),XbP,XbP⟩⟩,⟨⟨XsU,(zp true [14,35,62] [] 0 0 (by decide)),XsU,XsU⟩,⟨Xer,(zp true [35,61,62] [] 0 0 (by decide)),Xer,Xer⟩,⟨(R XsV u86 86),(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),(R XsV u86 86),(R XsV u86 86)⟩,⟨XsW,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u128 128),XsW,XsW⟩⟩⟩,⟨⟨⟨XsX,(zp true [37,59] [32] 0 1 (by decide)),XsX,XsX⟩,⟨XbI,(R XxF u86 86),XbI,XbI⟩,⟨XbV,(zp false [23,57] [46] 0 1 (by decide)),XbV,XbV⟩,⟨(R XsY u106 106),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R XsY u106 106),(R XsY u106 106)⟩⟩,⟨⟨(R u42 (R u14 XbL 14) 42),XxQ,(R u42 (R u14 XbL 14) 42),(R u42 (R u14 XbL 14) 42)⟩,⟨(R u29 Xbf 29),(R (R Xxe u23 23) u87 87),(R u29 Xbf 29),(R u29 Xbf 29)⟩,⟨XsZ,(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),XsZ,XsZ⟩,⟨(R Xge u191 191),(R (R Xux u64 64) u128 128),(R Xge u191 191),(R Xge u191 191)⟩⟩,⟨⟨Xdo,(R Xuu u86 86),Xdo,Xdo⟩,⟨(R Xta u164 164),XxY,(R Xta u164 164),(R Xta u164 164)⟩,⟨XjW,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u6 6) u92 92),XjW,XjW⟩,⟨Xtb,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Xtb,Xtb⟩⟩,⟨⟨Xtc,XuE,Xtc,Xtc⟩,⟨XjR,(zp true [38,55,59] [] 0 0 (by decide)),XjR,XjR⟩,⟨XeQ,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),XeQ,XeQ⟩,⟨(R Xtd u86 86),(R (R (zp false [24,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xtd u86 86),(R Xtd u86 86)⟩⟩⟩,⟨⟨⟨Xte,(zp true [59,61] [16] 1 0 (by decide)),Xte,Xte⟩,⟨(R Xtf u92 92),(R XyK u86 86),(R Xtf u92 92),(R Xtf u92 92)⟩,⟨Xce,(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u30 30) u64 64) u128 128),Xce,Xce⟩,⟨XjG,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),XjG,XjG⟩⟩,⟨⟨Xjz,XyC,Xjz,Xjz⟩,⟨(R (R Xbg u87 87) u93 93),(zp true [25,31,37] [] 0 0 (by decide)),(R (R Xbg u87 87) u93 93),(R (R Xbg u87 87) u93 93)⟩,⟨(R u113 XfT 113),(R (R (zp false [5,9,15] [] 0 0 (by decide)) u6 6) u16 16),(R u113 XfT 113),(R u113 XfT 113)⟩,⟨Xtg,(R (zp false [17,24,29] [] 0 0 (by decide)) u30 30),Xtg,Xtg⟩⟩,⟨⟨(R u113 Xth 113),(R (R XvB u23 23) u87 87),(R u113 Xth 113),(R u113 Xth 113)⟩,⟨Xti,(zp true [31,37,62] [] 0 0 (by decide)),Xti,Xti⟩,⟨Xtj,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u6 6) u30 30),Xtj,Xtj⟩,⟨(R (R Xtk u23 23) u87 87),(R (R (zp false [20,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Xtk u23 23) u87 87),(R (R Xtk u23 23) u87 87)⟩⟩,⟨⟨(R (R (R Xtl u86 86) u87 87) u93 93),(zp true [19,25,61] [] 0 0 (by decide)),(R (R (R Xtl u86 86) u87 87) u93 93),(R (R (R Xtl u86 86) u87 87) u93 93)⟩,⟨(R u8 Xtm 8),(R (zp false [5,17] [40] 1 0 (by decide)) u6 6),(R u8 Xtm 8),(R u8 Xtm 8)⟩,⟨Xtn,(R XyU u92 92),Xtn,Xtn⟩,⟨(R (R Xto u23 23) u87 87),(R (R (R Xxh u30 30) u64 64) u128 128),(R (R Xto u23 23) u87 87),(R (R Xto u23 23) u87 87)⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

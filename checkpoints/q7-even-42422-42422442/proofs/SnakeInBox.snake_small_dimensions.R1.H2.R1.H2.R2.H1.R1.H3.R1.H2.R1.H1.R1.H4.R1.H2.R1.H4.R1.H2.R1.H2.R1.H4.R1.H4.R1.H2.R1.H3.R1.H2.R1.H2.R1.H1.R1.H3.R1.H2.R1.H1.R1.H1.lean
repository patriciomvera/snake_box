import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30519 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 1279072873654419468) (lf 819738699360550936) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1126004372998078634) (lf 109959216431168) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778271) (lf 96767761317936) (lf 778271) (lf 778271))) (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035920284480454790) (lf 109955995140124) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503843527) (lf 14161133582) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 882802289357127728) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 107212585238552) (lf 1171471) (lf 1171471)) (node (lf 11068532859376786292748) (lf 819747494782418984) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100949364644900102929432590) (lf 15973736558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15973843120)) (node (node (lf 46731190509587) (lf 711647910256951312) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617462112403) (lf 113254932676654) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827015) (lf 10738565132) (lf 1827015) (lf 1827015)) (lf 991329))) (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 8191210140077751713934) (lf 954846691940007960) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148527) (lf 139646433427520) (lf 34638576148527) (lf 34638576148527)) (node (lf 827427) (lf 6494001601647080685604) (lf 827427) (lf 827427))) (node (node (lf 110512261243017) (lf 3539291) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342766245) (lf 113257751363612) (lf 11342766245) (lf 11342766245)) (node (lf 128106595147913) (lf 122607358967856) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 15838576720) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 10939269166) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062946280693858444) (lf 954855485616947240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 7231763262812585050120) (lf 53331750395977) (lf 53331750395977)) (lf 7852433461)) (node (node (lf 954862087250813074) (lf 927820693310390288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64324987412501) (lf 819754096281436212) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901657) (lf 1044912086343876620) (lf 8120901657) (lf 8120901657)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3506491) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 918826688060915740) (lf 1400995) (lf 1400995)) (node (lf 1144019321196298398) (lf 1008922872817385556) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925315) (lf 8560172045895129923620) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3342701) (lf 13624254603) (lf 13624254603)) (node (lf 15637815465) (lf 837756396002197534) (lf 15637815465) (lf 15637815465)) (node (lf 15772278987) (lf 1071972720797663268) (lf 15772278987) (lf 15772278987)) (lf 9224444023324234301610)) (node (node (lf 44531361882121) (lf 116559171977280) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026049810447) (lf 94566053429292) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781943)) (node (node (lf 12282224791) (lf 7527172381168909221904) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 837769590544482358) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827037) (lf 104463134605326) (lf 1827037) (lf 1827037)) (lf 3490065))) (node (node (node (lf 10134560903) (lf 3408201) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 123151745138716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 1062972116733624328) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 97867943788586) (lf 15906709733) (lf 15906709733))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837764100167843978) (lf 918821190502973470) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886871693) (lf 14966718512) (lf 130305886871693) (lf 130305886871693)) (lf 13503584176538181550126)) (node (node (lf 97317584773261) (lf 123158389522528) (lf 97317584773261) (lf 97317584773261)) (node (lf 11215841098488869093392) (lf 927836089292013612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 680007) (lf 134149546344456) (lf 680007) (lf 680007)) (lf 2089087)) (node (node (lf 14563942553) (lf 83570937004056) (lf 14563942553) (lf 14563942553)) (node (lf 12282306713) (lf 918836583665762362) (lf 12282306713) (lf 12282306713)) (node (lf 6510321749) (lf 134150351650836) (lf 6510321749) (lf 6510321749)) (lf 3522845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 837753101628162072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227823600260169882) (lf 1008918473160097856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826975) (lf 12751994942) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869320014209028) (lf 3473749) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786663461) (lf 123151745286172) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 1071979316391034894) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 134152364916786) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789811215) (lf 123156241842204) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 1008898681950552104) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532684431) (lf 1062977070374420584) (lf 131405532684431) (lf 131405532684431)) (lf 16577896691)) (node (node (lf 46730922074117) (lf 7379454313390888255504) (lf 46730922074117) (lf 46730922074117)) (node (lf 102816619585683) (lf 139646432968750) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023575) (lf 91268860657676) (lf 2023575) (lf 2023575)) (lf 3162371))) (node (node (node (lf 1089541) (lf 3277107) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 86864505847836) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216705583) (lf 954873080219074632) (lf 69823216705583) (lf 69823216705583)) (node (lf 876611) (lf 93469494558756) (lf 876611) (lf 876611))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318121824393) (lf 123153356161052) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906121) (lf 1826976) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 130857453863016) (lf 1925227) (lf 1925227))) (node (node (lf 927820697673220230) (lf 139651063988270) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 61026184060971) (lf 7822338313941447966760) (lf 61026184060971) (lf 61026184060971)) (node (lf 12396576851988690042896) (lf 792721504474628104) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 134706416615636)) (node (node (lf 1677910035) (lf 810727105817378832) (lf 1677910035) (lf 1677910035)) (node (lf 12148170917) (lf 918833285130879028) (lf 12148170917) (lf 12148170917)) (node (lf 15101272265) (lf 87970460336142) (lf 15101272265) (lf 15101272265)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 88255274414894044227608610) (lf 1144006672784883740) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028272) (lf 1004379691844468744) (lf 175926223028272) (lf 175926223028272)) (node (lf 8929278100447367282850) (lf 7010555472807673069606) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 1144001175226794014) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 14966636582) (lf 44535388921869) (lf 44535388921869)) (lf 15906726093)) (node (node (lf 10035389073414974177288) (lf 123158389325888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 91277957943850287122169870) (lf 819749698234925100) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 765686708812726280) (lf 134705007206597) (lf 134705007206597)) (lf 2056315)) (node (node (lf 10330573011789929414664) (lf 954842293893496848) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388647) (lf 918834384642506806) (lf 12282388647) (lf 12282388647)) (node (lf 1810587) (lf 129751902421006) (lf 1810587) (lf 1810587)) (lf 3293461))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 98960341893148) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 116009215295500) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 127554758180906) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3539325) (lf 95117487743115) (lf 95117487743115)) (node (lf 1053944578863022218) (lf 86869472182302) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629901) (lf 14161526846) (lf 130306960629901) (lf 130306960629901)) (lf 16040911055)) (node (node (lf 792713258540826760) (lf 684626310076760080) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879686313) (lf 837768490630152238) (lf 11879686313) (lf 11879686313)) (node (lf 778263) (lf 8781505937789120135176) (lf 778263) (lf 778263)) (lf 140204310388927)) (node (node (lf 3959660571) (lf 711652312061558808) (lf 3959660571) (lf 3959660571)) (node (lf 12215189656) (lf 102262634971194) (lf 12215189656) (lf 12215189656)) (node (lf 761941) (lf 765702107344224292) (lf 761941) (lf 761941)) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 105014166282395) (lf 954846689523925016) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244511) (lf 1008919572671742016) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709958095064) (lf 15839002732) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 84122371432581) (lf 3408215) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128487) (lf 927851479636181020) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 14966489108) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 129755123646526) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81604190059559036492267526) (lf 107212987432990) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577765) (lf 810740299956912168) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770998018190) (lf 5239505895649074839560) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846315699)) (node (node (lf 83418980840614172431630340) (lf 9371702673355143708688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6863008549520194945170) (lf 927853678659469358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973385289) (lf 104463000387596) (lf 5973385289) (lf 5973385289)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 918821190502694940) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823216672799) (lf 8265069198701746569292) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 97867541135396) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 756691603112132638) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 130856850292846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 1098986069003206724) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 100066497396790) (lf 1187857) (lf 1187857)) (node (lf 34637904994319) (lf 8265069178910537269288) (lf 34637904994319) (lf 34637904994319)) (node (lf 942163) (lf 6125057697579801018376) (lf 942163) (lf 942163)) (lf 134705476960436)) (node (node (lf 3691241495) (lf 837748703581650960) (lf 3691241495) (lf 3691241495)) (node (lf 12148056213) (lf 98964100087860) (lf 12148056213) (lf 12148056213)) (node (lf 778333) (lf 91268994875406) (lf 778333) (lf 778333)) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 98959536537628) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 1004392885984198664) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 11140726822) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559947) (lf 3375481) (lf 15944059559947) (lf 15944059559947)) (node (lf 90067113590792198824411146) (lf 6863008537417445982238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 14161362986) (lf 44535388872717) (lf 44535388872717)) (lf 15906480301)) (node (node (lf 79724190736521) (lf 109964249989192) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189365777) (lf 918828887084367916) (lf 26941189365777) (lf 26941189365777)) (node (lf 9003002018649834406036) (lf 8560081958509419560968) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816755)) (node (node (lf 1261056275853246472) (lf 756688302966538264) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12282290327) (lf 100063611715638) (lf 12282290327) (lf 12282290327)) (node (lf 1728715) (lf 10738630676) (lf 1728715) (lf 1728715)) (lf 3473689))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 918834384642424860) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670170696942895236) (lf 116007872626700) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 8560172049193664806954) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 79169333723152) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416811) (lf 927828392710619166) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472097464460) (lf 680016) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1144045712696983758)) (node (node (lf 1543675923) (lf 756683904920027152) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 100059853537326) (lf 1466419) (lf 1466419)) (node (lf 1777875) (lf 6493893502061884063756) (lf 1777875) (lf 1777875)) (lf 1148553160883421374)) (node (node (lf 12550660251) (lf 774702703086764056) (lf 12550660251) (lf 12550660251)) (node (lf 11584834533905444192282) (lf 927843785873408058) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 761885) (lf 792724804620124198) (lf 761885) (lf 761885)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 1335431) (lf 1335431)) (node (lf 8191075032088930599054) (lf 900803496411463704) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956087) (lf 116556286296128) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958062240) (lf 1062957274937262148) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 110512261111941) (lf 3391835) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112224777) (lf 927853678659469340) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 122606687879206) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282196222757368004648) (lf 127556503011396) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113809185431691) (lf 107213658521640) (lf 113809185431691) (lf 113809185431691)) (node (lf 1062946280693907620) (lf 9371783751342576058408) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523155985) (lf 630578719991365640) (lf 44535523155985) (lf 44535523155985)) (lf 8121131109)) (node (node (lf 117108257235077) (lf 7600833256674315042832) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 116556286296110) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967257) (lf 129751768203276) (lf 8120967257) (lf 8120967257)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 352291) (lf 1144001175226662940) (lf 352291) (lf 352291)) (node (lf 140200551866527) (lf 1144026463994839116) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925351) (lf 127554355527716) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (node (lf 11342749833) (lf 774706001621647390) (lf 11342749833) (lf 11342749833)) (node (lf 5302231115) (lf 14966620196) (lf 5302231115) (lf 5302231115)) (lf 16040943819)) (node (node (lf 26939175854089) (lf 109964249595968) (lf 26939175854089) (lf 26939175854089)) (node (lf 25841409253391) (lf 1008898683561574440) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 6272640657369000624136) (lf 1728659) (lf 1728659)) (lf 17114783987)) (node (node (lf 12282175639) (lf 954842291477413904) (lf 12282175639) (lf 12282175639)) (node (lf 1098977826827436180) (lf 927840487338524724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 679963) (lf 7010555459613533536270) (lf 679963) (lf 679963)) (lf 3375377))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 99517413499013) (lf 109955994992668) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 14161084424) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 134151559610406) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 837756396404949022) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344237589254090412032012) (lf 1044957720505810986) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826438094895)) (node (node (lf 97316511015049) (lf 116561319755860) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055115281) (lf 94566053576748) (lf 26941055115281) (lf 26941055115281)) (node (lf 778329) (lf 9127460872) (lf 778329) (lf 778329)) (lf 16846250171)) (node (node (lf 10805780629) (lf 900803493189877784) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322663) (lf 954863184614424630) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 96766955749396) (lf 1663131) (lf 1663131)) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3490127) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875314855) (lf 927843783054671900) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528711) (lf 950349690858405902) (lf 4899528711) (lf 4899528711)) (node (lf 7449944167) (lf 127555160834096) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 83567178965016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1144001175227400222) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 15571083368) (lf 61028331806735) (lf 61028331806735)) (lf 15906709681)) (node (node (lf 7748434236364146507923) (lf 900799095143366672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 102262634922030) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1777815) (lf 666609716033650700) (lf 1777815) (lf 1777815)) (lf 1040449)) (node (node (lf 1279038238836817932) (lf 83567179055128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 918844280247222336) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 11409817642) (lf 1826911) (lf 1826911)) (lf 3162407))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 819738703118647320) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 1144024264971190336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843423) (lf 1062946279820984368) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 112155286831132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 14966439950) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 104465550524466) (lf 16577798375) (lf 16577798375))) (node (node (lf 25839664226311) (lf 10939121692) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318390292645) (lf 837761893560336424) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644899552838074382) (lf 16376291444) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 15973810352)) (node (node (lf 15944596496389) (lf 711647914015047696) (lf 15944596496389) (lf 15944596496389)) (node (lf 133602945179827) (lf 116553870213166) (lf 133602945179827) (lf 133602945179827)) (node (lf 1826967) (lf 882793497290637324) (lf 1826967) (lf 1826967)) (lf 991297))) (node (node (node (lf 1335443) (lf 3162419) (lf 1335443) (lf 1335443)) (node (lf 88521357598865) (lf 1008889887468552216) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576148511) (lf 8265060189303468556360) (lf 34638576148511) (lf 34638576148511)) (node (lf 876647) (lf 91270471270436) (lf 876647) (lf 876647))) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 1144027563506122780) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 1310803) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241449) (lf 15972810832) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124955783) (lf 13086752814) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189349415) (lf 1008898681950699560) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388905489) (lf 81372987424776) (lf 44535388905489) (lf 44535388905489)) (lf 112434528969722038816768052)) (node (node (lf 954862087049461892) (lf 1008885487811018768) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987297813) (lf 837768491032854580) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272277) (lf 1098955282677628940) (lf 15101272277) (lf 15101272277)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 954855485616750620) (lf 1466531) (lf 1466531)) (node (lf 139650796044446) (lf 1144030862041350228) (lf 139650796044446) (lf 139650796044446)) (node (lf 1925283) (lf 1044925280483409956) (lf 1925283) (lf 1925283))) (node (node (lf 10403045515) (lf 3162479) (lf 10403045515) (lf 10403045515)) (node (lf 128104984289417) (lf 86865713938462) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893197963) (lf 1004396186532397094) (lf 13893197963) (lf 13893197963)) (lf 1941613)) (node (node (lf 44533509398541) (lf 116553870237760) (lf 44533509398541) (lf 44533509398541)) (node (lf 61027123585063) (lf 810742495222071340) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974726248130400632852) (lf 6494019600652427411464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144050111280365750)) (node (node (lf 12282159239) (lf 7600977371862391160848) (lf 12282159239) (lf 12282159239)) (node (lf 11437512784544503578646) (lf 837769594302578742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810643) (lf 107761669537806) (lf 1810643) (lf 1810643)) (lf 3522833))) (node (node (node (lf 11208302727) (lf 3424585) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 8053440540) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 1099000913752653832) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 104465013653546) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944578930204834) (lf 927828389891932190) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306960629957) (lf 1004407182319927344) (lf 130306960629957) (lf 130306960629957)) (lf 17114718443)) (node (node (lf 97317584773257) (lf 1144037463741677664) (lf 97317584773257) (lf 97317584773257)) (node (lf 11215908654132681310224) (lf 954857687056285740) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 974931) (lf 7231979435594699227144) (lf 974931) (lf 974931)) (lf 8523735103)) (node (node (lf 14563877001) (lf 1143997876691763224) (lf 14563877001) (lf 14563877001)) (node (lf 12148088985) (lf 927843783054721082) (lf 12148088985) (lf 12148088985)) (node (lf 794717) (lf 882786896194338836) (lf 794717) (lf 794717)) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777367054) (lf 900803493190172696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 112158239719488) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 13154648132) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3490133) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 8053587996) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 950349691261059092) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 107764890763326) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863553039) (lf 10939727900) (lf 43433863553039) (lf 43433863553039)) (node (lf 130303739125925) (lf 92367030173736) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770998051014) (lf 1099005866588143720) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16846332147)) (node (node (lf 46732801155093) (lf 7600815242275805528080) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213631667) (lf 927851479636181038) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002143725928598) (lf 93467883945996) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3195139))) (node (node (node (lf 872488965) (lf 3309875) (lf 872488965) (lf 872488965)) (node (lf 88521290481808) (lf 819741997224149020) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216705567) (lf 1008916275747618888) (lf 69823216705567) (lf 69823216705567)) (node (lf 942147) (lf 96768029491236) (lf 942147) (lf 942147))) (node (node (lf 7379454317793767399558) (lf 3228003) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289447) (lf 1144037459110920220) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874296258756) (lf 122608298491966) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449976939) (lf 130857722298476) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394321764490) (lf 98966985769012) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34637904994343) (lf 8265060171711282511912) (lf 34637904994343) (lf 34637904994343)) (node (lf 12396644407632502259728) (lf 10738532360) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 134706416615604)) (node (node (lf 2080579607) (lf 819734301314039824) (lf 2080579607) (lf 2080579607)) (node (lf 12148170901) (lf 927840484519837748) (lf 12148170901) (lf 12148170901)) (node (lf 15101272217) (lf 1062937482520002574) (lf 15101272217) (lf 15101272217)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 94562295316508) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 1004384089891045384) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8560081975002093977638) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 32438747504683) (lf 6862999530218191224862) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710789) (lf 1004407181648838694) (lf 59928551710789) (lf 59928551710789)) (lf 15906726061)) (node (node (lf 10035389090457605750796) (lf 10939727936) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 91277957943850287122137102) (lf 837764092986343468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470204565) (lf 8781415865796572561416) (lf 134704470204565) (lf 134704470204565)) (lf 1040507)) (node (node (lf 1261056275853262868) (lf 1008885489422041104) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819292327) (lf 927841584031465526) (lf 12819292327) (lf 12819292327)) (node (lf 1827019) (lf 130851414065166) (lf 1827019) (lf 1827019)) (lf 3375385))) (node (node (node (lf 13355835527) (lf 3440973) (lf 13355835527) (lf 13355835527)) (node (lf 30239724199943) (lf 98964099989532) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 1004393985764278284) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 129753781469226) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 1417261) (lf 1144001175226941470) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 14966833214) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 17114718415)) (node (node (lf 792721505079378060) (lf 684626312492679184) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879686289) (lf 98960341893166) (lf 11879686289) (lf 11879686289)) (node (lf 581655) (lf 8560172030501967134728) (lf 581655) (lf 581655)) (lf 1148555360443678942)) (node (node (lf 3959676955) (lf 756688304577249304) (lf 3959676955) (lf 3959676955)) (node (lf 12080971928) (lf 1144016568389730362) (lf 12080971928) (lf 12080971928)) (node (lf 6241820701) (lf 792723705108496420) (lf 6241820701) (lf 6241820701)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 1597573) (lf 1597573)) (node (lf 88521357582479) (lf 1008889885857677336) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956091) (lf 113257751363648) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764448) (lf 15973220462) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92918464454789) (lf 3424599) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 954873077803057180) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1044957719029415956) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 130854635290686) (lf 1908841) (lf 1908841))) (node (node (lf 81605370651179753903570950) (lf 89620801847326) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 9371765736944066543656) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 720652915320127496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9224480056519836713138)) (node (node (lf 99516071190675) (lf 774698303832293392) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929061901273753084066) (lf 112158239719470) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901717) (lf 107761535320076) (lf 8120901717) (lf 8120901717)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 123156108083344) (lf 927828389891653660) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216607263) (lf 927853681478058060) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 104464611000356) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 11879653541) (lf 8264898036627138740254) (lf 11879653541) (lf 11879653541)) (node (lf 1044953874296258696) (lf 1004393987374891044) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846266603) (lf 8707908145663846449220) (lf 16846266603) (lf 16846266603))) (node (node (lf 9346855575561) (lf 107214598504502) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123601455) (lf 9371873823335123632168) (lf 61027123601455) (lf 61027123601455)) (node (lf 1745107) (lf 6493992579054663139336) (lf 1745107) (lf 1745107)) (lf 2023543)) (node (node (lf 3691175943) (lf 900799095143661584) (lf 3691175943) (lf 3691175943)) (node (lf 16443154597) (lf 1144013269854847028) (lf 16443154597) (lf 16443154597)) (node (lf 1007709) (lf 6494019603950962294798) (lf 1007709) (lf 1007709)) (lf 3244303))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119098552453) (lf 100059182383132) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 1004393985495842824) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 127554489745446) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932939) (lf 3408249) (lf 42333143932939) (lf 42333143932939)) (node (lf 90068884532267570048622626) (lf 819741997895434270) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928820162573) (lf 14966669354) (lf 59928820162573) (lf 59928820162573)) (lf 1067481769849749676)) (node (node (lf 88520417992845) (lf 112163273244748) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416622121) (lf 927836086473326636) (lf 35737416622121) (lf 35737416622121)) (node (lf 9002984002601856041108) (lf 8781442887394336833544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114816747)) (node (node (lf 88520954929289) (lf 83565970948120) (lf 88520954929289) (lf 88520954929289)) (node (lf 16577388711) (lf 1144014369366474806) (lf 16577388711) (lf 16577388711)) (node (lf 2056403) (lf 87970862989332) (lf 2056403) (lf 2056403)) (lf 3490073))) (node (node (node (lf 22541129293831) (lf 3408207) (lf 22541129293831) (lf 22541129293831)) (node (lf 88859811084653856798556166) (lf 100063611633692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 1044957718492545036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 104465416306736) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 79169334018064) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 9371873817837565493278) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1728592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040960233)) (node (node (lf 3422724115) (lf 79167924437008) (lf 3422724115) (lf 3422724115)) (node (lf 32439284441139) (lf 100063611633710) (lf 32439284441139) (lf 32439284441139)) (node (lf 1827033) (lf 78074720927756) (lf 1827033) (lf 1827033)) (lf 9408965512754617893054)) (node (node (lf 12550627475) (lf 7379472332187444281368) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957909034) (lf 954865383637680186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305045) (lf 11141382182) (lf 15101305045) (lf 15101305045)) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104918) (lf 918817894920978456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356146207) (lf 1144030862041055296) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 129753110380624) (lf 843877) (lf 843877))) (node (node (lf 92919001391241) (lf 3440987) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128457) (lf 112158239719452) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 122606956314666) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282128667113555558440) (lf 129755526299716) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365063) (lf 107213926957100) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 900812289283194920) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 720654014831771656) (lf 53331750412361) (lf 53331750412361)) (lf 8121131093)) (node (node (lf 117110136316053) (lf 774698308798349328) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 123153356161070) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 130851279847436) (lf 6510288921) (lf 6510288921)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 417827) (lf 92362064068636) (lf 417827) (lf 417827)) (node (lf 140200551833759) (lf 954876378753957966) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990887) (lf 129753378816036) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3195245) (lf 9597722763) (lf 9597722763)) (node (lf 15637749925) (lf 774706005379743774) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 950363985986175012) (lf 13893214411) (lf 13893214411)) (lf 16040943787)) (node (node (lf 44531361898505) (lf 112163272884288) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049810471) (lf 9371954888128416448552) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 6494001586253917896712) (lf 1744981) (lf 1744981)) (lf 16577880247)) (node (node (lf 10671546515) (lf 1008885487811166224) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 954862085102796852) (lf 1499191) (lf 1499191)) (node (lf 614427) (lf 792711605111881742) (lf 614427) (lf 614427)) (lf 3408145))) (node (node (node (lf 2617368583) (lf 3293509) (lf 2617368583) (lf 2617368583)) (node (lf 125906229502117) (lf 112155286683676) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 14966390792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 9002866883166711824422) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 102815948431499) (lf 837756400163045406) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947084) (lf 1071979318270083114) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13503584176538450182190)) (node (node (lf 97317584773263) (lf 123153356161059) (lf 97317584773263) (lf 97317584773263)) (node (lf 35737416572945) (lf 1144008871808335916) (lf 35737416572945) (lf 35737416572945)) (node (lf 729159) (lf 127552476479496) (lf 729159) (lf 729159)) (lf 1144052310303654074)) (node (node (lf 10268876937) (lf 918817891967795224) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 1008906380142968886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056347) (lf 97866467393556) (lf 2056347) (lf 2056347)) (lf 3440925))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875298439) (lf 954865381221548060) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893181639) (lf 1004393985898496014) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 129754184122416) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891648401546) (lf 89620398735384) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416805) (lf 774711499179786280) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 15839420524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15973843176)) (node (node (lf 1220629) (lf 927820693310242832) (lf 1220629) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 1144016568389681198) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728711) (lf 747685508469276684) (lf 1728711) (lf 1728711)) (lf 8523817057)) (node (node (lf 10478164980977407000588) (lf 83570937151512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911211163) (lf 927851479636181056) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 1062942981286101034) (lf 794719) (lf 794719)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3424553) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 837753097870065688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998013082) (lf 927853678659469376) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827023) (lf 1098975076840013872) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869319544422404) (lf 3391829) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 113254932676636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1004407180038225934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 129754318340146) (lf 15638257863) (lf 15638257863))) (node (node (lf 43431850270727) (lf 98966985670684) (lf 43431850270727) (lf 43431850270727)) (node (lf 97318390292621) (lf 92363272077352) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 16376389748) (lf 113813078204559) (lf 113813078204559)) (lf 15839592624)) (node (node (lf 29139004497941) (lf 756683905322778640) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816485367955) (lf 123151745286190) (lf 102816485367955) (lf 102816485367955)) (node (lf 2023623) (lf 87970326118412) (lf 2023623) (lf 2023623)) (lf 794689))) (node (node (node (lf 1597587) (lf 3195187) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 1143997876692516888) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216705591) (lf 918844283200045128) (lf 69823216705591) (lf 69823216705591)) (node (lf 942183) (lf 747687703466000420) (lf 942183) (lf 942183))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 116556286296092) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 1728672) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638012073) (lf 16375513168) (lf 15638012073) (lf 15638012073))) (node (node (lf 711647915559436422) (lf 123158389325870) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34637904994347) (lf 92367030321192) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750395921) (lf 738678308946083848) (lf 53331750395921) (lf 53331750395921)) (lf 134706483601589)) (node (node (lf 954862087250813060) (lf 79172890640400) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1387172460461703188) (lf 837768494790950964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564368585) (lf 792721504877281294) (lf 14564368585) (lf 14564368585)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 1008898681950502940) (lf 1351717) (lf 1351717)) (node (lf 139650796011678) (lf 1144037459111116896) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990851) (lf 93469628776486) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 15637749897) (lf 900806791724908574) (lf 15637749897) (lf 15637749897)) (node (lf 8634004080183119200394) (lf 1004399485067329574) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315497005)) (node (node (lf 44533509398537) (lf 116561319460928) (lf 44533509398537) (lf 44533509398537)) (node (lf 61026049777679) (lf 810742498980167724) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974708232082422267924) (lf 93467615510536) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121131113)) (node (node (lf 1253401) (lf 918813496874467344) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503480342) (lf 9371783759039157452854) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810635) (lf 9530114062) (lf 1810635) (lf 1810635)) (lf 3178773))) (node (node (node (lf 13355786375) (lf 3457353) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 139646432821276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 1004380791624548364) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 107763548586026) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053936882281627786) (lf 954849988058808350) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 14161428530) (lf 121509793800333) (lf 121509793800333)) (lf 16040943823)) (node (node (lf 6493974569610265067656) (lf 139648916504696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11215908654132547092496) (lf 1008900882584829996) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679959) (lf 855758701360300040) (lf 679959) (lf 679959)) (lf 115457101795695841518534718)) (node (node (lf 7969714099905612644488) (lf 711652308303462424) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12215287976) (lf 954865381221597242) (lf 12215287976) (lf 12215287976)) (node (lf 6510321693) (lf 1098959680724140052) (lf 6510321693) (lf 6510321693)) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 1138821) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 918817891968090136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 1144026463994478656) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 1310800) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3539285) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241189) (lf 139646432968732) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 1004396185324437524) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 12751339582) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794823) (lf 13087211548) (lf 43432789794823) (lf 43432789794823)) (node (lf 130303739125901) (lf 1144006672784932904) (lf 130303739125901) (lf 130303739125901)) (node (lf 999912930287337614) (lf 1099005867393450088) (lf 999912930287337614) (lf 999912930287337614)) (lf 16443662515)) (node (node (lf 46732801187861) (lf 8264898028930557345808) (lf 46732801187861) (lf 46732801187861)) (node (lf 133602945163411) (lf 109959216431150) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 96766418878476) (lf 1777753) (lf 1777753)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3326259) (lf 1409359877) (lf 1409359877)) (node (lf 123156108132504) (lf 837756396002066460) (lf 123156108132504) (lf 123156108132504)) (node (lf 34638307647519) (lf 9371954905720602493000) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 7010555471708161441828) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399556) (lf 3309923) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766217) (lf 139646433427484) (lf 11342766217) (lf 11342766217)) (node (lf 972888033719779464) (lf 10738098256) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742763) (lf 134156257230956) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394321764486) (lf 98964099989539) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 26941189316623) (lf 918826691014000680) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 87970057682952) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 134706416484532)) (node (node (lf 1677910023) (lf 819734305072136208) (lf 1677910023) (lf 1677910023)) (node (lf 99517816152213) (lf 954862082686713908) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564270233) (lf 90169483231246) (lf 14564270233) (lf 14564270233)) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3473729) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 918828887084204060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 122606285029384) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 104464745218086) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32438747488267) (lf 810734798640676894) (lf 32438747488267) (lf 32438747488267)) (node (lf 42336231399437) (lf 122606687223846) (lf 42336231399437) (lf 42336231399437)) (lf 15906676941)) (node (node (lf 10035389090457605750792) (lf 13087211584) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1450033) (lf 837764096744439852) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 96766150443016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1007675)) (node (node (lf 10330573011789929414664) (lf 1143993478646005776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12819292311) (lf 954863182198341686) (lf 12819292311) (lf 12819292311)) (node (lf 2056415) (lf 134149948997646) (lf 2056415) (lf 2056415)) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3457357) (lf 11208417415) (lf 11208417415)) (node (lf 56628540203047) (lf 837769590141796380) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 14161117196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 130853293113386) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055131685) (lf 9371846796239801221150) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 14161576004) (lf 990904631520952460) (lf 990904631520952460)) (lf 140203773485263)) (node (node (lf 792721505079378056) (lf 684626316250775568) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11879653521) (lf 98964099989550) (lf 11879653521) (lf 11879653521)) (node (lf 974871) (lf 1044909887320621064) (lf 974871) (lf 974871)) (lf 1148555360443547838)) (node (node (lf 10671579283) (lf 7527028270378879615000) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 900822188109135930) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 11007164452) (lf 761933) (lf 761933)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 1138823) (lf 1138823)) (node (lf 105014166282383) (lf 83570937298968) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211759) (lf 1144027563506122816) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764448) (lf 16375873652) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 110510650499205) (lf 3539287) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786647049) (lf 109959216431132) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 1062972117538930708) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 134153170223166) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81605370723237347941498886) (lf 107212987891742) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 130303739076749) (lf 8264979106917989695528) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 6493884492663606050824) (lf 44535523156041) (lf 44535523156041)) (lf 2007157)) (node (node (lf 117108257235091) (lf 6862963493724590800912) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929043885775664726162) (lf 113257751363630) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385241) (lf 9395896332) (lf 5973385241) (lf 5973385241)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3506485) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 954849988058529820) (lf 303139) (lf 303139)) (node (lf 105015911309471) (lf 954875279242330188) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876163) (lf 107763145932836) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3309929) (lf 2885804043) (lf 2885804043)) (node (lf 97318121808009) (lf 756691606870229022) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044953874296242312) (lf 1004399484933111844) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906726059)) (node (node (lf 26939175854093) (lf 107214866481210) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060943) (lf 954855488033030184) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728707) (lf 90169080578056) (lf 1728707) (lf 1728707)) (lf 8121147447)) (node (node (lf 10268893331) (lf 918813493921579024) (lf 10268893331) (lf 10268893331)) (node (lf 16443154581) (lf 900818889574252596) (lf 16443154581) (lf 16443154581)) (node (lf 761883) (lf 93468018163726) (lf 761883) (lf 761883)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 102258474074140) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 1004396184519131144) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 129753513033766) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (node (lf 90068884478223274941366282) (lf 819742001653530654) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 1004410480452206634) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 97316511015053) (lf 113262784872526) (lf 97316511015053) (lf 97316511015053)) (node (lf 26941189333009) (lf 954857684640202796) (lf 26941189333009) (lf 26941189333009)) (node (lf 9003002017000365523092) (lf 104462731952136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816699)) (node (node (lf 10805780631) (lf 837753097467166744) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841255) (lf 918834387595395126) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728667) (lf 90169885884436) (lf 1728667) (lf 1728667)) (lf 3522841))) (node (node (node (lf 40133315338247) (lf 3440975) (lf 40133315338247) (lf 40133315338247)) (node (lf 88859811120682653817520134) (lf 1144014369366392860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 1071979316256817164) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 107763951239216) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774698310208405636) (lf 107212047908880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 954849990474891294) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097415308) (lf 1826896) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16040960177)) (node (node (lf 10134659219) (lf 837748699420655632) (lf 10134659219) (lf 10134659219)) (node (lf 32439284424723) (lf 1144014369366392878) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777863) (lf 639588118269378572) (lf 1777863) (lf 1777863)) (lf 1040505)) (node (node (lf 12550627467) (lf 774702706844860440) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 1008908579166224442) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305037) (lf 1062940782262845478) (lf 15101305037) (lf 15101305037)) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843104910) (lf 927825094175735832) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956079) (lf 123153356161088) (lf 69823350956079) (lf 69823350956079)) (node (lf 876645) (lf 134151156957264) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3473755) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920688686960707141640) (lf 1144026463994478620) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 99135754527527676485861384) (lf 96767761342512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 134153572876356) (lf 15638257865) (lf 15638257865))) (node (node (lf 113809185431687) (lf 107213927415852) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062946280693907596) (lf 918826688061112360) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523123217) (lf 6493893499862860808200) (lf 44535523123217) (lf 44535523123217)) (lf 8121131061)) (node (node (lf 810731505810817156) (lf 837748699420803088) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 29140480991253) (lf 1144037459110920238) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901705) (lf 134149814779916) (lf 8120901705) (lf 8120901705)) (lf 3490055))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 1351843) (lf 92363272028188) (lf 1351843) (lf 1351843)) (node (lf 105015844192414) (lf 1008919574282502222) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892547) (lf 130852890460196) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 128104447385737) (lf 810734797835321374) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 1044951123033391140) (lf 15772262603) (lf 15772262603)) (lf 16846250155)) (node (node (lf 44533509398543) (lf 113262784528448) (lf 44533509398543) (lf 44533509398543)) (node (lf 34637770743823) (lf 1144006672785539112) (lf 34637770743823) (lf 34637770743823)) (node (lf 64327135043605) (lf 91268592222216) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975)) (node (node (lf 12282159251) (lf 79172890787856) (lf 12282159251) (lf 12282159251)) (node (lf 34638307680295) (lf 1008905280631341108) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007643) (lf 8781442890692871716878) (lf 1007643) (lf 1007643)) (lf 3440913))) (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 6641602578041397330052) (lf 113254932529180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 122604673957896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1044926379995037734) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932933) (lf 3219847) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 9371783745845017919518) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114897932) (lf 1099000916034355242) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13503516619794991923246)) (node (node (lf 88520417976457) (lf 123156242038880) (lf 88520417976457) (lf 88520417976457)) (node (lf 91880723694654925561987088) (lf 900814491527741484) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 974937) (lf 129751499767816) (lf 974937) (lf 974937)) (lf 958573)) (node (node (lf 10805780617) (lf 927825091356753944) (lf 10805780617) (lf 10805780617)) (node (lf 12282405033) (lf 1144014369366933558) (lf 12282405033) (lf 12282405033)) (node (lf 9224371956932425629850) (lf 104463537258516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473693))) (node (node (node (lf 40134926016521) (lf 3211601) (lf 40134926016521) (lf 40134926016521)) (node (lf 819747502366670982) (lf 102262634922012) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503794375) (lf 1004396184921784334) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 130853695766576) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828891447050372) (lf 83567380529176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416781) (lf 774711502937882664) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 15839518828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 130857723297968)) (node (node (lf 15944596496403) (lf 79172890492944) (lf 15944596496403) (lf 15944596496403)) (node (lf 92487031319405306755432466) (lf 109955995140142) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023635) (lf 765699906978791436) (lf 2023635) (lf 2023635)) (lf 8523817025)) (node (node (lf 1279072873654468628) (lf 810731500105793560) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138001528610987) (lf 954873077803057216) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 1071950180540858410) (lf 778319) (lf 778319)) (lf 3227943))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 10551960982613777399830) (lf 7822257240352062128152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126002723126591642) (lf 954875276826345536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2089183) (lf 11946688562) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605869320014209030) (lf 3424597) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 116553870213148) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 122605076611086) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 130853829984306) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 13086752796) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577771) (lf 927833887449923624) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532717199) (lf 1062972120760156228) (lf 131405532717199) (lf 131405532717199)) (lf 7852679219)) (node (node (lf 46731190542357) (lf 756683906530738192) (lf 46731190542357) (lf 46731190542357)) (node (lf 133603213615283) (lf 8053588014) (lf 133603213615283) (lf 133603213615283)) (node (lf 1630359) (lf 90169349013516) (lf 1630359) (lf 1630359)) (lf 8120967233))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863954577) (lf 756691601501437980) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576082975) (lf 8265069196502723313736) (lf 34638576082975) (lf 34638576082975)) (node (lf 942187) (lf 8560036937906308562980) (lf 942187) (lf 942187))) (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879653543) (lf 1144030862041055260) (lf 11879653543) (lf 11879653543)) (node (lf 128106595131529) (lf 1310815) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 129757942218856) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7600770206283894702214) (lf 13087211566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189349391) (lf 1144006672785080360) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750363153) (lf 747685508200841224) (lf 53331750363153) (lf 53331750363153)) (lf 134705544077493)) (node (node (lf 1237015) (lf 810727102059282448) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 900818886352961588) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564368537) (lf 10738581518) (lf 14564368537) (lf 14564368537)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 92367030124572) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592305) (lf 630578720192692232) (lf 4362592305) (lf 4362592305)) (node (lf 1990819) (lf 96768163708966) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3342703) (lf 13624270987) (lf 13624270987)) (node (lf 8560081976655523119240) (lf 86869472034846) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 14161330214) (lf 1679437) (lf 1679437)) (lf 13429720636300764741676)) (node (node (lf 10035244958226898321416) (lf 123156241842240) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61027123585039) (lf 819749694476828716) (lf 61027123585039) (lf 61027123585039)) (node (lf 102762974726246480931749908) (lf 7010528434717234380808) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13872496543863466164312)) (node (node (lf 1261021641035644936) (lf 927820696129224720) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12819292339) (lf 900819985864589366) (lf 12819292339) (lf 12819292339)) (node (lf 2056413) (lf 127552879132686) (lf 2056413) (lf 2056413)) (lf 3277077))) (node (node (node (lf 10134610055) (lf 3375437) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 837768490630152220) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 87970326142988) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 11409162282) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136398098436) (lf 3506557) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8633913990596238000266) (lf 1008893184392560670) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 14966734898) (lf 130305886822541) (lf 130305886822541)) (lf 17114718439)) (node (node (lf 720655664502898824) (lf 139651063988344) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 97318390276241) (lf 1144008871808794668) (lf 97318390276241) (lf 97318390276241)) (node (lf 974943) (lf 8560145008904202862600) (lf 974943) (lf 974943)) (lf 140204578824383)) (node (node (lf 2080612379) (lf 7822131139562495524888) (lf 2080612379) (lf 2080612379)) (node (lf 12215287960) (lf 1008908577555349562) (lf 12215287960) (lf 12215287960)) (node (lf 6241820749) (lf 747687708834709540) (lf 6241820749) (lf 6241820749)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 88521357615247) (lf 927825091357048856) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244527) (lf 954876376337989696) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709890961569) (lf 15570567272) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663433) (lf 918844280247222300) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 14161182740) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 127556100358206) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 139651063988252) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390243469) (lf 810740296198815784) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998050958) (lf 1099008066416705644) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16577880243)) (node (node (lf 83418980732527781374738436) (lf 756683910288834576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 133603213598867) (lf 1144024264971190318) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288981) (lf 792710505600253964) (lf 6510288981) (lf 6510288981)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 123156108132496) (lf 86865713807388) (lf 123156108132496) (lf 123156108132496)) (node (lf 69823216672815) (lf 1144024264971583560) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 8560081973902582349860) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 15637749927) (lf 756691601904173086) (lf 15637749927) (lf 15637749927)) (node (lf 1044945627757707400) (lf 14966587472) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960491) (lf 8560172060188781084734) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394254614662) (lf 98964100112436) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61026184060967) (lf 9371864816135868874792) (lf 61026184060967) (lf 61026184060967)) (node (lf 696403) (lf 1098966279136378888) (lf 696403) (lf 696403)) (lf 1103514964915290292)) (node (node (lf 3691192343) (lf 837748699823554576) (lf 3691192343) (lf 3691192343)) (node (lf 134702322573477) (lf 1008905279020466228) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008925627771322520) (lf 6494001589552452780046) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 94566053412892) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 950349690455752712) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 107763280150566) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 810734802398773278) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928820162629) (lf 1044957720237375526) (lf 59928820162629) (lf 59928820162629)) (lf 15906676909)) (node (node (lf 10035389090457605734408) (lf 139651063988288) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416622125) (lf 900814488306450476) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117540287063797563540) (lf 7010555456314998652936) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523833403)) (node (node (lf 1261056275853262856) (lf 711652306021744664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16577454263) (lf 1008906378532094006) (lf 16577454263) (lf 16577454263)) (node (lf 1826971) (lf 855761999895183374) (lf 1826971) (lf 1826971)) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3490125) (lf 13356032135) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 100059853537308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 14966423564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 134151828045866) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3506559) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131661) (lf 918821193455861790) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062962225558880396) (lf 14966882372) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203773452495)) (node (node (lf 792721505079361672) (lf 711647907975233552) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 97318323159184) (lf 837769590141796398) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038938879508502) (lf 720654015100207116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1148555359906676926)) (node (node (lf 10671579275) (lf 756688308335345688) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 918836586618650682) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241755165) (lf 765703206855852070) (lf 6241755165) (lf 6241755165)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 1143997876692058136) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 1008922871206674496) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958095008) (lf 107762877595716) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 92919001325701) (lf 3359067) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128485) (lf 1144024264971190300) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 122606553661476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757368004680) (lf 13153992772) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 87420906365067) (lf 92363473403944) (lf 87420906365067) (lf 87420906365067)) (node (lf 792728653582860428) (lf 837761897721184296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412365) (lf 76974940848136) (lf 53331750412365) (lf 53331750412365)) (lf 7852679253)) (node (node (lf 99516071190661) (lf 774698305040252944) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929061900174174208146) (lf 1144027563506122798) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288969) (lf 127552744914956) (lf 6510288969) (lf 6510288969)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 86869471903772) (lf 319523) (lf 319523)) (node (lf 140200551866551) (lf 1008918474770874444) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876131) (lf 11006509092) (lf 1876131) (lf 1876131))) (node (node (lf 2885902347) (lf 3342697) (lf 2885902347) (lf 2885902347)) (node (lf 128104984289445) (lf 9371702681051725103134) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 14161313828) (lf 1663051) (lf 1663051)) (lf 16846282987)) (node (node (lf 44531361898509) (lf 107214866939962) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637770743847) (lf 9371900844932887904296) (lf 34637770743847) (lf 34637770743847)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (lf 8523800631)) (node (node (lf 10671562903) (lf 927820693310537744) (lf 10671562903) (lf 10671562903)) (node (lf 134702322458773) (lf 918833288083767348) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 96766553096206) (lf 680011) (lf 680011)) (lf 3326223))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 99517145063557) (lf 4295344156) (lf 99517145063557) (lf 99517145063557)) (node (lf 55531042086981) (lf 1004399483054063624) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 130853024677926) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 9371765731446508404766) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947140) (lf 122606955659306) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 61029808201775)) (node (node (lf 88520417992841) (lf 116559172272212) (lf 88520417992841) (lf 88520417992841)) (node (lf 35737416622097) (lf 1008900880973955116) (lf 35737416622097) (lf 35737416622097)) (node (lf 729171) (lf 107761266884616) (lf 729171) (lf 729171)) (lf 16846315707)) (node (node (lf 10268893321) (lf 83567178907672) (lf 10268893321) (lf 10268893321)) (node (lf 105015642742935) (lf 927841586850152502) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 93468420816916) (lf 2056395) (lf 2056395)) (lf 3375389))) (node (node (node (lf 40134925950983) (lf 3457359) (lf 40134925950983) (lf 40134925950983)) (node (lf 100616656707719) (lf 102258876825628) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 122606285078542) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 11811815472) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 107212048367632) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403964941) (lf 1008893186003435550) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 15570985064) (lf 1695823) (lf 1695823)) (lf 16040927409)) (node (node (lf 12013707411) (lf 79169132396560) (lf 12013707411) (lf 12013707411)) (node (lf 63225878470707) (lf 102258876825646) (lf 63225878470707) (lf 63225878470707)) (node (lf 2023641) (lf 81373255860236) (lf 2023641) (lf 2023641)) (lf 1040481)) (node (node (lf 15944730714125) (lf 837753097467314200) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957843482) (lf 1144016568390189114) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14832804045) (lf 1071947981517602854) (lf 14832804045) (lf 14832804045)) (lf 3326245)))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843072142) (lf 8265096191712208519192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956063) (lf 1144037459110920256) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 1062977066146562152) (lf 942181) (lf 942181))) (node (node (lf 110512261177481) (lf 3490139) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318121824421) (lf 954876376337989660) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 116010289201200) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257833) (lf 15570108496) (lf 15638257833) (lf 15638257833))) (node (node (lf 113810124972175) (lf 102259078152238) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062944631225090188) (lf 927833887450071080) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 78074452492296) (lf 53331750412305) (lf 53331750412305)) (lf 66528305913909)) (node (node (lf 954846693886673028) (lf 79169132544016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64324987412517) (lf 139646433427502) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973286937) (lf 882782498147827724) (lf 5973286937) (lf 5973286937)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3440955) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 900812289282998300) (lf 1368227) (lf 1368227)) (node (lf 139650796044470) (lf 1144027563506466894) (lf 139650796044470) (lf 139650796044470)) (node (lf 1990891) (lf 134151425392676) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3309933) (lf 11476770955) (lf 11476770955)) (node (lf 11879653513) (lf 819741997224280094) (lf 11879653513) (lf 11879653513)) (node (lf 13758980235) (lf 1044957720103157796) (lf 13758980235) (lf 13758980235)) (lf 15772246187)) (node (node (lf 26939175837705) (lf 116553870213155) (lf 26939175837705) (lf 26939175837705)) (node (lf 61027123585067) (lf 927836086473179180) (lf 61027123585067) (lf 61027123585067)) (node (lf 102762974726248130400632900) (lf 7010510420318724866056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783927)) (node (node (lf 10671546503) (lf 1143993478645547024) (lf 10671546503) (lf 10671546503)) (node (lf 11437260579116744491030) (lf 1144013269855305780) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608356753915930) (lf 97866064740366) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457297))) (node (node (node (lf 9597689991) (lf 3375433) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 116553870065692) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747322053) (lf 1044957718224109576) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 96768432144426) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022219) (lf 900806791725056030) (lf 129205167022219) (lf 129205167022219)) (node (lf 130305886871749) (lf 14161412144) (lf 130305886871749) (lf 130305886871749)) (lf 13503584176538449985582)) (node (node (lf 97316510998665) (lf 123153356161091) (lf 97316510998665) (lf 97316510998665)) (node (lf 11215908654132681343016) (lf 918828890037256236) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 729111) (lf 130851011411976) (lf 729111) (lf 729111)) (lf 1711434936395595868)) (node (node (lf 119307817394313) (lf 954846689523630104) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282405017) (lf 900822184887844922) (lf 12282405017) (lf 12282405017)) (node (lf 1810525) (lf 129752305074196) (lf 1810525) (lf 1810525)) (lf 3490077))) (node (node (node (lf 40134926082057) (lf 3244369) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981128999074) (lf 1144016568389681180) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13490512007) (lf 1004399483456716814) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 134152230699056) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401540) (lf 107212584779800) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 59926403915789) (lf 810740295393460264) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 15973638254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 130857723297968)) (node (node (lf 46730922074131) (lf 1143993478645252112) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816619602099) (lf 112155286831150) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728663) (lf 792721504743063564) (lf 1728663) (lf 1728663)) (lf 8523620417)) (node (node (lf 1279072873654468620) (lf 810731503863889944) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 855786745484361882) (lf 1008916274136809536) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1040479) (lf 11812470832) (lf 1040479) (lf 1040479)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p30519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x392634a859d00fa11dc28e849a9c5b0d4c20a84489a9f353c724828b1c592bf62ca8afca00339542698d889033214440c4fff84d20f127fec8ed102f232440b4ffb830e07f27fcc04b02d13f2e2f881851f963ec40e54fe78a5e061c7f34ff78c1207040f882209feb07a47e54ff381b207ea7f8c4bb0bb93fbe1e483b89fdb1f5c0ff4feb8bd6061c0d58f8a9fd3171c2e484029fcf1c6c2a14f938c123e4a7f2c5f10b421c6c7d44fe38c0618527cdc5c90b823e6a7f0cef111a53f7e048808b004d20f6471883c9fbb14bc22a853e906f23ac41b46158b561852447c8eb111e15ba7edc7390e7a19227ecc6030b5218427ebc8ed10ef232443b4fd5830e1c6c7c54fd380f6073a57ec18703952bee57e878315f53f461b98ecc9f9f182421c8ec29f9b14dc2ee4fcb830a07f27e4c66704bd3d762998f5c8fdb21443f64fc78bea184a41cc8d710711f3e46b87ce9f8b1c847c54fc38dd6142a7cecf9d0fc53f063a987510c913efe29b87510e253ef61a08e7c9f77181c3aa84390ee5154629985f70aa13ee629985509f6f01c40e7454d8a6615327dac1e903f93ece0fe8fb18fb21f327d7c1e703563dfc10348ef91de072a23fc1ab1f1d02b623f858a815702ac00580ac9f5b1f8c475884708913eae2f986109f53061c7c3c52f1f0d3e9e1bf83fe9f4b0dcc7414fa386fe100a7d0c6e31f3f1b9c3244f9d91d622927cdc1c104353e660f7811704313e2e2ca852f1f153e5e35a82e49f2b04cc0fd4f93886a07047614f73886e3dca1fac1eb0e9a18040d8837308460fd441e88e30fca081a7c8c47b0965238647188e09f1f180420881eb040d3e36442886191c62182443c8d7110d3e2e2a181cb1f13221447187cc9f0f150c44388d70fb607f27c2c6810ed51f6647187d89f071f8c47588469f03079c7628f7f83fa3df63f188eb0fad3dee0db8ec29ad3180c6b4424b807a092a7bcc5f708be153a7bbc5a1039d3b7e2618ede9e1302fc78447f981061fe446d879e9eeb1a3c346858a9ee71d547b8c73f0ed93d0611f868f1e813d6e11f83e507a6162c3478f5a8c87190c31c806305011f4e45487d29edf02fc07a4f6d8faa1fba7b5c7f111ba20741b04f6982aa03d2795cf2b0fe103fe06485dc81f703ec00680fe9ecf1ad41714f658cde1caa7b1c6af068202d416a4b018d0e0aac7974aff96022bfc1bf8b029dfb15d42bb8efc9ec302d419c82d49ebf08cc2fa80f69ebb17cc2a84f5b80de0a027acc0c505c93d5e31186c69eab112c26a845c9ea7002c092485b9146216a7a8c6330c7e1b4a270c4e109d217727a7c47d09653d363b186da9e9711fc0134f49889614f422d4f478b4a162a7a2c3c907c93d0e36586489e8301bc1414ef3809e3bca79fc1f503e6009a3d4c8dd0f511e263c480089e7b01a4172863905093cee199835e9e7307cc201478b8f1600221b1cf2106c511ce22684e708e5208e225865b0a7a117226fc4e309be17723eac8db10451e6e3cd87d49e6f209c467880a9e6b199c33687049e6711342394f3180de162a465c859118a232a45dcf2b11753cbe03482809e5b1ea4795c8dd10393ca613e827f002a18e417448c18ce208f41d9825e8f2f1e5c4604f2791b61fe23fec23d00a219cc131478f8f1e1ff2457c62d0f2e22ba792c44f00d6142434484849e470d7c790c7f911b6206a78fc81b06c13c76386872a9e371fec404c8dd101113d614f823d10520984317863109e920a6005800d050218e4172437982e60de23c8c79110513c6622680510ce611ba3e4c44d00a219cc23847958f2a1f22403c8db100d3c5e3fd882591ba2092003c23b000e01541bd83bb050513d6140801505c913be27a85c509dd3c5645f87ad91461eb2789c7ab10af233c42b4f118e1a0e5a787c23d00a219cc1304f0d917a1fce46787f29e17196401c824e91571e3c455862c9e131aec1724d698be6168c3094d538472016c19c82729a971ee4096c8eb0fc504ae09580150259351e4d487211391350e02c867b04e534fe69f8d431a9e0cfc6a94d4386520c946b44d3f9a86352c1998d469a7334fc69c8d430656351a69fcf091a7e0c9469d4f09866e0c8c6a74f0781961772782c70d1e07198c3944f01818a1ad41744eff8d161ac43784efd8c061dac2eb850a90cb23244324efb8c0616a43094ef98036002c33784709a6f0a441448d369dc7180c7714ee18c0a3b82251c0bf060a03d224fc4a3093e162a77bc6bd05c91d663ac87570c913bd60f78026896b11f423f8284895f12d42ba84ae9de711342a5866f08e51ade35c86b70bb93bc647188849ddf17ac2a08eed83f63bae44388d70fb53ba63ec88e3114d3b9e25c84d890f3130c28947998f3221e2772c5a90c063b7c2e286109dc712ec2864ee188f6144276fc47b0c06143276ec7550edd3b6e30185f50c213b6625d84ea9daf353469e832b1aa93b563aa8711072d3b4e35d82e89da318042d081ab04163b3e0e788ef8fc623ac3e547eb8fd622a44774ecd83d20fd2765c49108b214b4200c85511ba21f21ffc4010bb60ffa764c6790d5e1b72763c1bb03da0882762c60103ce3af2761c1f104353b06206837307853afe1b983a49d7b105c75d45b183ca026c1f245598a5e15642d885429d7706c41034eb98bf617f461e40c1817a03042ee4eb7846a092a75ac04701ed) (ReplayFast.packedGroup 6 0x417639f876ca0a31a94257502d8b42061c6d0902b9f120722453ca4b13e22d644538b55208240562f985a30c212d5e0809014914f17c40c38da10e363bc47c588a703563ebc55c822716ad1f163c487c4a05312e427d4faf8bca41727d4c04f08dd3d9e22a9027111a1e6c57e4f61a0222d2a7aac1af15f93cf63e78afc9e531b0c37e4f0b8cca11aa777c91b14953b2e23d84aa9c930104022854e9a8717cc3084d3789ae13ec475c87110cd238e2fe905091bb112c76548db8a3a392246bd029205923563008fae919f17ac7d44007847e001a464c52f1ddd231e2c8902a8497197c12548c5847e3d9a461c2411e5122de1208f3c915b09047b348a9846e3d82451c6571ea922861478d3686f308ec1bc48518526350a414c24110510b8e11f82e28ecb08d478542098c020822137c23704dd0dee11d837a86fb08ec1be4273846e09ca138c23704e10b5611c82d485a308e416842d784720b5a169c23905a50b6611c82d888b3112c22c445b8896116a22ec44b08b915162978544849308d4124424f846a093a27ec5fd09f9150e29785428a7f14bc29f45478a5e151a106c6010419081630082048417180410545ff8bfe1d92281c5fd0a0514062fe850089f717f427d44ff8bfa13fa126c2350499091e11a82469087214442148959152225202ec8a900b91f0645487c08fbf22a43ef4009919e00223d1c8cf0f451e2e46e878a90ab237442a47f191ba1fc2436c8c910d91efe46487be8f3b235c3ce480591ae201244fc8d711a920ce46b88329123238c448486991c621a2418c8e31061224e4758892907723ac41d4845908a231a44ec845116d2206422888090bb211442e47b591461ed23d2c8a30f491f1e46287c68f13236c3c4489b91b6230a3d7c8db0f5d18b6456862c8b7f22842df4899913a16fa44bc89b0b7d225644f85be9127225c2df4891913216fa2b7c8950add1e76449856e8f1b22442b7405d8f3a0172004c78d001109d611b8274a0bf06c4103c601040d41762cd860d8bf6183282dc3f920ae18fc170801d072d41660db821a9d7b180475e4f858c0e3e12411c03b10453d8e11c8f629eb309047ac4f2f847e3cba784c2411e113c061208f009e23090c78844b5847e12d277bc2411ded3b763038edc90f3181443c4ed584863b52769c2411da5099611e826484c708f4131446b889a11aa238c44d08e11c4e29b871282f314e40bc425f847a097a130c23d04c1097611e825c850708fc1414285847e0a12170c24105c1185e30186168c27180c3094281847e0a0213fc23f04fd09f611f827c8aab14cc2aa454f8a66153a2a9c5330aa5131622884c488db1134236446f889a11ba286c6050a191216227848485d30904174505784820b8a173c24105cd0b9612082e48a1f1814287450b8c0a142a288c6050a21144e30285128ee7181c3b9476b8c0e1daa3b7c6070edd0e5e12183968733090c1cc439584860e521c8c24307210e4e1218392843f182410f42198c120862761c6091d85086e304821a843b182410e476d8c0e1db23b8c6070ee141562d48fc69fef10d47fb4fbf8e723efa580c23f160113d618184f4a0a716a476d4ec78c123b1a815c52320550886304822088fb11f42c55051840a16ec27e504f897613c27cdc43b1f3541360d783c49f0b1cf47c2504b8d061a9a824c5f31fb1411e302847b0b1541167cc8ab8a07f20f43f24f998c123e627f6c1af1f151f8e3f188eb1fd93f1e3018fc6a07b17c47da4885910a238c3e681c69fc31c847c34fab91ce21be454886e8c33180c30c486188ee3b9c24c886110d13dce7c6849692372bec5ac891b13e23dcc7d58b550b4640fa7d5cfab169e16a481f4fab80fe1a547f04f73a082246c4f8903d0c0e2d648228f73169607a47d58fd90be63f945aa4faba07a181c8208afb16b2246c4f88b4f00fe1a547f08fab16a93f862d081871b423f84442856d11c61f340e6504592360fa27f0c5a10e3636847f087469fcf045c08d80269b4316842f88fe692372d6448d85ab207d246e5ac904115f640f430885f30bea2d442e286070c3208941148ab9132e03ec06c891b1f862d4c28c8109025635d248dcb5116aa246c5a7869508aa148c6d08d9f0cca11aa7c3c5f11f0d410e0db8fcea0832d6481fc78116ad40f65ac877516b540ee7d981c6a07308947c94f7b8c0608947bd50378c0206ac10350358bd6061c7da4fc9847a3f22431c8d710c5150629781871f6a3bac2a05021a0421122819c10f1da11f8642887e0a06317ac0c381c71f623ed2413c8cf104d40be30182270c2d392603e8e48a05b181c375876b0ede1cfc21e502b8d2a01f422a849c9ee3182421d8f70a0531824375811f0ed61614288485f90e2217a813c52f0a81409606c81fe8c23180c3085023830e3e2a810c7d910913926724814d10c6235c3de501f90e21ee27f9c5ef1fe53e1e0c68f86a03b06340fe501b8fce406641c83c4a02f20ac3c9c00911461e4a80ac0cf02d1404e03c81ce9d7718042188ebaa023181c7b9500f8c0210b475d4fc388f63f0a806c7d90f75222e454888a8f8721443e1500b8f9e1ef2438c8eb10e127ce03c807d13e53e5e01f80f483a309047cb41c783a2157c0e346158c06089430a50098b7a16cc0fe50078f9e212a802c55f0aba0f12801c0d90a32052a7bcc5331ef1)) (q (ReplayFast.packedGroup 6 0x451e2d284b2a28b0b9435d86b50e01450e023804b0a9d13ee36c8477097213ec2ff4ef5a2563bd27f3c661058d3bd67f3912b043e08740df8ef4a2833f6c3b8409381260234013510f8092443a89fc0bb025144f637584bb0e06142c34f86a32277161486a51398dd61c0a89bc69b113a1fda89ac5d709d544ce0f8821ca263120c08e850ca25f027c828512d9c0e37441ce8deca25707b40dd821a8e631cc422c4aab8eea2aaa834c1ed20d144a634d8083224f1e9445a506386ca1964831881ea24b02fc891c03f01ed448625c84fe91df062c4774a4b8b52292a883c1af220d447e0c589e097431c845d04835830e16540f38834a23b218c3a28496a23717d430b5119813e16a425950238bd606bc811511783ce40da88ac5a100f63bb27e2c18b1f8913762f3845509b923be2f48f8a906b06c4477905e874b150c41a83a48f571fcc3d54a1f906a3afa2acc559222a287c72f511585da0be46c54a1f85e636322acce2b0ab238a246cc2ed05f639aa468c2f51cf515661778d86891b013433882648913166450f41cd8a5e1224441888d1de2223c3cd88d3039a12343a34545835623bc81b448b809e3cca244c52f0ab2151424581cd0f961e6c44788d90911122e2458493111e23443a34a1f8b26168450f46838d0a1a0c2c551139442166c62051118bce136c83a8542a207440c70a510f8cda0c54132510d835e072a885c455204d442644388e50ebd441e0d58ad49f8b17a47e2510588aa42f2881ce07073e37b2880c30d03a1222e16e8648906b222c41a48099012207287fc1e921fb17c40ff50fb9ade346c09f8da4a1cf439c25550f9830a072a0d2c7df108106860d2800f03413f160d78fc49f2b06ac0f38595030e17ac84a85431106223409687e11f2a081283cc59120f143de02480f4a1eb031401348b7818a22da879c0c51ded43c635d82e4a1df171430850ed8d4a1c120e4c7cf039143ae05f82e4a1d33e843b550e7808a3cca872c4510bb9438e0878204891312243a350e180fa05322f0c5e10c19437e375850aa1bb15d428550db88aa3a5a86cc5890441435e2168107041543567e0876aa1a707ac868c4270411433e33490cd8d621922865c37f21931d5420150c79e2611624cbc109132e13fa820c1090291246e08482048e6321743fb46ef8e6241042d586192082405448d46ed8dde1bb432450c58cd611ba861c7350e8d43062d58edaa1771dac3b686d5081642ec2804ebb83ce3aea103c1e7040d42fe242858a89bb14fc83a84dca17b179c77390750a7d360e22a8d82a17721ec3f682089b3f1c840c68de096b31f5c0968871168f2d1c1024b5588aa367a5a1c12d04112ae6337846a94971a94259491b8e624104525891b16aa089455c81e707c62d645a185931fc142e6385872aa16f02ec07a50b58b0a12ca859c47b0a1542c625c8892a15f012c23650ad809619bc23850ab88ee40a2854c11d004d429e238866b09e142960348284a147054c2864b5187161c4a5a7c6731e652d2e1b68704968f15ac27e49f1884607ac82f49978b760812398d04116a21cc46b48b548e63292c4f88731132e2d440c390a3169e01ec5ac8da1205a22340d781ab0fc22d1c55c903d1695428e8208b51214316a430c509f8fb207ea84ec43b0435426e025846e96973e4c5a550998f9e238a84bc0bb01f142568158542a12717a40c587210a854246229817b0a9d42068408498a11f09e43a086908fbb136c43687dca11b017c052508b8872420e3aa876c9fdb1db43b5840b0daa082c27f80ad90ee1fa2033c06701593d860c58f8a9af3011401f84ee9a8713ac025847096b7011c07a43838e760e0c3894b51a1061cc44cb89f1149608ac7b08b5101f6036480a8b55030e35e45ac87751a862d6a6bccb5516a21cc44cb89f1169e01ec29184551a3235e46cf804108d9350e2f885a91fb2350c2e38b551ee2061c38d8fed168d4226324908789821b942854f6194961cc44cb89f10bea2d643ba86111fb22d6c2d18b4f16aa01ec0c38da1205a22340d787e1168e40f47b0478d8a5e12cc257847508a61e34778853ea10b07c41104f8d8c761ca224ec49d07033e3429f41bd837a0e02471c7e710ea238a841c731046542062b581cea0fb3f6c3b545078d6e141c262504588f61432777c4bf09d93bb60d781ce96af11dc27e4b53808a11b2398d08116a21cc47778b5713e241046b48b5506da3bb45a7851516a62d645258da1110604b483e816d02d601c4049902d01fa069c0d590449ddb0db404f86a502de05b4257804b017603f25abceef06da41041138ab91496079c4f881ab1dda17cc5aa8b5716b1420682085f50c2e41042fa82271572292c776d04116b23bbc1b681e713e206ac30885a316aa2d5e6d0902d1dda220c038812d16ae081283fc5750c213bb62f881871dda368283ec101023e2ae483dc1ab03ce081227dcfd709f541e622a902720ef135c83ac86d11113dce2f384551ee6409a839c21903e210fa1c0c38102f141c6337846e9bc711546f148a78976142a398d071114e41046b48dd316b22d5438d8e1d076a1cb639886330e5941c645390411ad22d544f8818714953cae75b8f2b06c941be25c84fca0db16ec27e506b8ca63ada834c1bb02f1419e7c68498a0cb1a2c14250638fe63ada7b3c5ef030e3d9a830c7930c59) (ReplayFast.packedGroup 6 0x309c63b4c318c0618246578c2783ba08c244dc3dd08891d3e197833519061814304812b07820544629467d8cfa0cbc19a83330c0e18243a78c7b190a0f2c222474f8c0a182409581530782326233ec39b05d62cc42fccc930c0a18241b0859982722cba05bc39b162a2ccc6378b31069a0eb4175831918961fbc3fa8f27100e226c42d8c63016e3354302860906c204c409c8145190e02ec093805500d22cac66645818d5e0b5205bc2eb19de00f432f86c3166216042438d07016d1606175858108b20bac2c08cd50c0a180c1b081310b32147429386d11861166630286090b31160666a86050c120d8409885810b33335c62e86af1ec60b5464380af2361160630286030a4a14642918c2685a705448d840b799de121c22d84590a5e179c2638cd519b21abc7b182d305aa02e405b85f90b0215cc1b0867d0b3212aa33ec4db10ce21c4449874f0dbe1b6c33e84fc8b331494352859899b3315466c8cd706c21494162859898c7312c1cd804b09ce19ac23784871a0e318a625c39b048e312c1244c6399aa19ac02584e708de318c35787ef100e0b5405780f7192704c41b04c639926318a683c6530cf244dc1244cdd8cf21a6a66ac6050c120ca41978335198631f403480bb025d324e66b814506c1323609880f698c731542538cd898971974329865f0c9600a4017803919de139c2378c4b1de634347108c629897312c2538c92966308d4175881f10361fcc403824b048e0924001802f0072192c30e86530cba1964598830d191a0ca416a4c8d99aa323466e84e70a96122a598cb311a112cce6708b33060a31ba630c05b068a2caa599cb3319d6178e30386090bc61112599c5cf0b9a102c599840306fe181c6308d071a1e10cc20d8bd29a1f341c303860915ae10745694d078c0e182467ac42f085a10545754c618c0e18246308cf5159210645614cf58862325620b8b8898c3181c3048b75157e107c5b84b338c0e2ccc6308c9516f6106c5f54c9598c22ccc20f843316ed318659986070c122b745608b37883a2b62599c6070c122ccc59b842908262b0a59bc60716661824564840f15d52cce2158411161b109c5c44b038c0e18245818b0d08562aba598cc61192a343c683854b23352cbe0958c82965719fc1394b19816a3d5a2f1c5e308852c561d68cb896270f7c1164ab38c0a181c4c6c6bb0d161bc2411c6050c0e1aec34086f0875b0eb41848c6e8bc3031476945998c0a180c598851916550eb66378ca904a2208c1d685990eee17822f1c5cf0b9a2aca2f0c6050c0e2ccc4c880f102a62cbc28b8c868b33094430186070bc62cea1d6c82304a226341d681eb0b3210ac10487e50fb21ddc2f045e38c061dd459c45e18c0643f4522459983d61814303860316762ccc28f8599114a04b41048411164d16663038603167617842cc8b3c8bc3178c30643ad84a218142e785cd0c0e180c2e08573162a2cec5998b190a3e101c202837f075a0ebc2058b131f7206c42f08b36962b09442e785cd0c061ddc58a83a9080d2ace1bf84068bc3163c2f08f9d041526361288ab2904732a4128882302ba263467a8ab38c12180c55986070eee2ada67ac6050c0e180c0848b330eee2cc24c6c6070c062632411c823195126364c887771319208e3018609045e0c5412d82590b8215cc09880f107660ec47dc8f3319fa316c67a8d0519de324402b84cf104546d63d1881ea367227440151b180be049a8d7c68b1e5d15b601a82468783181430480c500d204ba1dfc3c10ada0efa789c03708b23c4c07151ad805e3ada8d5c06f00d214328d4c6b5060e3d628d3c659234e3c3436351a7806a3ada7abc6af06520d8440482d49e43016c7904f2d86c23cb40724f218cf6217619683611e4209ca30dc61b1ead208e01684911046020c42e87a6a34b02cc19182d4a3471d3421185f103ce417c3f287d9107a23840ff83f705ee1d7a8d0c5ab04523f1a1ebc5890ed61db434583d70509467e01f815122c5467637484810a15466e2538665008a11c2820c519208146662a18eeb1fe513762c884dca32f01a48ac40918b4e02440cc81e4a32b363471582ff1cf5464e82b82e9017e0c82710c0450cca129c2374d3b8612012407e4d338212236a698cd33052e0a4414d8d309a6734cc14c828d1a7534ce7108d329ea73d4c07b5191801e03da8c7ce391b2e0be473c518d808202a28c5ce3705e636528bbd18b22ee362c17a8d86a2ef0bdc8bb518b9b3238ec1798e6aa3130bdc75051878016005c0cf5185851a0a447155183841e030c09251818032006c7ed517f808645f63368260a2f704c41b2517981b2053a8bbc2ff1c5145d6024825ca2e72d141b98b4ca2e31aec82b4e2185263882852cbbd17ea0dcc5ed45b58182450c07a425f8cda097a100c68b214907e60fc85b5040145be25582c5095945b66ce87451b2d45ae3b787710e7a3f028b4c6a51f2116de2db879ca2cf048c0908026a2cb012c8b1c0bb01ed458605f80f6a2bf08fc11e82c6a2bb0134028854ea2b718dc0088647033a1cac7dc5159850a1cf43458772a2af1fa443b87e70c02042423b879d22ab16dc27e509fa13e1f920e5c5a1039543ce8798402a2a315348a88fb8a2a70e4c388870f0ed94546027819ca29f171c2e48404a29b002c07b514b8b0e06fc28691498986009a7bcc5a51ef1))) (q (q (ReplayFast.packedGroup 6 0x1bbc2b68c830ae617042fc8ca902ba31922e0cc550cfa309a2b9c24919c111ce025866b08e515b630186090ae615b465445738ae602dc78785c10762153c1d98c550b9a3244682853d19dd173630386031836305c3bd8c18876b2c9438d8b208493173c2e683b50bc6102c20282489627002c006812e8bc733ac1da85e296071a1c14f866704c2002c14043b5876a32a2462cc210db2304a1dacc6302c202dc62a86ef16260db462883b509ea31bc46286b516060b9400a827c98a31814303860902b60db458f8ab1164e2c14087843319090ed605b8c550dde2c4c2e785cd050e0dbc0b0816318a20ed463ac2e120ae00346504c5198de1be46284b138c0e180c3048b1298df31d46374cbf817e440265cc7130c9132ce360864890bb016c42e4851846e214262fcc5b19720a2c6644c539eda0df2628cc53196632fc1498c5098a7332c629828d18bd332e1458299199d33161bf84449987018c0514cb58c720b92658c2ed197132be00880fc995701248be4ca18c62098264dc0bf05c132663338c978092098264ac15b0255324e1e58c898d0e09fa643c70706f9320e6378cb905f2338263fc77f167131f60f5903698f7199c15e8c77808609825bac2b116e931d665c82ff19f931ce0418c6b8f4a1fd2632cc5b052a32e262ec7771839315e343828298ab181c3018c4d8f061e143bc8c4497d707a47f24bc595ca115456f4b758d0e018c1414b2f8d5a0b522fccc6319510926303860904922f142fc8b748ecb1a2c13f43b58752100a05bcb2f076a320c67080b719d62fac3b24c4b80d209f25f5c32b064a33241e08cd2978b2fac124c24917892fae303860916ea2b643f5c43317d502de59780b70c0e182422185e305b60f0462587eb189a331462b828b196931366268289051e3142626cc53052a32ca624c9bf0eee26ea5bac6070c122e246248b0318a92cbe1da86090c0a0dac5974ad7970204244cf43b5876a33ac1da8b750c122b5c20e8429086610bc56c8b0315a52b5e3038609189a2bac124841516062b5a626c6050c0e106c0878c1496eb0ed43038609189a2c0c62a8ac9192a2dd262acc551586106455f4c55883e10c45b84c4d98922f163038609178a2dec20f8ac0978b181c304841108262b2258ac4f91d911d963b28ce09607173c2e68fa28ecb181c3b2882397121dd45c34765888e33aa1dac0b70c0e182422285e307961fac1da8cb919c20a2466443b58bc6182430384450fd6110c1bf83ed07760bac1cd8307104632e41da8cfd19ce32443b28f6d06f12bfe3438c54956f018c1404ab380c609f23f5c30b0fd52abe3438280904734143ae8cfc8fd733f43ae83b31a091d3e09a836486bb04cc02b808086631fac2ff40b786622f1458180b7019e0e6c1ae8317104619f467586090e9e2adc557841715fd19f633e8ca89047181c30483f908850d76654836b18c50cc66138369184e2f1458180b7019e0c8418b835d0cfa3284559837f07f232ac411832b066232c464c820118ed2ace303860908863c04655833118ed0d7605b80cf16060c5c61382eb0736181c304867d06ba0b6c62484431955208e41183331629208e5598ce28cfb180c304856d87c608b21aec6050c12325c650856d0fe220741ae8131027e19f48d88822978b2f143038603189a307c3ba8c1c989b2f1430387770f0230825e2c5cf0b9a313462e840319d618245e2841f0832104c5684bc58c0e18246328bc508222b5a632c6070c12103420b8adc98c7180c304822e98bb181c30484449607173c2e686070c06182458183a908062c4e589844498ab0a0400d864896072c0c626c6030c122c4e5898ca89607094458186070c1211046754ab78c0e18242088413156d3126303860916ee2b0c2158b889607309c1248b0298631de45244c278c0e180c599cb270eee2c8a598c05916552c561a3834318fe0f046624ab3866a0cbc64283c11995208e3018609026208bc626467d8c0618240988135045e31da2fcc42708522baa2ccc2a900c60eb6345828085a70cf405a82d48493181c304841d0836103c56e40b79666092430286090b320bac59980b704920e6c58a802f048e1fbc79387f1103a0eb416985f900e20d3430286070c1219f435d8ab30de2208c33b82c706ca1d3c67584450776332402c82748e9f181c304841d08362ada33ec0b71a011666098859885a70d3418c831705a60bac2fc42d38c0a18243a780bb025e04ac034815319320c8c64d4249816e2ccc1a68b15075a0e6c30286090cfa0c6418b82490e9e02ec169812f18aa01a41918c528e9f1814303874f1dfe2cc463e832318f52cc6193832d19851d3e66d83271911092617582491a010b4e302860905a5092612486f319f1092662d86050c120924169c0bb05a5092632982490fe220741b08131186119f605b8b33162a0bac1cd867d061a31d462486f318e6194c12487ef1e4e1d3c5988ab318d52cc630286090cf609cc02a805b18ca0314097474f8c0a181c3048eff18d60cb463280c5166119f605b8b33069a2c541d682eb07360c8405f874f0fe22074613867c989718143048b30984f18143048d0118b62acc664832d19062cc602f812e8e9f092432c8cfc8cfb0bac61340b787362c545998c6f16620bac05b867d0e9e309e64986030c12316c6138ca89863180c3048c31027a) (ReplayFast.packedGroup 6 0x35d409f8dbaa4931ddc610506d8036008422781250a1915ae438812d0212082c104856b20d9491e0d5820aa4831a8492050d78092435a922c4271781490e1aa814ca4831a74324523f8da213c427784bd23160c7c18e83690ff9439629a90e4a47b1bac919523b8da213c291cc9b30a3e2fea42cc5270a3626da3e3c7c710b148de28f8bcaa46b1b5438152338976143a7f8c6051fe148c630284bb233a3b6436686c91f9948be34d845910ab21544594997932e15ac28050d183d64342916c4bb2165205e302919d1f990d261048349102e1fa27e6c6490eb23f325a3c4b902122d1a868c10721a1336625d8cd8a45712042884e5d8d3a12ba0bcc38902f1390e6b68e4305163972914c42d03ce417a913cfbf1f4148960da819303c9488e0c38542a4430044011819c899b13346a84ccd999a1db290fc52116f948763358f32a4370bd46fc5219809a068a44ac4171129485e2ba850ca42b211440141f3832607ca232c1b1082e082a0ccc5ad03321192909c243047e0f6a908c3dd0401483e1478b30a41b04b47c7520b848609041ff520987961db2903c17b20794816368920386d60c82900d1311e7d126623b851509313ffe0d8842d1ffd406e33586690a99403e0d8842d201e09a480d436784a20d9c19051ff8b0a15dc8e0c6a523813b3e2198b7c841b06c4106420583563b3c10251fda07e0fda8fdc05f004d47e606c845511913bb60f388c883e707cc77650a7a14e13b278ac5ef01be07fa6a5cd4b04112dbe0728f150d8d225620d8b6e9083225442051f78ca6093a30fc37d0c3e093a8fac0d703fd131606084c4a3e72a4c28a8a9ea3e301a4092502988aa40a485c515da28603da232c4651c92450c8ae8052a3df3bf437585c50b8e142c2c2876aa173145485544698e5a175c2e390b908d219a42754b439686211a477c1ab11dd3d962a78f651f712d6608484b916b207fa8f6c1e7035616847e551eb9e4a162a3ccc799109d479606c87dd1a1940a681491e4a3d311548f251e78f8622328edc4b923b547962c985e70a7d3c1e78385dca3c702848b4447d8e8211f286bc30921ad4786335846a9e0f1d54783840523bf1afc26251c98a323b9a2b2c109097217b430081eb08221d3410491c90fca159444851dd9d2e13546ca51db8a3213f28ecc57d0ed53d762d18f5ca3af16a423d84aca3ab09441f44f4b889e3d2a8e9c523029d474623a8a4aa39f05ec1f950e788f616a48738f72a39b19ac33084aa9a97352c0a54efd8dd63bf430851c98c0247228e5c73f0ed5472625c81090a3202b41028561238f22443f251c58d4a1bfa8e1c4b91aa133162038cc50809470604f84b2a05321dc444489990ee2262788c4b910e2224c2b0902884ef1bac28741c3802e09dc0e18f1107b546fe03f81ce9dff18d4322872a8e8718f432287431dfd03e600580f8a37b017c0924b4f80a22d3a44bc79d112d402e805814ca3770ec40268262a37302ec092475b8c6218cc3ad51b782ee0e5a8d3c62f0e85469613e827f00da3dd28c5c0cb05d145f611e8241062d45263368262a2731c2c3ad511380be028a885c6310c7e1ca2880c671061e325a87ec66f00963cca87cc73f0ee11556334866b0aa9436e36c810b224109963368264a1af02fc07c50a9823242a2865c2db0809430e3388262a13b19a4394507d8dd6336489c85d709821a8483e5093884e31f2812c6c501b6136a7fac10921753f5603180a69f8719c43954f078c0e1d5478384049f5f041c1044fa385960fda7cec00b001a04927b9c5a91f2102b625c8109040a02b427e4f6d8e2a0ee27abc69f0d463f027a3c71d0e362eb2790ce911cd60fbc7424eff889e14d42c54ef381d203bc0134eed870a3b22774c6310c721a9a764c1b502f1376673a8e7f0a7a3762725cddd1d1614f474a4e2f896612b4713c6651e65354629785e711210e062ce85ed08aa1c6c044c381092d021e043800101110e5639f87390729350610f821d0af217243094a758826103453a4d3b8c2615d42bc850d0bb2086269bc5e722152bfe11f8afe9a630bfc8d34d0f85223c82477c72111dd34362f790249a1306bc87c45078b8a141a683c5911ee534162d090c29a030bbc8d248d185da234267cc489222533be0d890d699d710dc8654ce78b423bb21ebc06d07ad338e05f8d3a99c3070484e4cdb8b2a424a66cc6071f85092e11a824a99af0c1c45648a3806e228a1f9c5a307e512361db848c99ab0e1c7df4cd38be23f52667c5110a1e120c8a44ccd8e7a1ce47e08fa10edd332e2998f4699931774283c0c70a0d32c625c8d36995307c410c4ca18f0a1e044a64c918b4617cc2a64c85889a191431a85a70a9e15340cd872a990716442ce895893330ad413048a19a6226644508e27052a3502632d18b1ccd0fee1fd85dc98c7148c26e46fd8e7e1bf262ace751b860c9c7324c51889a113c04e85ad09591dee3bd87870efe259a3bdc94d0ef6253a613c51521b52cfe228844f21bd26666988d511c5e0a2c7254993856e3262467c1e90b811bf60dc858a8cfb3ebc7748ff48bf306342f58f808bc7408481a45cf927611544a245cd8232130c28645bd8daa1a4c37e43f38be6153a1f8c3f30b7a0fc22e0c595119d15ce2b98b3f020e26622b9c10f0212264a2b6c0c521e109266708cb119a502de1248c55016e)) (q (ReplayFast.packedGroup 6 0x66c7ae52fba00e1122877c41103d64bea63fc5a921de42ca59ecc7f16794c6e98d8d36a64f33842ed8f70a64b08cc11781b7210920d620b8834a64717ac0c3841111a94c8603d851d02914c7e23b851d0a01409625c9024853b09a414e527b80be00fc93d531d869e1122813c187204d4c6e441887121714c660d58f669f9706ac0f38fcaa44717ac911504181b206543dc9040a62f00fc0529315802a03da0fdc5eb030e07ea989c6d90bfd4c462f780d923914c3e03d9030a61b04b41034ca9836e088c654530b84524b22984c48708aa148c6c290af1c2d44162ce871b22094c1e083930588660822981c5c30b154c0681081fea5ff21242244b5983ce036428c8b58a5fb06543eb4f7da1a23df487f4faf88363eba97dc18b0a891f063e0884ea53f40fc82f4f3d9e7a1f6a78ec58509590ebe33883ff075e3c72949c1072525497e328925ea36707c43aa84390809354e33f86af06764a7a454cf27100e354c31188a89c8739a472983391b8d38968d98e250526390a8d9c2450532390a34cc27323661a622dbc7e910ee1f9c3008477021e16dc281527786aa49da97cc559062e1bba05ec0bd01ed4bde20b841117854bd600c801f02511026121824108114bce0db8218a5e31c8461a52efa5d62b3a976c0c702514bae38e872115e94ba66bf81331a510e6631f839895a317b48124abf912a4ba4568840f157d4ba6206841515811bf630386fc912b104444a44c5898a17726a3cd470e3626e27a3cf4718321c845d84db3867636ca211cb771586108c5b84b4196824b9e3c186ee91b3404435e91710ed5234697388d911a2397a973ce2b1c760bc471452e583de0862865c0271e7e432a24ec52308aa1272971c6e5216548360f38fe1203a157c90687d6a03b17ac80e52e18446410a96fc2252591325610a8c94a5bb0abc62b52db83c207542c552d983b6010415f815922253d6e7ad91a4a5af06dc1128ca88adf11dc2d0856f0f362d1a96ac2ab155d27263628d98937327244dc52d384d23932968c735201d495638a875e9f573eac3af50d983d23e8a82fc74d1f453b363a68ecc9f1f1f943f4889110ee158428149c98f0627227c1c2250b563e6c309484380de0a023b9c5c70c210d2620a84491f06082a0b8d0d90ee50436087834881a7104425c85ef03ce180444985bf11221f5c3f6884310e607fc7da92551f1e0fdc85c803301a605c40868f630f26203a7d6cfad20bd314e36686488c3b18743138c53049d4b3e3438f2e996714d429b85d10ba632ca966c66508e14b2e267849108b14b262d58618919714f47a488cb0e454b1e27c8528a58b0eec1bc52c38d0e2ada95ec57907a24af2960ce0907de37e230fc80b0fe6209c30f4f5b87a23d6a23ec1b90b5a11f295fc6d109dd4af67a0828300da162a60fc781183d3c36786824ea577328495cc9490f06258295bc1e7201d3d2e2538f4aa5674acc95acb9b0f062e12959c7850f022e1a4d0c13d09f22682839d07308894ac63c1897c9c6311dc1c04ddb802a00340534dd5861631ea1d1cded073f37fc1448df2873b0e746ea8e3f074238c21cec39d1bb60e7c6f0439d87460e7474452af826e35fa956c015001a028a955ce751c6a0a2472752a980761f1a953c7090e1e0ee2952c1e3095202aa0c8c17303214a8e383837a98d700c46358082a54302d47b181150f6a203a94fc273000a0b528b2d165233e12b294ec1c124ce4a262ed82208417043c0d8820a9fa71bac7ed90d49e9719943534eef84523f8a5a3c59f1fa5221608f928888bf017c89f41ed83da08620ccc18b110a336a0cac871025a079c5a340eb813a16b42fb845f1ef2066425681951e9603ac77747c783221f1c22e529b878e0e4294cc017003a04a294bc6d5224146d63bb8aac810f46d40434c6b98d6092a94ac0c505d14a4e0f3843306914a4621c81f121063b742c4856d044145268a4831d04b94a3e021928d8cce098a945c0c505c14a260db8f99043205b40f68fdea50f015c015813301054a1615f928383ba028a940c88d24ff1f840fc527d80be0294925c00d025146568ca924a9e0f10e40f887550c0e3c1a3a3c71b0e8d456611390a0837f45648cb81bf044149ee0a880bb0146009c8de927983da3b2292bc5e924ad49de134834aa4eb142c2878483024949ce00a8280a1870ecc861527181620392937c05b065a09ca8cad26f232a0be46cc526f85fe0bec6c6524b9c76492c8ca526d9eea42fa35ec6bd20ad49ae0c288d4831f1f140c744ff8972146408584ff203e400a934c5330a6e1cba10fc225036e41cc10f52678e7e1dca932d0110e7e0ba435e876a9a77047c69d82270b8a172428685870431087e0db8225043d498e3aa876aa4c30f2c92d525f8926116292ec3f91da5496e150827ca4b307a47c346bf8d7e0b9292bc18711a949560f58411041143863bb87851805265e1ad90e08ad7042409688710ad6102c3b886d5132d49263c292489a77089c69d45078bb2141a5a8c73b16a134de2c88d36a3171afc8c541cd8b3e07328ccc5eb233116d629985b4a2b7008c8ad51578a3a455a27dc51509f5452e0dd914a893b164424e4f678b2a3d9a84ac5952129218628a886091bb00c446e5253897a1b02928c3af0e1a1cba927c72117e52e5608481071729493620b841b16e5492e17e8d869aeb) (ReplayFast.packedGroup 6 0x324294ec43b253945be226844f22dd3216098893d089a113c650894926ba32148b7c5a922dd3216483893b01b214640988013004203dc4a6801b127244144a28c8511fe029403d8d16a6bb11340098451004217d476d90530b46429c27586d101e94a2621d8f7103824a22921c10b248545de8bb8436a6b308949ac535b90ce220c26b875d0a7d4d662fa8fe298cf04c42fe84c7097217bc68680d901ee1f5c6338892a6af0d5c22449558bea1b44275493d92aa1e0c49e454f8b4e153a872c60903e243929aac5a70aa532162f98c84a51f0af49475353a67e37b29a8c5911fc12e5e35a8f588dc304245cb46df8dbe188c370524982121ee4801467d8bca19f260fcc1f2492311260fc783183d3d0e3678f42a69f21144084f498c9e124c7a452518ce249429a6c21523794d2615c90c2a5fb12e444987d71a19455e2fe84b91126455a815c591205634da97dc1351a25453605d914d227d469e38491a70e51492e0d1885f8016492a07cc0bb01f244fa24cc47708aa12e424c885f09f921b643684d8973b4bf497d8b9ca66f1ff488152fd8eee1e045cf52fb8eea2e6a95bc47708aa01fc833526d9a6a0a3c711526b808602a292fc5d909d5410628c9040a2af219c26d50678bd6167c833902692371d2c27dc737085e13ea2dcd1570f3a16e448d4ff383ce4bf47f951e7887643e28bcc88f110647a284cc1090a3a11dc0d59099168d3af62f780d903ce1f8c75e51539b6e3cc610a812a87af0f5c798926c8113164422a851508ee022288ec18700f634dc8f391789e7b03647be45438bd2150a77ec705219e1c0a760c8371d81379e05d8eb49b7b447443a4db39e7a40d26d7c03124bd353e06c8d4a9a731b8c3604d098d261c546824a1f8e42287a280c07b08ee042c28e814d203e14022a1c5910a85082e216820a96cf10b45a44b619c8e36dc19c8e5e90c311544304b5f852a379a027c04f08d92d762cd8d08969b06bc8094b498be249aa5a1c27f0eca1a343b84437886e4d3241fc83f10720efa527c1e71fc1266e39a92b68c77198c39485738c761a9a24ec07d093910de4cd8573086e4b241f4499b8dde266c3c18a4e93371bbc9a484370ae60fa40f086ef0452089476d935103ce1e0c5a4899b16be3b145a0c5ef13e703643f1449d8bce12724cacb43089115ce377934916ce1cfc46c9011086e2bec5a08353132a0f2c21d935113e62d341b791cb0b8e3bf409585731b5e36cc6de4b4d96ce40444ca843b26a227cc21b8afb16820d4c3758b5d021e0dbc0958db693e74054985878313ea4cdc5a64995886e2bec5b38b4106a61cfc87c876d0dd6171c4ca9351083627cc30b8b5d021e2d840ad8157235e353c77783eb0c2215e41d483da96c3106c6e04b5d8f062d824f9c12b06de15cc6dc49958e7e1db42e38fd90bb643e43758afb16820d4c46c9011038240bc110836f1f0649f48d783eb07b634e41d489f31a9e103c4ca4437886e4d345ae83dd07c21bbc8a9935116ce07047b890f90e7e40442e385db0ea21bac8178221202a4a6439681a1072e0f6c150839d0f062d125b3c77916cd454e9a68b5d07c21bbc5a0841b0f0627d480a8a4f24ae2d8a5aec6ef0ef22d74377934d086e454c7bd92fb26a24d3c5b353518f062aea9a7c4371dba4d347bd85ab0dd64d3c1148618a69f1bbc20b8437025615cc6e04d3189a634c28b9c5ef16b1454e377915316cf1e0c5b35153886e2d741f186ef25f6454c3c18b4d22e6103474152fb8f062d22973c1851bb93e962068fa496bb4b9c9a68b4913ea06bc97d8b630dde1de45b38a4f030e20d457e8abb0f9a2d743ec899b206a07e45a680d921162d7c2bb8edaa5f740549a64fb19eaa3ec481a50ef83ce151221bcb410dde4d3421b83e307ba1e0c877456f8bfa15ba805c07b20162d1a877c6ef08162d244fa8a4f035e43bc1ab899b202a2d8c5ae883515752d7680a8b63044e456488d8b5d1ece2d7a877d0ef202a2d8a877c1af25f62bf221bd34d0dde2d04205843707ce4b9c5a28b4921de4b7c55d50ef949e17e40f38b631f5a35a41ab8229133510de9a686ef07c21e0c3778b4513ea40545b184370ef22d9a21bc595086e10ec5a690ef15754d3637793498f0a1e0c5b24a1f8316287c66d47998f321122613c48723c2309a99bcb632646293a99ad2750255486e58287851611233628686f08223080c08848cb8cca426a312c6251bf20bc490d82eb1bda382c99b8dfe916b08e405a80570f111f1e29e865702e61b143e3479587961d92391c2eb02be0dba34bc0491ed118966fc82f1243637b46ff82b30d86486c6f69335009237e41788dff0cae0bac12e8c9922020e6c7078e152692374401d83a91c0e1c1c31284870e8a232a312c7450e0e00ec29e86570c4a1c8c24988cd1a561e540af8191038a02aa312c03b0cae3d24465885b0c4a22d434b534985d601249a44f4980763d229a5c04d26930ec412e534780c2075c0515345814a4d0e00a80f48183030407a534185820faa643c173190d3da605d8f68a66b4cd46c0533fa436384234cc67b0d3126660218998a67b0114862533b85d60afc1b749c189a205044e053399bf20bcc6f65331a662035c06d8a9aa66f0acc78753359c220bdc6fc533385d60acc1b75331938a037c4be532f85de37e2996c2eb01f54cae1138f92a653)))) (q (q (q (ReplayFast.packedGroup 6 0xff6357833b16623c6c16a43fb87fa0fea492cdab0922215c43f92c69247366c71e82ff1d5505de0bb819e886307c486441c98862072449244319246006c8f784309bf71c6c8f4445b8926116a6fbc589257937d61a092a088472afc21149a1866a26823a3c5930e8d1cc601e873086bb00ac1ae4def8b42443247fc5ed11fd378e062934c8113179c0444d398ea634e26e9c595204d236639f88d89b57195c9654d5182c64a1222ec65f08b924561788914990f0e846434d4f8b2a488a655c4c125c5328616292a499270abc649493d88a224f2283c5d10a0d319e021934893270c3c4c94c51862a32aa065c0cb23bd1afe06586be967f2cfc00d4b5186ae0d4437749679e5e18e47ac49638bfa3c42056c519015925462f39078929303c4902493da0da006a22ec03d08b924ee213929e812306dc0488ef4926f00fc85b49358eae2d42499d19512530c8421b4927888e3cea48ec2bb21851cc632f873104952466025847309ce451c8624915864e02d4597421d85f210da0f7d28b05c207bc10e49118e3a4bc2486ce1b09aa385a480c659235923fe28c90248ef71dec6fb83291bdd1dee19783231bf91906572871b15d118367e785891f75006e650801a89b3043c20d8208814b17ac0c38fb315f9006e052801b0c1a1dec32084d9202a23fc4a288f58e363faa3bdc0a50c8224f4052801b0c1a16ac98587830ef522961ab85191a9d1dee47a91731db624ea3a1c5930a5e17f423b91788c1b136448345cf8b5608aa00dc5cf1942006c32080a48037029430687430ef6006a3bfc58921151dee0d3878311fe241c66989450be643943aa894e80371834010801b0ef610e47e79085044e04a23bdc0a509b2253a3a1c60d0c1206dc2e7877b0efe16ac81c87428eff1dec65080a512c625223bdc60d0b9e328405284391ef619063c189488b9f02942e787831269154e39a81af111d00962268013004a067477f85528c7b4c94899460d922213663c180a483ef42e443988690bde12e42fe8455263635440fb84d88bcb079c10444318ef224a2198c4310e6e0cc475d459786ae13fa0e4c7851245029605281c9122a165c11389188b2f1dfc052844d1ad6173c49b81c9122a02943bf85970bca446c4b045e580421904172891d003618f47c98285124e07c430486250bca37ec6fa8339064636ac0aa8e028bcb14d44b384e08b2f1dfc228844d09da17d448c41c9921a18342cb890103561dfc226801308a200940f385e512c23f1c2fa8d6920aa16342768959033e25440678187119207ec6e987db092207222f2c597120224f43bd85970efe24040f385e51ff607fc4ac80cf21dd18362cb890104061dfc49e890d045a079c22684510bea13b4067860d0ef71f5c0968953124d183622681fb12b2473c0fc45978efe02942e78937127a4684628896112a2165c28d894d121a179430688a5025a1dec762901112651dfe48c877f261602924a9c1ab03ce438a3bfc93d014a1dfc48c48f78a7a377a3bfc90d12a617bc480844d089e40544ac8595030e1dfc28a89510b5212b403881c70f9a1f6477881f909a2409a3bfc901202a25640c38013004a067c2f7844d089e1dfc6e98951044e16a4256891500e2079c81d477f92021134009802512b2067c0c38de2814b1dfc49e891911ee240448680130042006c9ae8c6712a603dc4a880a501b2146403d8d1892cf1d548b7477f927a008400d877f024e259c48a822f12c223dc28f81091b51259e47b877f122a24f4486935d22e6254a3bfc5cf126e008400d877f12c204a496b477f8b9e24dc0db81f10042006c3bf8967087204a4110477f8efe25328b7c77712cd3fee2f28ffaa1df113422885f709d93ac615d91ba8c6b4d4c21b45cf8c6a1e0c2e74c67889a004c227801b0b5245bc75849638efa258a623c5ad0df918d648c893d0b9e18d46238901121a07a4009802118a24d7447b895326be1d341128c66988f24f431a8c4712b224342f4874d0a5e17f40f490350fae224c25c905312a5311e650904912c118d62e7893d0c6a43bc62392bea6bf254c47b856512294afe3c1890c990724343be890e988f311c80a930b19064afc9af878312b14d7e0f493231fca254c9b18914a57f1e0c4804c83a02a4c2c3c185ef190624044ac92b988aa1502623c1e90bfa004c010801b26ba03dc3c1895311ee12e42f780d91a1a2d643eb874d122a319c4498225014a240403d8c46a3cb17bc8f247dd897214542f78f1501be1f72877c5cf0f0625426b6c2cb1ccd35ae07892be990b1b0c3ee46358c6a173a49cc36b086d18d631a89199942258231ac7872571173e49e80130c7a18d400d894d190a24642e788f51ad624e405386a70a3a1a5403e8d6c9ad735ac2e78c8526be1134009844f003616a496f8eb1814612b26b5c91126be173c47a893d120e4d748b9893a8b9f32144a68ca11292173c488930b21de23fa2e7c2271232253422680130c7a18d400d930b22b2446c6b488ff12721a9c05485cf0d2a01fc6b5494f8eea253a642cc8511ea3ac447f930b26bd3ac664288f5129a24f4226912f127232844a48eb112764d8c8778910a6c717d48174eb1929a11343228635098e14548778911044e35a44a285cf0e521c6c7585361844e35a29afcca1129143be2d09015120e25140c38923084e43ba246c3f3091a) (ReplayFast.packedGroup 6 0x331a1f7c30b086d0de635584d50d8d0a0e1bc82830d0e32dc14b8cf685070de414383ef0506018c29a8cb687df0de41f78fee8a6b0a5462c43ef8a6e14cc65b82971e0633da1bcc37905a231641d9800719a20de41de8c8f050e0a6c01980cf19f6340c67b83a9259e43346728c8119da08ec0b980b100ae112c29e878910a6228a1dec2410a6e14d435a866d0c910de63438379053633da1bccc59050e001c668862f008609841858687065708741a686fe843b323c1de8629000e3344120834d019e0e6c10e80c50ada178417583ed06423eec30e8cc7196e33dc13882470fde1fd43f887d50f4a2074195844719d2188c1fc862f19ca0de41dd8ca50a6e14d410a84450dda0fbc097813102ae015462c8cf3092a020a195c241069a15b406783211f76331c1388627194a14cc3c98ce906562e0c582818707c627e23c9c56d05d645ec1f74627998e09c41a68a57147a0cac16383e319d2189c6524271851209c2311c00719a209041a6856d077a033c19085370a6a3d0a127c291219108761de8629043a093c65b82eb07360a2412387f1103a320409a832d06c1093e10e83bd0c52001c668834d019e0bac35d8241073614dc29a8cb7198e0c843458fbb0c92188c67b824f0cd60ee468187f519da0f2442d8f4904fe0ab462c421d877a087232ec289196d087610e8cb6877b001c66886bb048219741d483b3077a1e446728d03191e33dc663823b02e600cc148867b0f263204058832d00b649bc3fd88250f16321c48b83ed04a245c23c9c03304821aec32e8cf70a6a14cc29c80c50ada178412c83ed004e321c02a805f1056316442d87a5027e3d2404190e319d91e461508794877b0ecc1d4800719a2090435d865d073617542e984030bc21e446728d03191e33dc6748c81077a331a3c8c6bb048214dc29a868b0c92096c8b843bd82e60ef414890c91e2e4a8a32ec5370a6a1a0433386488c570be465b424fa3ee093c32e8d0a8c5300d40198c8a800f001c17780cf086e0b241a683a9062d001e0038ce48c4f08540ab822a800f001c12282c9069a033c18b91788c4714dc29a90ce87df08542e185710c2208ba168c2a3156d044610a822c800f0bbc05981110c460b4435785811016203c3d682ef016608e41cd853307660a846478d03006605cc0038ced169e131c072814319e5001e38388270896196c3c988ab0cee001a168c2d107de0a84674879519fd188e08882d107de0fb417780b3019e32ec1e5843f0c460ca41938cc1040231e2311cc93197a1d8411f82c9069a14dc29a861f19821a2c21b8f430635187e35785810cf2204442286da86fb174c8ec4111822232da138c2911979044616883ef07da0bbc059839b0766323c6638d0302e60c8c08883bb25461e443ff880d165e16046808cfb19fe188c3798271052233da088ccc7064633a417780b306fa1604405880f0f1e1ed481c8c59194a010c15c81dd226e320421e813500b604421becce9047a14dc29a8cff22f2096c7d0843e85af096c21b42d185de02cc1be82d7196e0ecc6478cc71a060c8c6438f3705a10b5e17780b3073600d416b8173191d0df61be82ef01660e6c647803302e60b5c65b461d8d16484479742d78c3a187c16b437d991e0bbc0598239006605cc1be882b0f22203416b82d10c520c943c9805524b60f2c674437d82e600cc17780b304720e6c1be83790c56189c16b880b00120a841dd805504f9473e12c8436a2f30bbc21b4581865216028b7c04305724a0a866c5d10a66170c866485590aa1a6a8a3c251086d44de0ab9112a1df0aec94650e58af615c425950e3890e1f22866c4f1169d432633d926ea0f3011490e50558ca60a3482a506d854e3cba82ac67b0d3540e6197920e9f771a0481c46059f76181281dc6f50ed540e629b85350cc24332294c0570272020a22cc03f0a6a14e405d91fa880311642008528924b04ec49250278bee13c2492c4cf1249409690a86dc9ff713e4630cc6110021ed408a4fdd9cf6363417b8e5e9fa719e40178299092a44dc75b4997932e30327e3c25b063d3eee3ba8c1e9c2f017c6a84c958b223f7262ec78515ed18166268c5d184100660ad8215045608540ad8605003208ba302c21502b63254302822f1c2e16ac30885c50b8e30e43b5850925b52d562918b549d771e146154c398b0a1da42854bbf8e7a1ce47a14b118b8a142a4e0c49113811416302857b0a0a17724cbc783187124f60628124879f1e0c3bc8bbe8033405410a8445079e110c0ad893d0032325430281e107c20f7c308836f0e5a170c2e2893525b646740358509024a1bec00f8f42803332540ad834d042a102c08086f71d760064115822f23de405463f844505820f7c7dd8449109a1efc3c18b11176a2edc4d48523132d3eee34982c107be2c3c5d68ba91e8e269c24e8ba69f6730647bdc77518353cee3bc89cc9e371dd46064f11986e3bfe3c18c089d77229c2ba8edb045d00661cd821502b6325437b86f91d7600641b78f9d251a08ac11785ab0c22171493a80bb018a0c7a77ac72115493aee80a822e8d83302c3c08c08803324f434f86a30e5a006421e84432396175c7ab801f24e9006649e86c1024a49d400c84c11d751b0600f80c5018e1d643608ebb9fa6192449a84449c2f170c0ad8215045608bc701c5ab0c2137f621e91cb0885)) (q (ReplayFast.packedGroup 6 0x4884226872b9f3e4502376c1a11dea4b9c510459b8dda1cb474a87211dea1cac97543bd8f0615f42aa859b077a1eb43768aa515ea1cae5a48a20877b1d9c3c287830afa1d543a8877308760894395839317ea0ef45cd47738afa1e0c3c2859b0ea2171c3b9869f18811dce2be81d90afa08a42d587550f061e142b287730b361d442e387fb15ea1fd64dc91ef1db630ec8b989108ee715f43a885c70ee61cb434f872d0dda1eb621d83e68ee7166c3c1857d0ee61eb41f3843b045a405457a47ad840608b43148f5d1bc22a940c28a208ee71d542cd87850f0615f43a885c70aca17c43b981d90ff6310498585ab23de26e476d8c3b16b230d23b9c7850ea2171c34f874f9882089457a459b8f0a1e0c2be87550a761c84396859b0aca06340ec8de08e5710ec1128bda8acb29f455482250b5608a48f78a371db625f455085651535166e29d81a11bc2063488f41a5a07a0694766457d8f0615542cd857d0bb633842e383e71fc618763c28aa88afb1d543a885db19c20e4c3a987490b8e1e143c183e720b21d9c7f18b9b17ea2f6c8528fd11d0e15f441f459b8f0615542cd861d0f0a2bdc3c489e91ad206843b9461d8f0a17c43a887490b8e1e0c0f38b491c121d9c709861d241a1cac5118c410ff605ec5cd81fd0fae04b441d874f21a51cae3c48d69144118763aa8bf50f1228222cdc5c70f0a185c406427184e2394a2aac5db0f5a155467087f50e5618742aa8755108210443c187ff1f96166c6b48bf490831d542ed87ad0aaa33843c1882795b6103c56347ff883610444fb47f58eaa1fd4516840f14511fd63aa841b0822295230ec5db0f5a1554670872b0eaa06843fa872d0c391fd63fa877313ce10445034773830a374230ec7211bc206340c589d50822273a2aac40b0f5a1cfc3b981c10bb608843ff872b0eaa1d443a98555236e0f6c15082a7252a18a411981530cb9155620587ad0e7e1dcc0e092130bb608843ff872b0ea2171c30e8f650aea168c119815b167e3d5c413908f0dfe15547e048278ea2171c7d085550e0918763d687730382102c2ed82210ffe1cfc3aa872d0c3a3b5442d86eb10824a640ad882690b7102c87c48418e3a1c84927840f1731187630e83da901f168c7b247738ffe1cac116822b0eaa1dcc2d1872d101e111c1b68e7e8ee71cac3b94827888e39fa407c71d25d6104492747ff8e560faa242c68909091fd653d841114691a462ed81c104421cfc348472b8ea2171c39581d90fea1ffc3fd872d1bc2203c413882b8f062bd2413c2250f0a1e0c620480f8f0a063440788258f0628da407c225101b1e0c55447ff8e421c743a881d90b8e1fec97582250f0a31023fac7550ea21cac0ec85c708221fec3fa871d249d1fd620887550ea21cac0ec85c70ff61cb46f087f5031a1e0c53e47f58eaa1e0c5f9472b8f5a1d543a885c70fea1e0c1f08b170ffe3854396872b1f86198c3fd8ded1c1e076c14c8d2a8fff1c5492785a70ff615348db93368feb176c3d68ce10eaa1d442e384110fea46dc3fd872d25d638523fdc5a71ec91fd620885db0f5a33840dc873f0816174c2e3860707b60f843fa8e150e5a169c7ad47f58e2a4bac88185a70ffa15323d6c40b0eaa1d442ed83930f5a1fd47d287ff07ce41643fd47ff8eaa1d441c9840b0fea3e943ff87850f062f6a3ffc7550ea20e4c20587f51f4a1eb41f382250ff71e0c56a47f58fea1eb43aa85db0ff61e0c56d47fb88160f9c10dc1b7044a086a3fac7550f0a1f563c18bf48f5b1d5444a47938b8e3f623c4c5c71fc51dce3b9822c8e9f0d041fb470786720d0472b46eda02a08b234fc1e103b23d92348c3db235e43e232ec3170cab156421b462d8cda3f9a315c31911a210da314d0150341189e41e92fe877b0dcc1de8e868c471054969461d85420e722bec345067636fc94a8e60877b10341b98e83042a36fc19a834108920fc441d884686570cec1fb42839a9a0a4c73c42718532388a11bc4bb1a86413a10ec6591e1a1b1a072c74d03d221041fb400781ca09c41a680cf125208742e9857d0ed60e6c11b80e50c5209c414182470fe220743f787d5000e33441de8447191e33fc6748ca50c3a0cac640461d9e0208541f683f9088a4b1467243bd873608dc072862904e20a0c12387f1103a08740038cd10e9e33fc640892706ca33a4098813f18b2378c652437983ba02aa195c135066a0d82141c0e5196d09c631580e581ca08740038cd10af615f4138832b05d60a0c33683bd04c220a4348432b800e334411b827115f60c2c072832a84e30944138843705070bf467d427181ca08740038cd10af615f41de82a10d21039606785c304e2174486684f3046e14cc07282bd18f60bac67d8c8f19da13541418b29030e32940ee89ec81cb033c13890cd046e087407242839482094452640e599f631646478cff19da0bf409f802b0cae13541bc88bd117e215c3d187ad114603940738005030e0202138c667000e334406785d10b861ad41de830b0d3e3c3c30e4237800e3344138823707de1974141423785060a2465b8283046e08740678c8f19f633fc1d483b30d5619fc8668ce51a0633b438386550a7a112c316885b114509c617e8cfb05d60a0c1478289050e001c66885330a6a09c4627919b0cc21ad406785d10b86187627686d28a6b45fc62c42838506) (ReplayFast.packedGroup 6 0xbfc6cb4b3d8b5608940db81e48a0b17d47f8419d80d615ec2ee850525d9008e011801103b2067259dc6e92455062e024928c81a7034c0c589d696672ccc59e87870efa2cea5acc28b1a992d162e48406965f38fc73f82f91b392b9e5738e368ae718cc2b94363865a0d8c8644b29805e2bfa58bc00b002a03f257fc0590cf644a257dcdad1c560c9c7144aed9cda0cd46da4a3588a228d23dac7b510412b9e73382ed1ced2b2e6f68df905da37fa562c44f08a2142c00d4abf85763262389c713086d2af61c383e694f70e1479c49f7817e27da173c0bf05cd29ae2858a4d8ada1afc2864a458bce3252520c7010d021c1251ac44f0a1a006a516c01f195d284e2fe91c2940f39fc6ce82ef1cdd27fe0b485e10e011c4e7ee871313fe0bbc6cc49ff9cd61c4e17e82f11b150f661968e44871b191c39d8027071a1c4a0d1c0110046068a1eac3d907aa1c4c57f49f7807e03f24f8c2e12516032410c49ed8d061a9a31fc1eb23fa27c21c9c393072218fc00e82e693cf012c96649d5869a051409c8d74939f387c70c848f1c3524be3178f8c925b3dd455b4927803a464248bc1af205524561c387129223171c3b5490d91be1d7a474ca450f0a28f245fc755199922f63688d6b01e2252418e87c92316409a455d2992495228e97b8ad5081a2b6a0fac2e50d7e415c0fa85dc88472afc21188a3084210b456c48a3a48a2b4a44accc90441216e6488fa91eb921067758d36907f167c43187cf210110c621c843090670314094480f901e04f40a28d1a901f34a409d8da4901b3804696813f1b09202637b84b28fff1ffc20e841f15891ffe5c7841b15d91fee336831113320c443e48f0f056e12ca3fac65305323ada3d6c3cb04f91dce0aa913e8ea72e645c689a514c627ec9878b788e57090492e8cb88e3b24346c2469185e204e4193891510120d822c7c7271f71122667c84890b1e1654511467d9c2217ee3ae8e148b3735843ae8d5c8a9b4b04703447f8ea21d4c3954469a16e002c89f44638fae157c9864271884e495a0e5c6d101e213c20ccc1e91efe43420c2c2711a7905d62c78fe081a706340c28a10804b118c069847f08d200943b9818514261e0450a402581a6118c0cc847f0a9a00942d2857508d2175c3b981cb183a2854600867d0a36437c609402588d2034c231819908fe15340f485f10ea2176c2e386071eca456c012817b03fa1f5c3ed812d0f9e1dcc0e58c1d142a2d745e8873f170e424c5748ce10876479c0e082210d2208cc7d086e70dd6056c7ab8efd02e9072e23185f1033207a40fe87db0f9e20cc3aa80d30bb61c743c08a13039647b46f781a715ce0e9c5e78ce10876479c1108245046617840a9815b25f111a60698463033211fc2a687510eaa171c3fd85a7236e11a22a6cf470ee6152c92c858f0b2630722a5cc1709971e0460c44698b8e1d543a880d3033211fc3d6877308d21c542a6869f0e2a440c1f087fc88d3034c23f846303321ffc60e85fb0be207a42e387510ff605ec0fe87e111d21f5c3a4875f0fea152c2cd8ca31c16224c265846918151ffe2f881e90b8e1d443fd817b03fa1dcc3f088e90fae1d2438e87810ebe1fd42a5869f03d21d246518ca71c16224c26584691dfd1fd63a885c70d3e38523d6c3930f5a3d1c3968e890fea1e045d78373179d1fd65d8837317a11eb61c987fb0ee61eb41b981d91c0d1eb65e787898f022f423b9cbb10f022eba2cdc5c70ea21a7a23fc463033207a406985c708fe1dcc308858d0b463f8450881a1030a166a3b9cbb113fa3f9480a8bac88ff171c701419988c617c406987550b8e2fa43c08be723de2f8c0cc85ab0c2a3bbc76d8ad9135e2d645f0419981a61d542318ba317d21e045f385c71fb22f7c3a88a0523da2b6481789af00f6066423f8be488c7034c545846313ae171c3b987810c222a223b9ca8b0b561bb63c08a888d231d5406987530bb608b4119843b03821a441108ed502a64a540ad800f22924be2231c46301a629a2231c463038a034c54486ed038a06842cd818b83162a1a376c7510b8e11fa231c0d30f022a2a0bac62f0ba6171c8a8854d002e05d423190be8b371cb47a38de08afb003c0534555819e48ea23fc629101d0ef61a68f2881a7034c2e38e030aa9034e1f383bd0bb6034c670843b038208843c1847f0aaa089c4d48b6d0eaa2e943a98357081e4a547318e7305962d141b483ea8aab1e0c1de856488ff176c67082250ac9034e1de80d3089b1e0c53540d38aaa11341de8783159e034c3f2847f13fe1e145de8789045226a48688b6c81a717c43a885c70fb23ed40bd80d313fe495c5dd8f650b4615963c28bbc81a717c43ec8fb502f61d240f4883d125a24bc3a885c70ff62eec2978785177a2db42d58edb23de3f647d18bb71772034c5da45558eaa0ef42aa444d8eaa0ef422645558f062e92226c44d0836103c565444d957a10445b443bd8afa11340ec87550afa1e0c3c2844d0aca0ef42aa87510b8e1fec6ee872d031a3a54620874f0b5608a43fa444d877a1e143c185550ea2171c2cd8ddd0dda113474a880f0e591bb655481851445166e3aa83bd0aaa1e0c1f390f90afa166c2ed81c10442178439f87850ea246dc314869107b608cc1b682a102a60c5c2ac8b64889b1d443a985c70e2a1c843ae8e910dda3d7464885a32036))) (q (q (ReplayFast.packedGroup 6 0x1f3c20a8cd50fb2212c98e8abb08920fc40fc834d156a033c128831705ba0f0c7ed90e88b2f441c45192570b5d118e92692568813165424485eb0a5e47bc204846317862dcc5eb81e9206a150436b87d708a620ec2fe874d20be224c21b84b7097225545ea4463830e16540d7910d1b661f3c5bc884b082a11241ab89b1044e456488d81870b2a06bc8868db30f9a2fbc5f68ef11a6d102624491ef0efe422c2ae82270aee1b5476d840916e62f5c4d6859717a9102624491ef0efe089c21c801b0eaa07c4204908b0aee3b6c39e87390aae061c2ca853b2046443438a87cd0fb207e4998843723663d0c419918708c51eee1b483c289131eec244888f105916be6d98ada891316bc37784890f751bbe39f843b03821db42ed8ce10dde08822d7c7bb0b5e20bc447d0110f0a2fd49918af6905f16bc416c785105a2f6a2d7c5af0f771e1451145af8b5e10e421d87ba8b5f181c29d84890e7e07048f38f71264e484c95d86e70ba6176c7e08233044216bc0ab86a10e0a19ac257448989121eee3c28bf51f622f6a244c53b0912422c2ae877f0aae15dc2c287330dd608cc0ab87851d72061c2978bdb187a06bc88687bb0f96114c44784ad08ee30aa416c83515ed16be2d791ea8f7717ac57e8f891ba51e66172800d04c11c6602f88328ddf056c11946d7881e10345b945bf8efe08cc0ad85568ac308540b7455f9b6e3ef472f455d88723b722abd08b087216248424555807e376c07b454b821649da23cc31903160c72231cde10eba377a1f8d10d200e38b20d9c1e7036509ae8c9862a836740742318f86820722ac59e4075804a3dc202ec1b304d6040c03a847900b90efe1df832307e10e961b98ebf074a20bc2af855d1d8115162e482188a63042c2068799263d02960d581e70149132e8108fb4859b13640c1ca130fc905f60c182cf03060b34510817d17322bd420d8bb5025a211c265853120224c745b187550fd221dc3f287d90356079c4ac895723de30ec5b3810f0be226540ff834d06ae325406789b904a20c5c4a483c305ba2da47ed84b924c63fb436a85150a0630a423a809f149514c60c182cf03062fcc0be8a21059a2bd42658b99176a1f9c3e787e5107a1f6420d81e70be22d243a68ecd20be43fc5dd83f706e22d8c06782c9173247bc61d810f11c206ac20d895912ae26541a68c9504a20c6c1e185570d86495491344cb830622bc0be43c38d9e1a8c38242cd82fa0b340c18b99059e1de4621843923de1dfc8458edd187615dc11386d51db626e42cb8b6886ef1a9404f8a4b096a0b1a166c17d030628845f982cd059d0c9606c9300859f132c62042cd97321de462191ef1876103c0f485f10e9a0b344dc835702160b3c5b48d0d201a400a167d1ef1876042c0f485f520a630a403d84770a3a05343dc87bb107621c43ec905f09fa43fc5b184b70aa90b368f78c3b0bfa089c30c902f22b2446c2bc85c918522da410c84770972145408084fd195a2262136c07b0a3a05320c1c78302fb30645c1832515ca05f47bd854b142206ac0f385a123de40446078bcd12a6043c21687350fca1f9c8078545040a1f6444f8839164205ec0698071078a0f0c5d6826706e2060c5b4826d1e2a1bba136c36904a20b1c68483b8830747bc60790531db62ff42bb85b70daa498a0becb8317ca1dd460d8a1115ca424c3f388390fca20f43ec842703ce18044a1893f0be247b43c0874d21fe40f482f8ecd07ee305c067818302fa1bbc16482cf059a47bc607810f04da0eec1bb8b6922360cac11543778fd221dc3f288e10fda12e42df85610a6213f4281837b09a61b5c41687190ebd0cae1b590531ad61b44643426d97ca2b940d58b83128624fc4a28941087a2f3423f873506ee192c1364325864a152a136c421078a09ac1369060864b3ecc5c18c19128a250450891ef181e0c9421c877f20223b7484188bf044e2f3436a857713723b6c0858b69166a13fc5fe834d19762d42192cbe503d23ecc8f78c0f1706306450885f10e9a225c4dc810b06562f340e0843b23ce3dc436a86e30b8e176c7ec822117fa4a5493e807b0a3a4c7c43d87c31a923594192814c865747bc607810b03d206bc39a8421166a2ff48298b690a3234343eb88371076258c19583c4966b17f42d091150a3a11dc3e5887122aa154a44bcbe50e9a47bc60785fd183228442d08227205e456488d8f9b17fa2da45e68477097214540d7873519e2225a2abc8e10bfa255c38187010d86198436886cb0ebe2da47ed871509721dac7df88911eae49042ab8b35237e30a2457c77918851c6638c88ae99d3042c98f4ccd83d207fa31ec4390c79331e1448e369983458418c4cbd8a32373a65dc6cf0d421c1265cc00b262932be2858ca78bae17642014ca5821211dc28e90ba93cf1c1427589e709e111fe23f8ccc829f07e4806814e99171b441b58d6b01e2088c645831c9947171c2eb84ec992b2cd41a98b98917b1b441b580f1180e22f418e809b238a17840b44c8b82de05ac8cd85e10dfd321e3e4831a98f320ec7e84c5383d247d23e2c43b08fe3dc20c8c7c50321313e3648c528d131aec34486f0980f35ac3fe89488a27144c00d4bb58356106c1034b6797762f645528af516ce2e625c7d29123652e3606b81f889971e14265477f8efe3f3a5b4cc070f0630d25aecea71c72) (ReplayFast.packedGroup 6 0x259476d85750ae217d42f58565187e229c918850509761ba42298757189e374c12284f08acb01ec0c384770a3a419c0a78453019e035c27785478da210da0bac3f122b2089c88d8175261618642c68779017217ac5fb8a25132e4ae4617417587e2089c88d915926564c2c3bc80b9144a265c617817517b912662c885150931150e2fa923a8a83148c88e45318bfa42c226cc4b709d512269ab8b9a881316b48f143f1817231321dfc2ff1b010e9e1b48436874b1de43c28c2c86ef35ac21b432b908207e2192ce9f1c6e0a347284245911a033c93f42378f9213ba0d9c5f5046d06b62c58f75108505d60d78f66817305d405c85ab1db647bc9858325035a0914012853b06ee0cac0f383a5203a1cfc3eb876d074e04b420581b286570cac4c141b39f5e351c0d943a7848a48345bc43a58bf206b412292f7174206ca1bbc53b064a06b43968175017208943908e14864b06b412280b902ea16ac2f5852f174a07a41bb89a923de3b6c5dc8325176d09161d28377017205d414e85ab23de3b6c80883a70bf209121d3c98315aa2bc45638aef082a0d5c08584490f82400a1d2c377017205d414e85ab035a2b3c4d481e723de3b6c8088bb9172a2db492688a5176d0dde05c930b02e909b623b851510e241ba0cccfb50fae20dc41d83be82eb06b42f58377035205d41d28565031a31749599011033209b21d2c1ad004a3dc40bac1ad02ea1e141bb81a9035a009495983570aca063429d872d0bd62f6c20a872108920e94424826d0fb220c4778863d087207e41d385430a8e465c72d80d701b209a43984377835a0ddc1f88c5d0aca4044906826c87e306b403a4377835a0ddc0bacc5d03ce15942fc817517b50dde05c81ad044614ec3968e150f0a1c845de41ad81720f7c0d6410d973630f4165834f02190b3626c8c3c84db1e145fa41ad817206b42d585eb0a5e09b41bb8bc303d21d348f7930b1db62f5c4d682cd17a90dde0d6826d06ee0fc424484090a623af48f7832a8a63260c4d881e71d8a1d348f787e51426271a204c1ad0912228c2f58aef138a2fbc76291ef0fca04b461987d9108e04246298437025610f45c983571c5a10246dc4489a18202e21f8d2df01710dde1bb81ac84db02e40d6829d0b560fc41368ad487e302e414e85ab06ee0fc405c829d06ee17ac2d581e71d8a1f9409687d9108e07fc76d9331086e122406c89a51c5a0f8c4c74489938a2e4c8f78357020e38b40958db708130da459643f1958e260c8f78edb02562bc4577810b06f714646e24377a61602e21adc59123f10cae2f5852f15b62bc457781e9064b1d34166c5fd25f90a76112904284db47bc9858edb048b2f5c4d6917317a906b63c28bdb035a2bdc762812d108e02e40fbc1f7173507f61928c36835b02e430385eb035a07f43c292bb256625745ed8bf503d21d3411d826d16ca0b340d4832b167238b41349301108e212c06780d91076201461b83f70da20b241ad82450766096c14e867d08fe04cc10a81e1190246946d8435b96ca30dc368831e86570f8c05c42cd97ea07a44ae80b90a76088c645836b110a30dc61e8a13109207de71681f684db07a4313905e84af11dc28a8d0684772e6c1a981f683fb1b5c5e1841516f107de1f18b38837f2f6c2068bf4835b02e43aa843903e206fc1f1878525662f6c3118b3883531e144e541a5834a0d5c1ad8b0a834b26941a9898e817302e40d289e90c020ddc50485eb091227ec20781e90a5e1d348f78a1d09b20b343f28a1b0fb220f444885f503fe417c25b80cf247627d20d2c0b906ee282412b84890e9a10ec4fd840f23de07dc7b88a1d12da171c7ec8a190a3a3a3205cc2570a7602e41bb807503fa1f5c3ed812d110e353c19592ee8173095c24491ef202202e42f5852f03fa1f5c3ed812d1076221c1958dd315b62b1c4138af108a607a43a690d90bfa2aec44984b70972255457740b9891247bc12b9011264e089c8f386d51ee2171c7ec843b0382176c11081010e920e6c1dd81870b2a17ac29d852f0ea609b40f490350a8236cc818840f0b821f5c2258569035206b401881a50e2e20ec449823b06f60fdc05c901684db26c45f68bf106ae4c7c80f826c86ef404412b432ba6462ed45bc41fd830e17ac81a81fd03ce2b6a18bc227264d095e1f3831714060fc44f48ec50fca20f43ec841703ce12248f78a1d0bfa17ac29d852f1f0207fc0bd80cf06ee095c504874d1d9a18fc509889106e20b2450d84b7065617d482984ed13ea1f247b691a284af122418b8a0307e227a41bb8ec5025a211c3f488770fca1f640f391ef143a27ec0878e2d04ae27ba1bbc9e923de2874115896d223645cc50d42578bd607fc06791ef143a14ec1b6825714363c544fa82510642309c1bb8a1884af0db48f78a1d0c0e17d48298edb143215c42bb847724c6420c36a8503096e0fec853923b04ae15644fa43f1891227ec2048a0903d247bc50e85fd0bd614bc3a681f712da0fc48f78a1d02160d5c2048a0920a6446c76d8a190aee147429886d50ee2118e10a8dc483ef47bc50e8227205e456430c911b0b8e28642bb8a1b0ed6145436a81f6881347bc50e877f2116157411385770daa25b476d835709fe286a1f8d2fd14350c5e24484090b2e0c5c2318ad4862f47bc00d8755030e165441a9023221a244c56387150f9a)) (q (ReplayFast.packedGroup 6 0x2d52244c4bf214d116e21c87bb117d11463dd8436889f313c27544498a8a18521a7c0930fd10d261a78348882f222c20243f78a323fca056c1e701590fd65628cce87e30db487643c3806224921bac65108b50dce2bf8df6832b14640ca4371805e1fd218dc75712290c660a88936859b055c6f1425b8bd6374a11dc0311b55088e034926083ff172c28341fd8dce1b8c375801b0c9107de2638c26837f14ec984419d8b42154a0ccc341162906460388e24828f1454882410da1f64ba409c92fa81a317cc2d18321063202fc8ae40b98e82161439d9088812721dc167405d8f0602e404980d100ba4b240be40d1812602e402e80d1021a2da45ec817d0c161d3c1148ebd13710436860817c81d72e54563810b15e1035680f932081a3017405c809302fa16ac0688edb186903460688093017201740be8af51f0622ba068c0b901262e640f380d113722d047d740d18172024c0be930b00b9024e80a805c81231b64674405d8c0a1e145cd878501220d5c0498199185603ac0a381bf17ea17c45ed810d073602e44af895b038a06747da8ccd01aa03442248847109e20ec02e8ecd06ea06420cec78501d602440a381bf06ae40820ccc78501d6051c0df81990be22fd40f48091017231047bc81fc828f04341ef8092821b03ac3c28bf50e9a02445de810d037e051c41e88490911043601280eb0f0a17c45fa81e901723104048810d199a314c68680cf16ca30dc2fb923e83331814075878517ea1d3405c8c410126066c5de85f102f63ed43eb883b028e0094086414781d61e145fa8bdb037e3f42086c7d7025a03ac3c28bf503d202445cd8faf1ee23172048c9cb0332024c07580b918822fd40a3809115ee2e6c20781e90b4e14cc302873f0dfa009423a876d11ae37f461e82cd0daa043c3f287e9021a42ec3ec887716ca43fc28188bd099230da0ccc09307be051a048c95d12c2088c048843b0c09051e0758bf51736024c5ed814715ee3b1409688471c5a2ce45ed83f507c62ef20a3cb9b0be22f6c04980b91882169c0758bf5028e2ef4282817b0331051e049822301d62fd405c8c4106e60f8c41e8b39109238b2075c0eb20221812075c7790f0a051c0758bdb13962bdc20b81e703fe3eb20a3c0eb183e1e1431e81010126096c2d381f717b6272c5cd841506ae112442687bf033a30dc06c9003028e052c61e80710a4630ac8b483e4833b410c3aa81f1036e18242d385330bee06742c587390d3d03ae3c2809304b6169c4b0895d188a2f6c9708af703ce3b1420b8fad0fd204b41a68877108e2e6c98e835316ca2ce418d8c3d047630dc07880ea86371bac9318bbf0e0108ee08784b9059e30ac35291c10e0611d411d42cf89720fc2075c09b12ba25842fb80eb0da244f40b48ebb09e21c0461e810108ee12dc11dc6d50a0507de3c2809304762bdc1ef8bdb1d8a04b442381f684b702e4167423b84761d84302423b8f0a024c05c8c4112c2257462285a7033610e497089cb0aba22fc5cd823b0daa1bac3938c3d0aa213fc61b42598daa1c02049cc4d0f0a024a0e5c36d07d1024e0498af714462e6c5da812d108e106c2248a2301262bdc0e58b9b06a62ce420d8b4907ba2ef20e5c09315ee2f6c20b8ec5025a211c22481cb139607fe1ab8b9a83972f6c0498af71d8a04b4423841708922e6c1a98b3901262bdc511822d1d8a04b4423841708920d343f387cf0fca1f640d581e70be2142428981fe8127072c0498b9b0dde10ec12c8bf5081e39ca12cd0110125072e0498b9b08760f0a049ca23017205f45ed81af17361054049823313961dfc1ab8bf503d21124424884b0fb21f3c6868b47186e30ac9038f7881270f9c5ed844f17ea2e6c20a8093089221243ec8847107607a44ae89610be21d3482f8ecd207a43fc1fb843706e205ec06782c906d641a40e5847f04b6046c08b811f042a009c61e8c9d04b214c418d86d1186d096e42587cf14462f6c0d781690a120fa20e5c6cf04b5024e5cd834f086e0d4c59c834d089e2fd45ed8415144606bc4ae8961078611440bd81cb0236045c10a80930f961f5c28490ff0a27033c0b74093869a20ec766837120d23bcc049816e83971d342f8834f086e0d4c59c834d03d2105451181af017205f40e587cb0fae43fc06781690a1301c404f81cf0b3e3aea0e5c83710760fdc19183c50ace158c44984b704ee30f42988c370bee072a228c74d0be207a420a8fb50fae1f6c41b883b0f9e0fdc886832320090f0e1a6895d12c20f0c23f444f97b62e6c20a895d12c210e42df88bf1ce60f0e1a9834f16720f0c21b437392ba2584048840b036e3e642d3819b03ca3b347ef837124f1091622784510a2506661b9840f03320912282c1b7044616c2166caf7059a2e6a265cf4111410fc628a8b5684b7096c18d43cfa5323b1a195c6d90a95091620684490996211c2d98c7882eb01ac284883281731de41f882450b563b6c05c930b02ea17ac57c89cd173e265c0f389f31f5d09163bc817501722be40528a2482eb1de41f892df02ea02e44e68b9f06ae09145fb840f0bc62892122c77907e202e412292df144909160c3817501722734122899701b20fc40fc832b0fb630bc3e788871fb23d5466d8bdd079e10d41bf8fe8848b05d40f883f10bea18543bc83f126ba02e451289cd173e0d5c0c39053185e) (q (ReplayFast.packedGroup 6 0x8b46ff4699a30a1a624a1c1730011250609d8db6926b304c3c28c3c922b308c3c08c2483bf35141918d3c83a7077c0e9858a920f08f4120862a9177384470584cf1c19226e31586bb04d5187600a800d01510e1e52b878514c10e0e4d68942802718740128013047a1c040d2870926161c1433389a91fb2171c1c381fd07d60fa41d98382870f1c4c1a983868efb189c814470994ae1e0c531461d80260aec3824387948e1dd452440138e0218ac35d802500260e1c1359011034a4c2c1f441a58c3a1e0c0d2461d94ae28f41aa8976870f1c4c618835314c61df453240138e0a004c35180250e02405439487090e2a1a9434989330c5602fc35d826b1e120e1c375908b0c3a252444d878315362a5455280891541226e541894115021bb628a8a848c3b0094095855101ee00fc442897d0f0625da2a8d11b0b9e3b6a1c3c701126618ac78486bb04d6004c3518025202a1ca438586450d4a3c143968681017e090437881b3070e03bc69d889b0806329c9004387804a03dc01f83e307ba0e1c2228907110a085448a438788063fa40f8822b0c2d009637687830c39004e00980250d461c0434089330c5602fc35d824104d60f742a886bb0482255c45d86f10c9234ec18d8387088a15dc7f48610804b004c35186a50e021a04012490792fa25fc3be8976804b24cc31580bf0e021aec120826b004a15463aa89cc804b255c45d86f1202a19240d9831b01ee011c95340138d461c0434089330c5602fc012895700264c2c380862b126602fc01288bb0d7609042a8826a9177320c48345518c9224d41f340138e0218ac49980bf0d46009435286810025009612080251399004e380862b0d7609ac49980bf0482255c3789015036603dc009803f0c9224d41f392df1f3a11142a88447117527d64fa8289052238e24face23052e394a4f9d0110bc127be17590568463076411849e99d32370c6878e4e93a3178c21b49cd8dd6006c37386e31fb61cac23f491392264aca4e5c3a90766489a4e2c1530bc526ee00a82e4835306a445e43d78dd6006c37386e30c0e07f47ed8fc10a6e0f5a4d8cd97052236221ecce0f052237ca193c3271b6a0c8c6d84327864e0f624d6c145027e36524d4c6810cce1a9a2a8c72d1e8e3734396896d1e8e15424b6c9bf0eea26f2466c5e10d76462c4664915922a34aa442c8851ab204f468f491392da0d4c489496d917a0d544b649a38086330a4caca9b0f062a0a4c7c91312db2c8c48987811649151633f854492cb229c4b1c5751db525864d287811345257e7e091ca92bb03148f84449844a11224add0e117fd25660038c6c8eef30343bb8c0892af255c8da8aa892af1e0455546ed8dda2a2a4aad015169d251668b8d5d09aa355a4a1cd17028635624a0ca8315022a2c5428e31150d1c4e545877515190c7618e8712927f124474e49378f1e225a492c29b051e394a48ac1451c19244e3c187851671235e6818ced0a7a323a45fc8071aa506a63c181a8917b26f43c089ba91773a543ae8e909097212c6e448b395da0ca41938dca9133226449948b1a1422d4a457c2fb1d4d22ae0ae8dec914b229469a829b1c71229614b82951ab5228e9368295051234f244cc15d1bfd225e1978b2a912b07747084891890e11ba417c493105d223e7508e3b028a00bc04184870922232c74d4885828a04e46e248558cfe4094598484f9c46391c17d8e54909b04e41b0484b8eba3732424c3030d761e62423c6bb1079210e42a8dae9083015c09d8114907b0c1487548358586056402f8833245a35e4053483185864b0a158c2b1259d186e09e832d10ba0d8445d861a83b7076c8c6458183ba08ca139c6530cf6415445888b31e4e1fc413980011d6d000e2c080031d6d20be01886510a5220b68938cdc904f0f4c2c54731899e1cc2402d287224e1a6a3fac66d06222662073c0370286134486380e68fb705042688f128f8f19ac84d47c194b62a640878a308f7725cc4bd86d912fd1d5e4b889d100f628fa3a9cadf1d9e300a3a7cbcf170a09a459147499de229123a0ca5b14ba145452c47219e4e3c7a212c03f222510662128a7514fe1064536442594ee2a342128a6e8843042c542440d88421c8452a840d14a5108653b8a57084229ba34fc69f0e4f1c9c207841d14fd1c9e52a841314c91c86207841514d911260db84488e2f171483f46fd92d6282c03e89ea8ddf1bbc56b8107021e26da377c98115c6042c56146e18dc225ec08789728dc3041c0848a5c8db71ad48c580ff05d11b5e4bf80db15391a7e52b8a7708522a3231fc97702122a12313ca8b0e362a1a311c1eb238d18265e28ae08bf32f9438d8be88bef01744c080d915c1178e3128e1085f3360417c8dec877f38441df8dec8b9700fc9a245c1975211545d345b780ba035c06f89b489bb1b1426e45b59efe41ea2d9cb1d22e62c7a2d8c1070dc116be2d7898700fe26ca2d7c07b00f22c6a20bc759082d169e08582ce8b2f036458e457f9c260cec6fc45698c1222522b3cab702d109461288369058d159615286fe8ac739a474783371ca5095612a84368aa716742db4551827235822a5c6af00b219fc19d854584e6485436d451380761f1a284c0fb0bee16d2244c00d0911141e8148dbd2171141625d86f089ff17ac2f78b68809f2d4c0278b3c8993089c3bf44b781b2) (ReplayFast.packedGroup 6 0x1d3c6c48e471caa0bf421b831d00ba430c1d9805107ca301c72784d50eee40444ff474f8cce0e1c48380490316430c1d488988a4f0e1c382874f0a4e4a3c1d4866718ce0e1c4838899a576181441ad2270e011d3e1c382690a4e1d3c14488ab12651d3e73d889918ce1d3a293c269070e19f4009805d0a4e0a441478d5b0b36430c1d9805100923f2460389450d81149e0098e7b1a9a0a4c73c874f00ba430c1d9805100923f246038e750a4e3632134c2691069210e3ae8e58906b0e1c4898e468e9f1d7473f42698e9e0e1c41a82690026017452087051e96292427786c084d30e1c134874e906b09a441a8383035120d66a68e771b1a05040d442698e0a062c4898dff04660f7c13447898b92497a3a7c3870e9e391c71188a30b020e7a3a7c3870cfa1d3c33e85811bd91d3e14485811bfd19f64518b591c55158e96d823289cb34ac6c081411c19134e06989fc870f13941c3860509a60c0c78784ef11b2263c012826900ba39546c48e4f0a4f135436044d3931e18141c384e509a60dac46c843715aa09a69598269004a01743c4874e89a718141c384e509a61bdc375818514960c92269c3870c0a134c012805d0352139427786fb2566149c41a84a7143248f449a45279086288c5da91e70e9e09a42b1852719b22f1a269c4e50352009402e86c101b2134c5248d891c422d92326c16316ad134e5da90010c9a0a2c71d84d31b0d19366ae84d31a2d0e1e2728387063e0dac78784ef004a017452486c0870f263c272831f0cfa0e1a2b1c269246e1d3a1c3c64d09ca255c59a86f70dd60e1c2b181a8870f0e1c02e8b85133e2e04511851f1ab20a4c74f4b358c9a15fc95949578c9a13945ce895700ba31244ad86f70ac7158c511cd891a7a0504728495b8afe2e722b1ca230032256c14985629447383c1498d2a8c9b0dbc272831f0c9a19f663385810cf9193617592b30e0e1bdc7218b351caa36247228a231a7a3944326802b01661ab42698b6e966b0a4c5aa4843845e2eea272c843060a211c59a816102be1bec41e89930d7e326c05f898f0c0a2f3c62f8adb06fa012c1fd84e501f92f3e7748bcf14fe2bb25e7cbbb16652cd6421830506dd210e421830f086e2cd44218bbf861e0dba421cbbf179d0c6607d84c7063242dc0c28b490096210a5e7ca6d0dee263c5e2c185178716045ab4bbf82c218d61b5863494db29b49594bbd8d161d94140801520223b4a5dacbb51ab12eee6f98d2b051637b25dcce511cce0cec7514acf80d220ca54cc4bb2355256e6a283371aa924d60d4895b0a4e147449a87831821256e5db8bfb0a3e2ffa1d2c3a512b528766a28a991abd210e5638acf143a2ce433d849310852ede3c18eba976b38dc1458e50974b181430389ec974338f417a8e6c9737356468b81371a3d2e667558e5506863a4250cca191ca12e564618ea91b8e0d1c7474aab9556357a3b9c0690ee52d1e5a38d34943b287474d4b939d4e2de673482f71b2d2db65b68e99092a355a5b9c78718652db624784911ab52d9e34586bb050e1d941408795079200547699011194e46ac3784a4b83521c645258b65026e371c1468dac96cb361c1468d96967319343298e3a958f2b1c7534b29959e2aec7218b390672194c6a2813b092a2ca25b1c15f01552d5e6f68df3051a383a4e8c36b02c227425aacd1f067235125a4cd351aba2d1e17a8d44967338a471183391b592cd60b085e2965b286c7504b2b868e0cf47364b159d5239a41a08dc69617366c6c583411ae52bf613f827d0c5e002c1304a719b36362419d8d8a94db1c1c2bfca71003215fa524ca491d4229b46cc4af99d362bde6c982f71cc929fe2bb8f1c9187230c14c8d5f1a3e0d1c6aa48c39c7a36b41a38e3285bb230c13e827f05ba498c317918094eb031453a418594fe061257acdc91ae60bfc6d64af19c663a4417f8d9095df09f413f801519692bb63b592630d792b6e76e86bd0edd2b5e00c83be95ab298472a4acf932a3952563ce3905ea39a253fca7f051a0a4c69a4abb9b922ad66d682f51b692aae6a28f631a3d2a766a28d5f0682347a54cc33b1a7929fe71c8d5b0516394a2bfc57f1be529c653f8a711cae0cdc7364a7f9cc63a4c19d8e4c8ee30df430390f90ee215dc8d24a759896479c8f84a7186860cfc7224a6d89a23a6a530cd8905fe388a18fc31f22ed29667508a539c6e0bfc6ca4a4b9b1204dc6d84a49a3ba134c2678d92947f2c043438ab71b92357402b84f9027637d2511ce511a7a04ec6d847078e0e395c72283411b6128867518e6706820cec6e28b011ca11c1e51087070676372a510ce6d068a36d250ece3505ea399250dce6705ea38da50ccea3068a37124cace2305ea3912009c0130e091c26885892f0de1004e3808013004a405473b8e7b14361c244d49053169e39d426789948e13286c3808013004a286480a8e771cf618ac4998e2b11363c2480882eb1912391c3ae8e7f0c76121c82990fd0e1239d4267873104d229c250dc7010026009450c8b3f0dd6405473b860b1cf6241c35186a508fe286c3e482bd1cea353432b84cf0922237454781310276454c88d4a1b920e1a8c59f86a51eae0a1c73b8e7b0c5624cc71580bf139a3c2485682eb1cea1cc424882c51a9928665018712941317d476c4a038f0627ee3bc8aac935b25b43c18f3a92ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d44ae8f2f0782031431c868f0d1a0ba421a8f9303e208cc96d83c90ba6100a0bac27b01e209f4932801502e909f6038827b01e20c141b582d3002613d45ce8b3307962e5213dc0f100260b74302421d81e211f41b58013043a29d4302421d88fa0dac078827d00260874140801524ca181210ec47d06d603c4182827d05d6004c27a86390d1e09ec13f821d014e028c302837d188d08760068029008a01041748ff7045e37b47098d811c161aac26a821d079244b213fc47d06d603c418282d304fa004c27a8d5b02ea2e7459983cb118509f600980f11e82312c559827d04fe0b7462d8d5f18b2347c036868d173a0d1c6aa856320e50b4e00980f1047e2c044188aaf1912002c00a801724ca0fd41698d591abe347c5cd84f90f7601744db46598d1649cc878461b8c5e18c44dd828088fb03c4009833d95de236430242d1845a3842134c04300c6268c23e80a681e30cf400980f1063e0a7c168836b04d216648d782d31ab90b4619e801301e20c7c735861b1d4e0a7c78782690b323574750849505a1186e14f86f71d563a8458182eb147d0cf619e861b002603c418f829f04d246bc1b582d2867b186c00980f1063e09a42cc8d450b320a7c8d78d1f06d62e6c41a833d0f22355230dc01301e20c7c14f82690b3210dc7878b0317261a5c57c849305a3292427784af122909a6134801301e20c7c1b58b030df509a637d80f1063e004c343861b05a209a230dc013160203c4169c763035109a60098b0101e22a745cd883481e303c43d78013054e03c47358269061e38ec175801305a61bdc3458599235e3a9c1408d5d1d42372402a8371005e0a6424a813b18e50b4e17580131d561bec51f8ea084d3004c153836e81e3004c13480f10ee61bac30240f193a2004c153826900261a2c078827f05020dbc65c82eb061e131c54c82d30c0a4a241178e0f1b4e37b4706813b0dde0a641cfc05d12e10b4e2cc8d451a6a347c35686590d8e22e440382d30f2a355218cd34f033109a607886fa82eb004c3d6877081f7002c9a140f180260aac3438ab701e210dc07d801316021bdc0ba8db500262c046e582ab19261dc46e0833f173905d61b581a90276288495940fb8dee264c69a86591a8a1ab4078843700260aac5808aab10221e5c36384c706d632e455740f19326004c37b88311692264c0098b01156a286c09d8ba109f203c471480b5068221043db88450dbe1d845ce40f185d62c04078805d02ea03ec919897a81e30bac58080f102eb058499f40f181f648cc4db4013863209a41cf8013057224ca009c3190e0a0e7c01f81751caa0c64723801300ba09a414382bd0d461a94711884f0cb210dc30d813101e23cac237803d1c9d186e18c817504d20e7c15e862b017e1a9401f890701ee4aec302913d126a39421cfc3190e0a05d469e83191c8e004c02e8269050e0aec1cf81451ca115167ab876a87f70fe494d423b8bba0fec0648ed282eb0c64382831902ea09a415d8932839301642a2417586321c140ba82bb04d105d618c870502ea072407882eb04d20fc409883190026017414388cb0c3605443988365103e1fcc42b87a30eee016444789011c6e08ec71a461b82ea0724078826907e2232c18c82eb0026017430d815d11761b0230dc3f1119604c4009805d050e1cc41b2881f0fe61e8c3bb8059111e24046d68e371c6a133c30d47778eee34d2398ce7b1c56353473b8e7509221cc20e4c319039210dc0ba8319138a0da619392b283933c24380417582ea0c64382417584d20aec13486a50632241c31580bf02ea448c95d8605227a24d473b92b308be0cb46e2417584d20c6431586a3120e05d40e485e12576181423f86eb087204aa0bac31902ea06a44428339928239da0e4c3190e0105d613483190c561a8c4838d4d18b2316c0d488850e021aec0ba8d2b046608bc96d82151dae07247ed8b9c86330c6472a826906d210dc19c82b314c10ce644c833904d20da421b83191caa0acc4ca431984d20db418c49579cce46246ca49239d1a05046c8435d866e00647484343861e43da18cc89904d20da418c895706863a9c491856d06ba4aca491c2b31b9236641438e3b167200d415f8d5d02662bfc3a7c4951d410d0e134836912ae0c643a782b30ada10dc1438923057e0d0a3a7c31904d222641598369086e0a1c5ae8b39057e1d3c5298763092a2bfc017802b1b0d255e18c8269128b0acc18f46979a2e0bdc6a2431991320c6419cc8470df50c661348369086e226419c869706310ce613489451cd6372419c88351d4204ec15f8d5c928b09a444c82b306d210dc1438ab514360afc5a38b29115704ec41a4899858209a21aec8431731044e09980b1046608bc0e2820302260d72421c0191c211ebe0b08e108227044c3d7879e906b267c02e89728eef092c6ab47638ec636540998dc48ec7050409d8d7286871d3c02c834315ae2bc23a7cd3505fe345a293c32d1e46093a193c32716c10e7e7238e55109e0e7c711426984d2263a1a1c6ab0ec60d0c2a2439f805e418a1c3c15d1c2103d617580f485070a0c148828f1ab509a63a783870a4e3954134839f18ce210a1cfc9331c4605741cf474f870e149c72382691a7a228c492866723760e1c009805d0e9e39643bb87fd1e8e4d541f547778c0a4aec3338907075220d23a7c3870026) (ReplayFast.packedGroup 6 0x21c37a815702230c944c740878026008437a81110de60b74043411181ba019c00980210dea19b4021826106160da206ec01300421bd43798283010f263c033c60500421bac00986f30dea019c65f80c302a2027c0ae80dd0abe32fc193813105d61b44346874100ba021a06ec0130042181403382b901872cfc37986f5058e18b48af89cb221d019e30280210dd6004c37986f5061a019c163865d011a055c2f080c50efe04ba033c2b900cd021e5bf921f1709019e302823d0026008459f866d08fe0c3437586f502de0854589806713960992033c0130042181430386eb061a08f43588b3f0cda3f6c3738fc108fe1bd40b782150de607f429b828702620bac368830b25660d8c243912f169e1694033812f018633242a48025022201740e286c1010e391c6c68e791cfe353406e864f15fd021e0ef808706c90d8e79292db02210c3614381310c0a004c01086f50d6205a40b5809f0136146c32e830d20ae2e3c116430d8026008437a86f305d61b44346933d061a0d8c4f492b3176e123c2b0451b8026008437a851a8d1b39dc6e28e9f1a1e39420edc1db1211193602e8986847714dc3a8823b0ed9158673c8e53065a371a22fc15108bd152e6f98dff064637e22a2ce0d0ac237fa28dc2b902d1120660e805d15510d8e2408d8c8477181c3b3823a861b0d8c186447d9d3e35642498e96870735141798d3486c712041b289e9103e1fcc1258e231c720d8c6d641c98392151434643598086098a192c3d91bfd0c366c68d890a96365a122c065095507b61778d9483b701744a341bb837607b20e4c64d1ae500860e4801300420c2c33681db0c0a1ad412081d303a20914006830d04c1008630281c90026008406281d30d9e0742010c0210026072430281db0d6a0904122830d8e0609de330847c8043004c01086cf0c0a07240e9824504821ad47ed876b03b60c3436887510bae09dc4c782dd05a60e0c9208e21064a4aac26889150d823c4428d8b7283a74aec35a82411fb6498c78040218026072430281db0d6a09040e880bf018a0d644c7802106fa181c16e82d30cc23f6c0b5876b0ea23f04920868503a618721acc437002607240ed8cbf131e06a41ac83830d1b36dc09b8e7683b7181400981c90cfa19b40ed467da352091435a82411fb6498c66b41db8cfa004c0e482410d6a181418391a9048a1be41b681d1115a2bb456d88d9002a0fe44c785770b0a3f6c0c28669239a0f940ed83b88cfb072400991a9048a0c1c30286b504821afc9598aed0a1e28642bb85851fb6473449a464d9b1a04f46ca4561827a369a2a5c3631ae5120671584811b6e39d401a824b0f5649c22a2c143026a3712292c0d706710e0e6c68d890512361a141c2830706391a240ce7509a239da1e0c95919bd0e0e14189251a790ce66bb8d930a7a367213fc2ef1b6907561c1864c839329b4009827f0c0a075456283c10e060a1c3b0866d047a0af423e83390d521b2c21b852509020bbc7228e6d03923512240cd9b1b12362c2a58d16878309fc11e8605002619b456283c103aa29b4024831501761c0c23e86c901f90ce62a28e4683ab1814536827f06d21204959833903aa055c3bd41d594da004c13f860525660ce43368c51131e4aec11e847f06d2120433e86cb0da228744928561002608f495d866d1fb61dac3a88c51248205bc78c81d5045919f613f8a6d0026314421b85252565075695d8c5106fa181c336823d02de07840ea8ba50d0644ec2564481847a004c33692bb08fe263c62881a90cfa1b443658fdb0ed6175c3a8802500ba1b0406c8d8d136249046ca8481126919f6628866d086e09841ac80430c9b35346c681411ced149619c8a7105de1492240c50b1872120486a45259c8a0cbc736427f8a4a29b432e827f002618141b4815302a218b42bfc7030026157c56286cb08fa009402e89470f02252a2b1cbff0a2a30422afcacb086d151672f8e7d0a963532292ca6d0026149436892b303522d4419c452594da197495981a9064e467c19c8a1d028a2ee223ecfdb0a890f0638392b286bf32dc66f82ed19a10d4e71c8d9705e639a21a3ce331cc60bcc6c8433da672360213fc98f04fe0b4c19e92b3064e0ce40a8835325f10cf613f92b312260ce67238e5f067639f2192ce77198e394216ec9f51c8e461473c42d38cfa228c723427f85a6017447480130df209fc0c2815917850b4e00986f905a62ee41928b0485a709fc00986f905a60dac36786d105ba2c8c4c3852516390b760098ac50df2256c5ab857f0032248423f42d386de05640c2857f160909fe383921b00261be40c2864d178909ee0a9827a80070ca41af881f10361fcc403800284fb22cc2af427b80d208548dc4175914a38ac6a682991cf101b67158d4d1cea05d4635401380da004c38241759cea124c73c401380260abc0098175235e1a2c036823f0c0a2abc6448ab7177a01bc944862b0cce07f429b89a9188e08b44bf816d1225087644283391a9905d60368700822727cc10040f18ec62e6a036c06d054e004a036c175002603c413d884716ce1a2c2cc8bbd131a46bc32c8d990502357427b8dc923560dac02a806d043a1764089821884f7004c078827b06d60cf213dc0f106de0c1416986fa843b08bc7084175802603c40ba8b67177a2cca0bac47d06d603c4009821d04f6)) (q (ReplayFast.packedGroup 6 0x16a47174505a0a61b442fa89e70e02290435c85048213042429047639fb6420a0a4c07902911d4623d8cae8e83482c865473189d632fc276457d802e15f22dec07d2485095e98d85bd04ad0cae1958ffd0e311cae42c9238864333041904727809203da38cc737085e4c4a306d1d5077110d621a860c8e0f182c001460d83e23e9c7fb837f21e50d8e3068363236516962f885a48d8f4a4436345078a2a141a139c28d04e5144e24887da87430e8428946df946a452a1a9c51506a51b3602e87268d970a6c41745838546268a212c15108490dce2c183728d931aec39543d587aa3222322c29315fd07de29d81f6837f131c0df432b885e0caa1c6c6450719187e194861e8d670f7c5e945018db214022ddca3900ba2baa209c15b0e010d96209836483d707ac359430185961b1406d83011026205441d886f20be16ec56846c7a2e227c42c48aec8d831b142f6875e8d67109c82f46ad83d624ec84946a98b8e32922cec59d1bf51a667f28a0c8d2f1f5c44188df0a7e1d7c26a90fe8d1b4b7c50645b98a3216e233ec1af19a5157e8088a728a0f11542c884770a0d0d4e22a85e70abd0536085851919ce1f2c3e8883710e21efc1a99121065e0532136c26d10cd16d60f385b48b4b1d342d2462d911216ec43645b991fe23ac89045a583d2224a2b3c5670eae01f44ec459d9dd634322c0cf0b23c21c122bfc6310de10c4e2c883128adf17b47d584d68acf071403c875689bb037c26e4563a02a3062269c53b00ba061c26945618d8a1f722afc4771961152e03d91d28a9340541544545830e4a046d0452783d629da290c4770b3a18040d887350b72238a28fc1af1ec1146e7a38feb15d1145e154817d140513a63c1877515d5139e50b8775142913863bc8783144911f60d7900a88bf11dc03d851d20cd10ae53781af0e6a15ba1ebc6930df50e9602e8a02861717a4185438390562b921bec9af00ba25d21bac98100ba25ba1b5c9b300ba25e21b4c1e715b10d96215842915850d8e2b6913286a71cd482640ed897e03b42a143138bce2182186ce1d1c0a0514697430b8bda2da2179c13d0286344216ec1411ae10b1e20f8a28855305f454342a188363b42124c2490a210a164de8c010a46302a141c51d1825092628785750b8a184a100ca63155a1b6455041df918a2e1a0e9c05d0ef22a5a089ceb31c820bd473840c7892a31cc1b8406d93123b844c54067890e1a9a010c1131d19004e09591f1018e142a001c02100da000c00986f500ce077c62541139d460cfc733406780060a9c0104003804201b40348003235e2abc3814003804201b4034823f0026019c0e981130cba46e489f860525761bac83e913d23ce1f1c142862f0c7245ac369827b05d60a1c012805d1bda37e46ff8e131c16197c00141d380ce01b401080130226197405d81530c0a074c38186610afd074e03482490401044e5cb86cf0c0a044c0e9427d8e7e4822124d3270dd604ba108cb6d08f903c630292bb08fd01b601080f100da0aa42cc8ab303bf18141e5877080db03c4036802103be2adc559868b0d1e4acc302827d06fa49949568c471bb5077e01082ad01e301b4009821103be03c403681a881e303c4189836e83c318bc0f0421180420a9c0efc06d043a06a2088c3d1104d03e60f491e480db004c03680f918a2077c0af8cbf0df21bd49598111162a2a7414c898e83bf077c38181df146a01b4010823f00261a1c3308c8912be004c0ef80f9197e09f45ce41df802601b407c8c5100421a2c3798ab702ea263a07cc06d0042004c07c81df06d61be421b82110c0a4acc4c782490c3619f2124c3531616044417982991b6a2a745958ab307960d1a043c08718110846009802115fa3c3c30291cb194608420efc0f900da00840ef8702842319b457e86d30d66472a0f0c6390da5077e3438566822338f46d683411c51041635a830b0cda1e6207cc06d0042004c34586f50acd01b601082a700d903766da82f31b59030e1c18d1680db008403682af0e05021e2b185210a2e2fea036ca350042004c34586f305420ab40b4816d197e01b421b835f15ce0924043866b0d9a44bc5b683a5162e0a141f092890459021e01082ad00261bcc34586b1047e1b4c273912f16da0e9423f8fc107ae13840f08211045901b60098021055a05a465f82a10de61a2c51a8287026208fc17586cf0c0a4acc012847f00ba0f2c142805500da01bc48c406d95f6315401e808700d903060188374810f197c79540678542008600980210c0a1bac033808701ba030436786cd01f1030630280210dd6021c06e845f00261bcc03380c325ea1bd406082dd197e2cfc23f8f310a96486a06ec02100261bcc37a80c105ba18140438cbf00ce1bac19380dd130a2c24583851f1cee371474f8e3715ce394408286530a4e1e1c34c40dd810e030401080130de61bd41638cbf064e019c4b085810a89030630280210026021c0338b3f0dce181c358823d0cda012418a81fd1f821b4c29b84e90181021e033860500421bac00986f503be021c32e87190042004c37a81c901b9021e03386050026008459f86eb0de61bd411e866d08fe021c79882830221021e01080130cda077c02180670dea0724141808704c10a0e15c81df8042004c37a81d501bb019c0d4408786160c9c4b040678026019c06e80210de6) (ReplayFast.packedGroup 6 0x2df4540877b163506968f78973024a0bcc20e80d108f61c5c36a85750c3208ac4ca89d114ae2a0c0d289f293a31dd43a5897303ce0cc49a88bd107be2ec24cac9bf130225dc4d989b90e960cc40f3935113560f7c4d3457d8afa3002392c2850a4615f63ba8c02883b1bcc38b42f393a22752092c97321ae049435f88b9120a120c23d8f19091a24f428782dd0de626d44ca86c51d35049609290d723de090420e82f3008615cc77289a88ae73b842be83f485e7435c8f782f2883b0af4179c9ad05bb0b746ac82f30839049615d80c5024a01ac8438f9d237a0fbc3338241251a1c942b986810e011c962d488171c5e1c946b449f7a66a27d62e285cf8c22173c30b48078fe6201a4c4d01523c1209602e8824883b262468e42c780ba10741638a6493e7041c2918dba93e3094c494441d883610742dd4973a3de0e9216ec97305b927a61f5837f07d1279e6ae8d4d05f634d24eccb1b0a462c7217cc2f91bfd27568ca84cd265a012c50449d18d6a1984369472584561c9499449cf9a4e34a41448d248e2f144438b850e939702ec034802692b300c44ac47f980b21fe481c49c58fe6101a179c2f313aa35624ddc70718391dc602e8a5a85e7275417946818d021dc21b1c43906c526c62b6816a934728048088a0493332b4c8088ad88803121c0544037891e00dc32884d1080126564dc89b308aa26d24c7c7eb24c5263641b860481cf123c32880e6931304f409b8d1492e704ec4b942dd9aea051416e42778de609da4bfc753083d25e67008d85026a36a24a8c5fd1f1d1d7635a86d28e9342e41a988730eba1d223c2c1871a9e3bac5c647818f0a1e045d8425789722544361825692eb299c02e8ba292e727546ba81331b1d1f563ea8be692e33a4473182f11ce525be35d82e492c325842fa800292cf19b4130854692c340bc001495f9ce636441778e62876f0edc928906892b70ec41d4906892b319442478679245d124e32884930c89253e0d5909490db23148d942eb85d621b2460c2eb11810b9e17582e68f6f0bac3db494d85d63d423acc2eb22e910de17587588037006c21b44cd85d613324a4d23b086d0e3e1c784368a0b141421b4321864210da3a0c741086d18363068436886b0bac21a41e185d607824a3c2eb212d0d9e1b3843686c70bac1b145cb85d6172a363c2eb0d8d03b607684368cb30bac32c461b85d6186a4a0c2eb15b524ee17589f681f70bac07d493585d62bb2495c2eb18ed24961758c9692330bac5ad450985d61422128c251086d0346068843688b7116c21b41d185d607422a1c543086d11e623c8436922b32ec21b491385d628b2487c2eb162d24261758abe920f0bac526490585d629aa246c2eb0919240617590f683eb0bac0fa48ff85d627c21c9c2eb072507be17581ee8a6b0bac29a48eb9f8e10da234c2eb08d123a6175896691c70bac9a5482b905610da46fc2eb1ed12366175899891a30bac46c48c585d64a4235ec2eb0d79230e175928a8d7f0bac35f48bf929210da132c2eb04c91ffe3ff843691770bac58148b985d631ea45bc2eb193122ce1758c74915f0bac8b8456d85d615b2456c2eb216d097e175825e914b0bac8a248a385d6416a44cc2eb116d224e1758f58911f0bac784488b85d63c3a414c2eb10510b8e17582e2910b0bac77b4315862a10da188c311086d094e129843686130c2421b430f861e10da079c0f3086d0c0e1818436860f0c1c21b4305860a10da130c2eb04c10976175825c86df0bac1b742e185d60b82369c2eb0da503f617580fc85cb0bac17246cf8d9e10da074c0e9086d03be077843685b70b6c21b4351a6061842180c351060121be972802690db057c7cb4861940e376419c82ef1bae14f473248599e4e22fa427cea11c6e0bec73b424d98e609323b8c6bb0c91006e00d8770871f006c1c7483b8036459a3b1c01b0ec51d0600d874084ef006c13b40b9803602e2227c01b089d116e00d845a906f006c913482f8036313a3e2c01b0f891b2600d86c888ff006c23f482b80363d0a413c01b2151206e00d927a902f006c9204815803648c2409c01b1f99201e00d88168fff006c77947f380363cfa3f5c01b1fb51f7600d8fc08c93006c32440278036009a3edc4b9148a115436290768f8f437430c47bf9c7222bc73c47bb863e480c17247b7a1e20c7a3d7c6c50ee72b8402e8a308ea70d945868aea8e5f1ffc3a941db861e3c3a011c1db12961e0401141db8f0a008a0d1c73f047e090c21d81c107b5008e0ed872f004635a40d1472f8ee6191c11e863704860e7480a872e8cab090411e917d0ca91eb62e391348f57006c12090f48f33294402e8b6a80371e6495d801b23de253c4a647a38816417421141fb83f61f923ccc77900ba2cfc4874797891e359a3c3cbe517be11545f0441f8f0e2b045bd841f16ed1e1e3c3841b0fd51e1e59b8adc8ef70d54949477797d2017453e47739256017448247718482222a3b3cab100ba289a395cb0500ba28ea0c8c1911ab1021e39580868c4b18944e74759818a1afc77b85dc899b46547b788d083f73bc43ec81fb099a096a311c1e7213e445a106c1e7041906362c9871f031a46620bfc18902fe002220bc6010c4631f21c7c7591e7e009c201838f082d17fe3a585fe8da3040422446b99dbe448a2f5c5eb1b421c6c3a691088a43))) (q (q (ReplayFast.packedGroup 6 0x184480a8709097e175c2b8860303ea0bac11b87b685d712fc098834305d62d24596813b10950e5e37a84f109d6012c238862f0afd06ce1cb81b288330fa48a383e6872f414c076834926b204c40e485cb04390e162108a5683872f4c3ba8bd081db070c07683a703673b6c07a85a30a0903b61a4813101ea4d640e18547072e03b4079841909460fac10a820f0bea180c80a861120a615c41ed845f0df61adc2318ff103661d6c31b83ff070a20ea231c6f1125e166a22fc34926b2414c1ed9015089f18ec2cd441981ea070c80a8504872f35e489b40eda0a6070c1a4821501da151c2778347a02a1f22076c543097a151c1a4935901da0c7c17489e9194d070e1a49359026217d480a8463115a070c89b834720a604c445690a7091212f41cb83db826216bc02e8566872f0b9406143479116259c27741c382620d2423188ad0426083c10a9015089e03d49ac85f50c0612ec94c819f0c22414c2b88577211a429c24484370bae04a4202806908320f740e183db072e0acc3198c6501860d1c23881410d9a117c6ce4419880a17d43088571050e03d4263860305660c7c06186f90dea137c491841901ae36546cd8d9712b2364a26cc0c503a10e261c2838907cd12ee098834908c622b49ac81d520a64232231c349041e085422784618262217a22fc2a90a4a189a227d0150692048425d919d026203d42fa845f00221184480891900961cc422788150a6e3fc4388870b07720e743cc8975059639bc73186cd1e8d118625d85f5209e13b40e884610f92156437a896488bf12ec2fa88ad20a6429a215d0c101ea1384273442792c63b8a207cc0100ba2a521a4c1310aa107ae1d280f59db6446c2d581eb04560d2407a805d1db615dc88d85f51fb247bc845842715422a5453187770a3a042c2078dc5042a3a32213c78301e90d2607a805d03d64ac207acedb0b5603d450a80f503d626f407a8a8b01ea17d47ec8349180247bc609851d202a30642a381eb1db615dc88d845f0b9e114c3d68b870eda0dde0858462869303d40f58edb0b5617d47ec91ef1802304c03d851d1516035c6ca85cb1ab1081e38d878481eb081c1a4837701ae03d476d85ab202a15140be4377869203d476d85ab202a081c0be81eb0aee17d47ec91ef0a8e173c8458beb1b422ddc5f18bdf1106042c28e845f08ee21c422984d909f90d2607a8edb0b564054103817d03d615dc2fa85cf21161c6c46789ae81eb07ac76d85ab12d63b6c2d59015040e05f40f58577223617d47ec91ef01ea151c0768a0f1416173c28e871b13f2042c7528dc5042a04a43b68ef90f5903d60f58edb0b5615dc2fa8fd923de283c50585cf0a3a422c4fc80f51ada2812103cedb0b56275c0f58edb0b5640542fa8fd923de173c4bb82a915022a1403d852f0a3a081c93e8d58840f4a2421541eb9db616ac2bb90150bea3f648178377069216d40f589d7150228bc0d5820714ee1ab452b4207a3de2a14931901114ae1b54537820b0e6a154a0f5c5f51fb23b6c2bb85ab205e40541bb8349055216d48f786fd141e282c4f2820713f2043c0f58427207e1792103d1ef141e28144d1926321061cd40d889f90daa102c2a982068dfb1c6c6d08feb119e22344cc879b1ea916d680a8edb0b560d2415485f5205e47bc5458c13142a2ba42f881870b6a043c5c343498bea3f6480a8377205e3b6c2d5805d0f06278451b834914fa1ab45314349a3de0174550901114c60d24539437786ee1f2445f46b382c602aa2d7c5af0df903d62fa86bf0e621acc05f804b01e91ace35f85f509e2074476d85a90b461222311cc0d0a46300a2b1c0d1202a25cc8f792df03421cb47a3877b061a14ee0698de0861b1dd45d841a58a16144410a8ca681a315444b991ef01a2069480a8f7a834b03444b9856281a303444b98c0b01a225cc8f78c2101a225cc4de80d112e62ba40688973170e14ec068830b12e62a2c219810703ce03643f185e481a3164c29d81a50b5603444b991ef06161dd45c485bb151a30345278bb3061a220c09692290d650c3638d85930a7e37ec2298ecb0af90bce02f87aa834b25cc8f7822b1ad20aa40d28c21137a2ba46058a8b170e2854185843301b2061c31141a5834a25cc1158d6901a247bc1798929061a173c30c87258b8a485a186c22b1ad20aa417980c51f3a25747a991bd1ee611b438d830d060e1c945708a831f2a2832392c7250e390c36406830d13b21cb41d988a092530e9c49480c512ba46f4128872d1e8e0c32494c41d224a203e4bc880f1ade050c6d2480f827a4aba20ec80f1c0236a409c8d2c85e71dd44df41a584561afc48281258aea1862068c0d10dee1c5c2e780c50b8a4cd2068c12505e603440628f9d06421bcc4fb40d181a227d428640d1824a0bcc20e83211252011c068897323de15d438b86d50c3208ac0d283e307c21cb43bd87750e962ba4545833117a11dee5468c1b1b3e2eca0d2c12505e61074190800d1252448c2ba87170c3208ac36a847b009603444b991ef132a27440d28b89181a300c60d8b27020e115403e8d20834b25cc09282f3083a03444948321009611ec8f787170daa15d430c822b132a274416481a517062a1c3bd8b2093a32b845618adf0c122ac429183551d0106968f78973024a0bcc20e80d108f61c5c36a85750c3208ac4ca82c9034a) (ReplayFast.packedGroup 6 0x4ac17346b187162af2102c10f04091ab60ec82328d2f20dc3b540c1807e02ec060431986323d8a1acc2b906b11a0616280a88c671aec3b140c7805e031a316c5772169175602e8779154e278c47785ba8ba702fc07680fc8ba315b438041e183c21b4c3ee86e30ed5172e49c87048b831b9c41543b98772358c24a8eae877312443cb40238772008a2decd81265e37fa2dbce111bfe0bf46c045b593621bfa293c3a716090da629381e906d1149e2938a2e8a27195c28945b1954a017460c45af81de27c22cbc597130d15fe605805d1535159e02e8024885327e45028429142d0d6e06c85ef06b634dc22a862c8ab341d412d44238816499c211455389f20d145c8454f917a26ac2a889810a8615442e7454392da26f439a81b10be626e42a78543136515464b68553137222f44bb89bd0aa20a740b98da1111a1e6c8088f55135515464d78553137222f44de859312ee1c6c2a84553a02a22f20d4c1a9202a25dc4d789b90b261c6c4d68551937214bc3a685f103d203b48f789b5136e14c434b454f8e3625dc7f5817303ce16a42c987350bd206c4300854f130e403c4cf454f81421a943c64543937a1c6c2fa89b50e8647bc4db45398e0a26a4380433985520ce406dc5b701b50f6e1ed85af02e60dac02e807f0ead14d6024894689e713cc3ba82848a4b2fe428c8bfa8a0b30544df85191819036e4bb80db150514063bc86d689e726fc60686230a3231fc60a4245808602ac05185a9048913c60768519132e1de460544dd947a2c8458d8b1d076a1372078c24101e113b62bb8585095a412a275c7dd1a721fac3b544e1889a1812258c44d00051166076800287af08bc1df43c184660efa1d0c6c307ad0c4630c816126590b9e0758af484bf0584850418f8dde0174370417392d601744b440c180be009a03bc9bd00ba25f2028c5ed26b500ee479805d11e100ce01987a901c601740c088fd11f21e2a014c02905660c3c0248c5111be33ec014830f0566012413086310eb20ea403b82e719a2238c88089930a6601443e488d71a0633946478cf7190205cc67683a1007607145b18c588077112c01d80c1116a214a03bc5d50ba620f42034029805214cc29c818f243201da0c7c67124d101de15980290782097c1884029856614cc02887c907360ec41d483b307820c440828cd1005201746818ced11ae31b46728c8f0a6a196c59080df02e62ff403f92a8805319b413080290a6601443e4823919da235c6368ce5191e14d42258a93148602cc0b9807700fe063a1e0c5c30a6601443e485d109e61402028c051078219cc1d9926880a314cc1e08b4f09620aec44580510ce643bc1d4845909c211cc11e84ed01da2632270c3c1111614cc5a785d10b862522258c3c10af615c4258888b057212ca258c3c100a214cc5a790e5057212c44b38704896314cc5a785d10af6170c2b887fb061e13c222cc30907de4332116c22b223208b21e0c4eb076213ac1d98459078213842bd857113260c3c258815f2659116666f83c111ae116411e85390af615c425684ab1172141222cc23d0a6615ec2b889b9095a33cc22c813d1901141604787fe878315ec2b884ad09d614143fa83c08a0b1384280c53311ae2da467d8c6d09aa33b2275c4eb0ae215ec25644ed8d3a32ca275c57b0ae24a3c25544e7857224aa270c5d10af6170c2b884eb09da12b425588b90629137e508805d13bd134e35886d283db399c0f68e76873b0ee41ce814a897f066c2a740dd81ba35ca25ec66d009a098225dc6030a6617cc07f44938b622bcc0858ac88913253484e44638d6a19b436943558cc21c0a07fc6bf0d7a03fc170430d885629a20a5c42b14d210ac2448acd0f32118c1868bab02161e045d780ed1752146406c819507ee41043dc886702f601c40a5931106aa114c58783f3175a41442e0448988561e045d78bb10eea2ecc03a848908920f9a244c42b0f022ebc1868bab08c603b45d4813114d2036428c846ba29a3652186c42b0f022ebc8f7830d1765118e215846b159a118c5348707175e03b49b08d3b261645645d48bad17561cb47a381a109a62e9c28a8de488d7000c215846b13fa40545d680a514d111ae985846283f7079c0fd911688c710ac4d3445f8d862432227c13126591136076932c8857017422644278a3a16f2084c51d021110868a4865c872f00c424941a383461f121a7c1531bcd0d2611f89ca85070904340427984861c34324426d8be60e0a134c241139908ee39c823a846f09e413440e58be203920a7c51908aa053c09f813904da3b9a0f5cb69153e2a4c8f990aa83a747845a790af08d618c43dd41b3869e491a0a7c499026a0c4a075c0eb138e260c08789a481eb171c5a240ed83d603b40a789bd0eea03d20a7c0f50eea17d40f5814f205e2ba20a7c1eb085607142a480a5151503d60f5842b01ea17d40a781b3205e2baa0d9ca8d038a02942a4414f83d603b407a89be81db446c11b901501da06cc213834d20a60d2407a935903a60e94154839709ce035c03d8187040e0a0c0a74397950a295c4eb85011519074e20781d30552282c1038a8086872fec02e8a90846f08dc80a81b320a60d249ac81310a8e0e9c37d80ab07b6113a11bc5f5202a03b40d9842720a60d2407a935902621bd41cb8709046e0e9c05582eb87b6166a11bc4bd0bea)) (q (ReplayFast.packedGroup 6 0x62c6718e911d5a0ea4223853d07fe3c845f2408381061d9c3d387a511022084295810f06c105fe14d82951d4e22dc71d40339272039c6ae81db1d363a8424880c700d2372402a844b08b204c400182312616182c8c3890f1bbe366426880b116d214b446e887f10fa18840bf803283b7039c6ae80c7007a1164098824b049a3a9c132893903b6055471d8dc91d4200bc14c865300ae125404187a7113a1a6c33b890f050109961268704849f3c645a7862d1995093622c824b00961994127424b81ce031c01e845904963a9c332824d25aa002c127c2311e650936967816884971a4c063803d049637248d786ff1272222c474831e8497039c6ae8ea1092a366401580c7007a04c4080805702d224e44458e3b063e0a643298659010620b475540e7818e00f422c813100c6039c0b1815f127205642cc92d505022acc3218d991b923aac7538ea10c5e13e446c831f10520b8c7c980371d3611bc799809d05a1039e07380c700c600f455786fe81cf031c031803d0759031e72a80c71aba0e1c22c8e55018e35740738e9b1c42092c7538e7b052219ec01e81311266222c42e82e68497116472a80c71aba039c74d8163000608c445840e79caa031c6ae824b04ca3a9c0638d5d007a116473d8291049a37240a881571b320c742da8ea101ce134402e8b1c849b0a44328867b049e200c44e869b091e3a82125ce55018e357422c8131049a38ec1578e7b0c5624cc14481511b9224ec1968f6b04950abe75080c71aba11640b1815f02b21bdc6cc80031b923aac26882490aa5093672a80c71aba116412683871b3109369478ea109a20932137c32f1e5a0d840028937103d09361188b6918ce0ec447b8eac818f00f409880c7051e0a2c1498e7b1c763a9c49c89931182222c0018d991d423ab474d860b09a2196c46e40c7807a0934063848704de3a6c13a874f1d4d09d622c82311e1509be2488ea0849b00c4017802d1d3638ec6ef86732375031e02c803d0262020c3d3889d018e3a9c1cb90550c8a3a6c71d864f0ffa0ecc75640c78262016404187a510421e9c440803d08b23a84001860b0a5a031c4aa86671d3613446cc89251326338c73d8e6b06460d82063c0c70463405400140c79c7604c402c80830f421fc43cf8f27049a031c118864b2359093601e86f700063aac985867f07d20eec13a42319c7604c402c80830f421fc422c8933018e03bc1258f331d35031e0988e7b0c5624cc3fc888f1d5500f622c8131050e0db473d82df1c7624cc0638ea70d461a9484d8ea11d36197c01e82311aba124470881531b92015c294824d0f3e0e6c79382af1caa0cb413783bb07ce0ab6985800284630db416f8230818f0db416f8933070e031a13fc2ad1ca9031e13f8dc906da0b7c499862b017e39ec22c8d5d018e223c75586cb1d36012c07e40c784fe372402b82df1c760a1c09880c71d4109fe1b682df04fe24ca173cdc902ae384216fc2bb16950b466b482d084ff054c708426582c63842118c387126508be72a832f0e4240e2103c28f053639549678ea6820b0d5436940fb863a24cc38087050ada22e40b4408780ba21b404380fb020a081c8f7812b0dde35cc13f8db6820b041407d808710da081e02e80ed23de08c406d86ef1ae505ce0768462820b021c80a836f01f62514043810501da1222082c36f01f605cc02e81051e8e367406b83e10a9d04161b783e302e503ee2268087810e21b4117932d01f601748dc923d0dde369a043c86d045e021c1eb93330b6d021e436822f06c60d7c16f80c5001a01743aa808720760b9c407810504ca0f742a74087818a08bc103805d0aee161439c873d0fd60ce4417866b0cc21bd470684ab10f2021a1b1c33d266616f21afc86d0eaa0d7c4b7876a86bf1ce439e833906de074415983d6867308bc10382e70b6e20bc2314207847a090419e4173840e080c115800300ba05cc2fa80db265a36020b9c2070006017419c85a30552079c101817301ae08ac2268d8082e701740b98fe513790ce610382030456184c0014207840e21b41154207800601743aa860706c60dd44f28ae901ae081c1c18d810b46142217cc4f118250b9e11782f8844314dc1af82410d6a19220cfc66709d505c61b6815f1326222c25740f1896203260b88af101e20324076893306de0c7c1208a5905ce2d7437d819f0ada25bc4628ff703e2088400683a50dbe208c282842f03850b9e07686f70d4a3b741d284f284631afc062856d266905c607880c901da24cc1b782c116ba05c40cfc0c901da0c7c06882e702561d1457a8ead031f063c3d7417188720e9406d916d1392302a078c0c9063e22bc17088c30d7a12ec006801d01e237f4224819f073a0f1c1c940f1863e27bc31882e1001a032407684bb1e66230c57a801d04822bc423f89ad01e2107c3a9836512e6124a078c4490d9a067c19c40c9863e03c45788231115e0b8446186bd019218140b8842284630c7c30288c507ad03ae377878301d503c618f80f105c20f5c21c860481e30c7c06280f1046222bc1eb929d0c0908c6078831f018a3fdc1eb40f1803a0c7c1c98399063e27bc0788605086208c41df4399863e031406480f105be10f41e086ad25e50e4e1fc839913dd03c6499836f073a0c7c1e083d7036e0f8c1f088a307264214449863101e20c7a173c31f01a2) (q (ReplayFast.packedGroup 6 0x3844001803f00620afc6a881dd06f200547af8fd880130004755828d0dee3a9a002c0011d5616646ae868b1d4204ec8368dc8800309640428ea1001200c40208d9900ae00040a0803b1ab9000602b8009006233ec67e80131aba010c0008e550546160c7ea8f2f0b5a08dc8d240018012004c6ae802d0062000415a80e28003004c6ae80411b3200b400480311cf60cbc1b0881f103a1e3c3d488970002001415c864d01c1004e0208d991d4200b400480710056004c72a80371cf61fe413784870922131c78c8e9a806f002418180391cd5004e02b80411b3200b400486d50062016473d8303053e2c047978e6b130a312c347833f00263a440e0803708761b644c840379d423a9c01680090daa00c467e898b006e229c041405980ae010401680090daa00c41a6831d12ba01641998e91042a384202cc5651309015e0208d991d4200b400486d50062372405884f9026e039c72a80591aba015c6fa8e6b060639ec19a884d0f6a210202cc23d00860a8c02d40419d4200b4004830f061239ec73580411b9204f458c404180120c3c18486d50082357437f8009057a0302020c009061e39ec1848e6b06523a840a280408077017c0344039805a002418783fd01663662016c009005a0a1c01d80c71b3200e46e4805900e704dc7504059850e00c4016836f00723724004830300e639aa01dc02d0012016401d83031cd500ee004802d050e00e46e4803b1aba3664099803100e70d0441a4059850e00c41b7403b80622efa016c0391b920a1c00480311cf601640398d5d00ae04e414d817f00763a9c18484790cce3ac473583a91bbe08e405a8f631d0a00b40884073801201640248e7b00723724143823d0daa00c47508573134101a68b78e1080b300e46e48e7b1b3204d419a804080730a1c02c8d5d0072081c73d4039801201646ae80691b320a1c018803900e62c0472a836f060639ac35780b306760b54408884510863d34748407380b2357400480691b3200ac14380311d4e0a4c72a84f51e5e088c02a8e6b0c5e3a4474283ff1e4208e435780b323760cfc4ce82d9123e377c03981119286202a034c287006201a45df8e7a80d3012405d8287006233ec67e829b051e3a9c72a8667031601a462b83490d0e3ac41e983d1037a1a9c24f878901ed030600480310086444c11e80c1036a017c05385ad0daa33ec67e86670316128425386830326162c8b287890f5a3b24929870f0c91031e391830e80b3002414380310086225488940398cfe19e402c402f8096251a004c0091c761b540188ea1005e357402f8111022a4b6415f80c72676377c75380390ca619e483587f7113a1a6c243848f014e011474d4115801200bc6ae8933022a09fc004802f1aba39ec49981811c763a9c01f8031065e22548468487099a09ca0c0c2c5022b225421241119c76044473d829705123a9c1588e5482230a1c71d803119f633f496c80c71d4e0a3472a823f1e5e312c321868f07960f24088881b03c60c7c0558acf0ea24a52063c03100be3284063831f007e35440ed40c780be00c40628833237a000c63f806da5be02aa02ccea716023952017ce3b018e00bc7508ea70ca63f4a017c0c700da39ec75080091c762c0472a828b005e0454735402f851600bc42c80590fde0714123839b268104561608ea100620c146cc814101c70e7c4c340c780da39ec042c0c700620206160836e80b30cec59888010f4a1abc02c80850102147442a40c78daa1bea036c6d5069a1bfc0368009069a18ac01880c71caa257456792cf118622647c9843507c2158c11940c7869a24cc71d82951d42051401787f9090e124474d8665009608c4238406d869a24cc71d82951d420514004822f1d42051402083331d2209ec7084041806220d2004c2591d4201b46e48009060a39ac7b18811108a0d0435780411aba13e40cc8ea70dba20c433f8e5480db01046ae8031267501060048dc9006201049968dc90daa00c47509233027613e44db805d12f501061828e6b068200c44558ea0801338ec499831f048237246cc86d51d4204dc27c806d1aba0024753803700823a6a02dc57313150106022803119f633f415f93470ae6262c1468e55125a12947ea400980da35740188dc91b323a8409b803b09f2090401a80b1046a1b5416188311caa016c1a281150f661ec442b80090f52031c74d84ef09a2270c22e80e30ae606040208dde818f08c48cd406d9b923a8427c8d99026e02c436a824b1d4e031c036848704e9031e6e48d991d4204dc0188e9b09de27042688ee1138501b67508cfb19fa01b4143828b1caa1a1c6448aaf06e60f4c0058231093e4b32036cdc909f21b5401880c71caa0aac036424b8ca619e414c84951009076e30c800281cf016c1a28c60818f016c1a28ffa8107093c74d405587523d1201ec8b7061100ce33182788063116406380e71aba076c74d80311d4212440198e7b25aa12bc01e81551b3213445fc805d151d00f6063803d006200cc73d83ad1d560a0431c81db01ce4b542578ea71aba3a6c75084910262372459d84f9006e2e2c6cc8341107a39aa019c031018e00f4557834d075a1bfa018c0c700d2372402a800b01ce35740ed8e9b006200f422c81311d4212440198e7b02d205b400187050e0208c4985860b044e461c4878ddf01060a5471d87952186) (ReplayFast.packedGroup 6 0x2c453b80dd140a01ec53b80ed23de2f845f180d90626152206ec087044a03b48f78be117c635a406c814717c902c605880c3817a1c1c061908b0e7e0a741f484392416031e436845a818710e4049908b1dba10e42c48ec3046618f42a892b5020210c404386d50dd60f3c6088395263e0f8c43d802d0f86109a060c07d005902f605e855725c213242df843924161dfc436805b02a61b3c2288539126502f638380870faa02c469d8be30bfa29dc3bb822726c24c2c99382a90bf228145e080b3830e06bc39a81cc81631e0c3bb40938f060174012805d012647bc55040938126021c058877700ba1d344be851d01da004c54d86c3097202cc43985a714c502ce2f6886911c2135c3af845308aa1c546488aa4816301744be851d053a2784808855714c629cc080835708f9024e11380930efe1dda049c05d062e29cc985805d0776021c4f0859f0e9a34ec5508227223635a454d8aa5143e0c3404985fb03ee0002049c4b9010e145422a830b0e2a1f6c85e856f019e1b0c1b383e8810f021c3c1840e810f021c1b5800301264c2c5054093810e0dac001809315be089c0588d6917f902c62be8a810a5e11645fc8003010e0dac0498adf1a760d0c25c85fd081e368444185a509922f7a049cb7d1502080c1188bfd015e02c4049925681632df4540827117bd02be0c385f1085a2352043c57d010e2b7c0988003150203b48f78bf9068614942f780d9015e2ff429780b114160a745ef81e90e9a004c361915681632a040578bfd000603b45fc80d90a8a103a057c00301da2fe48f78343097214940438adf02622a0429985f31e0e2f7c00986c301f1021e5be81071502080c04390d1245217945ef8093978e404439740879502079c00187e50fb234340768bf880ef44c43f9402d800600b402e80770eea2c92042c1870fae07e2041c18706b501de016805d00ee2c6c0768b1d164e2c948f78b1f0106165c0a390151641020e016805d164e01dc58d80ed163a47bc58f8515261627ac80a8b2109ba061c49c825680ef03b4016805d164e017459290a123de412458f8b21076a164c04180770d86004a041c05d20922c84985915913d63fac558407780ba2c7425c8597130e45cc28c8ab1222208940c389ea805b00b451e40759cee35342488e7480e7355c26a8d1680d3283c98d8a1080b7157421c8633236501660db88fe80af31442f14055818604ec06e40418b560792011c243004500ee366897e8073252c02e890a806f01dc4d68783035215444c091ef136e25dc07689b5202220d437789ab0a8610b41068fd90fd2024c1b540319abe356468b86ab1a61004e8f78013007200ec0188933063e00dc1d34031807600e4018801323de03b4996914d074e0c8444d803f0aae03ac68f403b80721b9c3718031002647bc0768607047a00ec1d38255228e094c0fe847f0fba14dc020831d229a249c05e84c50be61cb47df805501d610e421d839080ab0ae468f4041a3de03b4065823b0be61cb41348fbf003a0fea01dc039002647bc0768001265a0acc18e856d115e23140758d7305fa36da01cc01300721c0415b86fa8073004c01c83a70e0100e6076932d01920c7c1208935202a1bec39e873922161a8c3244031802600c437d82c10e0100c680a8071002647bc07686e3007200ec18f932d006100ee5a7803b074e1bdc9968957042212bc1b5840f0f06149201dc705063a0a948a68327043a20d201cd01500e2004c8f780ed000200e46718b4f00760e9c8a3870503aa1cb46a386a506d624fc752403b8ada25bc45780af118a021c0758dc31ae6144c6e240398dc647bc0768031265a00de2b688af15ea2314075403180e2004c8f780ed074e0c84382893304d6012c352914d0aae0874075836b1b8612446e2402b9b120bdc722401381da47bc0098031025603ac0158d1f006e17142e380391b620a3c149828b1b6e371c6d6836f0dee3e1411e8303033d00e601b85c7002647bc09580eb0056347c07680310072371c6448aaf2022472c00a8cb91da61bdc18e40398b8e0a6c14c8db71b5a0dbc13e830300aa2d0c07a843c80631d9c01889870b6628f201bc0130b9d00ae00991ef0056376c8d883791b4d00ae009802b03ba4282015c22b214202aa009c01308924a241f44013a3de03b48a6802b06de4b7c1f481a300ea004c475403580be4ab4094403180ba00b63c18a46805747bc076914d063a24cc419805f00260fa459e83b107c9004e80885e123cd002660289b515c22fe484c8a0c8003000c0008031002625b48f7800880270004018805d2561002600080310aa204ac3778dc8800b0124079856d0c55000600180011cf63a840a18d99027a37240a28d5d01da467a000c0011d5600ac6ae86f71d4e00dc6e4805f000a395433d8009005a004c6cc80311c2200648c18e91007238ec18f80350ca641ac49e87f7113a0afc018869b0006121c10d80aa80730c0c15a8e6b066e1caa004c0011d56004c6cc80051caa00c414380091c761bdc22c8ea1000608c40a08b4f1aba38440ee8244806f004c0398d98805b004c6cc80011d5600c41b7802b1aba0ad418f856d00e63722015c0131b320504750401380023aac37b80131aba00c40158e3b1c22000475588471cd6001472a8ea709620a4c1b887ef1e4e22a4428835d1b9100ae1598bbe8027))))) (q (q (q (ReplayFast.packedGroup 6 0x3b42bf912110f61fb492389e1261625f48688cef0abe1dda075d0150b62030c36a803900ba298c05c841b021e080c27b80ed0afe12e428c851512fa021c98585a913c206ac2ca92470fce1fa43e788771f6e140c23a84ad1c5e20245898ff8818700e402e8a630172043c076857f202a12e42d885e70186021c23b8515059e11542c8887310ea21a443184d70742125a061c0ed0afe00e402e8a630172043c7ec85c70ed6472c3998a7308ca1f9c41c80c323fe3ffc01640c38072017453180b9021e080c27b897d02560dea05cc4f7007201745318a3701721b54100809301ba42847ec80c3044e171c4be83770edd02e605c80dd8ace00e205cc03900ba28dc05c80c301da15fc01c805d14c61de455690a101c64124112822714e616c44f0897d082a06bc7e2859506ae042c21591210b7221d443d87cf1032404c0e7834b005a01c413386a504a1030e076857f0072017428c851512fa456404340b9812627ea01cc039137a0ab40758a150006030c05c80b3007226f454590150b6203740ef80ed0afe1d2404383dd22b2146a06ec003007226f45c38a8b062e404457482710eed030e01680dd142a02e40598039137a2e1c54580f3044e2ba40f389530fca030c3ec81872012284a079c0b901662a2c6b485b12142021c28a92b681d700e44de8bd101e6000c07c8ae9044e446c2bf80eb01e6000c01c89bd01f2456457440f997a2000c50a80b901662e1c545810f085a11642bf80af036616c4824808681e700e44de80f30452000a079c00317a200e44de91a10afe4284075c0b901662e1c04380091236308205cc0e701722ba2073c039137a34ec4dd40b98e0e120480a8b870e0e12048f78c2108661d2c076857f0c0200e44de8a8b0b6207ec9858a14807326ec01c8a8b15d22e1c0f380ed0afe02e48f78c2116824c1a05cd173016500e654580ed0afe03642f780df02622e1c1128a1501d602e4059810b097200e404990490b620104042877710e24a5c2ae4039970e02e4059810b01d600e45e880ed0afe30840ef842f0e6e448443b88ed0bfd02e606f8225142a039c01c8bd1170e47bc610842f01be2a2c076857f01b204c405c40eb80722f4406f8a8b01da15fc06c8131170e146414280b323de308421780b988f616a40768ee5042a45946c8403981be089450a80390382038c07385a91fb2170c07582f908f632ac772904702461cec05c8817239a3dcc765870508ce3542075c0e7202a16c42d48a8b01da15fc06c813101d611ec77291651b2903ae54580d9170e02cc0ef810b224221c404240e7951603b42bf8131010e0a1404180c281ab042c06a85a681c7024c7ec85c71ee1037e5458d690b62446c850857f010e03640df40dd81da15fa061d0150b6102f6850800281672a8402e8c12815b06549244009a02a0022020d0ff190a004a004d1ef01da02f40498087001202b401b822b0082079c0598c13180a303c0c6814b1bf6222443288c7016102ce01b80ed09fe030c2d88b69021241045e6807d0165030e01b851d01da038460581091792404439f871b17c215ac3a6845f002501068f780ed008102b68f780ed017a024c043930b02fa14bc0568ae915c22b8c30489e50bfa11dc061825b03d2220c0ce8998815b4c2c07681e7015a038c061d30b01ba061c50a851508ee1c6c2b080c30701037622a85150b22232412b80df127102b68f780ed180a4c645074009a3de03b405e8093010e0024985861902fa15dc30b85c70ed61db436a840b015a037492b8a0e81bb4c2c07680dd01c7029450640dd8c3215dc30b85c70ed61b5498580dd2636061c50a40ad95d22b845718641205100268f780ed017a024c043800900832ba457085f715c6051c5724009806e47bc07680bd010e079c0048c13180a16746074009806e02f407684ff010e002460c80e1181500260438477017a00dc0f380ed09fe024c08490990012410405683f701c201c40d3817b0082137a004c03723de03b4043800917923f8c39f86a881c303640ca845510ce472205ec093010e2a2c07691ef15062a1480a8a87017a037630c85070aee185c36a8910817b03b45419015150e179c8f78a850a2a11dc54580bd0c4e0e043ed80c3a0521a4c49c9234817b179c5428a2f12ee18fc1158109029e29bc46d80b387c200b2058c3e30059024e05880bd03d2000c07685f123de024c043874d0166304c60584b90a2a030c2d893610aa2004c36191e48187145425c852f0b22115429880508167000c80a80b3017a02c43a681e9000603b4049808701862f245b48f830d31030e2f891ef25be05f42978dfb1106223429887e11796343418b8550816702f4058874d03d2000c2f891ef0126021c06180b325be05f4297871b1bf6220c4468ef1110e14c43cd88d311ca283c88a8d050ebe1b042a886930d86172a059d1ef01da2da4602871b0bfa02cc34640c3817a02c43a681e9000603b42f88093010e168c2f993610c2a154400986c32036216c38a875f11ce1f7c3e98d0d222a283205ec00323de03b4049808715162a0c54280bd14de030c2f993610c2a15444eb807b19ce1f2c4388385059d030e54587350c4e2a1c5228743110606bc43889d70da20b3a05ec093000647bc54280ed15062a2c0438f8323ce405436a877d055102c60438707017a030c1be87d50eee) (ReplayFast.packedGroup 6 0xec4b88053029618a42ea80d31bb9014e3338052805303b4024932d01ee0c3c05d802880a7451c4f640298046171428685870aea170c00d87050cce180c15d89ec804703b402980ff004601248b140238046006c37d80ff00ee014c00d91ef01da1b942e7812301fa0c7401483a70c2e3f6496f80eb00321acc8c180dd0ad20ebc89c40fd81da014c0ff86e90dca03fc03b86030bc203f42b140ff80ee008c00d85ca81fb08f416b91cf0fe6204a03bc05301da03fc08c8077009203f203bc0ff00a6008c00d807706da05644458f730422021a07fc01b0046014c0768535266601de37f856d0639014e011801b0e0a03fc0298939074e173c96b8ff707d1014e01180ed1fb23c64043813d23de03fc02980ed1fb23c6404380290046180c69d836d00ee010c1084077847a098412e863103ea33142ec807680a7175c02940ff804603b408a8fd9010e3c6407f830f089a057c10840ff81da04547ec8f19010e00a4011801b23de180c08e80ff12ae185c090813d86de0ad410841219a76058c221803b0771047607681151fb23c640118939074e021c30885ab0156084208ac02300361c12011c0ed1fb2008c02984c3022a00dc08e82bd056e1c9c16e411d8cce1a9c4d486850a2104560118053098217642eb80ed1fb23c640438667047a006c8f78d3b16761a9c143836d057a05a4671864901ce110c01d80750002355473186911b81014e83f850c80473f64333823d003603b401186e50dee26a40ff861700a604740a9831d0ada17842d7880680a7008c30885ab0c2e03b437b86e90dca199c00d860303fe08f41158121041e204c2f087270639008e30b805300463f6430180d10ac6083c0918215022a175c35f918b239e29ec3a041158cce467428586a70af610dc8a3405380a6008c7ec801b063a0adc80a86170c2216ac359863b01bb006c1ed859a80a7006c4c987008047006c380815b0c2d00866a68d3505da351200dc01b01ba1bcc0888717042a47bc2228c7f0cc2180c010930b0b5606e42e785c307c227b2010d1ef00424054396802503420e943ba877a8043006c06e86f302221c5c10a91ef088a110c63f90150cc21be41bf8021210e142c2eb85d9080e0b3408a83dd0c760f54169802c8043006c06e86f302221c5c10a91ef088a31fc33086030aea161c2bd83dd13d9006e010801b027a055c06e86f30b8a142c241919d0b92171c0768c7f202a478408887170cc21be436191ef02fe008c15d8181197e053c0628f0100a60e3a0c0c025010e03b4202865d019e054c01b8181074a0aa40c58f1b0e2a318a0c5ce4b05510606012869f0d9a10a40be80831e3505fe06e8661027a17148ce86f318fe1a9a010c13d01ba4c2c0ab801b167a034401b86f318fe021c076901523c21be48f78020803704f42e2919d01ba1bcc63f86610d4e037437c80ed0de61c5c088834f0caa04f42e2850b0b0a46742e485c70cc247bc0bf8d3b261618a400d84050cba00ec4af914682ff00dc06e86f901da1bcc38b8111069e04f40ab81d480371ad494a801b04f23fa200dc6b5252a053c18d801a82af037416280dd0de61c5c076919f0222055c2e2850b090631fc37c80a70156010c96f80d10cb904f606e86f302221c5c308813d02ae328209ec0dd0de618442ba850b0bb2175c84385ab01da31fc80a91e10e2e198409e920b080a100c65f8115071205fc06e86610c2215d484381150b5640541c48cbf0de603b463f91e10e2e34ec41d85630756014a0bfc5cf104e014c1d58628827b037437986110aea142c2eb857123de180c36d813d1a7600ec06e86f318fe021c076901523c21be48f780751d26398c194806c827b180c06e86110ae21bcc2ba850b0bae1b6c63f808701da40548f086f923de00dc010c07500da00840a28d3e81bb03b406e8f73010e40548f082108223186430b8575162103ae2bc82130c31020e291808281cf101c202838b0889003e8dd800f04c6430c1d481bd1d92183206ec0e701ba00fc07686cf089a057430c80fd0aea1732073c0ed022204f4367901520f2439c043817f01d602ac1d3865d12e6405401b91ef01da034407382a90e2612dc78d417f81da405483c811101d60ae4122417789a61c0a09ec13d01da134c0888176827b044409e8177a6761c0a09ec6690cda04f20a7c6b505ca1364006801d07e904f637a918f165e1d14012411581da1b4c1f7411180e20442083c2a9020e0092088cd3b261640548f7802512e60aa4083c4e90eea2a3450b80f9835640b206ec0dd01e705440ae86190e4a185a06ec0dd01d7077496440dda02a03b4873931680db208c3bc8783173d011680a80ed0e0a1bec022867521ce01b418f815f265a0e9c2aa406d818603c406883a700d9030e49c930b06da18744b74045a02a03b45a980452142385c77240478c5e18c4378901501da011c33a804b08da11ec2d48ee5233e38ba023c62f0c621bc480a80ed0dee1a84351862b005a02fc061839d008e3ad4985918705021a0416940c3817e405407680dd018627a4985912281bb03b40238eb5261605da061c9e926162cf4068409d813a021a05cc211016712bc04340238c6e08f43238729004500e653c805d17c5009606e8025016600e402e91ef13f5009601c805d004a00e402e89fb01d6030c36a803900ba298c05c841b021e)) (q (ReplayFast.packedGroup 6 0x17460a4023a1424b2401187010df60db449c861d1dd20b92011d2c9214203b435a802303a204141b6861c80471ad4964801b060e05ac381805f018a4a54097932b0045011e0148045844e08a40b180710482405438087030d6a1984022898f04ee11fc174861d0f2637f2022c1070067009400d805d0ef220941638aa313c640cc532402981da00a40198163004a405402280fb0de605cc244918f0e8a2cba022c045202a009401982270452058c01486d500e2006c07680cb0482180c02390110eaa0b6c0298077010e002402e80830d86170436785370e7208ec134860f0e2a162c0d380971eee137c1a989dc812f021c3e587cd10e23bc452281ea81071c1449980dd135101de114809f07d1014e5b4877300a6283407c8a8280a701dc3b940478dce1aec00d80ed01960904174801500a611fc32487eb087a08ec30783cd008d01de02e87c114b60a844ed4069855214bc5078a050bfa12e407240538d9e114448a926b126501160228032808f180c1a84045844e08a40389015074a041a019c0251ad200a435d86d500e2006c07690a10c32030c96480870af205ac02f80c50ada17840978fcf26563b0c378870924ba29041f7839d02f60e941548f1b0386245c03440298d76006c65f80bf107a0574769870525922904378901100470b141f4401b8036008c0148033006e011449c80f31265011601980370036008c014804501da24ec35f8933120a058c09240458c56057c18f40338066021c09880290046006c0768047063e034496f8044808f16a423d91650d7101160198087026200a4011801b01da405402392ad224624cc02286f718fd011600d802301da00a480a8033010e16a423d84ab21ce19bc02240478066021c2d4847b026200a4011801b01da1a9404c84ab21ce19bc0788052806725cc24381310066071401480ab0046006c0768047262e0e9c4994033890e04c40148023003603b4019804700ee155418f92df01a101de04b8053874e0c82023c0290046006c226933b126500ce2438131262e02ac50689330a4603da014c0c1010e40544b98023003647bc07680290aea16342d58053004a0aa449980cf00ee00dc69d8775151a285c4cb85bb030e115477640298182029c80a802912e6008c00d91ef01da00cc2418047108e1bdc0418939074e00dc01683ad0322039c3114083810e1edc5ae8a59001a1254247846d1aad011e014801b004624cc05f80330182021c80a897323de03b430885c70b92011c01b80d11d6a2cf403bc0830049011e00d8029014e008c499888f0dca09ac2418587202a25cc12091ef1a761ffc985804714f6102c05482a8808f18a40bc83e68067008c00d8053126600cc30886190b8a428a019c01b0046014c49980ed005247bc05386e9119a241c16d8eb501a2158c37286030c22186438285c30b8a143407582150b163fa49538033008e0a0a029c0df014e00a448380c1202a006c49c83a700ee014c2cd40df814e00a448391ef0dd2233416d80c1202a006c07685811572074c1d3803701a24b7c17540c1814e4054011801b01da11ec2d491d71c5e20240258932814f00a412080a701a2030430a80df010e32ac23d85a91f223b8477d8817252a1ac40d240df8052030480a8973014e034430a8025006e47bc0768082818300a405380d10ac600dc80a8973048247bc07685c50a16143c85985750906031404380c101be020c59e9225032e009a041c2a90eea2a3450b8083132d03062e290b3010e00a405380d1006e40544b9801b23de03b41128701069a0aa407380c081ef29641d340e78eea0092060ca8d142e15044cb40a78036029c2e2850f0826029c2e287c6814f006c0148023014e1afc49c8700815300943ba8a8d142e495c2dd40a78a16143c2ba861302b6054c4994029a02a008c00d831f01da00a4857804b08f6148203bc0370182021a014c02923ae021c011801b063e18ac0768077165a2d24996849506da18ec56340778052475c011801b0c560e9c029c0870c760842014d1d7010e008c00d862b0b3600a449c83a7018200da014c02300360c7c31580f1165a05540b084950922092437b81128047006c07680230be62d3c03b8087014e02a401b802900a60e9c016807d0b3603b401185f300ee021c0538b4f042200a407680230be62d3c03b8087014e02a402983a70ce217148ce86a680a70dbc15b8210805302a401b80a700ee00a401185c5233a17cc2e385c3047a006c30182dd063a1c143808f35018a158c06885e10ada473c09180eb10760e3c02983b70aee1b22054c0a70052008c2f9801b261602a41b6831d02d225cc06288a5228e052c3968f470c5214ea054c077003614e401185c5014e01dc04380ed0be62d3c073815b0152143a073c0a700ee021c07680230be62d3c08880a98dee0842053c0230b8a02a42868483014d02a602f80a7808601dc00d80dd01524c2c05340dd857a0ad43824077805203b401185f3169e171400d847b0b5241148eb90b30956017c02186f7057a4a3c30c831d226e17840f987aa805303b401185f3169e17140149045233e475a014c02900ee055400d8705057614e203bc029004603b467185c50a1a15d403b8311127101de01185c50a1e4c2c28685870aea1b9469d919d0be617242e385c3047a006c8f786030e0a199c32480e70886) (ReplayFast.packedGroup 6 0x4b74169402194560174569401580064c2c0e5802100064c2c00a901501da24e4002807102c6008c8508617006601b4015914f078e03d2015c00516a600ec2218e631d160b2c3c3402180060db401689390e7e2344002816302be185c01585c7239640ec37b8b92802b00541138002802b24e41b680150e46001200ac021002a0cf449c402ba14202a40434021804224e426c8cbf02ce008c0014021802a24e40108155077d008649c80210d8e00c40158ff7039500c647f81ef038210fa015cca900b1008631a801586da24e44458961002a31444c98ce302e218940434015927200540ac8004803307041f44015802a1fd40b34015847a24e41b681671256010c45c8631002a020c055801924d5005649c836d1116005417280050002023c5bc8af712ae123c04340198b0e15e444588b9095500366ff8d2b0536383a002c00500320034010899301710086006800500421bdc05c4021801a02e4002808100420064002816106da20f43188639017a1a9a010c021005500be52e805d170100ae0158019001a00140008b4905ea000c06e80870b52414c188402b803200340028d351c6a38f401080011c6e0f0c24880031b5a021c12f801b08d10066015802118de0c7c00080050032003427780b914b21bdc017800301a20a1c1b7930b0092021c85086a11fb216a4276815b0b8612b449a8af50b0e01b41e181ad068a393a010c00d00420012015c00d000a008400680b9000600ac00282b711660dbc00684ef0cce21240008019091a032c9858049010e456427687af24c600c4025899716d21de40528a8280971b14000403180620002024c07f00631b14014402b800a0064006800115ee00ac15b836f0262000432b8957099e000c30588dc80570004018802b003200145bc8293128a00b2018c005001a22ec05c40218df202e200cc00500421be400c4021800a345c00082ff1a6a00340398d570006123400c82b70cce0984277804d16d2348c29e88c11ac1006605c800d800a0084000803106de01240068d1705fe0acc69a400d80920014018836f0042251400c800300920014018836f050e008422c80130036034400685a909661a2437d400d80361afc63686030002015478c800b001a0324419888505c22ae46b985f30bba07c40c7401980060124002803106de00dc010813300960acc57a83bf003215b44a080da809700c40108049000a25141b7404980920014018804b0042128c01b8b49165a04ec4568aba809301240019053068d0126996803180064054002836d004211640188049005a08a4445831f00ea06143328e270916003417282e1221627a41ce40759052186c799404986da222c18f845902ce35a406290a103a500c60258161214235a4236402f9b360bfc71e4021800a116437c802f0462478490e800b000616a47a782a7050100160188005004208c42394021806202e44848003000a02e407686610092021c3ae807500422b9c06e849105da38d2024c0030092001405c86610c0629fc72e85a9225e0884256802d0b0e06b41694049896200c2002c049006e00c410e80a7265a22b4002922d08d1029e0188049006e087405d8087014e240442740a78092029c01b8031043a02ec0a2890113cd029e01b821d006201d402588ac8093116438080310092223c3154049809200c405383f11115029e05c912f116d01260008031010e029c0248f1900ea0bc400185d301ba3512053c0870062279c42780a7092a232c3df40a793ce0004053807481bb39942488e668063037418e80310ba205a206ec45901be037432e866d006219544a68003202a4c2c4aa80e5010e1a9453f8729097a0784430851681cb07b403a80e50922345c1778d4481cb364c1778e6481bf037432e866d02ee02e406e865d09c6000c06f834681bb037401881690ada1c0a06fcfd90005037633086b508b21b4a018c1d5006d00be01780b9030a000c0768954805f032c01680b9074e116401780871e320154006804b006203740014031800229643db8b5d092a00c202acf19218a41c4078402f81720e9c22c803700aa00bc272823101be002c00681290036102411940df969e4874799866f01e1015605c83a708b200dc118932d169e015406f8a5915ea04ec09b8d1681bf487400681d080ab015463240dd81da262206dc03701da035c28080da806300c469a40d18df2032c0098037202a03b401683a7056e1a9407880871572138452c81410922364a065c36d0059030e0b5880f006d03060b2810d006d015e02b8aca817f1dc45bf40ab836e020a054c6950049029e42782fb092238d204ccded052e383a04bc5e90e3606ac7c581890e6a164c105842d0fca1f9c778889f0f9e20e429f874719ce0f1422b86448127061c4a74083837621ba01bc037000501a62d4808680cb3f64043405395c601745194045808a024a023c9130ca901168ac80028053276c02e8a0c8047006c011857500ca18640b180450052121425087048053008c2ba86110b92171c30c822726164054032858500e20b24120801b01da00940228053090a1a2404f876d08160fa41f583c711a233ac2e08fbf0e2a1e0c01282a906d2164c014806913ad00a60148d4f150a28bc1028a568053220c446812d0f3640dc0e38187145d008e0148023197e057c38040238052011c01140779546))) (q (q (ReplayFast.packedGroup 6 0x74003800f007a0a3c00bc04d006d003e4e7800f05160a3c6f5400f803a2d7c6f84007803a0e8c006928f1172010c143803d0cce015400b80070132018401a80c300be0bcc062895b0832003c04681f30bb2027c2f0850a80c3010c03181d700c2100204cc8b903c61062031d28f016e199c3418066800f327c0038c68802f00340218dd5050e00f433380c305e6005c1418700803b0a1c00692cf0d0e2adc20e808e8033446c001400d9bfe026414380b5064a0034628866d0032015c47484e70181006614383ef01760f2c11180a10031003605e8325016a0a1c006830901761e44055400d801a02f41928dff050e0c7455b862f00c6010c11e80b9003a031c3f9800e818f190c17440b99b02010c17980b91b4d02f6192828700ae196437f40b5875237fc1438f4507b1028611f83150182018c0218421138a1fcc2eb80cd004e07cc05040199896369c05d8dff003234ac09c808e80332dd4707829716ea018c3b28057047e006405a8e130632383205acde90157314437f401980ae19740218019017235f200cc0b51c26187c3b084410156006404140bb8a9a0ffc05240b9826a0242050c0a1012102be3968de0814b029400480a314ed029e96f8002814b295402e8b768097014c713804a81471e0c01240a18262028a04fc131024d02760988128813704c41154095826204aa01bc16f006d02460b58036811f05b401b4049809200da046c09d006d022e1138036810f023401b408582a200da040c11b006d01fe08f803680ef045c01b407581d200da039c0ef006d01b60458036802b005401b405b8bde038202bc0570b7901563338eb080a712cc043404b895a021a024c095010d0116352808680831a7404340398d42021a01ac4a1010d00ce25480868043283c02e89dc8027248402e89028013000c004801300b5002601081e90026017401280330036283c00490491fca303a019c01b004200cc009805d00a603b49858c051e7a00da010c01b002600e4009805d0042039c8088c148067004c02580210006038c022401380060174009802500661dd401a930b202a05f450b8da100aa220c043812d22b2254c2dd40358026131c27b80370216036428c846b1b8900ce01080e300ba00240098033006e146427b812b00ba1bbc6e24033804a004c25c85ef0042017401a901126163f6480a803306d2171c0be87a32396082492b86d512a21d34502403580420094087803380ba40449858fd906d227947f2826c802703b40098037202a2da49858029006645643b9810f20f61f947788da1004900ce076805d00120122009c05d01da13dc024813101da008402e80091fb21cfc07190110b8e04ac3b98be11efa004c067903b0391008602e8035006613dc2fe800301da4c2c01b810b00420024824802525be04ac1bd8bc90ee62da40d88cef0e6a079c968852f0b261f9c016879d01424742010c035006613dc001930b006e03b402e8021044a087c8a685f100da2f245e98073008101b601a80030042087c112803309ee4c2c01b80ed00ba01b4606874b0e320cac476802d10ee024404380a107c635a4081406d800603b401a85ab004208942f8803309ee4c2c10f914d036e00dc02e80d900da35a460d807500e701cc43940758a32042c30191db08ea31c4012858b0e36469c6d140738a32036425c88692392136c22986c30e3901b63a580411fae1c62010c035006613dc001930b006e03b40958021006a00cc27b8003261604ac222803701da0174036842d00e6303436c874b066101ce0858cbc80db00d40198003261600dc0f3810b01da01745e48bd30bde12e436c874b12a24c12010c445021600843b98cf5197900ce0018033010e00d402e801b179642848248025044a303c0298593149e079c96880b10295016e00d804581ce01da019c045000600cc00d80768067000c243803280b3026c01b4045800600d4022804fa61600da022c05d0ec203b400d8c050a4603640988035090e0114112821f229a35a4607804f1b05011602e80ed0036301406c8131179610bc39b874b0dde014c0f3922903620cc46a587e7065e406201ac05d000600d400d804501ce3052022c003006a03b402e80450093039c6064045808a000c01a801b01da01742f784b901ce2f4c02a80870b52405460d80af0b76456401b850501b2042c0368049010a00b422988710d4a12ac23a91da80ab017428a8055006e005480a8c1b030e095a02ac0d901a901160018035003603b402e8a01142e00a4507874b09f6021c02e801b141e1b6407680290e960cc438c89e511da456443b80370083146486d40358006017402288fb01da006c0048029141e42842f784b900aa00dc11580d90a32010401a8a0480ab000c022805d001242845008025044e01644f2899b00590116001802500ba006c004904902fa36840c38883111a04b43cd87e100aa40f44988bcb1782254c0108045006b016c2ab80c721161a8401a862c80db05243dc87bd10e21f3c27e855b16990166352809f045a001425a825107cd01560e2805d1eaa0aa2026cd29101a05046bf404b8036000a024c0d90ab2472201dc5a300f6146425c8693005621d43de886b2172136c2a586d5077900ce02e8008806308a401b40178086005c00e82b918ce0d648dd838d0bb606f2015c7cf107e42440e3402382ea) (ReplayFast.packedGroup 5 0xc0108001002a01744f285a30be612fc0cd858f07c600b4009807d08b22b8444880d90a46450c7248d188043005400980010006017401089e515ca006c0768ae315c20364189807d016100860128021005a1a54009807d0006002402e80ed00521c6c24e8b7e8053000c076801b00ba2da48208c0e8043005400983e3000603b400d805d142200a402d80208067006c00e40158026005400081c50136000c00d801d003f14647064015802600040e2809b000600ec009800100060174076801521322b8200ac00300ba006c00a4013800640540018013006205f401280010012017456188f513f1006680880a4802b03b460240138002000c004805d1ad2006427f8ac316fe2e0c00980710006002402e801b003a009438d809313f20164046802d01520222009c05d0012000400c8b7f000635a45c180250026033c002807500e6006c00a801d011e051c097806900d6012a009c015006d0006001801f0116446c00f8001019e00cc001808b004a000c00d800900ba00f2000c003003e022c0098001002a024418e8933006e473c4ad82f28027007c00980338006022c6b48027801201745c14013804a007c01a80010006022c004805d006644ac6a0810100fe020403b801316fe00740138073002a00dc0388499009100ce00f8015003e00d4001808b00120174019808f006e01fc067803d96fe00740a3803b80d2076a019c6c30eea007c01a80030116002402e807100660244080807f042e2dfc5c4801d1f9e1264052808d0bd627e2019c003003e022c04281bb000201cc03a8033001200ec00980268077021c03683e88003000c0458005006a005402380010122243c01f80830af2076a000c003011600d46b48015004a000424480050012017404284d917061c6c503400180ba0004362800c806b000c045911a803f029c012801f0be200cc00180ed0036002402e89f916fe2dc400e80d90a32168400185f300ca445403d84770fa2219401d849a803f0094019800900ba05f44fc867d16e1004600f8011191a1952019c003001201740718822803b002401740179c1a00d400b8145006d003e7068025000603b400d861900d21e0c0078009017e1454017400f8dda2a0a006cb7f00122a0a003c01d000e37fc1478df2800f34ac143800700ae0034007862b0cba1bcc2a380031ad2186496486170aee15e48cf85c70b9200943c1876b0432041a007c287001a010c0078c510186017c001861925921004019400f801a199c1438a41000618640338032800f001c0078d2a806b344c6948037028634b2007c007050e003400e800f007a00d46f88d7b027e00da01ac287001a)) (q (ReplayFast.packedGroup 4 0xd62ab80a4802300943ba83a5002100ce062805f013900a60068519004100060008384804f0004313402380021032010c0011509007e00089d2803b00045444017800229ba00ac001150d004e00089d680230004546400b8002297a004c0011451001e0008a56800b28bc000c00301da000c80a80010296017400281a101a6009c012871f015d0016001804f0036002402e92df00162b0a000c00301da001c009844f01ae00140008d8103ba026a003c00301da001a005c00900ba2dfc8b9801c800f0054009800100060174003809b141a006c00f8a0e800f001c001801300160f8c1ef802d002201a403290150c32170c2e381d903ba005c0208039004211fc0118029254e1da441587008053000c00d80130002180c004805d25b611d45618b7f003a079c28c8ff48047473c5a783a9123a13b434b40218012017441140178166014c5a784ca8017002c001805d01da0032005c00100120174561800300360d3400980ad0039001e004805d000e0a1c2938003004217cc2d18013000200cc010800307e6168c2f9858f000e004c00080ed1122450c724801707c6026a003c013000600842f985a3000200b40148007013612fc0cd858f08b2224400591cf1c920f7c01140338336026c3094029869a00b400980290006009469980328053) (q (ReplayFast.packedGroup 3 0x6c0008029014e02546e2400588b2000c00880250036028c010800d0012000400382cf001621ec00987ed014e001408490d10032005a005c4590006006c0518021001a12e40048029059e01ec43a800b002a168c2f9802a801721c422a859100a10026007870701460024045801c8013001400180250022116400480310026003400d80210032001c00b9015021e10b400a81b3012d002622c8003202a006c04580310012002c051800c80171d3400d80a30026001401d8021002a060c849400988b20c2c3a680bf000e00bc005801f001212e42978411082d00ee1f6836880470fb40114039a366029201bd08b0149) (ReplayFast.packedGroup 2 0x4590006001403486190022028c80a8027002a01942ef8025001a006c01080090052001c00080130136038c00b851f0296002c011814d060201c403c802d074e0114128870300a601bc832400b88b200d401c803708c200cc2c2804a8003116400480a30006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30519 : (runProg 6 (evenMask 217) (s30519,get4 s30519 0) p30519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h78 h87 h92 h94 h96 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30519 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4992 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1514 u94 94),(R (R Z5758 u96 96) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7337 u16 16) u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z162,Z3696,Z162,Z162⟩,⟨(R Z985 u87 87),(R (R Z5148 u78 78) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1827 107),(R (R Z6134 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z7667 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,(R Z4112 u124 124),Z300,Z300⟩,⟨(R Z1119 u30 30),(R Z5328 u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2021,(R (R Z6592 u30 30) u94 94),Z2021,Z2021⟩,(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩,⟨⟨Z466,(R Z4774 u96 96),Z466,Z466⟩,⟨Z1283,(R (R Z5544 u87 87) u96 96),Z1283,Z1283⟩,⟨(R u107 Z2235 107),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z776,(R Z5044 u124 124),Z776,Z776⟩,⟨Z1583,(R (R Z5787 u96 96) u124 124),Z1583,Z1583⟩,⟨(R u49 Z2494 49),Z7399,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z187,Z3741,Z187,Z187⟩,⟨(R u92 Z1017 92),(R (R Z5175 u78 78) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1873,(R Z6248 u16 16),Z1873,Z1873⟩,⟨(R u120 Z2666 120),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z341,(R (R Z4382 u87 87) u96 96),Z341,Z341⟩,⟨(R Z1147 u94 94),(R Z5376 u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2060,Z6741,Z2060,Z2060⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z508 u78 78),(R Z4819 u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1317,(R Z5595 u124 124),Z1317,Z1317⟩,⟨(R u43 Z2252 43),(R Z7022 u104 104),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5080 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1621 u96 96),(R Z5854 u124 124),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2516 113),Z7469,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1033 92),(R Z5224 u87 87),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u109 Z1930 109),Z6338,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2731⟩,⟨⟨Z366,(R Z4566 u96 96),Z366,Z366⟩,⟨Z1164,(R (R Z5428 u87 87) u124 124),Z1164,Z1164⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z557 107),Z4868,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1382 u28 28),(R Z5653 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2313 109),(R (R Z7137 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,(R (R Z5110 u78 78) u87 87),Z932,Z932⟩,⟨Z1770,Z6016,Z1770,Z1770⟩,⟨(R u113 Z2549 113),(R (R Z7579 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z268,Z3874,Z268,Z268⟩,⟨(R Z1089 u87 87),(R Z5269 u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1979,(R (R Z6460 u30 30) u94 94),Z1979,Z1979⟩,(R Z2812 u56 56)⟩,⟨⟨Z393,(R Z4700 u124 124),Z393,Z393⟩,⟨(R Z1224 u56 56),(R Z5491 u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u43 Z2216 43),(R (R Z6854 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3211⟩,⟨⟨(R u92 Z610 92),(R (R Z4918 u78 78) u124 124),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1447 92),(R Z5709 u96 96),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2330 45),(R (R Z7263 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R Z5009 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1518,(R Z5763 u96 96),Z1518,Z1518⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z167,Z3712,Z167,Z167⟩,⟨Z990,(R (R Z5152 u78 78) u96 96),Z990,Z990⟩,⟨Z1840,Z6160,Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z309,(R Z4170 u78 78),Z309,Z309⟩,⟨Z1127,(R Z5335 u87 87),Z1127,Z1127⟩,⟨Z2041,Z6676,Z2041,Z2041⟩,(R u113 Z2921 113)⟩,⟨⟨Z474,Z4790,Z474,Z474⟩,⟨Z1292,(R (R Z5550 u87 87) u96 96),Z1292,Z1292⟩,⟨(R u107 Z2240 107),(R (R Z6950 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3317⟩⟩,⟨⟨⟨Z35,Z3559,Z35,Z35⟩,⟨Z821,(R (R Z5059 u78 78) u87 87),Z821,Z821⟩,⟨Z1587,(R Z5804 u124 124),Z1587,Z1587⟩,⟨(R u49 Z2500 49),(R (R Z7414 u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1021,(R (R Z5184 u78 78) u124 124),Z1021,Z1021⟩,⟨Z1883,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1883,Z1883⟩,⟨Z2681,(R (R Z7788 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z349 u87 87),(R Z4420 u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1152,Z5391,Z1152,Z1152⟩,⟨(R Z2072 u56 56),(R Z6767 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u43 Z516 43),(R Z4835 u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1335 92),(R Z5609 u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2273 107),(R (R Z7062 u16 16) u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z905,(R Z5087 u78 78),Z905,Z905⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5956,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2521 113),Z7504,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1042,(R Z5234 u87 87),Z1042,Z1042⟩,⟨Z1947,(R (R Z6368 u30 30) u94 94),Z1947,Z1947⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z375 u16 16),(R Z4572 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1172,(R Z5451 u124 124),Z1172,Z1172⟩,⟨Z2198,(R Z6812 u104 104),Z2198,Z2198⟩,Z3105⟩,⟨⟨(R Z587 u16 16),(R Z4891 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1388 92),(R Z5664 u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2317 109),(R (R Z7141 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,(R (R Z5117 u78 78) u96 96),Z941,Z941⟩,⟨Z1774,(R Z6038 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3879,Z276,Z276⟩,⟨(R Z1094 u87 87),(R (R Z5274 u96 96) u124 124),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1989,(R (R Z6570 u30 30) u94 94),Z1989,Z1989⟩,(R u120 Z2819 120)⟩,⟨⟨(R Z402 u104 104),(R Z4733 u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u120 Z1240 120),(R Z5510 u87 87),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u43 Z2221 43),Z6860,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3255⟩,⟨⟨(R u45 Z628 45),(R Z4934 u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R Z5714 u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7294 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z753,(R Z5015 u96 96),Z753,Z753⟩,⟨Z1575,(R Z5769 u96 96),Z1575,Z1575⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R (R Z7366 u16 16) u30 30) u94 94),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z178,Z3718,Z178,Z178⟩,⟨Z996,(R Z5158 u78 78),Z996,Z996⟩,⟨Z1850,(R (R Z6200 u30 30) u94 94),Z1850,Z1850⟩,⟨Z2626,(R (R Z7772 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z321,(R Z4216 u96 96),Z321,Z321⟩,⟨Z1134,(R Z5349 u124 124),Z1134,Z1134⟩,⟨(R Z2047 u104 104),Z6713,(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u113 Z2937 113)⟩,⟨⟨Z483,Z4798,Z483,Z483⟩,⟨Z1301,(R Z5559 u87 87),Z1301,Z1301⟩,⟨(R u43 Z2244 43),(R (R Z7001 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z828 u96 96),(R Z5065 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1591,Z5818,Z1591,Z1591⟩,⟨(R u113 Z2507 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,(R Z5198 u96 96),Z1025,Z1025⟩,⟨Z1887,(R Z6284 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2708 113),(R Z7821 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,(R Z4474 u96 96),Z353,Z353⟩,⟨Z1156,Z5398,Z1156,Z1156⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6779,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u43 Z531 43),(R Z4856 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1347 92),(R (R Z5614 u96 96) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2297 45),(R (R Z7086 u30 30) u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,(R (R Z5102 u78 78) u87 87),Z920,Z920⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5972,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R (R (R Z7533 u30 30) u94 94) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z249,Z3858,Z249,Z249⟩,⟨Z1063,Z5247,Z1063,Z1063⟩,⟨Z1956,(R (R Z6414 u30 30) u94 94),Z1956,Z1956⟩,(R u120 Z2776 120)⟩,⟨⟨Z380,(R Z4612 u124 124),Z380,Z380⟩,⟨Z1204,(R Z5465 u96 96),Z1204,Z1204⟩,⟨Z2204,Z6824,Z2204,Z2204⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4905 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1394 92),(R (R Z5669 u96 96) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2322 109),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3436⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z958,(R Z5130 u78 78),Z958,Z958⟩,⟨Z1781,(R Z6078 u104 104),Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z7613,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,(R Z3979 u78 78),Z289,Z289⟩,⟨Z1099,(R Z5295 u124 124),Z1099,Z1099⟩,⟨(R Z1993 u104 104),(R (R (R Z6577 u30 30) u94 94) u104 104),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u1 Z408 1),(R Z4752 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R (R Z5522 u87 87) u96 96),Z1254,Z1254⟩,⟨(R u107 Z2226 107),Z6889,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u109 Z660 109),(R Z4956 u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1487 u30 30),(R Z5735 u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7308 u16 16),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z772,(R Z5026 u124 124),Z772,Z772⟩,⟨Z1579,(R (R Z5776 u96 96) u124 124),Z1579,Z1579⟩,⟨(R (R Z2486 u104 104) u128 128),(R Z7379 u16 16),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩⟩,⟨⟨Z183,Z3735,Z183,Z183⟩,⟨Z1005,(R Z5165 u78 78),Z1005,Z1005⟩,⟨Z1859,(R Z6240 u16 16),Z1859,Z1859⟩,⟨(R Z2650 u56 56),(R (R Z7777 u30 30) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z330,(R Z4276 u96 96),Z330,Z330⟩,⟨(R Z1143 u94 94),Z5372,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2053,(R Z6725 u104 104),Z2053,Z2053⟩,(R u62 Z2957 62)⟩,⟨⟨Z500,Z4806,Z500,Z500⟩,⟨Z1306,(R (R Z5574 u87 87) u124 124),Z1306,Z1306⟩,⟨(R u43 Z2248 43),(R (R Z7005 u30 30) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1614,(R Z5836 u124 124),Z1614,Z1614⟩,⟨(R u113 Z2511 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1029 92),(R Z5212 u96 96),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u45 Z1892 45),(R (R Z6316 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z359,(R Z4556 u96 96),Z359,Z359⟩,⟨Z1160,(R Z5409 u124 124),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6793,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z548 107),(R Z4862 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1358 u94 94),(R Z5635 u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2308 45),Z7110,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z926,(R (R Z5106 u78 78) u87 87),Z926,Z926⟩,⟨Z1754,(R (R Z5994 u30 30) u94 94),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z7537 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,⟨Z1068,(R Z5258 u96 96),Z1068,Z1068⟩,⟨Z1965,Z6432,Z1965,Z1965⟩,Z2807⟩,⟨⟨Z385,(R Z4684 u124 124),Z385,Z385⟩,⟨Z1213,(R (R Z5470 u96 96) u124 124),Z1213,Z1213⟩,⟨(R u43 Z2211 43),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u92 Z603 92),(R Z4912 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1404,(R Z5695 u124 124),Z1404,Z1404⟩,⟨(R u109 Z2326 109),(R (R Z7229 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3452⟩⟩,⟨⟨⟨Z158,Z3686,Z158,Z158⟩,⟨Z971,(R Z5141 u78 78),Z971,Z971⟩,⟨(R u43 Z1793 43),Z6110,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2576 49),(R (R Z7655 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,(R Z4081 u96 96),Z296,Z296⟩,⟨Z1107,(R Z5311 u124 124),Z1107,Z1107⟩,⟨Z2006,(R (R Z6584 u30 30) u94 94),Z2006,Z2006⟩,(R u120 Z2879 120)⟩,⟨⟨Z455,(R Z4759 u78 78),Z455,Z455⟩,⟨Z1275,(R (R Z5539 u87 87) u124 124),Z1275,Z1275⟩,⟨(R u107 Z2230 107),(R Z6911 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4969 u87 87) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1503,(R Z5753 u96 96),Z1503,Z1503⟩,⟨Z2382,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2382,Z2382⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z724,(R Z4999 u124 124),Z724,Z724⟩,⟨(R Z1515 u94 94),(R Z5760 u96 96),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z164,Z3707,Z164,Z164⟩,⟨Z986,(R (R Z5149 u78 78) u96 96),Z986,Z986⟩,⟨(R u107 Z1828 107),(R (R Z6136 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z306,(R (R Z4134 u78 78) u87 87),Z306,Z306⟩,⟨Z1122,(R Z5329 u87 87),Z1122,Z1122⟩,⟨Z2022,(R (R Z6594 u30 30) u94 94),Z2022,Z2022⟩,(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩,⟨⟨Z470,(R Z4781 u124 124),Z470,Z470⟩,⟨Z1284,(R (R Z5545 u87 87) u96 96),Z1284,Z1284⟩,⟨(R u107 Z2237 107),(R Z6925 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,(R Z5048 u124 124),Z808,Z808⟩,⟨Z1584,Z5791,Z1584,Z1584⟩,⟨(R u49 Z2495 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨Z1018,(R Z5177 u78 78),Z1018,Z1018⟩,⟨Z1877,(R (R (R Z6257 u16 16) u30 30) u94 94),Z1877,Z1877⟩,⟨(R u120 Z2667 120),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z344,(R (R Z4384 u87 87) u96 96),Z344,Z344⟩,⟨Z1149,(R Z5377 u96 96),Z1149,Z1149⟩,⟨Z2062,(R (R Z6755 u30 30) u94 94),Z2062,Z2062⟩,Z2970⟩,⟨⟨(R Z510 u78 78),(R Z4821 u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1327,(R Z5598 u96 96),Z1327,Z1327⟩,⟨(R u107 Z2269 107),(R Z7025 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5082 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z5861 u124 124),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2517 113),(R Z7474 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3818,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1034,(R (R Z5225 u87 87) u96 96),Z1034,Z1034⟩,⟨(R u109 Z1931 109),Z6352,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2734⟩,⟨⟨Z369,(R Z4567 u96 96),Z369,Z369⟩,⟨Z1166,(R Z5433 u96 96),Z1166,Z1166⟩,⟨Z2178,Z6806,Z2178,Z2178⟩,(R Z3047 u124 124)⟩,⟨⟨(R u107 Z558 107),Z4876,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1383 u28 28),(R Z5660 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2314 109),(R (R Z7138 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,(R (R (R Z5112 u78 78) u87 87) u124 124),Z933,Z933⟩,⟨Z1771,Z6024,Z1771,Z1771⟩,⟨(R u113 Z2550 113),(R (R Z7597 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨(R Z1090 u87 87),(R Z5270 u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1986,Z6464,Z1986,Z1986⟩,(R u120 Z2815 120)⟩,⟨⟨Z396,Z4708,Z396,Z396⟩,⟨(R Z1226 u56 56),(R Z5496 u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u43 Z2217 43),Z6856,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u92 Z611 92),(R Z4920 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1453 92),(R Z5710 u96 96),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7272 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z749 u16 16),(R Z5012 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,(R (R Z5765 u96 96) u124 124),Z1572,Z1572⟩,⟨Z2435,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z172,Z3713,Z172,Z172⟩,⟨Z992,(R (R (R Z5154 u78 78) u96 96) u124 124),Z992,Z992⟩,⟨Z1841,Z6174,Z1841,Z1841⟩,⟨(R u113 Z2614 113),(R (R Z7769 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z310,(R (R Z4178 u78 78) u124 124),Z310,Z310⟩,⟨Z1128,(R (R Z5337 u87 87) u124 124),Z1128,Z1128⟩,⟨(R Z2043 u104 104),Z6682,(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u113 Z2924 113)⟩,⟨⟨Z475,Z4792,Z475,Z475⟩,⟨Z1293,(R Z5552 u87 87),Z1293,Z1293⟩,⟨(R u107 Z2241 107),(R (R Z6962 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z5061 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1588,(R Z5808 u124 124),Z1588,Z1588⟩,⟨(R u49 Z2502 49),(R (R Z7425 u30 30) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z192,Z3769,Z192,Z192⟩,⟨Z1022,(R Z5186 u78 78),Z1022,Z1022⟩,⟨(R Z1884 u104 104),(R Z6264 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z7791 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4430 u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1153,Z5392,Z1153,Z1153⟩,⟨(R Z2074 u56 56),(R (R (R Z6770 u16 16) u30 30) u94 94),(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u43 Z519 43),(R Z4839 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1336 92),(R Z5610 u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2275 107),(R Z7064 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z906,(R (R Z5092 u78 78) u96 96),Z906,Z906⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5964,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z7507,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1044,Z5236,Z1044,Z1044⟩,⟨Z1949,Z6372,Z1949,Z1949⟩,(R u120 Z2764 120)⟩,⟨⟨(R Z377 u16 16),(R (R Z4578 u96 96) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1173,(R Z5454 u96 96),Z1173,Z1173⟩,⟨Z2201,Z6815,Z2201,Z2201⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4895 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1391 92),(R Z5665 u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2319 109),(R (R Z7142 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3674,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z953,(R (R Z5124 u78 78) u124 124),Z953,Z953⟩,⟨Z1778,Z6048,Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1095,(R Z5276 u96 96),Z1095,Z1095⟩,⟨(R Z1990 u104 104),(R (R Z6572 u30 30) u94 94),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u120 Z2821 120)⟩,⟨⟨(R Z403 u104 104),(R Z4741 u96 96),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u120 Z1243 120),(R (R Z5511 u87 87) u96 96),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u43 Z2223 43),Z6864,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z634 45),(R Z4942 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R u92 Z1465 92) u96 96) u124 124),(R Z5716 u96 96),(R (R (R u92 Z1465 92) u96 96) u124 124),(R (R (R u92 Z1465 92) u96 96) u124 124)⟩,⟨(R u45 Z2336 45),(R Z7295 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z755,(R Z5016 u96 96),Z755,Z755⟩,⟨Z1576,(R (R Z5771 u96 96) u124 124),Z1576,Z1576⟩,⟨(R Z2483 u104 104),(R (R (R Z7367 u16 16) u30 30) u94 94),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z179,Z3719,Z179,Z179⟩,⟨Z999,(R Z5159 u78 78),Z999,Z999⟩,⟨Z1853,Z6216,Z1853,Z1853⟩,⟨Z2628,(R (R Z7773 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z322,(R Z4242 u124 124),Z322,Z322⟩,⟨Z1137,Z5362,Z1137,Z1137⟩,⟨Z2048,(R Z6715 u16 16),Z2048,Z2048⟩,Z2942⟩,⟨⟨Z488,(R Z4799 u87 87),Z488,Z488⟩,⟨Z1302,(R (R Z5563 u87 87) u124 124),Z1302,Z1302⟩,⟨(R u43 Z2245 43),(R (R Z7002 u30 30) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z5066 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1592,(R Z5820 u124 124),Z1592,Z1592⟩,⟨(R u113 Z2508 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1026 92),Z5203,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1888 u104 104),Z6296,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2712 113),Z7823,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z354,(R Z4504 u124 124),Z354,Z354⟩,⟨Z1157,Z5402,Z1157,Z1157⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6781,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999⟩,⟨⟨(R u43 Z532 43),(R Z4859 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1348 92),(R Z5616 u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2300 45),Z7095,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3385⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z921,(R (R Z5103 u78 78) u87 87),Z921,Z921⟩,⟨Z1731,Z5976,Z1731,Z1731⟩,⟨(R u49 Z2526 49),(R (R Z7534 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z256,Z3859,Z256,Z256⟩,⟨Z1064,(R Z5248 u96 96),Z1064,Z1064⟩,⟨Z1959,(R (R Z6416 u30 30) u94 94),Z1959,Z1959⟩,(R Z2785 u126 126)⟩,⟨⟨Z381,(R Z4640 u124 124),Z381,Z381⟩,⟨Z1206,(R Z5466 u96 96),Z1206,Z1206⟩,⟨Z2205,Z6826,Z2205,Z2205⟩,(R u109 Z3145 109)⟩,⟨⟨Z596,(R (R Z4907 u78 78) u87 87),Z596,Z596⟩,⟨(R u92 Z1395 92),(R Z5671 u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2323 109),(R (R Z7182 u16 16) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3437⟩⟩,⟨⟨⟨Z147,Z3682,Z147,Z147⟩,⟨Z959,(R (R Z5135 u78 78) u124 124),Z959,Z959⟩,⟨Z1782,Z6084,Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R (R Z7652 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,(R Z4011 u96 96),Z292,Z292⟩,⟨Z1101,Z5297,Z1101,Z1101⟩,⟨Z1994,(R (R (R Z6578 u30 30) u94 94) u104 104),Z1994,Z1994⟩,(R u120 Z2867 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z4754 u78 78) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1255,(R (R Z5529 u87 87) u124 124),Z1255,Z1255⟩,⟨(R u107 Z2227 107),(R (R Z6892 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3263⟩,⟨⟨(R u109 Z663 109),Z4957,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1488 u30 30),(R Z5740 u124 124),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2356 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z773,(R Z5033 u124 124),Z773,Z773⟩,⟨Z1580,(R Z5778 u96 96),Z1580,Z1580⟩,⟨(R u49 Z2490 49),(R (R Z7384 u16 16) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z184,Z3737,Z184,Z184⟩,⟨Z1008,(R (R Z5169 u78 78) u124 124),Z1008,Z1008⟩,⟨Z1862,(R Z6244 u16 16),Z1862,Z1862⟩,⟨(R Z2651 u56 56),(R (R Z7778 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z331,(R Z4332 u96 96),Z331,Z331⟩,⟨Z1144,(R Z5373 u96 96),Z1144,Z1144⟩,⟨Z2054,(R Z6732 u16 16),Z2054,Z2054⟩,(R u62 Z2958 62)⟩,⟨⟨Z501,(R Z4810 u124 124),Z501,Z501⟩,⟨Z1307,(R (R Z5578 u87 87) u124 124),Z1307,Z1307⟩,⟨(R u43 Z2249 43),(R (R Z7006 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5074 u78 78) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,(R Z5840 u124 124),Z1617,Z1617⟩,⟨(R u113 Z2512 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1030 92),(R Z5219 u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u109 Z1918 109),Z6318,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z360,(R Z4560 u96 96),Z360,Z360⟩,⟨Z1161,Z5411,Z1161,Z1161⟩,⟨Z2155,Z6794,Z2155,Z2155⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z551 107),(R Z4863 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,(R Z5640 u124 124),Z1360,Z1360⟩,⟨(R u45 Z2310 45),(R Z7112 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z927,(R (R Z5107 u78 78) u87 87),Z927,Z927⟩,⟨Z1755,(R (R Z5996 u30 30) u94 94),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z7544,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨Z1076,(R Z5265 u124 124),Z1076,Z1076⟩,⟨Z1967,Z6440,Z1967,Z1967⟩,(R Z2809 u56 56)⟩,⟨⟨Z387,(R Z4697 u124 124),Z387,Z387⟩,⟨Z1218,(R Z5472 u96 96),Z1218,Z1218⟩,⟨(R u43 Z2212 43),(R (R Z6851 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u92 Z605 92),(R Z4913 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1412,(R Z5699 u124 124),Z1412,Z1412⟩,⟨(R u109 Z2327 109),(R (R Z7239 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3454⟩⟩,⟨⟨⟨Z159,Z3688,Z159,Z159⟩,⟨Z982,(R Z5142 u78 78),Z982,Z982⟩,⟨(R u107 Z1815 107),Z6116,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R Z7656 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4082 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1108,(R Z5317 u96 96),Z1108,Z1108⟩,⟨Z2017,(R (R Z6586 u30 30) u94 94),Z2017,Z2017⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩,⟨⟨Z459,(R Z4761 u78 78),Z459,Z459⟩,⟨Z1278,(R Z5541 u87 87),Z1278,Z1278⟩,⟨(R u107 Z2232 107),(R Z6918 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4976 u87 87) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1506,(R Z5754 u96 96),Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7328 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),(R Z5002 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1516 u94 94),(R Z5761 u96 96),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7341 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z165,Z3708,Z165,Z165⟩,⟨(R Z988 u87 87),(R (R Z5150 u78 78) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1833,Z6140,Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z307,(R Z4138 u78 78),Z307,Z307⟩,⟨Z1124,(R (R Z5330 u87 87) u96 96),Z1124,Z1124⟩,⟨Z2035,(R (R Z6596 u30 30) u94 94),Z2035,Z2035⟩,(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩,⟨⟨Z471,(R Z4785 u87 87),Z471,Z471⟩,⟨Z1286,(R (R Z5546 u87 87) u96 96),Z1286,Z1286⟩,⟨(R u107 Z2238 107),(R (R Z6926 u16 16) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z810,(R Z5055 u124 124),Z810,Z810⟩,⟨Z1585,(R Z5793 u124 124),Z1585,Z1585⟩,⟨(R u49 Z2496 49),(R Z7405 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z189,Z3758,Z189,Z189⟩,⟨Z1019,(R (R Z5180 u78 78) u124 124),Z1019,Z1019⟩,⟨Z1878,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1878,Z1878⟩,⟨(R u120 Z2673 120),(R (R (R Z7785 u30 30) u94 94) u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4404 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1150,(R (R Z5379 u96 96) u124 124),Z1150,Z1150⟩,⟨Z2064,(R Z6764 u16 16),Z2064,Z2064⟩,Z2982⟩,⟨⟨(R Z511 u78 78),(R (R Z4823 u87 87) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5605 u124 124),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2270 107),(R Z7056 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R Z5083 u78 78),Z883,Z883⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5867 u124 124),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2518 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1035 92),(R Z5226 u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1939,Z6356,Z1939,Z1939⟩,(R u62 Z2754 62)⟩,⟨⟨Z372,(R Z4568 u96 96),Z372,Z372⟩,⟨Z1167,(R Z5440 u124 124),Z1167,Z1167⟩,⟨Z2179,(R (R Z6809 u30 30) u94 94),Z2179,Z2179⟩,(R u64 Z3063 64)⟩,⟨⟨Z565,(R Z4880 u124 124),Z565,Z565⟩,⟨(R Z1385 u28 28),Z5662,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2315 109),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R (R Z5114 u78 78) u87 87),Z934,Z934⟩,⟨Z1772,Z6032,Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R (R Z7598 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨(R Z1091 u87 87),(R Z5271 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1987,(R (R Z6498 u30 30) u94 94),Z1987,Z1987⟩,(R u120 Z2816 120)⟩,⟨⟨Z400,(R Z4726 u124 124),Z400,Z400⟩,⟨(R Z1227 u56 56),(R Z5500 u124 124),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u43 Z2218 43),(R Z6857 u104 104),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3237⟩,⟨⟨Z613,(R Z4927 u96 96),Z613,Z613⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),(R Z5711 u96 96),(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,⟨(R u45 Z2333 45),(R Z7281 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z750,(R Z5013 u96 96),Z750,Z750⟩,⟨Z1573,(R Z5767 u96 96),Z1573,Z1573⟩,⟨(R Z2457 u16 16),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z173,Z3715,Z173,Z173⟩,⟨Z993,(R (R Z5156 u78 78) u96 96),Z993,Z993⟩,⟨Z1847,Z6184,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R (R (R Z7770 u30 30) u94 94) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z318,(R (R Z4180 u78 78) u124 124),Z318,Z318⟩,⟨Z1131,(R Z5339 u87 87),Z1131,Z1131⟩,⟨(R Z2044 u104 104),Z6684,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z478,Z4794,Z478,Z478⟩,⟨Z1296,(R (R Z5556 u87 87) u124 124),Z1296,Z1296⟩,⟨Z2242,(R (R Z6973 u30 30) u94 94),Z2242,Z2242⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z5062 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1589,Z5810,Z1589,Z1589⟩,⟨(R u49 Z2505 49),Z7426,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z193,Z3773,Z193,Z193⟩,⟨(R u92 Z1023 92),(R (R Z5191 u78 78) u124 124),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1885 u104 104),(R (R Z6269 u16 16) u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u49 Z2688 49),(R (R Z7792 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4457 u124 124),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1154,(R Z5394 u124 124),Z1154,Z1154⟩,⟨(R Z2075 u56 56),(R (R Z6773 u16 16) u104 104),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u43 Z521 43),(R Z4846 u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1341,(R Z5611 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2277 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z907,(R Z5094 u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5968 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z7531 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3848,Z244,Z244⟩,⟨Z1056,(R Z5237 u96 96),Z1056,Z1056⟩,⟨Z1950,(R Z6380 u104 104),Z1950,Z1950⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z378 u16 16),(R (R Z4580 u96 96) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1201,(R Z5461 u124 124),Z1201,Z1201⟩,⟨Z2202,(R (R Z6820 u30 30) u94 94),Z2202,Z2202⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R Z589 u28 28),(R Z4902 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1392 92),(R Z5666 u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2320 109),(R (R Z7143 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z954,(R Z5127 u78 78),Z954,Z954⟩,⟨Z1779,(R (R Z6066 u30 30) u94 94),Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R (R Z7602 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3884,Z283,Z283⟩,⟨Z1096,Z5284,Z1096,Z1096⟩,⟨(R Z1991 u104 104),(R (R Z6574 u30 30) u94 94),(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2827⟩,⟨⟨(R Z404 u104 104),(R Z4748 u124 124),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u120 Z1246 120),(R (R Z5518 u87 87) u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u43 Z2224 43),(R Z6869 u104 104),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u109 Z657 109),Z4944,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,(R Z5722 u124 124),Z1466,Z1466⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R Z5018 u96 96) u124 124),Z758,Z758⟩,⟨Z1577,(R Z5773 u96 96),Z1577,Z1577⟩,⟨(R Z2484 u128 128),(R (R (R Z7368 u16 16) u30 30) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z180,Z3724,Z180,Z180⟩,⟨Z1001,(R (R Z5162 u78 78) u124 124),Z1001,Z1001⟩,⟨Z1856,Z6220,Z1856,Z1856⟩,⟨Z2648,(R (R Z7774 u30 30) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z323,(R Z4244 u124 124),Z323,Z323⟩,⟨Z1140,Z5368,Z1140,Z1140⟩,⟨Z2050,Z6719,Z2050,Z2050⟩,Z2946⟩,⟨⟨Z489,Z4802,Z489,Z489⟩,⟨Z1304,(R (R Z5569 u87 87) u124 124),Z1304,Z1304⟩,⟨(R u43 Z2246 43),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5067 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1610,(R Z5825 u124 124),Z1610,Z1610⟩,⟨(R u113 Z2509 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1027,(R Z5205 u124 124),Z1027,Z1027⟩,⟨(R Z1889 u104 104),Z6304,(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R u113 Z2714 113)⟩,⟨⟨Z356,(R Z4516 u96 96),Z356,Z356⟩,⟨Z1158,(R Z5405 u124 124),Z1158,Z1158⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6784 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z542 107),(R Z4860 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1349 92),(R Z5622 u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2301 45),(R (R Z7098 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z922,(R (R Z5104 u78 78) u87 87),Z922,Z922⟩,⟨Z1742,Z5980,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R (R Z7535 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z258,Z3860,Z258,Z258⟩,⟨Z1065,(R Z5255 u124 124),Z1065,Z1065⟩,⟨Z1962,Z6424,Z1962,Z1962⟩,Z2787⟩,⟨⟨Z382,(R Z4664 u124 124),Z382,Z382⟩,⟨Z1207,(R Z5467 u96 96),Z1207,Z1207⟩,⟨Z2206,(R (R Z6848 u30 30) u94 94),Z2206,Z2206⟩,(R u109 Z3147 109)⟩,⟨⟨(R u92 Z597 92),(R Z4910 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1397,(R Z5684 u124 124),Z1397,Z1397⟩,⟨(R u109 Z2324 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3439⟩⟩,⟨⟨⟨Z148,Z3683,Z148,Z148⟩,⟨Z960,(R Z5137 u78 78),Z960,Z960⟩,⟨Z1784,Z6092,Z1784,Z1784⟩,⟨Z2574,(R (R Z7653 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R Z294 u78 78),(R Z4012 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1102,(R Z5300 u124 124),Z1102,Z1102⟩,⟨(R Z1995 u104 104),(R (R (R Z6580 u30 30) u94 94) u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u120 Z2870 120)⟩,⟨⟨(R u65 Z434 65),(R Z4757 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1266,(R Z5531 u87 87),Z1266,Z1266⟩,⟨(R u107 Z2228 107),(R Z6895 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u109 Z664 109),(R Z4963 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1489 u30 30),(R Z5744 u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2357 109),(R Z7316 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z774,(R Z5039 u124 124),Z774,Z774⟩,⟨Z1581,(R (R Z5780 u96 96) u124 124),Z1581,Z1581⟩,⟨(R u49 Z2491 49),(R (R Z7386 u16 16) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3738,Z185,Z185⟩,⟨(R Z1010 u28 28),(R Z5171 u78 78),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1863,(R Z6245 u16 16),Z1863,Z1863⟩,⟨(R u120 Z2660 120),(R (R Z7780 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z333,(R Z4360 u124 124),Z333,Z333⟩,⟨(R Z1145 u94 94),(R Z5374 u96 96),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2056,Z6736,Z2056,Z2056⟩,(R u62 Z2959 62)⟩,⟨⟨(R Z506 u78 78),(R Z4815 u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1315,(R Z5580 u87 87),Z1315,Z1315⟩,⟨(R u43 Z2250 43),(R (R Z7007 u30 30) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3347⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5078 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z5844 u124 124),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2513 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1031,(R Z5222 u87 87),Z1031,Z1031⟩,⟨(R u109 Z1924 109),Z6330,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2725 113)⟩,⟨⟨Z363,(R Z4564 u96 96),Z363,Z363⟩,⟨Z1162,(R Z5416 u124 124),Z1162,Z1162⟩,⟨Z2175,(R (R Z6797 u30 30) u94 94),Z2175,Z2175⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z554 107),(R (R Z4865 u96 96) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1371,(R Z5644 u124 124),Z1371,Z1371⟩,⟨(R u45 Z2311 45),Z7115,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3394⟩⟩,⟨⟨⟨Z113,Z3641,Z113,Z113⟩,⟨Z930,(R (R Z5108 u78 78) u87 87),Z930,Z930⟩,⟨Z1756,(R Z6008 u104 104),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z7552 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z265,Z3868,Z265,Z265⟩,⟨Z1077,Z5267,Z1077,Z1077⟩,⟨Z1969,Z6444,Z1969,Z1969⟩,(R Z2810 u56 56)⟩,⟨⟨Z390,(R Z4698 u124 124),Z390,Z390⟩,⟨Z1222,(R Z5478 u124 124),Z1222,Z1222⟩,⟨(R u43 Z2213 43),(R (R Z6852 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 (R u62 Z3169 62) 64)⟩,⟨⟨(R u92 Z608 92),(R Z4914 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1441 92),(R Z5706 u124 124),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2328 109),(R (R Z7257 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3455⟩⟩,⟨⟨⟨Z160,Z3690,Z160,Z160⟩,⟨(R Z983 u87 87),(R (R Z5145 u78 78) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1818 107),Z6120,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2587 49),(R (R Z7657 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4083 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1111,(R Z5324 u124 124),Z1111,Z1111⟩,⟨Z2018,(R (R Z6588 u30 30) u94 94),Z2018,Z2018⟩,(R (R u120 Z2888 120) u128 128)⟩,⟨⟨Z460,(R (R Z4765 u78 78) u124 124),Z460,Z460⟩,⟨Z1279,(R (R Z5542 u87 87) u96 96),Z1279,Z1279⟩,⟨(R u107 Z2233 107),(R Z6919 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 Z3271 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4981 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1507,(R Z5755 u96 96),Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7329 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),Z5006,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1517 u94 94),(R Z5762 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z166,Z3710,Z166,Z166⟩,⟨Z989,(R (R Z5151 u78 78) u96 96),Z989,Z989⟩,⟨Z1837,(R Z6148 u104 104),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R (R Z7702 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,(R (R Z4152 u78 78) u96 96),Z308,Z308⟩,⟨Z1125,(R Z5333 u87 87),Z1125,Z1125⟩,⟨Z2038,Z6640,Z2038,Z2038⟩,(R u49 Z2902 49)⟩,⟨⟨Z472,(R Z4789 u96 96),Z472,Z472⟩,⟨Z1287,(R (R (R Z5548 u87 87) u96 96) u124 124),Z1287,Z1287⟩,⟨(R u107 Z2239 107),(R (R Z6937 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z812,(R Z5057 u78 78),Z812,Z812⟩,⟨Z1586,Z5797,Z1586,Z1586⟩,⟨(R u49 Z2499 49),Z7406,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z190,Z3759,Z190,Z190⟩,⟨(R u92 Z1020 92),(R Z5182 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1879,(R (R (R Z6259 u16 16) u30 30) u94 94),Z1879,Z1879⟩,⟨(R Z2678 u124 124),(R (R Z7787 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z348,(R (R Z4412 u87 87) u124 124),Z348,Z348⟩,⟨Z1151,(R Z5381 u96 96),Z1151,Z1151⟩,⟨Z2067,(R Z6765 u16 16),Z2067,Z2067⟩,Z2992⟩,⟨⟨Z512,(R Z4828 u96 96),Z512,Z512⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5608 u96 96),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2272 107),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z904,(R (R Z5085 u78 78) u124 124),Z904,Z904⟩,⟨(R u64 Z1634 64),Z5953,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2519 113),(R (R Z7503 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1038,(R (R Z5232 u87 87) u124 124),Z1038,Z1038⟩,⟨Z1943,(R (R Z6366 u30 30) u94 94),Z1943,Z1943⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z374 u16 16),(R Z4570 u96 96),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1168,(R Z5444 u96 96),Z1168,Z1168⟩,⟨Z2180,Z6810,Z2180,Z2180⟩,(R Z3076 u28 28)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4886 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),(R Z5663 u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2316 109),(R (R Z7140 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3671,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,(R Z5116 u78 78),Z936,Z936⟩,⟨Z1773,(R Z6037 u16 16),Z1773,Z1773⟩,⟨(R u113 Z2552 113),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z273,Z3878,Z273,Z273⟩,⟨Z1093,(R Z5272 u96 96),Z1093,Z1093⟩,⟨Z1988,(R (R Z6500 u30 30) u94 94),Z1988,Z1988⟩,(R u120 Z2818 120)⟩,⟨⟨(R Z401 u104 104),(R Z4728 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1239,(R Z5507 u124 124),Z1239,Z1239⟩,⟨(R u43 Z2220 43),Z6858,(R u43 Z2220 43),(R u43 Z2220 43)⟩,Z3252⟩,⟨⟨(R u45 Z622 45),Z4931,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R Z5712 u96 96),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨(R u45 Z2334 45),(R Z7293 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z752,(R Z5014 u96 96),Z752,Z752⟩,⟨Z1574,(R Z5768 u96 96),Z1574,Z1574⟩,⟨Z2474,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2474,Z2474⟩⟩,⟨⟨Z174,Z3716,Z174,Z174⟩,⟨Z995,(R Z5157 u78 78),Z995,Z995⟩,⟨Z1849,(R (R Z6198 u30 30) u94 94),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R (R Z7771 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,(R Z4188 u78 78),Z320,Z320⟩,⟨Z1133,(R Z5342 u96 96),Z1133,Z1133⟩,⟨(R Z2046 u104 104),Z6696,(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z481,(R Z4796 u124 124),Z481,Z481⟩,⟨Z1299,(R Z5558 u87 87),Z1299,Z1299⟩,⟨(R u43 Z2243 43),(R Z6976 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z5063 u78 78) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1590,(R Z5815 u124 124),Z1590,Z1590⟩,⟨(R u113 Z2506 113),Z7429,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨(R u92 Z1024 92),(R Z5194 u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1886 u104 104),(R (R Z6272 u16 16) u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u49 Z2694 49),Z7798,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4459 u124 124),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1155,Z5396,Z1155,Z1155⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6777 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u43 Z522 43),(R Z4849 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1342,(R Z5612 u96 96),Z1342,Z1342⟩,⟨(R Z2294 u124 124),Z7083,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z908,(R (R Z5099 u78 78) u124 124),Z908,Z908⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5970,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z7532 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1057,(R Z5244 u124 124),Z1057,Z1057⟩,⟨Z1955,Z6384,Z1955,Z1955⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z379 u16 16),(R Z4588 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1203,(R Z5464 u96 96),Z1203,Z1203⟩,⟨Z2203,Z6821,Z2203,Z2203⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4904 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1393 92),(R Z5667 u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2321 109),(R Z7146 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z957,(R (R Z5128 u78 78) u96 96),Z957,Z957⟩,⟨Z1780,(R (R Z6068 u30 30) u94 94),Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3885,Z285,Z285⟩,⟨Z1098,(R Z5289 u124 124),Z1098,Z1098⟩,⟨(R Z1992 u104 104),(R (R Z6576 u30 30) u94 94),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2830⟩,⟨⟨(R Z405 u104 104),(R Z4751 u78 78),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1248 u87 87) u96 96),(R Z5521 u87 87),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u43 Z2225 43),(R Z6885 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u109 Z659 109),(R Z4949 u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R Z5729 u124 124),Z1477,Z1477⟩,⟨(R u45 Z2338 45),(R Z7307 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,(R Z5020 u96 96),Z767,Z767⟩,⟨Z1578,(R Z5774 u96 96),Z1578,Z1578⟩,⟨(R (R Z2485 u104 104) u128 128),(R (R Z7377 u16 16) u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨Z181,Z3733,Z181,Z181⟩,⟨Z1002,(R Z5164 u78 78),Z1002,Z1002⟩,⟨Z1858,(R Z6236 u16 16),Z1858,Z1858⟩,⟨(R Z2649 u56 56),(R (R (R Z7776 u30 30) u94 94) u104 104),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z328,(R Z4259 u87 87),Z328,Z328⟩,⟨(R Z1142 u94 94),(R Z5370 u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2051,(R (R Z6722 u30 30) u94 94),Z2051,Z2051⟩,(R u62 Z2952 62)⟩,⟨⟨Z499,(R Z4803 u96 96),Z499,Z499⟩,⟨Z1305,(R Z5571 u87 87),Z1305,Z1305⟩,⟨(R u43 Z2247 43),(R (R Z7004 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5070 u78 78) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,(R Z5829 u124 124),Z1611,Z1611⟩,⟨(R u113 Z2510 113),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3800,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1028,Z5207,Z1028,Z1028⟩,⟨Z1890,(R (R Z6314 u30 30) u94 94),Z1890,Z1890⟩,(R u113 Z2718 113)⟩,⟨⟨Z357,(R Z4544 u124 124),Z357,Z357⟩,⟨Z1159,Z5407,Z1159,Z1159⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z545 107),(R Z4861 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1353,(R Z5629 u124 124),Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R (R Z7109 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z923,(R (R (R Z5105 u78 78) u87 87) u96 96),Z923,Z923⟩,⟨Z1748,Z5984,Z1748,Z1748⟩,⟨(R u49 Z2528 49),(R (R Z7536 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨Z1067,Z5257,Z1067,Z1067⟩,⟨Z1964,(R Z6428 u104 104),Z1964,Z1964⟩,Z2806⟩,⟨⟨Z384,(R Z4682 u124 124),Z384,Z384⟩,⟨Z1209,(R Z5468 u96 96),Z1209,Z1209⟩,⟨(R u43 Z2210 43),(R (R Z6849 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u92 Z599 92),(R (R Z4911 u78 78) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1403,(R Z5690 u124 124),Z1403,Z1403⟩,⟨(R u109 Z2325 109),(R (R Z7218 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3451⟩⟩,⟨⟨⟨Z151,Z3684,Z151,Z151⟩,⟨Z970,(R (R Z5138 u78 78) u96 96),Z970,Z970⟩,⟨(R u43 Z1789 43),(R Z6108 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R (R (R Z7654 u30 30) u94 94) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),(R Z4040 u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1105,(R Z5304 u124 124),Z1105,Z1105⟩,⟨Z1996,(R (R Z6582 u30 30) u94 94),Z1996,Z1996⟩,(R u120 Z2873 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4758 u78 78) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1267,(R (R Z5532 u87 87) u96 96),Z1267,Z1267⟩,⟨(R u107 Z2229 107),(R (R Z6908 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z676,(R Z4968 u87 87),Z676,Z676⟩,⟨(R Z1490 u30 30),(R Z5751 u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2360 109),(R Z7317 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z775,Z5042,Z775,Z775⟩,⟨Z1582,(R Z5782 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2492 49),(R Z7388 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z186,Z3739,Z186,Z186⟩,⟨Z1016,(R Z5172 u78 78),Z1016,Z1016⟩,⟨Z1866,(R Z6246 u16 16),Z1866,Z1866⟩,⟨(R u120 Z2661 120),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z335,(R Z4379 u87 87),Z335,Z335⟩,⟨(R Z1146 u94 94),(R Z5375 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2058,(R (R Z6739 u30 30) u94 94),Z2058,Z2058⟩,Z2962⟩,⟨⟨(R Z507 u78 78),(R (R Z4816 u87 87) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1316,(R (R Z5585 u87 87) u124 124),Z1316,Z1316⟩,⟨(R u43 Z2251 43),(R Z7016 u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z5851 u124 124),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2515 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3816,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1032 92),(R Z5223 u87 87),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u109 Z1925 109),Z6332,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z365,(R Z4565 u96 96),Z365,Z365⟩,⟨Z1163,(R Z5424 u87 87),Z1163,Z1163⟩,⟨Z2176,Z6798,Z2176,Z2176⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z556 107),(R Z4867 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1381 u28 28),(R Z5651 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2312 45),(R (R Z7119 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,(R (R Z5109 u78 78) u87 87),Z931,Z931⟩,⟨Z1768,Z6012,Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R (R Z7569 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1088,(R Z5268 u96 96),Z1088,Z1088⟩,⟨Z1975,(R (R Z6458 u30 30) u94 94),Z1975,Z1975⟩,(R Z2811 u56 56)⟩,⟨⟨Z391,(R Z4699 u124 124),Z391,Z391⟩,⟨(R Z1223 u56 56),(R Z5485 u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2214 43),(R (R Z6853 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨Z609,(R Z4915 u78 78),Z609,Z609⟩,⟨(R u92 Z1442 92),(R Z5708 u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2329,(R (R Z7261 u30 30) u94 94),Z2329,Z2329⟩,Z3456⟩⟩,⟨⟨⟨Z161,Z3691,Z161,Z161⟩,⟨(R Z984 u87 87),(R Z5147 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1819 107),Z6124,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R (R Z7658 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4084 u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1114,(R Z5327 u87 87),Z1114,Z1114⟩,⟨Z2020,(R (R Z6590 u30 30) u94 94),Z2020,Z2020⟩,(R u120 (R Z2889 u104 104) 120)⟩,⟨⟨Z463,(R Z4767 u78 78),Z463,Z463⟩,⟨Z1281,(R (R Z5543 u87 87) u96 96),Z1281,Z1281⟩,⟨(R u107 Z2234 107),(R Z6920 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 Z3274 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4988 u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1513 u94 94),(R Z5756 u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30519 ok30519)

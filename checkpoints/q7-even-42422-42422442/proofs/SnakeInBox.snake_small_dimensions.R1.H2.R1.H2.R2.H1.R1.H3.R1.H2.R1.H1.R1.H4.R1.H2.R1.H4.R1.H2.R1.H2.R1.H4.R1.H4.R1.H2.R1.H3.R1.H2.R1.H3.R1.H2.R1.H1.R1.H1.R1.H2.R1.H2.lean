import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342697) (lf 57349) (lf 57349)) (node (lf 11879620745) (lf 1080958476085624876) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013061) (lf 765686706262343688) (lf 119311039013061) (lf 119311039013061)) (node (lf 68727060930637) (lf 7010609506107596963860) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268778631) (lf 100066497658934) (lf 10268778631) (lf 10268778631)) (node (lf 34637904994319) (lf 109959484866612) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750395977) (lf 8707745983091911983112) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124760752) (lf 1071960076145508412) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 114910844559503) (lf 79171280076816) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 927851482723237960) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 936842186350477324) (lf 1826967) (lf 1826967)) (node (lf 8389533793) (lf 9002812839971183280166) (lf 8389533793) (lf 8389533793))) (node (node (lf 1270031589404983306) (lf 918817895189413912) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 34638307647519) (lf 1004410478975811604) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892581) (lf 6936777490517815869454) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 8707746005082144538672) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 954857687324721196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 738678308946083848) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152620) (lf 801730904363253796) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 111062084075659) (lf 139648916504640) (lf 111062084075659) (lf 111062084075659)) (node (lf 62125695688749) (lf 954863182198341686) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 747678904554258444) (lf 132505178579145) (lf 132505178579145)) (node (lf 134706416615636) (lf 7010528450110397169700) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1220629) (lf 8855355968876922372112) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1144026463994871884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 882803388063301644) (lf 14564270233) (lf 14564270233)) (node (lf 3211529) (lf 8707655929791062081578) (lf 3211529) (lf 3211529))) (node (node (lf 88521357582479) (lf 86865713938462) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362575929) (lf 1004399484933111844) (lf 4362575929) (lf 4362575929)) (node (lf 1876069) (lf 792721505279934484) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 9002866889763781591090) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 107212987285534) (lf 10000343173) (lf 10000343173)) (node (lf 33538393350181) (lf 116553870213166) (lf 33538393350181) (lf 33538393350181)) (node (lf 990906280989769924) (lf 6936741458422261956616) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507192058063) (lf 801734202898137130) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 43433863667727) (lf 1080980471888609364) (lf 43433863667727) (lf 43433863667727)) (node (lf 30240126951443) (lf 927851479636181056) (lf 30240126951443) (lf 30240126951443)) (node (lf 1744981) (lf 97867272699916) (lf 1744981) (lf 1744981)) (node (lf 16510779576) (lf 6936777502612443775012) (lf 16510779576) (lf 16510779576))) (node (node (lf 10268893331) (lf 774702703086764056) (lf 10268893331) (lf 10268893331)) (node (lf 12819341483) (lf 1144046255204171888) (lf 12819341483) (lf 12819341483)) (node (lf 2056413) (lf 1062953972912341004) (lf 2056413) (lf 2056413)) (node (lf 3375385) (lf 9002857878166480322602) (lf 3375385) (lf 3375385))) (node (node (lf 1351843) (lf 8855355976573503766558) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 950373881993625642) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 738671709728833556) (lf 1892455) (lf 1892455)) (node (lf 3359055) (lf 8781496956978144444472) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 107213927219244) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 139646433230894) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532717199) (lf 801715507442368520) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584210993) (lf 1062946279820984368) (lf 7584210993) (lf 7584210993))) (node (node (lf 26939175854093) (lf 9371630615761105649680) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538661834773) (lf 1144027563506122816) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 882795691481792524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366077) (lf 9002857874867945439268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330573028832560988168) (lf 7527091320773662916632) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723839311917) (lf 122607358050316) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 1071944681774759950) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 7010591507102250238000) (lf 3260709) (lf 3260709))) (node (node (lf 10846928735012479320070) (lf 94566321864748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503843527) (lf 1098994319367241776) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 7010555462912068419604) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 9002893916859104002108) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 101166882275492) (lf 7822320301741961707564) (lf 101166882275492) (lf 101166882275492)) (node (lf 972888033719779464) (lf 846751500762972168) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792233005) (lf 8707709960891962720276) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 112163272884288) (lf 13490004101) (lf 13490004101)) (node (lf 25841409253391) (lf 113256140750900) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 9002947931467330224136) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679219) (lf 936856485370658884) (lf 7852679219) (lf 7852679219))) (node (node (lf 792721505079378056) (lf 900799095143661584) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 34638307680295) (lf 1080973869248675912) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 801737494051029004) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3162371) (lf 7674692302657953431590) (lf 3162371) (lf 3162371))) (node (node (lf 14832607381) (lf 954846692208443416) (lf 14832607381) (lf 14832607381)) (node (lf 12819292319) (lf 116009483894820) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 8707691943194918322190) (lf 1876131) (lf 1876131)) (node (lf 3506485) (lf 9003074054247129382960) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 1080958476891324460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162573) (lf 846764700003172360) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 882795697656070180) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9887652990688889487364) (lf 954873085252239432) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 1144014369366474806) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080978823360118984) (lf 828743699054886924) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023667) (lf 8707628904894762926116) (lf 2023667) (lf 2023667))) (node (node (lf 46732801155093) (lf 954842292282884112) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 113258019946574) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 846777889042399244) (lf 1007709) (lf 1007709)) (node (lf 3178765) (lf 8707664936990316838954) (lf 3178765) (lf 3178765))) (node (node (lf 999887088878010510) (lf 86865713987614) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 565315) (lf 122606553202724) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 936836693356052500) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 8781532982476628590642) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 918841536971112478) (lf 13221666949) (lf 13221666949)) (node (lf 59927477755949) (lf 139646432968750) (lf 59927477755949) (lf 59927477755949)) (node (lf 1062970472298815684) (lf 8781415865796572561416) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1144046262788374758) (lf 882798996190953514) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87420906365063) (lf 13087244384) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920813158069854242) (lf 109959484866624) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 102762974726248130400632852) (lf 114359947362316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16376332472) (lf 9002812838871671652388) (lf 16376332472) (lf 16376332472))) (node (node (lf 10671546515) (lf 900803493190025240) (lf 10671546515) (lf 10671546515)) (node (lf 16845873323) (lf 1004399483054063624) (lf 16845873323) (lf 16845873323)) (node (lf 2056395) (lf 1099008059235991564) (lf 2056395) (lf 2056395)) (node (lf 3490073) (lf 8707800044979138199594) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 954849988864278558) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1071972721200316458) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577847527) (lf 6567788569145960087572) (lf 16577847527) (lf 16577847527)) (node (lf 3539279) (lf 8707800052675719594040) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 112163272884270) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 918834384642424884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 7674674271766769500168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194609) (lf 846774597218435122) (lf 7584194609) (lf 7584194609))) (node (node (lf 44533509398543) (lf 9371657637358869921808) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987412501) (lf 1144030862041055296) (lf 64324987412501) (lf 64324987412501)) (node (lf 581655) (lf 1098968476816801804) (lf 581655) (lf 581655)) (node (lf 140204578824383) (lf 9002947946860493013028) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 88520954912905) (lf 918817891968090136) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423205656265465908) (lf 122608163454988) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1827023) (lf 8707601871202370748430) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 7674692308155511570480) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120685952352403462) (lf 94564442865708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1004406083345154104) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8707655917696434176020) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 1062952873401057340) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 101166882259080) (lf 918828888426643500) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302231115) (lf 6493893499862860808200) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 8707745989688981749780) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7379382255801213173892) (lf 10939531328) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810447) (lf 131948912312372) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843385361) (lf 738668406630367244) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315699) (lf 129753110380648) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638256168252850312) (lf 1080943082922835984) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107957911) (lf 1144024264971616328) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 882802288551657484) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 9002857875967457067046) (lf 3227907) (lf 3227907))) (node (node (lf 14765490336) (lf 1080947481775046680) (lf 14765490336) (lf 14765490336)) (node (lf 139650796011678) (lf 122607358967856) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892515) (lf 7674692289463813898254) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 9002839868166017318962) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483101701) (lf 89619862355984) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 6442876974) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 6493992579054663139336) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574799) (lf 1098968479770247204) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797121270128132100) (lf 927853686511222860) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11216124826914795126800) (lf 954863183003811894) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823225868432) (lf 936830091722391564) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783987) (lf 6936768495413189017636) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268876933) (lf 1143993478645809168) (lf 10268876933) (lf 10268876933)) (node (lf 11511056563710617616408) (lf 1080980466318442580) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 679963) (lf 1062950674377408524) (lf 679963) (lf 679963)) (node (lf 3162383) (lf 828755796904312874) (lf 3162383) (lf 3162383))) (node (node (lf 10805829785) (lf 927828389891932190) (lf 10805829785) (lf 10805829785)) (node (lf 1663171) (lf 950362886608748582) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 6272631656766815633428) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 1062947375842918450) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 107212987924510) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 112158508154926) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 7010555456314998652936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983758) (lf 1071950180540858410) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 711647915559436422) (lf 131954482577520) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308953267) (lf 112156629106752) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 134151156957196) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089211) (lf 8707691955289546227748) (lf 2089211) (lf 2089211))) (node (node (lf 12282159239) (lf 1143997876691910680) (lf 12282159239) (lf 12282159239)) (node (lf 104466222563498) (lf 116008409006092) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321741) (lf 6936642382528994508814) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 6936777509209513541680) (lf 3408159) (lf 3408159))) (node (node (lf 10773348923200854310916) (lf 1144001175227203614) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 950362887279837232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 6494019607249497178132) (lf 15503777959) (lf 15503777959)) (node (lf 3473749) (lf 7674701321951836094524) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9739988966106397196292) (lf 13087244334) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062952877965025444) (lf 112155286831156) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 53331750412365) (lf 7674692286165279014920) (lf 53331750412365) (lf 53331750412365)) (node (lf 7583965233) (lf 855785095008075832) (lf 7583965233) (lf 7583965233))) (node (node (lf 44533509398537) (lf 774698309066784784) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339638464533) (lf 131949717749824) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777863) (lf 846767993437601804) (lf 1777863) (lf 1777863)) (node (lf 1148555359906676926) (lf 6789167522324991524902) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 101715631349897) (lf 1080947480969347096) (lf 101715631349897) (lf 101715631349897)) (node (lf 1548461) (lf 1004392886386851854) (lf 1548461) (lf 1548461)) (node (lf 6510288977) (lf 6494019603950962294798) (lf 6510288977) (lf 6510288977)) (node (lf 3162411) (lf 9002857881465015205936) (lf 3162411) (lf 3162411))) (node (node (lf 1035927981061849222) (lf 7527091331768779194412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259970569) (lf 1004407183125233724) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 7010564470111323176980) (lf 16846282987) (lf 16846282987)) (node (lf 3228003) (lf 9003074060844199149628) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 10994466657705893576714) (lf 927836087681400876) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15772278987) (lf 6493920521460625080328) (lf 15772278987) (lf 15772278987)) (node (lf 132507057823917) (lf 9003074038853966594068) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885804043) (lf 8322023459) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585039) (lf 139646433460276) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858316945) (lf 936826793187459084) (lf 114912858316945) (lf 114912858316945)) (node (lf 112434676543674628493180980) (lf 6494019616045590200356) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 82814444134824463330082835) (lf 900799096754339856) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015642841239) (lf 1080976068271931468) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 1071953475719790604) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 6936768498711723900970) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399830) (lf 7527046288075924013086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356228145) (lf 1004393987374891044) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 9002857862773317533710) (lf 1990851) (lf 1990851)) (node (lf 3195197) (lf 846774593460338738) (lf 3195197) (lf 3195197)))) (node (node (node (lf 4630618117) (lf 900827138058944536) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 100063880069166) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 7674593206973476683784) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834670) (lf 855775199403425830) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 43432789811215) (lf 113260637192270) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686381) (lf 1144014369366736950) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 90170691190796) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 792723701350400036) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 7379409281792660979736) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 1144030862041382996) (lf 1515703) (lf 1515703)) (node (lf 104576584825608356753915930) (lf 103361072824332) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3358995) (lf 7674692304856976687146) (lf 3358995) (lf 3358995))) (node (node (lf 303139) (lf 86869740617758) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 950360687853895722) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 6936714443421567451156) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 7231970454783723536440) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 107213926957100) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577771) (lf 1080980466318344238) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858300615) (lf 8781442887394336833544) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946225) (lf 846773497706807344) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 927828394321764486) (lf 684626312492679184) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 31339638579237) (lf 954876376337989696) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 801730896981164044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566573) (lf 7674692301558441803812) (lf 8389566573) (lf 8389566573))) (node (node (lf 10330428896601853558792) (lf 1080947480969248792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451705614506) (lf 122606552645644) (lf 137451705614506) (lf 137451705614506)) (node (lf 8389369933) (lf 792721504877281294) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 801737497674924080) (lf 3522847) (lf 3522847))) (node (node (lf 15369347237) (lf 819749693805674540) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 122607358509104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 8707628896098669903892) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473751) (lf 7674728343549600366652) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9740205143287027277828) (lf 112163272884276) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026184060971) (lf 131948912050228) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843434569) (lf 9002857859474782650376) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 882808891795603516) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520417992841) (lf 79173159075856) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325524299813) (lf 8855355999663247949896) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023635) (lf 828755793682972684) (lf 2023635) (lf 2023635)) (node (lf 8523849793) (lf 7010555472807673069606) (lf 8523849793) (lf 8523849793))) (node (node (lf 7969822186296669536392) (lf 900803494800850968) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956087) (lf 950352989795991572) (lf 69823350956087) (lf 69823350956087)) (node (lf 876647) (lf 7010555459613533536270) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 8781505959779352690736) (lf 3178801) (lf 3178801))) (node (node (lf 12416589991) (lf 918828887084367916) (lf 12416589991) (lf 12416589991)) (node (lf 99135754527527676485861384) (lf 639585914816921608) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 9002812830075578630164) (lf 15772246187) (lf 15772246187)) (node (lf 3178857) (lf 9003074071839315427408) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 12416491657) (lf 94566322012204) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 792708304429219848) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 7231970434992514236436) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13490004103) (lf 107214598307894) (lf 13490004103) (lf 13490004103)) (node (lf 61027123601455) (lf 954875276826345524) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843418185) (lf 936823496263729160) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506990543024) (lf 1098981673909780540) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 97317584773257) (lf 1080943082922737680) (lf 97317584773257) (lf 97317584773257)) (node (lf 31339772796967) (lf 954873078608461896) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 93465468026892) (lf 2023623) (lf 2023623)) (node (lf 8389533761) (lf 8707691956389057855526) (lf 8389533761) (lf 8389533761))) (node (node (lf 12684894357) (lf 927825092565123096) (lf 12684894357) (lf 12684894357)) (node (lf 69823216672815) (lf 122605479460884) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925349) (lf 801718805977251854) (lf 1925349) (lf 1925349)) (node (lf 3195187) (lf 8707800048277673082928) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 1080958476085887020) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 765699906710355976) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855504637150434525356) (lf 828752502127525924) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42332338626571) (lf 139651063988288) (lf 42332338626571) (lf 42332338626571)) (node (lf 35737416622097) (lf 100062001102902) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724066449) (lf 765693303332175884) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986896951) (lf 7231889378995314442276) (lf 7986896951) (lf 7986896951))) (node (node (lf 29138736029715) (lf 918813497142902800) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076626847213796245654) (lf 954876377143345230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777817) (lf 936846584397053964) (lf 1777817) (lf 1777817)) (node (lf 3227913) (lf 9002803834970951778346) (lf 3227913) (lf 3227913))) (node (node (lf 105014166282391) (lf 86869740470302) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362575921) (lf 950362886474530852) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 801728704534691860) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 7674728338052042227762) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 89620801388574) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 6442975278) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697860) (lf 7010528434717234380808) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203907735759) (lf 828755800662409258) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81605370651179753903570950) (lf 131952334995552) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 63225610018867) (lf 954873077803057216) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 103364830920716) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306548920) (lf 7010564478907416199204) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10671562903) (lf 774702705234247704) (lf 10671562903) (lf 10671562903)) (node (lf 16845889725) (lf 1004384089891045384) (lf 16845889725) (lf 16845889725)) (node (lf 1827019) (lf 1062957271447273484) (lf 1827019) (lf 1827019)) (node (lf 3408153) (lf 8707718980185845383210) (lf 3408153) (lf 3408153))) (node (node (lf 1368227) (lf 918821193724297246) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 116009886089258) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 8707601874500905631764) (lf 7449944167) (lf 7449944167)) (node (lf 3408207) (lf 9002857885863061717048) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 10939269166) (lf 13355835527) (lf 13355835527)) (node (lf 130304812916909) (lf 131949717749806) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532684431) (lf 8707664918298619166728) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194665) (lf 1071953479075741744) (lf 7584194665) (lf 7584194665))) (node (node (lf 44531361898509) (lf 711647910256951312) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299827) (lf 116554675683392) (lf 64325524299827) (lf 64325524299827)) (node (lf 729159) (lf 936838887815544844) (lf 729159) (lf 729159)) (node (lf 2089087) (lf 8707718976887310499876) (lf 2089087) (lf 2089087))) (node (node (lf 10330573028832560971784) (lf 819738701508034584) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 68723570810925) (lf 116010422517772) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 6272631653468280750094) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 8707691961886615994416) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912193109418018) (lf 1144008871808188460) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893165191) (lf 950367285460631602) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 7231916391796985692180) (lf 7449976939) (lf 7449976939)) (node (lf 3440993) (lf 936852083566051388) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 900814489917128748) (lf 96768164659336) (lf 96768164659336)) (node (lf 972891882211819656) (lf 936823494652559368) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 110016824881924623630630956) (lf 9002857866071852417044) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10268844169) (lf 113260637044800) (lf 10268844169) (lf 10268844169)) (node (lf 61026049810471) (lf 113258019799092) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418129) (lf 9003074032256896827400) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577896691) (lf 1062957274937262148) (lf 16577896691) (lf 16577896691))) (node (node (lf 936836693155233928) (lf 927820693310537744) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 109959485063240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 828759092217905164) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 846767996390572070) (lf 3187075) (lf 3187075))) (node (node (lf 12617777300) (lf 1080947480969609240) (lf 12617777300) (lf 12617777300)) (node (lf 17114325175) (lf 122606553661476) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 8781478919489890746382) (lf 1925351) (lf 1925351)) (node (lf 3522869) (lf 6936804531906789441586) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1144008871808827436) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 936836692550746120) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 936838893184614436) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 109964249792584) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62126769446957) (lf 900819989354315830) (lf 62126769446957) (lf 62126769446957)) (node (lf 941365585509941392) (lf 846758097832804364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089207) (lf 9002776810074652622884) (lf 2089207) (lf 2089207))) (node (node (lf 10182981059645083369476) (lf 954842294161932304) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772813337) (lf 1144027563506270286) (lf 31339772813337) (lf 31339772813337)) (node (lf 761883) (lf 855785088431357964) (lf 761883) (lf 761883)) (node (lf 3195149) (lf 6936804527508742930474) (lf 3195149) (lf 3195149))) (node (node (lf 999903581619609750) (lf 86867861471262) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 581699) (lf 1062965521542905892) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1062937482922655764) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 936846586007912498) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 89620801650718) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 109957605818414) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 6567833598545164107784) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796814) (lf 936842191719497770) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113809185431687) (lf 139648916504672) (lf 113809185431687) (lf 113809185431687)) (node (lf 92487031301390908245950482) (lf 1144024264971190336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 10738270220) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615731) (lf 6936804524210208047140) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 83569326538776) (lf 12282159251) (lf 12282159251)) (node (lf 12819259563) (lf 1004400582565707784) (lf 12819259563) (lf 12819259563)) (node (lf 1126021967398977738) (lf 6051198666989325418510) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3522841) (lf 1062942977796407338) (lf 3522841) (lf 3522841))) (node (node (lf 55528894341157) (lf 954849990743326750) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 1098994318964588586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 6936723450620822208532) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 1062950674377801784) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13745036271623) (lf 10939531310) (lf 13745036271623) (lf 13745036271623)) (node (lf 1062946280693907620) (lf 100062001020980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092016033906830) (lf 8707691939896383438856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584161873) (lf 936846589766008882) (lf 7584161873) (lf 7584161873))) (node (node (lf 26939175837705) (lf 774698305040252944) (lf 26939175837705) (lf 26939175837705)) (node (lf 33538930286629) (lf 131948912312384) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038938879508502) (lf 765703198936973324) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140204310388927) (lf 1062939679261524004) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 101715631349909) (lf 927825091357048856) (lf 101715631349909) (lf 101715631349909)) (node (lf 1423205656265465900) (lf 129756532932620) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 2089183) (lf 6494001589552452780046) (lf 2089183) (lf 2089183)) (node (lf 3227943) (lf 846773493948710960) (lf 3227943) (lf 3227943))) (node (node (lf 15503646887) (lf 1080958476085526572) (lf 15503646887) (lf 15503646887)) (node (lf 40136939708425) (lf 950363987328352312) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 9002803822876323872788) (lf 16846266603) (lf 16846266603)) (node (lf 3539297) (lf 1071960072790016060) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8855355984270085161004) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 6936615357632695353352) (lf 13893214411) (lf 13893214411)) (node (lf 132507057873069) (lf 936830093333495828) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 13087014976) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 8322285620) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192721) (lf 792711602964119564) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 6567788577942053109796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936845490254913672) (lf 79173159223312) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 135802102669491) (lf 927853681746493516) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 936845484885409804) (lf 6510288969) (lf 6510288969)) (node (lf 3252619) (lf 9003074048749571244070) (lf 3252619) (lf 3252619))) (node (node (lf 14765490324) (lf 1143997876692549656) (lf 14765490324) (lf 14765490324)) (node (lf 35738356260921) (lf 122607493185586) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990891) (lf 846754802251038734) (lf 1990891) (lf 1990891)) (node (lf 3178809) (lf 7010609522600271380530) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 107212048400400) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 131948911951918) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 6936714436824497684488) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 765703206855852070) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9887797121270329483268) (lf 112163273048140) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124835161333678096) (lf 954863184882860086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 696403) (lf 81370839941132) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 7010555471708161441828) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295441557) (lf 1080943083728535568) (lf 14295441557) (lf 14295441557)) (node (lf 1405158271937331252) (lf 116556554829908) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1007691) (lf 855787287454646284) (lf 1007691) (lf 1007691)) (node (lf 3375377) (lf 8707691958588081111082) (lf 3375377) (lf 3375377))) (node (node (lf 10805829777) (lf 954849988058808350) (lf 10805829777) (lf 10805829777)) (node (lf 1613893) (lf 950356289807319082) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 6493992585651732906004) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 8781713126461723738162) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 94562295316515) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 113256140750894) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465358) (lf 7231916385199915925512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1098971778305130538) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 1144046259834699888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308920467) (lf 1080976068271767616) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 747687700647411724) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056435) (lf 9002839860469435924516) (lf 2056435) (lf 2056435))) (node (node (lf 6715326495144419672198) (lf 83567179104280) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 137451705696434) (lf 122605478772748) (lf 137451705696434) (lf 137451705696434)) (node (lf 8389402717) (lf 8707529813608332689422) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 7010564485504485965872) (lf 3440927) (lf 3440927))) (node (node (lf 10773348927598900822020) (lf 1080950780309930014) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1004406082808283184) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 6936741465019331723284) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539285) (lf 855787290273235004) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740205138888510980100) (lf 139651063988270) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941189349415) (lf 113254932676660) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 846751503716155400) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107217) (lf 936849888300892216) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389073414974177288) (lf 9371720687753653223440) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864357) (lf 1144046255204073536) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023641) (lf 1062940778772611084) (lf 2023641) (lf 2023641)) (node (lf 1148553160883421374) (lf 6936741474914936373286) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119309428072601) (lf 83571205734424) (lf 119309428072601) (lf 119309428072601)) (node (lf 1564735) (lf 950352989393338382) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 6936741461720796839950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 7231979457584931782704) (lf 3195179) (lf 3195179))) (node (node (lf 11879637157) (lf 819749696624312364) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874249) (lf 1062972120223285308) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 7674647256766074994708) (lf 16040943819) (lf 16040943819)) (node (lf 3260771) (lf 9003074061943710777406) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335431) (lf 3277175) (lf 1335431) (lf 1335431)) (node (lf 10994736874783114616866) (lf 927836089560449068) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 13893197963) (lf 6789068426640514777096) (lf 13893197963) (lf 13893197963)) (node (lf 132507057627309) (lf 747687708834709540) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 10939760704) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 900819985864589366) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 1062927584632881164) (lf 132505178595529) (lf 132505178595529)) (node (lf 13724936101521842143284) (lf 6567806592340562624548) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10134659219) (lf 8855337954478412857360) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 112158508318796) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777877) (lf 1098975073886666764) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 7010555475006696325162) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 774706003769131038) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592313) (lf 950352990869733412) (lf 4362592313) (lf 4362592313)) (node (lf 1990819) (lf 1062927584633618446) (lf 1990819) (lf 1990819)) (node (lf 3244349) (lf 8707709977384637136946) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2483200005) (lf 89620398997528) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898317) (lf 109955995140142) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960662733) (lf 6494019600652427411464) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203907735787) (lf 1062940782262845478) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43433863553039) (lf 113262784675918) (lf 43433863553039) (lf 43433863553039)) (node (lf 132503030833297) (lf 1080963974449463350) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728707) (lf 91270202834956) (lf 1728707) (lf 1728707)) (node (lf 16577896633) (lf 8707655926492527198244) (lf 16577896633) (lf 16577896633))) (node (node (lf 2080579607) (lf 7526983234382605828120) (lf 2080579607) (lf 2080579607)) (node (lf 12416639129) (lf 131949717749856) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 1062952873400696844) (lf 1827037) (lf 1827037)) (node (lf 3195157) (lf 846770195413827626) (lf 3195157) (lf 3195157))) (node (node (lf 319523) (lf 1144001175226941470) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 950362886877184042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 7010501419716539875348) (lf 16443547845) (lf 16443547845)) (node (lf 3375437) (lf 7674692312553558081592) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208302727) (lf 918828887084204067) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 116556554731566) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967755) (lf 9002803816279254106120) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211049) (lf 855780696961564720) (lf 7584211049) (lf 7584211049))) (node (node (lf 927828394254614662) (lf 684626314640162832) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638579221) (lf 113256140750912) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 828752495148040204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566525) (lf 846766896878944292) (lf 8389566525) (lf 8389566525))) (node (node (lf 10330573011789929414664) (lf 83571205636120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548349) (lf 116009885581324) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 801728704132038670) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 8707664940288851722288) (lf 3178789) (lf 3178789))) (node (node (lf 15369281669) (lf 94562295332908) (lf 15369281669) (lf 15369281669)) (node (lf 13893181639) (lf 1062965522348212272) (lf 13893181639) (lf 13893181639)) (node (lf 1621353597059760200) (lf 6567833605142233874452) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359067) (lf 882808888037507132) (lf 3359067) (lf 3359067)))) (node (node (node (lf 84122371432583) (lf 10939531316) (lf 84122371432583) (lf 84122371432583)) (node (lf 34637904994343) (lf 8322023476) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523123217) (lf 7674701293364533772296) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507124990160) (lf 936852087324147772) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 114908697059465) (lf 1143993478645399568) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299797) (lf 918844283468480584) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728663) (lf 846770192460890124) (lf 1728663) (lf 1728663)) (node (lf 8523751521) (lf 8707655927592038826022) (lf 8523751521) (lf 8523751521))) (node (node (lf 7969822190145161576584) (lf 900803496679899160) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356146207) (lf 950356288330924052) (lf 35738356146207) (lf 35738356146207)) (node (lf 942183) (lf 7674638246268285353998) (lf 942183) (lf 942183)) (node (lf 3211569) (lf 9002866888664269963312) (lf 3211569) (lf 3211569))) (node (node (lf 11879637129) (lf 927836086473326636) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614661) (lf 666607512983797768) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 7674674278363839266836) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211625) (lf 1099008059235991656) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 12416589961) (lf 1144008871808335916) (lf 12416589961) (lf 12416589961)) (node (lf 972891882211819716) (lf 801715503818178568) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129722466349) (lf 7674692292762348781588) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731907717) (lf 100066497888310) (lf 9731907717) (lf 9731907717)) (node (lf 61026184060943) (lf 112156629106740) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388905489) (lf 8707800026287440527368) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 1062953976402378814) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817673) (lf 79173159125008) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638441930791) (lf 8855392028460266979400) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 1062942977795899404) (lf 1630359) (lf 1630359)) (node (lf 8389402689) (lf 7010609516003201613862) (lf 8389402689) (lf 8389402689))) (node (node (lf 14832378005) (lf 927825094444171288) (lf 14832378005) (lf 14832378005)) (node (lf 69823216672799) (lf 1062965520469164052) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 8707664921597154050062) (lf 1990885) (lf 1990885)) (node (lf 3227955) (lf 9002947953457562779696) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 94566322274348) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 792721504474628104) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 846766900637040676) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 42334217707533) (lf 918844288233209928) (lf 42334217707533) (lf 42334217707533)) (node (lf 62126769446959) (lf 1080963973643763766) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579089) (lf 792714901499052044) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800631) (lf 7674611236765148987428) (lf 8523800631) (lf 8523800631))) (node (node (lf 46730922074131) (lf 927820694518611984) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 954876379022393422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 97863514603532) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 7231925411090868355114) (lf 3293449) (lf 3293449))) (node (node (lf 105014166282383) (lf 1144001175226794014) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543153) (lf 1004406082002976804) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 828750302298963988) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 882803390479368242) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 107212987432990) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416805) (lf 131948912050222) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472298815690) (lf 7674611221371986198536) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773485263) (lf 846770199171924010) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 87420906365067) (lf 131954482479200) (lf 87420906365067) (lf 87420906365067)) (node (lf 63225610002451) (lf 109957605818432) (lf 63225610002451) (lf 63225610002451)) (node (lf 102762974726248130400632900) (lf 104464342564876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135256306548920) (lf 7674647265562168016932) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10268893319) (lf 774702707113295896) (lf 10268893319) (lf 10268893319)) (node (lf 12685041835) (lf 950352988990685192) (lf 12685041835) (lf 12685041835)) (node (lf 1728715) (lf 1062963868517138444) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 7674728333653995716650) (lf 3424537) (lf 3424537))) (node (node (lf 1400995) (lf 927828391100006430) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 1062965521945559082) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 9002749779680795328532) (lf 7047274535) (lf 7047274535)) (node (lf 3440975) (lf 9002866893062316474424) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 13086752814) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 139646433460270) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297862) (lf 8781451894593591590920) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722695729) (lf 1098975076840013872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175854089) (lf 711647912404434960) (lf 26939175854089) (lf 26939175854089)) (node (lf 29140480991253) (lf 1080980466318344256) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 90166933094412) (lf 729111) (lf 729111)) (node (lf 8523735103) (lf 9002866882067200196644) (lf 8523735103) (lf 8523735103))) (node (node (lf 84122774184073) (lf 819738703387082776) (lf 84122774184073) (lf 84122774184073)) (node (lf 1423172670715232300) (lf 122607492284428) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1040479) (lf 6493992582353198022670) (lf 1040479) (lf 1040479)) (node (lf 3326245) (lf 7010609521500759752752) (lf 3326245) (lf 3326245))) (node (node (lf 10847144907794593103878) (lf 94562295382060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777927) (lf 1062965522482430002) (lf 15503777927) (lf 15503777927)) (node (lf 7315742763) (lf 7674638249566820237332) (lf 7315742763) (lf 7315742763)) (node (lf 3473761) (lf 8707800054874742849596) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 101166211170440) (lf 900814491796176940) (lf 101166211170440) (lf 101166211170440)) (node (lf 972891882211803272) (lf 1062924286097981448) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 110016382146554406048989228) (lf 8707718968091217477652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490069641) (lf 113262784528448) (lf 13490069641) (lf 13490069641)) (node (lf 34637770743823) (lf 116554675683380) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192777) (lf 666610811518697484) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846332147) (lf 1062963872007028816) (lf 16846332147) (lf 16846332147))) (node (node (lf 936845489248256136) (lf 954842291477413904) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091763) (lf 1144024264971386952) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 846773490995822604) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 8707709970787567370278) (lf 3195139) (lf 3195139))) (node (node (lf 14765260948) (lf 83571205996568) (lf 14765260948) (lf 14765260948)) (node (lf 17114325151) (lf 116009886548010) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 7010609502809062080526) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 7674674294856513683506) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 89619861864464) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 4295393326) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 1062937482117349384) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929871) (lf 90170691747876) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000834017446539126980612) (lf 109962102538312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 918834387863830582) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360118928) (lf 855765297221763084) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023655) (lf 6567833613938326896676) (lf 2023655) (lf 2023655))) (node (node (lf 10268876947) (lf 1080943082923098128) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 1080977168588996686) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 882806686598234124) (lf 778267) (lf 778267)) (node (lf 3244301) (lf 7010591503803715354666) (lf 3244301) (lf 3244301))) (node (node (lf 999903581619609742) (lf 86869740519454) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1614019) (lf 1062972118612672548) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1098966279941685268) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 8707800049377184710706) (lf 3227973) (lf 3227973)))) (node (node (node (lf 882795696851320965) (lf 107212987695134) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 33538124849165) (lf 109959484866606) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028331806735) (lf 6789194527430081380360) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144046262788374734) (lf 93469226631210) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124972175) (lf 139651063988320) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920812058490978322) (lf 927853678659469376) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311307415701) (lf 129753110380556) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114816755) (lf 7010591500505180471332) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671546503) (lf 1080947480969199640) (lf 10671546503) (lf 10671546503)) (node (lf 16845889707) (lf 950373879711924232) (lf 16845889707) (lf 16845889707)) (node (lf 1810525) (lf 6493920524759159963662) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 9003074050948594499626) (lf 3244315) (lf 3244315))) (node (node (lf 10773132750418740527108) (lf 1080950779504492574) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412634141899923931268) (lf 1004400585250062384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 8707610881700160389140) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 9003074058645175894072) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13745036271621) (lf 13087014958) (lf 13745036271621) (lf 13745036271621)) (node (lf 1062952877965025450) (lf 100063880069172) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1712209) (lf 7010609499510527197192) (lf 1712209) (lf 1712209)) (node (lf 7584161841) (lf 1098976176351641650) (lf 7584161841) (lf 7584161841))) (node (node (lf 44531361882121) (lf 7527046280379342618640) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286613) (lf 8322285632) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777875) (lf 792724797103849484) (lf 1777875) (lf 1777875)) (node (lf 1148555360443678942) (lf 9003074047650059616292) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 101715094446217) (lf 954846689523925016) (lf 101715094446217) (lf 101715094446217)) (node (lf 1423205656064065580) (lf 129757338238988) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1826975) (lf 6936723447322287325198) (lf 1826975) (lf 1826975)) (node (lf 3309863) (lf 8707709976285125509168) (lf 3309863) (lf 3309863))) (node (node (lf 15503515783) (lf 94566321913900) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 1004407182856798264) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 6789203541226405904404) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 1098981670956892220) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3228021) (lf 1597573) (lf 1597573)) (node (lf 25841543503883) (lf 918828890305691692) (lf 25841543503883) (lf 25841543503883)) (node (lf 15772262603) (lf 7674485120582419595272) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 9002947938064399990804) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 131952334995520) (lf 1006739467) (lf 1006739467)) (node (lf 61027123585063) (lf 139646433230900) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858317001) (lf 801718802353078284) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 6936723459416915230756) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1143993478645547024) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 954875277631717452) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 96764002959372) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 6567833617236861780010) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 774706000413687838) (lf 1302559) (lf 1302559)) (node (lf 35738356260913) (lf 122607895838776) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925315) (lf 8707709957593427836942) (lf 1925315) (lf 1925315)) (node (lf 3211577) (lf 7231970451485188653106) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409392645) (lf 89620398735384) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898341) (lf 8321925166) (lf 33538124898341) (lf 33538124898341)) (node (lf 130305886871749) (lf 7674584199774221926408) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 792724804620124198) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1171471) (lf 112161125793868) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333661712) (lf 1080963973644025910) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 942163) (lf 1062930883167813644) (lf 942163) (lf 942163)) (node (lf 17114783975) (lf 7231916400593078714404) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408773) (lf 1143993478646038544) (lf 14295408773) (lf 14295408773)) (node (lf 1405158271937331224) (lf 1144030862041153620) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 614427) (lf 882808885621522444) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 7010609518202224869418) (lf 3457297) (lf 3457297))) (node (node (lf 10805780625) (lf 86867861569566) (lf 10805780625) (lf 10805780625)) (node (lf 46734412161093) (lf 1004399485335765034) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 6567779561946705330196) (lf 16443613413) (lf 16443613413)) (node (lf 3408201) (lf 9003074055346641010738) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 94568939257900) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292645) (lf 113258019799086) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 7674638242969750470664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946281) (lf 801737501433020464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927820697673220230) (lf 139648916504700) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1089971177395601554) (lf 112158508154944) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206549) (lf 765702099425329164) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056427) (lf 7010609514903689986084) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 900803493190074392) (lf 1253401) (lf 1253401)) (node (lf 137451705696426) (lf 14966587404) (lf 137451705696426) (lf 137451705696426)) (node (lf 6241820749) (lf 738678309348737038) (lf 6241820749) (lf 6241820749)) (node (lf 3473695) (lf 7231925414389403238448) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414894044026257412) (lf 1144001175227432990) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198343) (lf 950367285326413872) (lf 5302198343) (lf 5302198343)) (node (lf 13282160193960349040712) (lf 7231889370199221420052) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359063) (lf 8707718990081450033212) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205143286557491204) (lf 10939269172) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637904994347) (lf 116553870213172) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523155985) (lf 8707709954294892953608) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192107185) (lf 1062950677867495480) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389090457605750796) (lf 79169132544016) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 139646433460288) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777815) (lf 792726996127137804) (lf 1777815) (lf 1777815)) (node (lf 8523849841) (lf 8707628905994274553894) (lf 8523849841) (lf 8523849841))) (node (node (lf 6789122479188201341064) (lf 1143997876692058136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356211759) (lf 950362884998135822) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 6789194530728616263694) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 855780693203468336) (lf 3244331) (lf 3244331))) (node (node (lf 12416508069) (lf 819749698503360556) (lf 12416508069) (lf 12416508069)) (node (lf 99135164195684672269221896) (lf 1098994320709419076) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 801722104512135188) (lf 16040943787) (lf 16040943787)) (node (lf 3309923) (lf 8707800059272789360708) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 954857685445673004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246155) (lf 7674512142180183867400) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 765702107344224292) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 8322048064) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 918834384642506806) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858284177) (lf 87970862497804) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662549) (lf 6789167521225479897124) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 900799098633388048) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 1144026463994642508) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 828760191729549324) (lf 14564368537) (lf 14564368537)) (node (lf 3547567) (lf 7231916403891613597738) (lf 3547567) (lf 3547567))) (node (node (lf 10551960982613777367054) (lf 774706005648179230) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592305) (lf 1004396186398179364) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 738678309751390228) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 9002857882564526833714) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 89620399226904) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 112155286831150) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629957) (lf 6567806576947399835656) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090831) (lf 1071947981517602854) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 43432789794827) (lf 113260637421646) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686353) (lf 1144014369366966326) (lf 16174686353) (lf 16174686353)) (node (lf 1990867) (lf 93469226123276) (lf 1990867) (lf 1990867)) (node (lf 16443449529) (lf 9002803831672416895012) (lf 16443449529) (lf 16443449529))) (node (node (lf 3691192343) (lf 7822131139562495524888) (lf 3691192343) (lf 3691192343)) (node (lf 1515673) (lf 1144046255204073568) (lf 1515673) (lf 1515673)) (node (lf 1810643) (lf 1071960072789655564) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 8707709972986590625834) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 900806795214782494) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 950363986388828202) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 7231862348601457147924) (lf 16443547813) (lf 16443547813)) (node (lf 3391821) (lf 846777891995222072) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 918828892922937388) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 131948912312366) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 7231925392399170682888) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 882802294725836848) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 8855121781696298680336) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 1080977167783411776) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 846766893925957644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389500989) (lf 8707709969688055742500) (lf 8389500989) (lf 8389500989))) (node (node (lf 10330573028832560988180) (lf 819738699360550936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738221977645) (lf 122606955347980) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810645) (lf 846764700405825550) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 9002812845468741419056) (lf 3195173) (lf 3195173))) (node (node (lf 1026915284114751620) (lf 918828887084220460) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 1062972119417978928) (lf 15503794375) (lf 15503794375)) (node (lf 1621357445551800392) (lf 6789194534027151147028) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3318163) (lf 8707746011679214305340) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9731907719) (lf 10939760692) (lf 9731907719) (lf 9731907719)) (node (lf 26941189316623) (lf 139646432968756) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 8781505937789120135176) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990128) (lf 103364831281212) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 97317584773263) (lf 79169132593168) (lf 97317584773263) (lf 97317584773263)) (node (lf 64324987297813) (lf 7822347338732888768584) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 855777391849848844) (lf 1827015) (lf 1827015)) (node (lf 8523751489) (lf 8781442903887011250214) (lf 8523751489) (lf 8523751489))) (node (node (lf 7969822190145161560200) (lf 7822338305145354944536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823350956079) (lf 1004399483859370004) (lf 69823350956079) (lf 69823350956079)) (node (lf 942187) (lf 792711606722494478) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 7674728336952530599984) (lf 3244337) (lf 3244337))) (node (node (lf 12416508041) (lf 954857684640202796) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 87970057125896) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 8707691946493453205524) (lf 1941613) (lf 1941613)) (lf 3228009))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 828759099600830600) (lf 7527172396562072010796) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 936859236700815496) (lf 828737101985054728) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792429645) (lf 846758100785922068) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268778629) (lf 109964249595968) (lf 10268778629) (lf 10268778629)) (node (lf 34637770743847) (lf 112158508154932) (lf 34637770743847) (lf 34637770743847)) (node (lf 62128917192781) (lf 8781587002582412951560) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913395) (lf 1071961175657136190) (lf 7986913395) (lf 7986913395))) (node (node (lf 114910844690577) (lf 819734301314039824) (lf 114910844690577) (lf 114910844690577)) (node (lf 65425170178103) (lf 954873080487510088) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023575) (lf 1098971775351734284) (lf 2023575) (lf 2023575)) (node (lf 7584096321) (lf 7231970444888118886438) (lf 7584096321) (lf 7584096321))) (node (node (lf 14832607393) (lf 954846690329395224) (lf 14832607393) (lf 14832607393)) (node (lf 69823216607263) (lf 1062972117538930708) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876163) (lf 8781451897892126474254) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 1062946276331290672) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 15771984011) (lf 1144008871808598060) (lf 15771984011) (lf 15771984011)) (node (lf 44535388872717) (lf 801728703729385480) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 855774099891798052) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 42334217674757) (lf 927851487487967304) (lf 42334217674757) (lf 42334217674757)) (node (lf 62125695688721) (lf 100063880151094) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178546321) (lf 801722100888010764) (lf 132505178546321) (lf 132505178546321)) (node (lf 13798732086116386390070) (lf 765702103586127908) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 46730922074117) (lf 927820696397660176) (lf 46730922074117) (lf 46730922074117)) (node (lf 1515577) (lf 1080977167783559246) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1062947375842476044) (lf 761931) (lf 761931)) (node (lf 3326217) (lf 801734199140040746) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 819741997224329246) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 1004407181514620964) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258181) (lf 882793497827508244) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8707746006181656166450) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 900827138461597726) (lf 11074183301) (lf 11074183301)) (node (lf 33538393350157) (lf 8322023470) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062970472097464516) (lf 8707628889501600137224) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773452495) (lf 855777398426681386) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113809185431691) (lf 10939760736) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289650596080848748562) (lf 1080973869248479296) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 102762089264516544363790356) (lf 107762877497356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16510550200) (lf 8707664933691781955620) (lf 16510550200) (lf 16510550200))) (node (node (lf 12282175639) (lf 83567179055128) (lf 12282175639) (lf 12282175639)) (node (lf 16845873331) (lf 950356287525617672) (lf 16845873331) (lf 16845873331)) (node (lf 2056403) (lf 129749620686860) (lf 2056403) (lf 2056403)) (node (lf 3473689) (lf 8707746001783609655338) (lf 3473689) (lf 3473689))) (node (node (lf 1466531) (lf 927828392979054622) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 1062972119015325738) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 6494001592850987663380) (lf 7449927719) (lf 7449927719)) (node (lf 3457359) (lf 8707746009480191049784) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 109964249595950) (lf 13356032135) (lf 13356032135)) (node (lf 846773498580123812) (lf 100059853537332) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8191291231262545068174) (lf 6936804508817045258248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194641) (lf 828760198708920370) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361898505) (lf 711647914283483152) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987412517) (lf 116556554731584) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 1062939679260966924) (lf 680007) (lf 680007)) (node (lf 115457101795695841518534718) (lf 8707800041680603316260) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101715631349911) (lf 900803493190172696) (lf 101715631349911) (lf 101715631349911)) (node (lf 11658900736126696718380) (lf 116011093688332) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 778271) (lf 6936714440123032567822) (lf 778271) (lf 778271)) (node (lf 3162407) (lf 7231970450385677025328) (lf 3162407) (lf 3162407))) (node (node (lf 10847144912192639614982) (lf 918828887084269612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486430125394151096454) (lf 1062972119552196658) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 792714905257377812) (lf 7449960491) (lf 7449960491)) (node (lf 3490145) (lf 8781587031169715273788) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 101166882275464) (lf 7600977387255553949740) (lf 101166882275464) (lf 101166882275464)) (node (lf 1663051) (lf 720654014831771656) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 9002866873271107174420) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13490135177) (lf 116559171977280) (lf 13490135177) (lf 13490135177)) (node (lf 61027123585067) (lf 116556554731572) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750363153) (lf 87970459795468) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662515) (lf 1098992669026058320) (lf 16443662515) (lf 16443662515))) (node (node (lf 936845490254913678) (lf 79171280175120) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 101717107957927) (lf 1080973870054113352) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 855780690384781324) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 8781496947082539794470) (lf 3219847) (lf 3219847))) (node (node (lf 120958896832660) (lf 1143997876692320280) (lf 120958896832660) (lf 120958896832660)) (node (lf 140200551833759) (lf 122606956314666) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 7231970431693979353102) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 8707691962986127622194) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 107212047908880) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 112155286732846) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344237589254090412032012) (lf 1098966279136378888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856897103) (lf 1062939682751217700) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9887797121270329483274) (lf 1144024269602144328) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11216124835161333678124) (lf 927841587118587958) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080978823360086160) (lf 882786895388639244) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023607) (lf 6789194542823244169252) (lf 2023607) (lf 2023607))) (node (node (lf 14295408787) (lf 79173159485456) (lf 14295408787) (lf 14295408787)) (node (lf 35737953542169) (lf 1144027563506499662) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 101162049536012) (lf 680011) (lf 680011)) (node (lf 3293453) (lf 7231952432688632627242) (lf 3293453) (lf 3293453))) (node (node (lf 999903581552427150) (lf 9371765731446508404766) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 950352991003951142) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 6125057704176870785044) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 9002947954557074407474) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 89620801880094) (lf 1105927) (lf 1105927)) (node (lf 59927477723173) (lf 112156629106734) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 6936768480020026228744) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341966) (lf 1062942981286101034) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113810124955787) (lf 131952335093872) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388627) (lf 954875276826345536) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 130852622024716) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114816747) (lf 7674674287159932289060) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282224791) (lf 83571205586968) (lf 12282224791) (lf 12282224791)) (node (lf 16845791403) (lf 1004417075240370184) (lf 16845791403) (lf 16845791403)) (node (lf 6510321749) (lf 6567707501054132387854) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 6789203556619568693296) (lf 3359007) (lf 3359007))) (node (node (lf 10773348927599370608674) (lf 86869740879902) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670170696942895236) (lf 1004403883784994864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 9002758786880050085908) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 7231979464182001549372) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852274697) (lf 10939760686) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062952877763674276) (lf 109955995140148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523156041) (lf 7231970428395444469768) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 846777895753318456) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398541) (lf 774698307187736592) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325524332597) (lf 139646433230912) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827033) (lf 828753594659684364) (lf 1827033) (lf 1827033)) (node (lf 1148555360443547838) (lf 6494019617145101828134) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 119309428007061) (lf 83569326686232) (lf 119309428007061) (lf 119309428007061)) (node (lf 11658900736126696718380) (lf 134154579509260) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 6510321745) (lf 8781397854696597929998) (lf 6510321745) (lf 6510321745)) (node (lf 3326247) (lf 8781496952580097933360) (lf 3326247) (lf 3326247))) (node (node (lf 127005875298439) (lf 819749694476828716) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 1062965522885083192) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 6936777493816350752788) (lf 15906726059) (lf 15906726059)) (node (lf 3195235) (lf 8781713131959281877052) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 9371864818334892130348) (lf 58827026571307) (lf 58827026571307)) (node (lf 13758980235) (lf 6272559592575707807752) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 1062930883168501780) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885787659) (lf 131954482479168) (lf 2885787659) (lf 2885787659)) (node (lf 61026049777679) (lf 131949717749812) (lf 61026049777679) (lf 61026049777679)) (node (lf 132505178595533) (lf 846754799297871884) (lf 132505178595533) (lf 132505178595533)) (node (lf 68727329169461) (lf 9002758795676143108132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422724115) (lf 7527172381168909221904) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841255) (lf 954875279510765644) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 1062946276330831884) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 6789194546121779052586) (lf 3318163) (lf 3318163))) (node (node (lf 10551960965571011592206) (lf 774706001621647390) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592317) (lf 129757338665068) (lf 4362592317) (lf 4362592317)) (node (lf 1925283) (lf 8781496933888400261134) (lf 1925283) (lf 1925283)) (node (lf 3178813) (lf 7674692309255023198258) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483134469) (lf 107212584779800) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 100059853537326) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 6936723444023752441864) (lf 121510062301381) (lf 121510062301381)) (node (lf 110621361578709332567834702) (lf 846768000148668454) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 25840603766799) (lf 1144026468625399884) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 100063880413238) (lf 11879686289) (lf 11879686289)) (node (lf 679955) (lf 1071938082556772364) (lf 679955) (lf 679955)) (node (lf 17114783927) (lf 7674638258362913259556) (lf 17114783927) (lf 17114783927))) (node (node (lf 954846693886673028) (lf 711652308303462424) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639129) (lf 1080980467123880020) (lf 12416639129) (lf 12416639129)) (node (lf 1007643) (lf 936852081955274764) (lf 1007643) (lf 1007643)) (node (lf 3522833) (lf 7231970447087142141994) (lf 3522833) (lf 3522833))) (node (node (lf 88521290481808) (lf 1080950779504230430) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042086981) (lf 950357389318963242) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 6789140490831622602772) (lf 15906676933) (lf 15906676933)) (node (lf 3424585) (lf 7010609525898806263864) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 94562496806956) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511147) (lf 116554675683374) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644899552838074382) (lf 8707655911099364409352) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211053) (lf 828759099197292592) (lf 7584211053) (lf 7584211053))) (node (node (lf 927828394321764490) (lf 139651063988348) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 33538930286643) (lf 1144026463994478656) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 792723697592205324) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615677) (lf 7231970443788607258660) (lf 8389615677) (lf 8389615677))) (node (node (lf 31337759285257) (lf 83569326587928) (lf 31337759285257) (lf 31337759285257)) (node (lf 137451571396778) (lf 116009482878988) (lf 137451571396778) (lf 137451571396778)) (node (lf 8389369941) (lf 747685508603494414) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 7674647272159237783600) (lf 3490079) (lf 3490079))) (node (node (lf 11611185285) (lf 94561490026540) (lf 11611185285) (lf 11611185285)) (node (lf 6912860231) (lf 116010288742448) (lf 6912860231) (lf 6912860231)) (node (lf 1621357445551800420) (lf 765693307493105684) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424599) (lf 8781505966376422457404) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143287027277830) (lf 109964249595956) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941189349391) (lf 6442975284) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412361) (lf 8781496930589865377800) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507191877809) (lf 1098979474886524984) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035389090457605750792) (lf 79171280027664) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 33538661720085) (lf 918844281589432392) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728711) (lf 801734195516096524) (lf 1728711) (lf 1728711)) (node (lf 8523849825) (lf 6936768496512700645414) (lf 8523849825) (lf 8523849825))) (node (node (lf 7969822190145161576596) (lf 7600959361861928157208) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356211743) (lf 950349691261059092) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 6936768483318561112078) (lf 876645) (lf 876645)) (node (lf 3326251) (lf 8707718983484380266544) (lf 3326251) (lf 3326251))) (node (node (lf 11208532105) (lf 900814488306450476) (lf 11208532105) (lf 11208532105)) (node (lf 99135754527527676485877768) (lf 1099008065611399276) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 8707664924895688933396) (lf 16846250155) (lf 16846250155)) (node (lf 3342691) (lf 9003074065242245660740) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 10994736873683535806474) (lf 8855392013067104190508) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8634004080183119200394) (lf 8707529810309797806088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080994218402152652) (lf 792723705108496420) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13624500363) (lf 13087244352) (lf 13624500363) (lf 13624500363)) (node (lf 26941189365777) (lf 927841584031465526) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595473) (lf 738671705165299724) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443547861) (lf 6936741473815424745508) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013723795) (lf 918813495263854608) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1080976069077368908) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777865) (lf 846774590507466764) (lf 1777865) (lf 1777865)) (node (lf 3178761) (lf 792726999885283370) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572064459407374) (lf 819741997224280094) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222010417) (lf 950356289404665892) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 765699907515662356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 8707718984583891894322) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 107212585271320) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 113254932676654) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 6789167505832317108232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735783) (lf 792727003643379754) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789794823) (lf 113262784905294) (lf 43432789794823) (lf 43432789794823)) (node (lf 131953275011216) (lf 918844280247222336) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728659) (lf 96767761055756) (lf 1728659) (lf 1728659)) (node (lf 16510779608) (lf 6789203550022498926628) (lf 16510779608) (lf 16510779608))) (node (node (lf 3691241495) (lf 711652312329994264) (lf 3691241495) (lf 3691241495)) (node (lf 12819341491) (lf 139646433460320) (lf 12819341491) (lf 12819341491)) (node (lf 1810635) (lf 1098981670956531724) (lf 1810635) (lf 1810635)) (node (lf 3293461) (lf 8781496949281563050026) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 918821191845249054) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 950367284923760682) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 7674584206371291693076) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 8707709980683172020280) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 94568939520044) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511141) (lf 8322285614) (lf 103915728511141) (lf 103915728511141)) (node (lf 113813078204559) (lf 7674647250169005228040) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 96767761514544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9346855575561) (lf 684626316519211024) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834789) (lf 113258019799104) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 855774093314916364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389369917) (lf 8781496945983028166692) (lf 8389369917) (lf 8389369917))) (node (node (lf 84628054252196339615170568) (lf 7379517368183718068248) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311925) (lf 116010288283660) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810637) (lf 1062937482520002574) (lf 1810637) (lf 1810637)) (node (lf 3227941) (lf 6936804530807277813808) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 94564442816556) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 1071972721602969648) (lf 13490512007) (lf 13490512007)) (node (lf 1621357445551784008) (lf 6936768486617095995412) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3375457) (lf 8781532987974186729532) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110510650499207) (lf 100066497396790) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026184060967) (lf 109957605818420) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412305) (lf 7674728314962298044424) (lf 53331750412305) (lf 53331750412305)) (node (lf 1085498367919390896) (lf 1062952876890751036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 114909770817679) (lf 900799095143563280) (lf 114909770817679) (lf 114909770817679)) (node (lf 93091568025198314593222676) (lf 8855365006862502707272) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023647) (lf 882798990016725004) (lf 2023647) (lf 2023647)) (node (lf 8523620417) (lf 8707664934791293583398) (lf 8523620417) (lf 8523620417))) (node (node (lf 2080595987) (lf 918817893310365720) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956063) (lf 950367283447365652) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 8781442890692871716878) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309873) (lf 882802290967740464) (lf 3309873) (lf 3309873))) (node (node (lf 12416589989) (lf 94564442964012) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614601) (lf 738665108095467528) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792478797) (lf 9002839851673342902292) (lf 68726792478797) (lf 68726792478797)) (lf 3309929))))))
set_option maxRecDepth 524288 in
private def p29541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c46418c0b0b8a18dc0f187690e1e1dcc3c18221188a414434dc117058d088604b82210bc2179c2f28c87190a19d43104637850e1a6c622440d8f0a30e42068c450596322431b8785059632242de88138382003c0ee4637838216f411485ef0c6d1a6e14a8293208910360ff8c6906d231ec1c98c3903760a1c605809704760d9410c8a690f2d0da61658c890f0a0da4642840d18e21a6c622823d1026012c6058c7f088610ac4f34813859632242de87850e7707040ee469b859632241b4840d18e216f461c8785038218de0ee8c850382003c0258229181631fc22185f50856094c31b8c86881b32142de8785038207740258c0b18fe110c21589e7047e0d046224369859632242de8c390376202460e878503fe31a40e0836918e20774006800f06820cfc6418c4518be171408b8303058e1e0c3878769207e30ac60a81a501fa03421b4c369059632242de878503822d345a7840d188a17bc114834d013e152c2af8626881b08ec605436983fe0d6c63e878513c90b2e61c840d19060b2c62f81ff18d20c1463d833f18e21b6c0ff8c690596317c1828c7b067e16944048c1d0b8a1cec2ed83e910261a6c40a87130f360da282ec3ad009616fc1e6436983fe0da24ccc5930c41204e26084c318fe20461d6804b0b7e0f3a39dc7850b4a202460e81c10ff61c3c409873b0d350da66388c7d06d110364048c1d0f0a0704206873b89861cea206cc390f0a0704206873b98fe012c2df81dc881b320c2e285a50376202460e803d1022194c2eb87f90ff61c2c38787670e761034003812a9023202460e803d190617143c281bb10221c2c3b3840d00aa30544cc8c2a90230ea42d287a90ff220441df85d70d361084300873f8c4a321238bc7170e7d29a640f877085971e140ff8c69060606ec3448809183a045c16587830e1e1da43c0870b0ff2320c2d285c5081a175c02a8c2b0ca630544ccc0fd057d20263c281c1008e202464285b903b9202660585fd008e1e140ff81c1133231140ee880920aa16fc2de81f304a631fc2218c7108560d146348c3918be0c0c53486af064613d436249f1802e08a24ccc23f101317f4023878503fe31a40e081dd0b0a16fc2de81f318fe3224215880918e2110c4f382dd18be3ffc357833f0d8a112627a83248887112429f844290131b8417789ec8f0b0704115826104be09546428c71181631142f2809713e2202463f83ad0b7e07cc0ff8c3918d2320c2e28999183a1e1482f83cf2092417282fc5a3075a130426b8c890dc20bbc34d8813102a1c3c38987fb100a176c30783e908420f3282ec3ad20ba0f423c2c1bd022a047462f8303043e1dd440c82d70f0a0b1a82ec0290abe105c222504980320f7c09b85210815266664185a3075a302c638822b024200d4824899908420f4426881929333025c2f281bd1331412664486e1183a00d404b85e504562d34824860f0162201c397c7dd0e5d41261d68421079a0f4450bc5191427157426e4a0f8e5a1eb640c87ac9013302c01c8261190a10ac12a8c45012e08ac404870b209520266428c0b012e17940de880893e3025c2f281bd045600ac0258c7f08562666058872910b71c2c404c771043d18de4ee828b188a17d464385ef190a17e42f08b4f044e27744cc86371872412414a8c5518f60d041a58c7118be216c4f8838b1012285c031863508ca283a42dc85b060631a40ff8c35190616b416f86550c1a073c402885d90321d7a404c38920ba034231bc5f50bf227744cc8227190e17bc64285e10b16217403081f120be31ec1418c5503e630d464185ad0caa170c3068a1310060af438580d513f22024225837d0c6d417e0308341062a0e246388c6913f203441cf8c5520bb03f46154999990e2d3c60a84690532283c63d86350182285c1c68998a0b716b401d81d4a0b3279c42e82db05ca31a461a905518aa07d48245055a0aa307482981ff18d1415e1a28c70a0a70bb416d9052a0ab011c0ee81ff0b7a31a464482ef05ba414e6389051868a317a827c09b10ba07742c18228a09b025c825870b0ee20862825c7290161412661c885d05362774823d02d04fa09fc822cc15190e026c821c5f5045141062d085b9190a1794332821b11db18343b8881f100518a6605829b182a043407088ec8c4b18942c18628a07f06f402a828903c940f62c5861ea077209c3a740d781ae005c06c5039986a31c417b8c1c98fb31c41d08c689893014c2e281e49887310c6248c51051e3162624c27904ea31f2621cc3b18920a0c621503789de13b481ac09f0a95188e2cf86410c4540ce04e854aa06317342f48650a05f0aec08747b9901e1ee2816cc3918aa09cc622502b803a00342dd83cea05303240d450278bea192a812c5f70451408e1ab90218daa1b4c2cf501f87ba0f7c0f8440d8b8a079a203c40d09e2101a80ec3ad09ae16ec1e845f18be617c42a5501b8a4205e280cc7e10bbf208c3e645dd8bbe15d42ee442f882210ba80bc41b08d540560e081c30419404e2b483db0826125423350118da21bc2327c413087d1936327858b0c99403e3a788270e81403611485f702fb17e42a5417582fa13d40ba460b8bca182a805c50309e6023c204500986ee401e09f81988cb3321c642865918a940162cb85832007011c0ee5001837a0a3c10d4fff823a0b527fec1b903a1) (q (ReplayFast.packedGroup 6 0x133c6388c1d1912311411581d704ca1cfc6058c850ee21794385880320ae076c30685a31905076e110866918a900260ed80090597096c12e822120a900261658c8303ea30e42e283350426317c62287850e7e0b0c3b9870f0ed207940048713190a168c38d471383ea30e464185c5066a076c622873f0ee61c3c3b481e50012001400087750e261fc43b8870b0e52084c62f87850586075c0ec82cb044231541328c7118160b841718c1d19121ddc63f901d084202c23bbc7790e52169c2bf85e10eee02c4210861e8eef194c3c141db8596320c0fa8c390b8a0cd41098c5f044231543bb802b0096076c0238c0b18fe30741d485a705c231c43f78c451012103482682c30eea10842158713190a1fc42bf85e10c4d1fbe63f85a70b8a1fbc2f786210682194c63d830903c61fde82287668fdf31fc6058c85088610ac82c47778596320c0fa8c390b8a0cd41098c5f038207742d085b90b7e16f46428c7f19120ea4344871b0c5231123b5c7130ed518a60e081dd0b7e31fc2dc8c850442315460584430856413c314471b89aa17943bb85e38afe1c6c3fb42cb844231542f182cb1889178e1158c8303ea30e42e283350426317c1108c550382410c643905f03ba16842dc85bf0b7a321463f8c890492178c1d4868918e215fc1a087ef18f61c3c184876903c5417e821822b044231540ed8c0b049632142f786810c41410e823822b0382410a823c22b044231540e0800f03ba302c2dc824b19090cd61098c5f044231540e083350456133c63481f5208e30e2267c1c105b60b7460e84cf19110cd61098c5f044231540e08335188a40b40fa8c6919060b5c16d82dd18e2307464480470b7a07741328c0b190a025c2d186650bca087c3b8870b1006183482bc4210856407463f4335844231540e0833518f6412c63481f5187209fc13e8c87182a17d404d82290682097482acc711906315464286650746321463886830dba2bc2825c1c105ae0b6c16e8c71183a322412d84cf808e16f40ee436b875e018c23185cb07cd0cd61108c5503820a0c13d8281190e30e460a85f503ea026c634822905ae096c6384213844231540e08213183a011c19a900503ba16142dc85bd1ffe320c6428c890cca133c825836b20a208a41a5809b18f60a0460a504b846609243ccd05718890dae15787790ef61c2c38787710f321354622834518e21b841b544d58bca086a267c213183a0704023833503ba16147ff83010b7a32241108c55099e31c41a2833f188a31ec404839918d1133e177839518d20c3463d4335842630741108c550382133c622833518d207d43c28c39205a320c180873f0b8a3ffc3b8868f0e1632243fc85a50cda175a19ac213183a070419a8fff0d1e3224177837118e10cd62678c4503b208ac1098c1d023a011c1108c55169a2d3c18090510e7e1dc438587290ef21e4c825826518e2302c177839f012e32241578653066a055409b84d709aa31fc01c80b10842187c829c5eb0bda152a825c4cf188a0884828873f0ee21c2c3bc822b18aa32148298c71067e412a829cc850456088462a839f0cd20aba39fc2210e7e3152828cc4518aa40b413a831718f5412e6418c7b0cca0e6415750418312152a3c2c7851889133e1098c1d04ba321412d8c7103b208ac08e8047044231540e0834b069e088c1128c7b072a133c2cc868f0052322402782ef18d207d461c8c8304f6171433281e5055e1ae63b3881f0ef1133e1108c5518e231ec1ca8c8503de322417786e118d207d461c827b148d07be0e08fff18f604740238b4d169e133c0f783b10a96135435041ef8b3e00a40f786b890cb302c64283ad18fe110c21588688d73167c01486b902a20c92267c1c11ffe0474023822118aa2d345a781f506220c4c19b8c39026e09ec26788650a12167c1f280288427088462a8213188a2054115825b04ba31c464282ed18d207d461c8c830b8a168c332834b18f609ec1ca82af0efa1c4c3fe85d6902b414c634834518e20bec644833913cd084e1108c5504260b2e1188c0a84270b2c180881513ce322417a8c691906084c11081f5205a315482585b90b7e41046428c7f0856302a825c1c103ba0044015804b05aa302c63f8593209a108421586271909279e0e085bd0d1e077400882d4902b084c1108c550456205463481f5187240b464185c513ce32142f285a30cca086c3b890458e161fe42eb49e78456088462a826518e2302c20687710e161de4336878387460aba165c2130442315416588150f0631a240ac22b044231541768c7104ca302c64280970bca087c3b8870b0ff2200c64185a30cca1834210842b18fe41741f485dc8597202463482ed05ea31c41658c889013084c3c2c22118aa1e0e0fa8c39205a320c2e281e30ed21c3c3b9873f9816103604b823104310b2e1108c55038216f434781dd002a00ac0258c0b18fe0cfc04b823118f609d410c87710ee61c2c38787790ed20b2c61c81f518d2320c1cc82af2096194c33284210e7d0b2e0f185c10b8e412c2cf8c87085617a4642422183821e140ff8c691012307416582db20aa0bb417a8c5f188a31c464481f30d1e06f42de8c39190607742e2801105aa302c19f830118f618dc0f182210ed20da64108772859707cc4048c1d0f0a07fc63481c1187206ec1658c890b7a0da463d8305081a) (ReplayFast.packedGroup 6 0x13543ba88190ebe00dc0e843d1801230d40dc8c0b006e0f44476821886db21e46054115801230d41b68c85022a093c11c8798822b0db46428009186a04548168c890b6206e460580370dc231c41a28c450bca202604b870b91da087a370c009186a302c01b836d190a04548168c890b6206e440486e10e151fbe3f780d0a08f20643af81cea08b1b844f6479394d21d6a1b6c79306d940b60e3868f05a91e4e08a81c70d220b521b6c281038e002461a8b4d169e0db4210871318fe302c2d9803f07a221e43c950018fba1eba43cc009186a08dc12687988f27002461a81b9016221e439643d18126025c62282590f050db608a8281001230d40dc83d10456098c12c8c71188a302c01b8097200240b410f85e119061e4c3af88190f36410c1b68809838e002461a82f910120b52821c61f0b6a1b6c644502d801230d401b877510321d7c1cc500184b231146058097001230d401b822b037219d46418c870f26179c42dc85b0eb531560ee875a8f2700240ed8c348e1707543af88190f360db21e8c115038e0b541b3c5850b26189a08ac009186a007c08a836718e20d1438543678456071c0048c35046a093c622878319090456004811d183a0b4c08a80270022071c3c9903906ce32141e88c890b6a1cfe0048c35007606e439f43d1801230d401d81b90b6207543b0880b0e7a04ac26084c307a231fc2f585b7079e167c28f879787ba102a1b3c11d00121e4c81c8c350372307482d875f10321e6c402836718e1182e31b89d686cf002461a85ad1906198c36e83670c160e5c622834b18f51e4e0048c35023a307401d82d3050206e45a68b4f06ca0d1419f8347188a31ec3c9879705fa32244018c8509aa23b63ba887990321d7c0e8480384c616d435086bd0aba136c2a587130bda189a3cbc009186a06e40ea875b103e1dc426a8c8504c6275a1e8cb4d169e13042618c7f0b6e0f423c9c28703f230e23c2c5e5012e0884534821c8f03025c054473f8d421304095873d10161d841b281d48e3717142ed470b988a08dc605439f850e086c10c8579000a07a2157c3df00510a0e1d484c307790a0662a839f061e071c0048c3505021c2c0f885cd1906321c2d4865f0e3631141a2834b18e231ec1208283055d1c6e0e38009186a06e411682790bce086c3ba88190ebe074401d8fff18391c2e18781c700320b52140c30f038e16342c9868f03e2322400b8061182a320c3858c4504520d141a5822b18e231ec140866d055d1c2e0048c350b6206e413b822d013208643ba88190ebe19fa1cac5e720010abe38583950eba07bc15741e1838e002461a81b91ffe0c041a281e1188a1da41b4821886cb00241b28c348e17002461a82410e1519fe33f81d08e17002461a81b90d920d940e846c9801230d433fc037181515f604a80e10151118e3b88767043608642bc800503c90f4638983d0873f00241054399801230d47fe83658b52320a165c5190a1108861108c828593002461a81b9039908863ad8009186a00dc0edc5a91ff90366024901c8013088462a878503ea31a40048c71073e0b24641871b11da0b2439f4009859221e40eb81d90f0a320c0fa8c69059631140de871b0012088462a8265190a302c40b85e50cca168c04b81db043a31fc3b8870b0ef2200c15782b10c1a0e6406e80e1084231ec6158c1520ba0f440d280610a3228cc06c840b08c619fa164c6c904420b2c3cb905118be31141808879037a1c6c00487930afa17941648c850f020994385836518e11e4e36482cb0f2e0c043c281f518d231140de871b0012302c04b821f0ee21c2c3c983328d93088462a878503ea0e9463446c18d8213cc36448ed8ee21c2c3bc88ec90f31e140fa8c69044231541d28878a0071df43fec8190ff91e5e3c282cb188a088462a81c10f2d27ae2f4862090f31c6c00489e48f2f09e413b8c87182a173403081f08f0b21e43cb878491db19b415747978e360b2c6228c39044240b464185c511da1e5c38588030ff231541328c85181619942d181db0bb2183463f83e908424172476c2cb044240b438d800913ae0b2c62285e5190a099443ccc7105960884816800918aa0e8c5164797837a1d9c3b881e5000a0872395c8210e551cfe1658c45037a1cfa1b2c79706c91e161658221205a1e12384c70900151e1638d800913ad196603082290b1607c2314c283055d0b2e165871b001208840e08629045217bc2fa86590f0918a6165871b0c51205e6058c85075a31fc221842b10f120560dd8303059118a600786288e1b1c3400548098d1e32223f8c5b90c411fbe0d28c2a8f0b19fc4f547838bde08a23bbcc850dc20db238dc22118aa1c6c642824b18151d2e35c82b28e371c6c605471d875216bc26183be8e3708ac1108c55038208c462285ef208e08a238bc1c120051c4e21e84350a951c3e40f87808d331c743a544cf8a9211121a7c69902561c5c40b433580c6142212dc3ad07a1084e033850883b717940de80970856076a0f7c8210ef5076e476821c8013076c00441dd903e1d9a0edc22118aa06ec0de81bf1872311462f81f518d2076c0ec825b18e20bb4177839f183a32243478223044a0d2c1a781ee83b706ec61c81f518d206fc62f81bd188a070440a8c1d008e07742de8c89068a0bbc63840098426317c19a800918d20b5c16d82dd2096))) (q (q (ReplayFast.packedGroup 6 0x167a364c8270fbd19fe0a690288c6f03140d4460b865e182a1ccc51109660e62307c7e90f45182e2598511027604a40ae87410e86209c411874f0f9a066429584c88bc3147c3634577904e2092176c16105da056a26ac389029e06aa110c38b044104b6098812d0051118e1ed840a873f0fe43e688230f690e6e40e87ce873313240ae83958f9a208c3a14393828605da1b7c4b90d3e17c42cf436d80d203da1b2c74f104e1e7a198c41d0a950c7628d86c2863714542b941d1807e0742189c5190aba136a167c55b0782136a164c0730ece207c38f42818ba2173c28442578bea1922110c6d10d6e1bba10fc5a50bad086e3f48748839b08ac3104005839a00140f7c009042107a60f7875c839f16d431341cd800a31a40048c3503d20734175836e839b002461a8c0b006e07a40e7800503720d2c19f8879188a073404b875b0ebe207c40c87710e5a1e6c10f85e10bca179c6428c870cea086c21080ad01ba0afa10dcc7120860a0210cc65b0bad07a61b68c7b039e001463481c7001230d40dc8b4d169e0864622821b187218dc231881f0eb607a417882f305d630746448c710d920d1c0e885b30b5a31fc64280490e26407210dc009186a320c2d48219188a31ec0e7800518d22d3c10d831b063a0e6c4f289db05e20bac60e8c71068e1bbc5028387132e060c0d5421b98f6001463481c7001230d40dc822103e2173464385e7051e086c4ed89d90eea0ca4823422198f62d3c0308065182a0a344ed89d906ee06bc4ca421998f6073c0028c69001230d41a28c7105d60e4c4f241e18b9a17d44f881f0839f002461a81b90456073c12b8263188a321460585ad0bca00dc40441cf839e0b3c62241cf800a0024106800518d2002461a8c7105d608ac0dc82b703d21d6c40f8771039e17341b28c87182a02662f38291013208720e7c1cf02aa31c4115800518d2002461a82eb03d21d74410879503c21d6c40f87710572071c0dc8b4f03e201840338c15013208641488c87043e17842f2864b190a119c2098220843302640048c35037208620f0c00518d2002461a82eb06020c5c198839318f5073e0e381cf187207846418061059e3114115800518d2002461a82c918e20bac15b836503e20c0418b8c7b07260c4a1b2c061000a31a40048c3505d607a43ad881f0ee2173464385e7072a31ec0048c350372087c04987ee85930b3c6228c0b012e002461a803704c632142f285ad045606e438541e1839e30e416482cf188a071c5a78c1503c20a341488c7b190e0c5c2e681f10572019c3258c8308ce104c1b2836f867e31c21b2c00518d20e841108c850dba0cd63318af0844308ac0028c69001230d417581e90ebe20643cd83a120860dba0f0c2cf188a02640f041e9801230d40dc839883c308ac0048c35037208643b8881f0442302a0e7c2cf188a08ac0028c69001230d40f48335182a02641448055039e0bc417982eb183a3224638868f03c1073e02a828903720d940f285750af2073c3c9830e86cb06e43b38769103e20843ad8773039e15dc18741e9801230d411581b918f60a1c182836518e20bac0f4881f0eb60e6636481cc86cb08ac0048c350372098c642878518150cde068805f0a110cd661580fd066706940db4313837216a40e783330eba20843ca42c98592302a187c09905120872164c5e1059e3114115800518d2002461a81b9006e025c1878c8504c631c4175885b04560b22187c009059e17f41b8826e859f302c12b8c710456096464286dd001230d40dc85ad006e00146348c7105d607543af88190f360a0663e836e83c704dc08ac55d032102c604d8228800b0d9408a830f18720c3463d82cf05a20c0414081c7000a0db40588c45001240e463883130eb61d7c40f88190ece1e6c0f18c890c1609643bb41e3983a002461a81b9190617140f181e70c6e013c00382590446205c014804d0b761cfa189c009186a307401d83988163002461a8c1d007631c40dc823503d2207c3ad8398800b04541878c39061a31ec1808281001230d40dc8005016208ac12c8c45181607a440f822083d31d9c3b8839e8163071c08a830f18720c341b2836d18f618dc63889d713b60d7c4f0400586ca31c408a830f18720c3463d82cf038e002461a8c85049e302c0028637016231fc221842b13b902c602480b1066e04da058cc71001230d4642824f09ae322417c9044800b002461a81c7022a0c4418682cf061e30e41b28c8509aa1d6c40f8767181600dc0dc830118e2093c3b88c7b073e31143b187dd0f5e16b41898b4d169e088c0f48293182a001426083d118fe0eb402484cd066a00a2002c009186a06e408a830106ca31c412784d50eb6207c3b8830f18720c3463d8767073e311411181c7059e302c3af88190e5a0014210842b18fe0eb402483cb209200a2002c009186a00dc0dc80b1000a19fc0f341e9801230d40dc811506020d946388c85049e13543ad881f0ee20c3c61c830d18f61d9c1cf8c450446071c1678c0b006e1d7c40c872d100a16b443286e118fe110c2158a3d145e02c41af80050c1e15e40f446e1801230d40dc80490052013c0f4867f8b8a320a26ac36518e2002461a824f0b5a06e433f43d1875210ac1df4365822a0c3c61c830d18f60a040e38365068a3114143836d07a232146058009186a06e463d8c39050e) (ReplayFast.packedGroup 6 0x27e42a890610fbe1f843f187bd0e8a0b3c31184d909b61a7c09a90450e760c9c108462393ee146c2ae82bd128204ec42a885920ba1e9c10889fb064e41143af85bb0d3a1a0c3118680859f146c2058503059e178240fc51b0aba215442c881f09b2136c220869d0d3e04d40978415082e1cec2cf802903da082a40fc10d1282145409d83c7078a1cec108833913de207c3ef881c903f02d481d819d0702276a05fc9410a2a02fa407c7d913fd0fae4ff89410a2a280440e87df07d627dc0d989970276203c3d3874913f5207682f8572901f27fc50083eb13ee25040d9899702761f7c3d389fb0aba104c2228569078a12e431085eb0e251e9e3c1903b07aa203a1f5c51b1282101c1e089f90aa241843f087bd0f4e280a05fc54f20c21f7c3f0903b0f06177c05f89f707d627e440dc3b51033137426343eb928202fc4fb813b101a131c1d983eb0e9227ec407c5630182276a406c4dd128102fe03489410276037442b885307d2147c82b840b080e27ec1e983b30ac6131c05e80bf101700bc09280730e1a1c82400c3db08091fd62348643201d1fce4fb83b3008a16dc1fa83cd07a60f5421a846713f51fb6020804509b51f7602e85088fb70f1426c47d99906280a3ebc5b50b6e1afc281840489bf011c26f414b829600a23ddc42d089e1e0c3dd47a7880e415c1d983c120a90dbe34e836e8ac7158c82c46238bd2188a3ccc1c52019182e2b3860a8e9f126c3a746e78ac21e620e8c5b303a119660e28658861f06ec18743d18b560f420f0c1c503c11a6e0df869a881b06f4206419b8ace066a166c1bf05990b1e0df82c683cb06ec0f2421d837a08721ddc3a907750ef61d483bc877f0ea41df41d583720752228c56308a1132625984c8898b12cc262419f8ace067a0cbc567032d06762b3819c8acb159437344578ac6115a22ac56308a9113e2b1844e88a7158c22941d38372074a3c5c7a70f151c4640c87108e472064391470d90421c323d5c8210f551d76410875c8f7f203c3df4735901e1cd238cc81d0e311ef641187bc8a73209c29c4119904e04623cec79d10191ece3ce88008f631e743d843d98fba0f62392c7dd0e491a9e40586a68e7b202c39e474d903e1d32384c81f0e111cc640f87308d4f206c353457f8fe615fa3a6c7ed0afd1ce63fa857e8a731f6c29c44eb8fb213aa38cc7d709d50f663d983d883031d340c041198e720462005c71900151c46388800aa0c717140f3c1bb03cd066609f85670331418628a85738ac215ca188c68f023e0c4416a50098ace4022605c52318150c4e25c83128e3b00f438e4099837a0262058c1c5016119fe2b6867ea03f070c80f50258b9a409a80bc1c5204940462b5901098bf15a480b43c9875a0f221e7c3ad079d1a4e25e869283e3070c0f844e18972138226dc4b909b5137e25c84de883f0ec420f43cb875a0f2a1e6c3ad0799119e2b4846687cf0ebc1f34229838a08a2234c56908d111962b4846488d715a423546ed8ad61bb2378c56b0de130d60048c34800b001462f42d5838e0b527ffc1c71ffd06a62b681a8835715b40d541ad8ada06b2377c56b0ddd1bce2b586f2829f0e240a747758d621dd282dd05b0d8d417e2a98a02835f15b40d7505b8d5e27ba644cc8902b91fa62b587e8a0731afc34a83270732137609489e487fb157c0c642cf8aba12e41938515208a1374167831313f20ecc82d806907fa058409c813b2072142282dc69d094e157442a885920ae102c4fd84fd07ba1044238836f085a17f433d504590aa21640908135025e057409c813b132e15b40d9867f208941660cb853508a1414682b89fb0816102425183b320a227e282bc3db093a102a82ac9f913f64146300904f882210b2826c019026d412e4f79049827a0c6e28a856102c21e5418d504788261112822c6370051410e2ae8135031940e62b68996a05315a41ed8508a03b1aac807c6f71409401e28d8efd8dee28146b5c6ab0d8d18de2b6863697c3130c5f04c89827a27ba642c6950d81320e3808a0081930314064802898fb159c09d81988f6f20743db4757874e27c40b0460f8eae183c1d34c158e8a0562605c6af06761b1a263c4b3098d2d3e2a28508969b1e0c39946c38d561b0a517c487091a11f44fc89f7202627ea38ac00b0fba1c5250bc13b02b9284e2b38385200d08862b582208fd311b423f848913f61fa44fc47c18ace0e04803474f87b61d3a39bc7a70e6d1e0e41387c082c707143c1415982c613940ac49f18e8a1e824eec4b9059d276635686be93af3bbc6b582911df926562b586ab0ddd053e2b6814f035d23b6209854a90f304ec1cc48658266051c28e817689ab15b426a485b88ba035a415c4b9142d209625983b509891e36413878c8fab209c3ea84ea902f1ac435a859e901312e450947a58f4e1e92402c82b0f8f203c3e347ef80de05823f4c64307b6104c23247e78ada0e340d547cf8252056a3e6c4bd0a951ed6274815a8f5f01bc0ad479b876a3a223ccc513091e15ca3acc7a70eb11e3e40e878e8f2b1f8c3a2c81d0e891e4e35686a90b3d1e1609780288e9f190c23246c98d921d3a3bbc6cf0d9a167a3bac4bd0d9a1a4a3b9c561090215ca3b8c2911edd1d9e25c855b09b91d7e25c84dc8e93157c24c84130881136625c84d88e7f1fa43f3470ba01e0572370c63b0c7e)) (q (ReplayFast.packedGroup 6 0x12844fc8551203a21526d4c04501210e6e4a085110e8a0e6c3118e7290ab25046d486c7027a215282ac0570121412e05c8562a08b0e3481cc6d10ddd18b6368862ca01f1bbc37683730c5606742298efd8f8e1d526d4c94120721b1a6d3c129073120663578818990b188c517c57f081127be1ca815893b7167c20c863d08c9265e02080908f8b1d4c3e2856290ab0ce44f744618be2118420f481f87b6119a40cc85913dd18be4ff8a030aa6250405e88eb0c5e27e4244881913fa146c40f85531282145405e88eb091215cc3f087bd0fbe1e0c42a880d1df9216609e832b02c1215605e88eb00d2101c20583b307a60f6c4fd8411085e037c22848198aa6250428a80bd11d627e424485730fc2177c40c885513ee0ed464284c490ab02f447589f9091220644a0851f0aa614542b987e10bbe1b0434a84c5076615fc202462f901e27fc50180bd11d618bc3f4c48f13ee1fa480747858d2a1e12405c417088118be05e862f13fa27fc5018553128223ac42a88591016207e4fb806f200e20364a083270672412a405c51b0abe0f041db89dd0112020c40f462f93fe18bc50147f587aa1142317c8190aa6250428a85730fc2177c31786c08f7f01141e5479b8b6a18823c2c3b3098918be34a84dd0991054620a854a829705440a540bd940602f44ff879b14020af4236885510b218bc3df807d010a02344fb8477090227ec4fc84130abe1d24222810f031a185c0638785079d1efe05e879b14020af423681128f37123423e89f70fb227ea317c9ff0aa602f4236879b13f61efc50087d913ee12044fc84130c5e03e43fa462f93fe154c3cd89fb017a1efc50087d913ee12044fc862f1282145420987d9057a02f423689410366157c3a48997021a111409d80b50c2e276c40589fd078e1cec10883390c4627bc3a0838120760672405c3b30982131c1e787d300961a6431182108f7f28bc24680f90f7e27da317c0bd0c5e28043ec89f7090227e420982bd024202f4236885510b2157c22286170c2220344fe851b0ece1a742cf86410d011f6604687bf8a3e415a317c0bd091a121c4fb862f13f11e6e4a08515017a11b423b847113ee27e4046851f080e102c1db83b30a0627f431784c70fa61a6431185e08c5f023405e846d076e18ba3c0c805089d1a1e1da84c7085a1efc3e8462d8dda116c2a543eb83be082a183c149005102f64ff8da912821e0434387e30e8a145405e830700d203ec3cd815a860f202c4a08515060e27f434387e30e8a188c09a894113ca145434387e30e8a411419589ef0d5e0fac3ec4307928214542a788190ae61f842ef84c9098e1a541d9862d13ee0ed44fc83070f01202e05e880b010a02344fb818d07fa15744fc89fd07960ed46d3480b901641544a085150f02153c2b987e10bbe13242638695076618b44fb83b5060e27e2316c51f0c5a102282ac819101536a6090880d101727f42ae80bd03191e6e09c813b0352265a3c0d055017a36a43cd89fd101603744a08853026a279419589ef0d5e416434f84d70e763a2471582d905d6074401f8e6b1cf61d8c1a2872f1c961e0466450598a360c9c36243eb8a360af41f586c4a0ab02f44a0880b02ae0484615808d010a1e6c4fe851b0aba136c3af83fd20a316ec1e6479b8f3627fa806c00505b230d23cdc79b0a9e250428a880b064e15cc3f085df1ce73214264479b8982202c05e89410242055c6158085011a27dc1fe879a9913104c2324c838c6611523cdc9f907961e6a413cffd03d20ad2411c41108a1208629a84509017202c4ff481d8b9a07c240dc5f10c95202e4058a02903327944a085150a9e04a42b987950c45202e4a080bd1ce60ce44f7813d13ca145442a88590aa615cc3f1874502ba048409489fd0aba146c3af869d0d3e1c0437b8a01140a0af437086808fe71c5439c47a7872a056a353c04b0b7e1cea343d05f20c118c6208844e8c5f20344fe462d8a061b12311c941064e0ce4644457f8a061b1a259c04907990fae34f873b04210ee62098466876f0f04203417f872a131a05fc4330a9502f64a081b3132e27fc09d8515017e04140bf89fd017a188a0bfc0bf020e04144a089ff0a2a157428d817f13f2154483087e30e8a0edc26d904514060c9c80343b7928227e42a890610fc21ef43ef878307660edc4fb8a030e02280424f89fb07aa1044227842d0c5617f433e43b78a36129c1fd8a0120a2280a0bfc0bf060e27fa05ec9410a2a27f42a790610fbe1f843f185df0e8a0c1c4fc83eb017a206c4fb40bd8f0640ec25989410276159c06e885710a60fa4253849d0a3e102450089fb07a610442b187d5089e014405e880b098e13240ae83b707721a1c0bf43eb93fa25041d98818860f12943ec417f8c5e18c4316857f0d4e1ce4183871502fe31f205fc94113fe14540d98997027602fc3d3855d0a3627941f589f90aa2418418d87e30e8a056c09082f10ebe136c61a869f008a02341e643eb928227fc28d881d0aba145442a885907d603e403e8085011a1fcc26d881f888204bc20b8028903b14543db87e310391fce1d989f70fe60fd422283d5082627ea1f5c9ff0366265c1f582bd103d1e9e4a089ff0a2a06cc4cb813b13fa188e2a790610fc61d1426e815a859f1c4439640bf928227fc28a81b3132e01a440782bd017e27f42ae851b103e) (ReplayFast.packedGroup 6 0x15b487ac09b00c2036a844c5230d8d05960b29088a1e700e41dd8a0f015543be2f78259016142be2e190ae843b025c10e50af8b5242bc3d84f8d8bd21734339845d0c951ec601b8ffc8d7341741e6804504210da6201905c843b179c13c82b106d20872306c0550b8a09f415886b903c915d62ba85790c191c7601783ef0e3a01cc393c7b10e4d3b3e1ea847708a10c7e28386ed0dde173418f81f09bf743bc6fd8ecf05ca3e32878c2f105b63ab2877d0ef1be60bc476250ef85b20b6c6df431986320bc416d8ec686333b441728f8e823f047c18c82d4a1db17a430f443f8c820f8423243c58ab6104c24b8617078a10fa875c5b50d7d43a609984dca1cf343475882511ed9439609984daa1c73af41268d1aa1c3438476d8d3904863daa870d0e11a2a090467250e1849a091c75c50df8c8612ac34150dda1ba3b6411b8d36a1bb08ec11a8ce2a1b73ce4680824d1d49434686d90d119f608e466e50d1847e434286dcd3b1dba08dc79e50d9a1b208ec1268ea8a1b3341411a8ce69f5b3e5c69182531f59435e01d803f006e32ba86ac66b0bb114e62868538a1a73b6469b82431ed143461288e9e8f171f4c3c582fe9d373a6c8688239046e349a868cec7047e336274dcf291d36094467b4ded9bda434476482f51b69434617982f11bf137b67c88ded05fa3afa867d0cf19b208b468450cf846e08c475650cd99ee3c541218e9a8f6b17343da50cb88a6149e2938572a1931bc437986b50eed431e3ff85d8a18b1a0c22e867ca187011c02584daa183160c32550bf810a044a85ec55d09b142ee060819c8e330f04849452f8eaa1f1c3a9856701720f5438c852f08a142e6253840aa1530a040f849dd8a322772853c27d1c791e0631a83d508221e042b240c9a15203221a8c78d0aee429c18540bd86aa02f41a840c9819206b285bc8170de542d6042807d005141fe247907ea1671a9c10550b1811a0442857c5d9215b1ecc3b243e389ea141420440cb87c6032c2335093811a424a855c9f9077542a60a481aaa14f09fc2b248278b52209a852c24304a237a2851c5d900e6428639287fea13f1174256509d8822114a84dc1d9102d155e0948556934f04f409d89a6860f0534183509985be37c282fc12920bd3bf620f854a833f3bf40cf45578aae0e6284bcd1b046e3c8a84ac85d0e59424e2538406a11b423484a90931e32093467a5095845a090c1208cfaa12708d411b8d0ca11b42347588cd704763a62846d08d19aa091c74f5091845a09141208f3ca11f08d411c8f6ca11b08c41178cdca11708b41218d06a113046c0a9504d801a4132843c047210b16f439d5083801e007c09b48798a9e21e2385c13b0e1631f2840c04904b541fe037831aa0ef15542644e838a1a144428789789cd33a0c73482e320ed41e609e815c9d073a0c83c8e6ca0fb0ed4263507b8d1e3ffa82fc55720bd41e616f8e30a0ef0be47104e699cd20b9c7124f9586160a5c2b241238a2e01bc0914c8f9bde130c7ca436986d21dea607cc8f181e03ac6ac507587b6126c2054313878604d41895073882241c6060900ea0df147c202505f827a1a5c82f506d894a0432835c00f01211a1e28786868cb3026c32c506988ce409a833c45d095d41962fa82288fe317bc3f84efd9dfa115282fc32b0731416e09490598656057280ec3b10a95401e2a785729ce7190c2324c85876a3f62502c507035d280e1c080b7033928063bb86ec93ff16d42f4859e93fb157c0c941978172065c22949fb8abe152a4fcc7b10ec927de32386450b3d27962db83cc92830f9c28448eb8b760f2242bc417088d2156252844490a71aa434941778a460cf4406850702ed20662dd83ce801727fc0058a030dee203c502463187aa18c2407c6ab101b148c19e86c68fd30cf436047e5879e16dc22247b580c207c2327c4970c9d07be1f683f103dd1b2636485728f4f0cf404581748e23050c31b867f02591b2e35586ec85a30b443494691882611aa317c523067a05e2311c5bf04b5181e283817a8bff1f1c3f245398a7213222f1c4c70a73177c3f0857289cf11c431841978a6a065a1fcc3db09590e7e1da8555073e131a091c13d0656057a05ec6911ffd002e501800b024628044ff80bd0fd223aa091c0bd11d6124c4ff400b9282002c28a89fe8017280c1fc89fd001627fc2a985730fc61d1409189408017280c1fc89fd128202f4475806f13ee27fc2a985730fc61d1428c8069001604843118c8509ae1b02005c00b09bb15740c643f987f2280a217c49b103d0fe64ff85570ae61f842ef894100da27921fbc1290f4e01b21ebc7b707e90e6e1fc83f709861ed2036c55702521a5c264400b940627fc03689fd0aa6002a0c0c4e902c1002e4a0800b13ee145c317846d0ae61f8c3a280bd11d601bc091c51b101a279440c86c680db27fc2ab8941001627dc28b862f08da15cc3f184dd073501ae2a484468017280c407862f13fe250428a846d094227e42a885730fc61d143f087bd0fbe02f40db81950ac2126c4fd88eb10ae214c42a89fd13ca01ac0058623200d002e03684110242048c18983b3085e10b405186070bfe002a035c51f101e18bc4ff89410a2a11b425089f90aa215cc3f1874510b2203482d400b8f0601ac06f8711001611440c084e707ae14e436585e290ab147c407862f13fe)))) (q (q (q (ReplayFast.packedGroup 6 0x123c23b890aa3f3123c2468910a3ef16ec22351f5816a04328f9c54f098947c6209849708890f1625c85690826125c21f83c491db15a447644db878e136a327c5690826125c21f864f0c2e18443e649278182249a8f7c7ab0ff5065e23f8196a3db17bc22345278eaa40ec3e387df0a4e11428f5c569087e1f328b5d16b0fbd47662a48445094215248ec8192a3331bb4377862b06e6432c0cd852b0a6a15cc2ff8452878b0f148cc47cd8b3e40843e651e98a5615ca8e3c55f238d479e3c187df20c1432e3aa903b0f8e1f7c8654e73893e39ca8f2c121073121e60948878a3bb12348ee51e388fa2b028b1c48722c547863ba86e08c0f13cc30346b18d621bba8efd14f112d477623b8adc9477120451d51db8b6e096a4c3c3b5130d4766223874f80921d3a8ebc2511cc11e763ce876ea0a3136c828875ea3ab04fc1bb819ca11f0af484751d38c360aec13851d18b6e16d426c51cf8a0613cc8c2509d88e2030484e51cd8b1618828e5c5fd228e08fc1258f1699070f5464151c98946471e1e08440a38b021408451c3827604fc4b251c18062074a491c92b123a0ed449147e58fca11028dfc29d055223e28deca55017223e28ddc4a5088546e6252810ea36f104c24c8444a36b018406843c387861fb4861804c8c6311bc31851b3878243928d8d04d132d46be27b854a82970f044ee86f102950f5e1eb87e282970c4c0a59134a35b0dec1bb8a38a357186c22251a98276155a8d3c4a70d05208e2388822a34b023c83a51a386e2064a8d0c5b70791467e1b8818aa33b0abc204519b8bf2107a8ccd0210a95465e7ec842b1a6d46562c0864a855f0ebc15751938e561c828c8c2a111e940d681a8798a31f0dfc1bb8ab88593312402982c8a31b463415282ab13bd463652e829d1445462e2a08192a3133ffc1ab515b88e603048ad5187856e099a8c2c08d0815460e089845d0211052e0a582caa07b160481e441b8762106c096518180ae0342311c04b0c4545fe33986eca2fb011c8b643df8c0a0ab40528d1685970f7c165517b83820714133517989e613d419151778b7e1c5a73ac047026d0c8627984f50641020e1ef8083081136ae73a8dab02ae30b218cc3191bfa370c16c8df68d6f1adc379517589de152a8b9c5b50b6e13828b8c5850b26187a8b7c51920e945b62dc873aa2bf1574415c82b22bd45ae81d84b6a2d315742a550c78ad20f6c16543ab8756431a47fc481091223fa8b3c3b321254596309859ea1bf437c33e516388e22b721fcc40907f2101a8b0c5b72101457e82e84e09237120448d515d86e206428adc63321394566006800f01a144d6097813500513bf600f84bf1df9207e872851d20a2207a88dcd1b0986329278ecf1d049608c47a34f1d9f0208fc78e50e9996a327c1228ca4a163071c0e1832280f33d9c7b884c31bbd01de03b800100f12016402909c903f04cc404449d893a207a847c4a7216141f62aa907c940706d487445578d2e155a1fbc51107ed1c460d9871088c314fc230439f8a1e0e7a42ac387223514e62a78538901708b484744b7827e280a1ecc55f10a9046625b811887570eac1ec474f8b7644d218fc065063d059602c81648de3157c405406d8a2201b20e8c56b0e9d06e60dc81d087a300e41e845e38a1a153c2f1467f836619fa35ac1b1031d1ac635a86b10eee1b8437842cb89720b2a227c47707aa113a8abc4b90aba45562a58461813a11821c9c1b107251eee20887ba9d9f104476751539f7e34a42158fb8a2a3157c0c8514f875a0ec42af84a5088145367f08ff1085634fa85ec51b2179452e2af90dca1cb157487250dd875a0ec42234dff9bda37fc16c8dc4a1b7437486d51498392434412790d891633d9c6c782771e6d229e45884710902229a458c8b108ee2292872c51d21c9451e6858d31046633e28a2c3b1075e39ca837c3ad075e41ba89ed13d22871c1c380889f0b3d450628d855d09b544fe28d84daa27b167c4498703119144ee6d182e71b39031e063841b08cd44e6876861f0bd61bb289bc49b100144d626b83cea267026c8325131921e2b44897c485158944b637b8ade97e713fc27786c690e3003400780da90df21bc438859e94a702e45294b6d8176271a5b4cbf316d22d641278b6ca257071c0e28356989306ec6245129a15a175a5e3cbc716ba08e45b64bc7846e09445e3512396b22e7411f8bac862b0c541c842cd8d120b325d2cba516c22da41208b58974b448c5d082471749448e121824d17a528ae51286ff14552fce8918251049a2fca893c7630e4a01c2892c7250ec5448e5d2825317590876118821c940f10ac503512196821bfc59d4be9a20215ac5768af50df62bc25e7cbcf17d1447e451889f0dee224a88ecaf50c6a2b7a88ac9150dee243a880c56b223a44548808705167944562b587032229447637a86f9220128fe51f80b911e9446e1bf8385146d446638286f914c1445e52186f7149144563808aeea227037c054511181be0144038510f8a262b0a886c9bb0dee26d2885c72f0af92f3e1d083a3179d2fa65f483a517a5442633682b08dfb1c1c37e8703167d441e02981e6a20b015c06d51038cbe170c2ec50ff80aa0a5c87f51018ad62bcc57886f715d543fe2e381e4a1fb17d42e68650a00f143480350fb8bb243e63d9876e81a7015c06950f78ad2) (ReplayFast.packedGroup 6 0xf4c340840b05360db2012c47f1041006e1b889fc8027157c0ca8013004a1b4411091c3003620f44b281b712e61aac36583770e0e18ac4c8894f07b2129431f863b130a46b4060840f033a403c3a887550ade15c423b85df0f8e25ec22b80270a3e1d9c1e984050f0a262200dc01b0a2a04ec01282210da2004c319855f032a06dc1fb86ab0d9640e41b982d3160e153c0948a170e161d0c3a285350bbe1f8c2639061076611b43a4844115e610542b1864b0a3e2cb61ee8404960f2cdc3838ae685a70094009801b0d5640e41b986d10d9618cc11083f7032a06dc28a813b0ad6157c25c851b0a9617c420784130c9616442e586c70d7e142418882d303062bcc4ee856295e72cb43838ade8ac7158c38392148ac7298c2b18b0e85a7157c25c854b082e145480e819503260d5c090913523da059450b870b00be0adc3a2852b021a1f8c23690608037009411086d10ad6004c3198195036e0fdc252801b0d561b2c579903906e618ec321863f094a145409d855f0da215ac80e82d3067e2c1c2a7812910f2285c34a87410e861a4c81d85df033a131c1d984430c2e1b8443780c111792c1e52d8b25160e2c46060919885a7190c25285150abe1b442b5901d032a44ac0c981212106413450b870b01b61d0c3a2852b0bbe1f8c8308b0710f2131c34a83b30886185c33a86e1021a1dd402082d3026d2c1e58384771649006e00d8025804a004c4c986ff12e50096009802511a5284e195887891a71bec37f8707168114c689e88d2829704a429c4025802618cc29886af004a131428f80270bc21afc193869510f2284a012c195036e004c4a383d9004a2bd4597847707aa299428a813b06f603040a540258dfe2b7c23b8a470a2a04ec1c380248a63004c0ca81b7094a18cc1fb8531098a1d9c34a8879004e284e57386ff1671009e013818313b91d9e28f91cf0d7d14c64a383d90a621d9a1ecd14f094a157c1ec476787ee129428a813b0abe285c0b08121025201a48d18a130dfe1d9c59c4a13894a2b9c3b3c767227e0af41e38681021a42144aec7b50415251e44d85678dfe2352298c7450fc61d0481d853115ea2af4597900908ee14ac8304531a076145409d85670dfe2b7c55383d50d4a284c29887d4898b2b2437f8b1087ef0cbc1958aa68627403463440278942277418991c7025e15248958026804b18d4060920a80271c04382801312e2004c1fb82210da200942a987050c66157c0ca81b712da257441a8947094a143434b813f0d561b2c1c0863f0c8618ec8d6896b081e0304807819d08ee1d444b385df22ce1312009c3f70442009438287010c66004c572905f1549004e1fb86d10ad6009438286330abe06540db84a50d561b2c31f86430c76004c579c51f057a023484990b90d0613dc389401384421b44579840f0fca004c8d64af382762bcc195855715b2290456185638182158a579ca9f23c62a6c2b1c477201d0fde37b870512ea1c1437d813b004a1bdc3828633032a06dc57484a50aae0fdc1938069057a1a043418211041e186c8b6903100961d22012c7050e0200942b1801b12e1158e01286f70e0a25d2013c51b09420f04013407f88fe02e428986e707aa1f7c29387830ac5009625c87050e02157c09d807f0ad61b442a5840f082a104c906801b15ba1aac28d86cb0c9629142e580c1201e11b48c291dc803715ac2af86d1203a088400d818322561b2c28d863f2435006e2b584b90da2152c209901d032a277435586cb0a3618fc90e801b004a054c4a0414b8a4e067203fc6f70aa61c14380855f00fe48348ef8af311420f14252851b0d5e2b848e491f502962b2a8e4c3270d8d01fe37b85530e0a1c04319855f241a477c57988a1155212941e2832b15c247d456591c913ba0f04203841700fd47d628a813b08ee0f542b9831b0fbe01a481d87830ac60af48fa52258b7a1a82911c24b19b90abe35686c6804f101437882ae802b009c00a8136a443047473a4d7b8b6a1a8264ccc9901d635ea904c4bf097a0b52319d2090c661c1c90fc705152d48761b78766a35b15ac368901d088a11042db87cc8c67065490481b70abe12948a786ff0e0a2a64368822112b6470c8d68a6d146a1aac3658515065a190c90e8a8b018206748cc87510ea611dc2ef87451502058428f80690d7e101c34a8632a43b18fc2b5887d151e146c90dc36f24331aac35f5203a076030490143d98e92104c8d791eb0b6e0f620a5d1c90a86052a904d209242f29e43808a7aa42b11f45235209a42648342af86d10ad6407443a8953145a1aac365813b0a2a4824315863f0c861d4453985df0182432c23b8a6f0a3e1afc34a836f212618cc53a46fb8df62bd43808af28df71bec37b8af0a42729f437b8a7aa4231bdc4b9520f8bfe1142906c195036d45ae8b590068dcb11fc81d878310421b940cb4633876647ca23ec47d018218cc905d0cb033947b62af9035097e12e42a29083026e08a402491eca4131aac36886cb2072190c1b990bb14e5478e51b80c1153d47768f191dd158d478e24691e28ecf146c3b351af8daa18f48d748218f0640ec05c819d033613a44105207827606728d7c5690826125c8d78c88a40b14841f18178a4070dec0ce501d8976407203fc07f2269480648491ff88fe2b028fcd1f91212124c56351fd888e110c20984aea3f7)) (q (ReplayFast.packedGroup 6 0x245a50fc22b0d122a0c71f85b9184a1c5c015804b0086287c1188d9f1c92308c0758c9d1ca6130c8af890c993b16e431286270ca6164c35084c1248a393250fca831c7e3094021804b00561a242dc822b198e2ff450f8cd10c4a189c32985930d4213049228cca943f2a0c71f8c2500862ff40258cc704561a242dc8717193a130c72e890d05520ab40788cc915ca19cc6678ccb0b86287a72ec6950b721c5c8af4e3f9c7e32f41168cb89c7f090c1188e1c984b08ac8b6868895071a241158e3f197e08dc70f92411506012c8b64a83845608dc70f85b90e2e368401a86250c4e309473285931cba130c2ae890d014a1cec541801105d20bd472a8e5706720b52612c5930ca64214350804b0086130472e8c251cbe49162d383f1077a490e8f785dc89971c5c2655241997e08dc70f822b0b721c5c0c644cba10a1a8483e84cb21851a269219240869f130c01e81170d120ba41a75243a486092c11f8e3ea487393c1188e60a48332fc6668233197948b6045922c945f147c517523f8a3e48f635783390d8d48ee2d983bd13f327e40dc5229a452158a91cc3070a1148de099851d02f148b6291922c95332a64918d23114ed48d61ea847b08a948c64079230a4671aac228845307a618ac28485470d9548c654c922f952a1be4549522d867a05ea54cc80f14fa29ec37f8a9894fb1bdc53e522b8e0a2a6253ec70514f948a63e587830c61489e3559038a44718d42b24abb8d56411255ac24b18e91c2e094870a954b2a9455d45f38be6107a552caa50e0a2ad290ec5810d421afa90dc68d0a951c462af87110319485628f840aa07f157c8ae48d38b4e234a2bcc6d1071a0d52187c1dd14d240fc2bc830ea41b3cec78582891b253d160d881a88fef1fdc0f24c459e8a0fc4622520b8902401a04ec09d01a947d665f80df184947ce21590f2a3d347a470f51ed847e3a628e6c581239947a671f8237197d47061ff805d07cd44be2d891c0a1b317c422d841ea14f190c3655091869a40d27cec6950c1517fe31885130aa217fa405cf9d2122202c78c4f9d9d623b741198e9e9d7f0be475f4f8b85c60b5a764cec905ba0bcc7604ec99d960b9c7c5478b86be0cbc094878b00d9287e01785a507e2130c1de8173a3de176a0b3c17302ce1422495c349206916b62d682510f6124a63048601143d2436494890c8bff17fc2b9492992521c14495415182a2167a307c375074e0d948ef41998652183c0cc4e638c2e167a1ebc51307aa11dc1eb85728df71fb4828421f8cc6087a37ac6fb15d62bbc37a8aec9c6b10941f783ba9c170b941748e309bf31c145114d618c36110a6abcd571cc6429c6b04d579aae0a1414b8e349aaf356413f8d569bdf44bc4874dc5958a11ec56d4db59b6a3e746f782f905be37e26dacdb51b8a3b841748ec09b8b0b8417d8ec89b6b36d46dc82e31b8937be7ce8def05ce382a7cec2fd05ee0b947ce50d1a1a24364129823d19a9439e01990e700e5478e2d481d2a0f30cb483c51df8182473e09f819c8fdf145c3f751c98aa2122483051c7836606a24f7c9ef0ac546be09489ef00d946ae8a7918587f212c28b3c3dd0811453e28f84b0a24b006400f80d4a1cf44940dc50d78422082402d81f0a1970e3481c90110a0e44cc0d747278b4e0fc403b87270775431e2af8413092e46aa804c051005a037c0394fc38b4e31241dd87ab0ed13e460758c28928340244a04519a2aa28121e1c51907850b5e16b8ec91f3a0bac7c842d785ae3b8416c8fc285af0b5c16f8ed2a1630cbc2ab507da27e1a82825c095015940a602a827d03c9407686b901d193e00f4670501d806a00e46de4db79b6e0ba47695009a012407412082431a7540768048d17049a439a804c24f04a2091468649419282402466b825321cd4026124922292833aec67382471db90a06140894086171a941854ae989722ba2634d029218e2ba625e86a08d93122436484b6959711fc0128633128f1f7c0cd470d8da21bb2051c3a90ed21db43d5870d0e4a0eec0518072922b00b42d1842b11a70fc41dd483d84ba45b20b7c05f00c614240b7851b2099208606e91f9158a124457545f98bf208a23edca470e0229123ebcaa50e022a9a3c2c87f0d67051c35786b28f031bdc55346e586520e9a359c33b2161139627286ff0e0a2ce2272cae70dee2ba2262c4c50dee1c14565419b833a066c27291e88c671d5486587c709c61152316c69f0a361f6a2bfc51f0fad15be28691f285a31acc16845638a1e41f21cdc517073514be2b4862c8a4f11bc3c0444988921b1a169c513091e02e416943d98d1e1a821b6c4f10afd067e3838932804f1b443654013804e203c009419787a6115a03fc6ef06e602e423f919909ca138c8078535033d009e01388d3004e1c1437d4027802606d4013819711aa235c49a807f165e0db46058abc86db11fc05c8af5027e0ddc0ce80250fbe401c59c91b3098a144c169c3d50a4d065e0138013032e251c37f889f00fe2b7a0cbc027002606d437f8913032e302c553419788fe02e437f813f0d4a0e140ce86e50fbe401c57391b3098a144c2974027802606d42a987050dee228c48a88a100fe2b84013813f18162aa203fc55f0826125c8d7864f23d616ec3f440278a4602e423f807f159612848d98ae9200e1f7c3f5903b0f061cdc0cb904b0c56) (ReplayFast.packedGroup 6 0x223644688bb0e0a22fa50fcded1bfe0b6c1728ed2943b16642ce85870b2a163c89e4a1b9436090c11b8f1a9437343c1168cfc943317bc0584a1599b633e411c8d3082fb13fc27c817c941b18648b242838b4a0fc41414a0b8b7a0f624fac6250bd218842c085b713db1d2432549df827a41624edc0e117f926766858cdb045a33e24a3c2bd0d0523be03788ee928b06cc8a849438a3620220a1c1431e89149e35283830a4d23be19783c491a70cbc0948a168f5f145c3d746b7871e1ada3c5d0c321090c7e194860e8503140c35489da84270c7c109828085a702e41698025128d1c66283900b011e036480d47098d0627fc340407f8e321c2403f86c08e131c243c5800b244e0dcc355807f2112251434a86ab208a267430589ec8f171c24510807f0d5627a2364c5510d911cce01988d28e131c2403f86c113be203c4a1878b11de009c005862b0d5601fc39982a30bc2190c5058a1900de0f5405d847b01ee2d3422a49f38d5617824f7c6a113d3146c363478b901e250c03f800b0e660af46b5851b143a1e2c108806913d20cbc8d7478b8d2a07243c589e893370e048ef48f189461112430cef71aee0a2478c485f808204da1e2c12913dd0e562ad83c482bf0e540af47338e6628943838a288e671c0c6fc407f8e3201fc9134719944e002a03fc73306e60c9c19c833d0016287c51386ab10be27b44fa8a250e0e1454514838d133a1b44386862b0c86286c06091df00fe46643a988f108e211dc3a28a15141a285c38c81291441217e0058339067a289c50f87030e0a288c4f489f310be486428d905f1439217e00589e910be2184355856b06e61a541c6870d133618fc3058a1d0aba0dba513ca2b0e0a1be45134a1f80162514382894293c304a4914497d8aa215ca3a6d1e70c611cce4f089df0e131c1400546a380a20fc403990a10bb919762d383ed0cba0eec2ead1ef0ba914b62f486750f3513ae5228a5d0e0a298a07ac97d143e08fc07a8cb8896b484c53b40f581ea287c11f8b89198d108e0ab802f00e90eae2e185d90ff207741458c48858b08ac15f40f581ea287c11f8cca81eb25f450f823f01ea32e208cca770df22a5207ac0f507e2046450f41bd86020b5207aca1f047e25f407a80331972046608c823f04022ff208cc23f046632fa07ac97d143e08cc11f80f5197e32e42e2811881eb287c11f8233197e03d450f823f023225f450f823f197104660f98cba81eb03d45c78a1f047e08cc4be811881eb287c11f85e5046606f44be821505120a2c07a811997fa32fc1008cb881eb16ac1d48053184a1fe43fd87ff03ba1d3438487ab0e4a441c25a8e3511a60ef403a8073027a0b1435186050846144409280f50e661cd43c1811908a614b41d584ea984b16ac2ed4b8f8b8a0fc401985ab1f86312430290fa943f2e3c72485ab12fa38742fe8a1f040207cc6118e5f19790a0e01e8282971f25f470e8b8984561a9a50fc5fd0d1125f611c825119790b3608b82cc900717143fb4175943e05d45c4897d046e308c1028b8912fa08dc11582511c9e1b045c68b8f10052e260ba8a1f17120804616823f18452e2650f81ff0d8208ac8af8daa92fb05d450f8c2112fa3872541c04513c925f6102823f1c5e08ac5c58b890d82200e2da84d30c4d16c657d8abf0e0a2bda269c5930b6a1a842ae905282eb287c115806902ea20ac2d8823f046e38bc71686250cf238ac07683f312fa388c2698e29080e2a0a269c237045608fc7178b891716134c2db86270bd6164c3128679184a200c2ae91a1242a147c6cfc5030d7d30965c58b8920a525f61f980ed0c4a194c5c58b890bba1fec3ff87ab0e4a01dc0ab8d9d12fa38a4269c5b722c2189c269905292fb00b421388d28b6305d4415802d143e08ac70e82511c9e16c46cf897d1ca6393417e91e30eca1ecc31286530cf217741f98e4a92fb367c5c68b8f0b6a189431386530cea19e42c985eb1c9a394472585a90b860fcc2ec87fb0eba478c17888031c8516c60ba8e1d04a2393c0348a1f045616c406c8e490c4a19e472684071c960fc421380ed122d16c63608a1f02ea38741288e4f1ca639344be85b11d1639242db84cd00920f341f48c250ff61d7489782e71c82047474851778b8a441a748c6bf0d5e1aa416a4e8b92fa0ecc85e497d82ea387472985b10456287c1288e4f005a25f48b08e491c9a0fc461287fb0f56234c2138e4b0cf21892612c5db0b8a07e4719497d9ca608ac50f81751c3a09447278e4305e644bc3b287b31c9a25f41f483f1234239224bec5dd0ca60afa415c82b1c3a0934722482b847608dc712417582ea20ac3118a1f045625f461281ff0d8236ae2dc8627193b164c3504c25847e188c01680691d1607fc6d58e91184a07cc2d38e3b0b8a014c2ed90a100e925f6115897c82eb20ac3118a1f045605d44bec7170b4216e48bb4175a482390c41586231c9200b40348a1f0456367c0ba8157248a32744be8e52a48b188c7248e4f0b5607cc72f524183fe287a4bec4c3121a02944be5177805a07cc72f823f1d223a2c6128e3b0b8a014c2ed87fb0ffe1eac39283bb014a01ca72fce4f1c9a3924719891507e217140b9482b9cbe20aa8afc5bd0456146c39d855d2185397e115908709b939760ff86c0984b3a441f88e8a905708ac28d855d105645dc26c4a83884e))) (q (q (ReplayFast.packedGroup 6 0x862175c05101ca01ca103c32709f213b43628207176607245128bc5048a289410fc26b00fd081e1038b45000207ec5d74207840e0c9c27c84ed0d89081e5ad81d3144a2f1427687e5064e13ec034817916f2055c0e4825100fe09ac15c89590cc62f0a0e9c2eb05e220545dd40018002074c17582d917760cfc5db41d3858e2d6c00081d30eb61c3c103821f06b612e425f853d032606440208169026d087e5dd8b8d03062de419f8bb706061a6a103c1d3043e2efc01f87630e4a1cbc00081df064e2d14029857b159601cc5bc8b8d03062d141f78bc10af600fc0e484b91776093410381070dd624345b983b52095087e3b287b30ec61c943978001039212e45ad80370eba087c5dd824d064a2d14029857b00e60fa41e5842101650c965e185c5064a2f0418283e921a90c162a284b90a7a0c12192c4b908060f2c21c826f00fd087e3b1872516b61d743b287b309720c9457c8b4508061efc5e18819087217145e5821f17892be600080530af62b2c40acb790fcb060c5c6457b81be15ea3aec001008a01245a28b7900a6055c56588830af703ac5b98b8d0dd62eca192cb5b17820c940228049168a2de402980ed15950c965e087650f66151425c853d1786171486a83e9060b1f941e541d3858e074a000c001058f16a45e1400180021da43ae84f9064e13ec0ef83250af6074e0e9803716b5000627c832709f6077c192857b177a0c14163870f0eb600048318bc2800300048f18bc28af70b649048bb6858f0b1c2bd8af9102a2eda57cc4f9064e13ec0ef832524110b1e5de830509f20c9c27d81df064a12f425f81e7000e0b1c16a8bb6858f2ef418282c6846b093c11a8bc495ef13b48ba4acb80620bc40ab912703a508be1178d3a951f08ac119871719452a065408a8f19ea08f46864a8f84a608fc78c4a819a2e3c8411d8f6c94b3472c8a382311e6528ce8e58f62945328a4121824b04623aa2514ca2719ce08b46824a278466091466a4a258b6a2ba24fdc5810b061922249c48f09262be2412c4b922d1143e2878824924f26ec4da86f713711bae0d289270dd622dc38646eb924e03f40d286eb101a06da4cec55f0fc925364a6848b090e24624a6c91709262bda4a0c5030dd61192493c0fd034a249c0db445f8ad213dc22f854a924f0694605839091af157c22248bf95920ed457342d7917e3b2416b48c18032007c06848bf9f1628a245dca8f076a2a0245bc6af0d560e42459c34d0a9522be69e8edf04a23fba455d11b1a2122a64ce88a91d5e08c474e48a9848608dc78b48a79c7e47a2131c263057d22968de80b7124d223647586be877b0fc41de48898cee427a443c0331f851c9e0198726907f00fc41f4883805a44421a7c5af069d0b4e23d82d290ef00fc91d487384861ec205cc0b915950efe2d983be8fe309743f842cd85d20b32230c54508c1027e04f919a8bf3027c2fc462d8ab618b2436d145003921a6151829f00151d9e25387668d0f15543434867811a42e21dfc03f077d21460d9818a909b08240b8820a90931ab484448478b02163435689ee85a31b4c1684845928209c2420cdd1046e3292138c27100fd18a61ce862880eb055c03a425b8abe157412d483f8b6642ac0dc45ad907e42542d6483f806e10a407180ac9073298c5198a59129a417c5524837848a092c65c44db8ab6136a3d2ced10496336a3a6c583193918be6d98c9f1b86092c03f41ad813606b22ffce8d08563a222cacced1a320a5c649453185ca289a273c4e71c7a09e471944e784fe09cc72844d5811618ba1d6c507208900761d6801d111a135446684e7071621b44268883027e030436886ab118222cc208900f08da11bc83788aa89cf007426a92271199135600e8893003a22fa1d6c3ad003a232455d8a24875b224c00ec88d0b2a163c42887a5075a139c3a685311576194400e80238366135200ec58f003a07c40d98abb0aa211c445d88af0a2621cc2ca80230bfe15cc3ef87831d9e02d414882971aae38cc15d82288a632aec2ca85990b3a163c2c385308e9b1b8c44f44e78e9a2aec45b43ad908221443d289fb1176229c446862b075a21242ff8846875b22ec1d688a50a26229c44684e70e9b1bfc44444e7916e1aac3688868875b22ec453888d0c5622ec42283ad0aa243942ae913f0242139c443874d106d139e2a8883f0fbe1f8c3c187450c62139c41c887709c60cbc50b483fa0c21c1441f48458ca621143c187df12fa401c28988a8908b18ac45d8631213a219a417c5130c621e0c5a647a5911a20bc46b87a513f618ac4468b110d5640e41b98acb10892c462ca858f0ca127ee013889e81e71fac39b80f29083210444b870511a1235e55d889e9067147c204482f905e1c1441947a581721e92451c55b227d2146460889e908b21443828844913f235c44f86f711452306368856b076212ec4fd48418b2a16642ce858f0b0e450a3d2c0bb108111462528d60874f11bc20883d50fbe1fac3c187a50c62114414283a690d32c4443448a9918222ec4544c258d421b0250fca1f1bda0b741738db6969b1f7c4be4a959b0e362c1818d6e945701fc8a490d09437286c7598ea10462337a514c2d714523afc7644a2985ae0bbc7644a2785e2399a512c6f91199235e38286ff11ad288606a81a892fb11c44be48bf8df2232245dc4a720dd) (ReplayFast.packedGroup 6 0x92c7634bb7a19e43325d9cd4905d2349a5d7c231047e3d6c1748f8894130fc45cd474b92b22822005c27d0e96002a5cdc0530b8a428a5c6c5a5062d2de679f82851ae51a8e01986a284930ec41244b738c82036a159d00305651c7602984270e392d6e1d783b108ca0072117c22f00fd2d362788d9e950344cc2fc84668a1f15542874249875e2c4400e422f950209245a68231045d2d361248f3d048e3412124c249049608cc67d4b4584fa3bca588c49f08cd2be6021916c945303d47274837945220dc7178243199928a670f91d7197d1f6e51487da9597010c52cd0850d8128ce1258f1494133764503cdd10496328a4ffcf231a0e092c7a6495992b208c411f8de892b332941198cb492ab45b43c5ca59146513663c584d88fb71f6c4aa825123d9255666b823919e9240e67482311d55237646e89031bba0b947a7490385e20b646ed48dd9d5e43c46d9480b9016343a3d2c7a51d5d221e1188db091070ed424085e290bf10443434815853603c40728c98901735041228cde900f157450540cf819e317a3fbc5490dd211aa3f2c55b0a361362079c0f3200d1f6e5148ebb1e4208dc68b45ad84a216b23d4ce1b1c4e0c2471047658eca1ea4750823f19bd1ea6128823919f91d966a08ee3046e3d0a3b1ca15047e094474e4761830606aa28cc4f90a311d7628f92188eb713e42f887928303145c3db874503020fd239ec05708ba03ec393c09b01a91c6e390872b015519362b585690c990b2601682c88dc32ba435f46cf8a360f3a32fc6550cbe290a362c07f0d3703d46668e4f046e38ba332c51b0a11197e52e870314bd17fe2ff8cc88cab1f6c382870714c515ee7a48d45046e3b9a2bacc790db231d22a3c6cd0d9e1b8485b44bb8a361a7c35f4403964a190c59b42bb857601fa1aac70513550cd63828a90862f01542e2827d0fed0b1e2de877684d31c0c4e642658b960f9a130c28905223c3a11ac2670433423403f42078b72082a0eac269101601fa056c25d00fd01d68858762800f12f425d89fe800300045cd800709f213b4022c2030d8d001e03a8bb9067a00045cd8045168a001c5d98bc316b603ac056822b04ca2f142d1866503aa2efc1f889150856400440387ff0aea17620eac0011736151425c84bf0a7a188c408804b088a04dc25084a316f223744818129121902b65e1800117362d1427b84ed0d4e2efc20483f103aa28948be8bcb015a2de20eacbbf16b6001c5d985450a7a2f14223824b140d02b65a28001173601d45dc86a7177e0fc40038bb30972130c1418a090f5207d40ee8ac3175e0a74624407596b62f0c5a2800117360114193807516f2055c27684fb02f2001c5d984b909ee03ac056862310221a9c20582650942128c5e2866511b902b60038bb3168a03ac5e1800117360114193807516f2055c27684fb02f213dc5df84090e4e0fc42158955178a0bd45128bca80eb12e425f84fb09da011c09b818302f5011600380011736151c25e84bf06aa0d5c16a8317061a011410784b9097e14f4021813702d20642022c53d0325001e0038b4500022e6c0f98baf00a62f0c0228b5b005a09845e2825f0a8e12f425c84bf06aa0d5c2bd82d50602418c3b4876d0f561c9448a8073177e0fa44084045800e2d140008b9b008a421c5bc802f03e607fc5d78bb91786014c2e280ad177e0fc403a871f03ba079c180830313ce2eda056c0010d4e2e6a022c001173613e427681ff0d89001e00082011735000625c84bf00022ee40568007040e2de2005c5c52051001e0038bcb001607240228001177208140564045944a09aa01dc04523b5001e005822b00762f0c2d482fd03aa02b40008bb9000e2efc10c8baf040a2f0c05680450eca1ecc00581c909722ecc11a83cf07d2100c0de866f178108d62db826a843302b400081fd177106f62d4812b8b8a1762003c00b045600ec5e185a905fa07543b0873d0eb607740568001177212f425f84c303fa2ebc0958007022e418c0de8bb6815b0cd45d98b45006200045dc8bc30b5208d43b187650e4a1ecc05680dd04320fa41f9806f17822d6c44182c716e62f1432a85d70b8a197a32ac6530caa12bc22e8bc884330cd45d98bc3168a00c411a87650f6616a40008bb903f21c6c5d740ad968a00c411a87630e4a1cbc19a8bb3001608ac0008bb90eba2f043f28bc90d3619dc1f48b5b04321084056809516e60404833421987d2086425847e580022ee45a28031066a2ecc2d482350ec61c943b287b30eba2f042e187e5058e2f1432a85d68fcb170c32d85d88ebb0fcc34dc07300a6197e0fc8bae866b2d1432f8bc1006208d43b287b3066a2f0a32fcb450536197c34d8bc28cbf2d1401882350ec61c9414d82eb16e62d6c075807300a62ebc5e18bb3001608ac0e48b5b04d63e345e4865f215d1a6e00581c9058e09aa19ac66f07e61772163c4b907d20fc45df8439234108d6005822b058e3ff2103c16d10bd002e00584f90d2a13b435f41d387e2221a005cbcb144a2f1403f825116b500060008bb3040e2eec12081c904ce01fa000c20717760e840008baf03a62f242e681c3064e12f425d84f909da002c2f4859f0b6a1b12005c207177608d40058bc517761b7415c833517850c9633a85e90c9508660838b8c83a7074c0008baf03f62d145e180310b52170c8f187650f66)) (q (ReplayFast.packedGroup 6 0x302463a842b18dd354660480ef00112486490891118cf0e948a9426d981231d46338c6f074a10ac56940e581ca30240708c12845f09b41174ab5956a3022072c0e501d6325a69fcd3f04963fc263cc39d1c5927be36086cb0d561b344f74b7989e21afa1a7cd951b1e35446cc8d810db20d3a2bacc6f217a31e42ba84c315cd291e88b8a468b67055c6a8427996f209e413b8d96837b2444569848915d500fe2d9803f077647bc0de4c55a1fe31540dc41e99e0e07a47824b078abe1e6241fc3af160d18a61f8883e85d70fc417541e9837207a431449fb8bd219d412c90350da227ec310471b805a025438d90089e8b17342fa845d0f6a088432842eb8066169c17590a12205245e48b84938912124a6b0c02d1ac2464c1754f43812a038c78d491b81da109c8794917922e121c48d417182e205b40c54f1b87da109c2d390f2922f248424689169ac30254889499f9ac20cb44cf4db78a22234a64ec1b501160cf4303880c98d702348599092949f190c0134a4b8bbe143a51fcad115c60ed45624a23a31e2bbc1c28aa29343293c52583b514ad261e3218db6923f120c48f490b930e28fc05b80c11215261e47189b1017626824bcc97f130e25e249ec1290a2241da49dc6ab229e31aa49cc93b127a0ed449c4a11937a0ed44e546018c022cec64e8b1a8c033c6c5118601142126662c289989d9734a476582371e553c8e6948ecb04a23efa78dc6030c122c626dccdb91c1209446554f17a3a238ca775ceeb0c06181456a4eeb95e218245694ed394e20ed45374ed1958e0ed45694ecf9dbe34f411b8f3e9d933e446614e8187e63da259ed07906ea2cf2722ce810516391275fca31054624026f6c1d91bd91e7624c810c8c733cec7e982871e15179e0ec807e8b8f313c06f8d7683cb179c02985c7051607943ce86389d770a7415488f6940b10ac73c4961940a0eb24afc95f076a25822fdc5fb0ea93abe14e860e82fb405c0be4e638c36398a607c545181d3a8615e91a6944f092c51343bd8b4e0ef22d6c0950b59222608088889d3b14f40c846f58dfa1bd26cfc6d11b3d076e0d99042806300c40ed48738b5221ca230c54308c13a2e31f863b0c8600742cf4e898202216a737c56b2465028e01680a282fb05f411442818d5a0a02731c54123b11c2e288870a92570dc44954c0f8a7e4362265c5bd09951c460d8871093b7303c8fa80e513b5397e03481588c7b105c3e645fb8f8e24a220cc6350bf5089631e8225083124a620889289ca30adc03f4e4f875e0ec45834e4d856e04220ccc3770331269672a8e6505ce387a4cfc32f14d50de61bc899f1349392e38286ff126939264f1893093ab007424f8b5a93a3146c35f492988de1fd22adc51b24790df61be86ff13a90df61be89d089cb24a403f43b789ca39220cfc705033d054625c862d0ab640840a840cd89420eda063c0c70199139637c84e5166539262728b349c8722b441788bc94a32954528882f14992c7e72187070e0a2c7a721cb190e062c6a71fcacf16621c0c5994e3d88ce007226fc6a709bd38d63818a92965b128c5964e33a0a61882717c61b00fd38b61d28fb68a4314848d24e2b8d5a1aa450649d58e0a27521bec6f9139d0de61be8378962f140c58b871896430ae403f49e38df224ba47dc705126923ce47982a30552278a479c8f3053a23ea58ecb1d0df21bfc58d4b1d963a1c1459040778bba428403b445188a201fa714c695064e1b02713c4f50a0e1afa70dc51f226d37fe19c86c0957b1be455e4ab995721be437f8ab6957b1bfc4c64ab9957a1c1455c4df993261c144c7499f86f60dd44d7437986f221544cf4b3d93e21b920bdc3790dc901ee0a2807b02f51bf637e91210e0a1be459e4ded8b02435a616c47918590226044820a9bbb015c3934a0581fa28126dbc7f70dd91dc66bb87711e312816822838d140936ae6a68dd10512371a6cfc38d06b1362e2d383169aff35fc737421f8fb6087a0cbc19710cd35fe1d28e588cbb170c32e4d6f818211dc8cc4d6192ae0ca44b14d578cce3da2665c58d199534663bb86ca99b71c0c4974cd99e16198c7864ccb8b26192a664c3f3173509a6664826893231c1c382899099931c1c38289d284d309a44e74cc7954a1c1c3818ab6997f01bc23d80f68eaf04f419683790ead17ee05d9234883310642fd4cbb828a05ea64ec60500fd2cde1ee8650925324a43028b3699071aac635d0eb22711ac636086a90d41151e2a386b098bf15042a48440985b03046414bcb8c22398a58bc4a1011e485258ac5f50b961942583c46b003915e68658578959f2c1c382870115c925b64c4870512d91f9e58a8ace875b0eb43f345198da215b41c690450a32404258acb150e0a2c5a5e4cbc917963b6c1298ce49797093c1288d389793351c775824d1fd1285604f88b288bf0d2404f854a813b018c27b854b08be02724fccf79034a35fa1dfc9f9077d0446020810a819b03340d9849f142a092415e90b502212f1611f8c6a97871bfc915497592ea48444b74bc189ca2b8a50ac1b317811d8e3b18f33142a08dc7684bc1819a127c5df85051622104c5e048cb918e232c37c8890978316242cb902f0c4e251a5dfc0cd03512ef65de8bbf0482090c69f4bbfa1c63dc25decee11d7a091c6744bbb85fa3d72443cc9f110e36ca5dcccd91d5a) (ReplayFast.packedGroup 6 0x49c10180d501ca2302155c55f0826191c4fb8777097a1c82136c07f04da0ab4155919084db230443484ea802b00bc44c856f045e035413688450d56005410186c709ea0b2c8e39227011a417404580dd04061aac36384f503ee146c3608a0b06462a942de8acb0d423e2c1158775074a2c7c17f84251f7d0b2e10186ab0d8e13d40fb851b0d82282c1918aa5011603e439e401589d609b442285f501ba1aac2b58015067207d419e8aa50596043491386e91242147c82b809f0c96209449cc58d2439248682e84a908b620947c58b1f1c7e0a7447983b505fd0b2e2b580b51576489c368837322ae188c16584071f162c7c1348e3f027e06743a8903b0bbe1f7c479920b0a1e2cec34b8a9091e72c3c3828b08859711744824015912e09b442285f503821aac2b588f3021204340d981b508da1b1c360820f0a3e146c34a85bd11d61734812877708b600545028c6715a60b2c4b8477584420d2c55287750d2a28146338f8a91e708843da820e91c33ce41398f0890b7080c7ae426d908a0354136820303ea0cf442d48c1925a067c488485b957606dc0c58c29198639fc02381e3049603ac460807084db035435586c70d82422427a851f0a36453c50588eb12423b8413681f706462a9455d81b70e7b35fc7c5472191661bba38fcf971db20b94702456f805e1bd206ac6690cda3fa2017c899005e0354422822f0d060d3e252855f069e17e43538446869f203c141c8db207d0356341822f108a125c87e85f5094a049432885c9101a03548218127908e1b0206ac09b0e7a216c06a801b041e15b482684b902dd0496092900110d2291a092c07f11e61bfc75d402f9132211411781250d06190c32988e101ba241401781f7020a080c565822b00e339f471b860d1ab900be44c8845045e0494321868311c22414253905d01ba11b42fa880f0d56194c3158109036615bc0ec85bd097601fc1108fb704522ad469f92270da20d2c841834f005e1f9c7168b8d1fd2092c69c402f80a232ac017828300e601c40938949105e1c7a093ce2d024e2e347ed471f95b21c1459242838e3e1c8438787ab059a0a0c5c68f988adf41740e0863f0c86007440786ab0ca618ac3bb85471f860dcc2a6855d030a25ac19c81f50696478434a856f0fce25fc4d88ad1137e182c542456f995624e42b7894902522a244d389ab20e628c24a4cab11646272452b813d20e522ee5768aa314ee417c571456fa0c21f7c3f0903b0f06177c2b7870514a20a7417f8a11117642743058b248adf25240948ed30add25264d98ad91482266c5504939927225bc4bc894b053a0bfa49cc96d200e1f7c3f0903b0bbe15bc287893912be25dc4cd894892d71b0434a8a0522a60b2c1d2896b12de20bc4b34a058fce25fc4d88f4915a226fc542813b216126c60a58a710e0a2a1a4bfc96912fe1c144c049058bea03ec7a248e1913221140928643101e1aac6e590df07d21d742f085bd0406236c0c58717045630a46618d611ab9236e55d81b68f13240438289048f0f1c1446d42cb9b02454a00ac5bd0382061400a8af72035053647088df0dee236a092c22f108a226434181252006147c24d85f5038205342df804b04b61e4c39d86bf01b2468a0a6c5f50ca2147c8b38203055d020e2fa872710b619440a680830ada17241658622873f0b3c1da8bc085ff419c7ed4125908a417444c8683045e17d4329862b2052037424f8c9d016643f41cf83390406281408481b320ba18ac32885810b1a0e4482c8327016641740e482cf12ea12d428b81250d2a1af4350855d2186414409082ff0f0e1e243c1821b0c62285c4d84125816642f480b81210249281607f8cc3140a39fa80bc2cf178248a456d8ae1a25a2b821cfc0dd08da083c8a9806901f604141d2811503160b3c5e08121076a0e7c80b90679b1e18347835059873a3f4c6c68fcf0d4631b2814c84520ba1a0c11785f5016612ac86286410382400c82c85bd0b3e1a7483383a522a6080c0729028a0cf0b3c5e09001076a34d40708d8ea0b31b04821c20301ca40be80090299c96392280dc7930b3e1afc25e921a990b40045e082cf090a321280bc3b524523f743048adea01715b491c4307860e06a2801c89f119a232437c911ea00344544894ffd8b9219427f8c09b034e036a28cc51910b53d1600e856b038203fc899809b1e8a062c0c883ad03b2083c29e80db102e05ba7e1c643003a15ac7458547097a28527dbc22103c1084e321801d0c7e18ec2b58e8b102e1ddc25e82129e2300740e091332136372e82280d685073c2c7888dcb05063c1a5a2cb451ae609cc6b64b4584ee2d127c8cc1304ee3102770c0f101d634da468c2090b9a435a462ce951ace3b6c5c68ee0912f225c468870511892c761f88f6695af43e462440b3963a2b5a057c77b0e56000e057800301653e2e572897115e2417c53c4f798d961aac3668f5c9ee300b4039427f9a7a09fc6784f5d8d8e1b0428d92249e9f13c42798e098ba6280244ec0d90d7d226633e857d804e1bd22bac09b23690b3e2628ac4824f32ac261914c824b2f0456b89751956453409381250aea130c69a8fdd1b1e092c36c8051012a15f444e8899059d2b5e56a8ad70dee2b426c0ccab02ae3602655ce09195610ac7014f4995da319c58d4e2d9e223c1c2618dca9b331bd48c586ca9b03))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15400a81f3014d079e7ed81dd87e631ba053c055002a029c33b8653040207fc15c807f04da3f8c0048fe51e123eec02985a30b8a175c3fc81dd03ce0c0418186c113ce3eb2136c2b903fe080433b826d0bea08a40078a5884db01fc1b6921520ba252413680c30b6109b61368fdd04da257a0a1c28d100d030e1f683ef18e5015600a80a704de015406182b91f6d030e2e685f50cee194415c81f906da2a0202ac0a7002a09bc2fa86770ca6030c15c82bd040a01fc899822917920fe42148017001e16a42e2805510060a4c48a836d0bae2a043fc81dd20c60c040a1880f0d56112a0a1c651072217240a1844b8bc20242061c26f0bea19dc32982b9057a083403f91330bf208a45b48bc907f210a4007801f012616a42e2805510060a4c48a834b069a209419e85d7026e1fe40c58db903261cc438781b7032a432c05983b7059a19442258a81085e030c2788503111a02944b642cd8b02163412d86a1229a0b3464745ad92f216b47f18ed910b63c224bccc971ada364c2118d668b5b25e42d485ad19ba3a5461980e3005a33222d6c85b1e1a16b4678485b8846171442d8c088f631ec471b49799fd23b6c2d68d388b53168c2d48edc82db05b4844497780022dd41448bb0851b0a346b682871ae50a36149828d1de5201e6c68f0505123cd22e3ce9f1d2a0a246b343699fd63cec1488d9286a70da467840a7814e005410081f303fe0ae415e867b12ee17e4360836d06a61a9c2e34353a10e062c8c586eb06a6201c0c949779ef21b04396908704c21914375818a92db09b469d496b8a820642390c6450dd61c82212c26d1fca109469d495f884e34ea1dbc3b7178125267ee8d35047e3cda490c2610e590b1e35586cb0d820db42e982c6814f005415c80a685333b7c6b382991da91ec666184231c4916962d28feb052a3f4a2d2c5a5052a3b7c2118d3c8b4b3b542118d3288d7170c42d44238b8a16a42eb90ad0f61029e03f88af16d209bc2fc867b004e1cb415e80a703f207ec360842308520a6448a834d06da11ac2e384ab0b76178435488250d4110a66ca8c9704a2359a211c0b10b06164c2fb88250851029e15e80270e5a02cc03f88af16d209bc2fc867b07f2100414a80b10b06164c2fb8825122a1bac0c59081014e081461240a787f22f241378653041a0cf4350904d229a1c9c2d2849b084634ec63a8fdd014a029c50444238c12108c28c8d3504a23b5a48aced51faa24161288d3288030da420082511fde0a5c6ca43f987f23c32478c8a51345226615781f0898b131421186f91619216e2d4912900611dd6620809918251cf66208c770522304a396ca472232297c37f8a648ccb12e433247219c8a38da322c7210c8a3c3c1438f3e8e433cd47eb828b1e09191614a828f1de5171e2358833095514661cf83b5076d13ae1f084aa885307e46124425884e3f72200cedf052e359a1fcccf104a23a521b4cd3d052e325a137c26f14550d3e7f28ed904a234da182ccf101c635b2136d1970852109469a426184c23c3c77982911ad9098613682610516365a136cf3f052e35ca0eacfe7052e364209cc4e50fcd02ae7b48f431ecd020e32289f7227a225a00ac899002a211404186f51eda0754686822f0bea3dac33185a3112e02ac210855f04da03748db8139204e08ac2e080030bae1ff4396426d9ed617d468686ab17a609b41f4851f0bba1b1c35f87ff040616f43928c4f055640247888d7684db157c8fe88110a361a9c35f84d7003502ae7b585a30cc602ac06e81bd085610a47b38f6920ba0da41f487d9189e40940168b9b1ded06f658f8ad281573dac33186ab015623041f4851f0bba1b1c35f87ff040616f43928c4f07f24024076804b04b635dc28c8f6881b32c7c5698ad50e022b42055c0ab0962355a055d05d09623d9c0de8f688107226400a822f01061a0c422834f113200541178d0d0106190c7b68f6b0b461a0c329884501b20374750890520ba35dc7b38095085600e435180ab189e1cb40fb87fd1dee17142eb40d9913200541178d0d01061aac321863b108a3c4486f8d770bc20254101830504d9020e11785f51a1a3db47b585a30d06194c4228bd30106125c25086510b1a17042e485d70ff61eac06c84311022146c35389d91cc6209206ccd0d1ed63db47b3891510b6313a041cf6d1ed6168c3418653016610ac7b3905d06d210041f491a70936036462780831dee00b46bb80df1735108e2628b0a81b3194c7b583e90bba1ffc392923f0b9a07dc0fa81f1189e3d7c3608a2f009e03642118dde837b06f42128b1e863b171c686430581be313a165cf5f1dee0c0c7a8426d802a3db47b585a303aa226486f83e923e63d9c2df86230aba3f0a0eac1c1038a075206ac69d063900be7708d50802b2264017801504da1bd411785f5108a035409cc56b0abe17e4114844711e21b4400785bf104a0f3a06ad15104da2114117914b03821bd42b586ab03b20aac8138127040603542e581d70abe06cc09c8443088a043490a8305082e036c0b78192827306cc2b79027024e0ce455284eb067a172c355856b08da489c37482cb0972146c4128509081e04e40099071164d15be13489b685973e2c1348e3f002604fc59d898b21622a42156c58d0b924872136c22f108a19342fa81c10abe437437a826d0d560764155864b1b96) (ReplayFast.packedGroup 6 0x4704044851f20150c6e800831b0aa2392213fcd0d04fe1cb23eecef71d62108c7b540f3852e082c3408653002a07642f7807f0c4e16dc2da80f3094e03ec8708bbd09d602cc16790bd0a321ec67b382431dad03ce00a81d90bde189c2da85b700fe0a5c1048327041601a4340846d0ca643845de8dff0fd202cc85e83b70aaa0c6c0528d0d19e20aa45c6897501e622ea18dd001029a2ae409e831b1c9113ae6868cf1171a325a1a9c7b11cf90a5e00a81d90bde19e412c90ef0c4e16dc059872d06a60754213829687ff174c1ff84ea8faf002c64b46619d62236c6bb8f67006e06e484a904a8c8b03bc0708d908bd717bc31344e797462f441218b6687bb0f742738f691dc231c2273c0ed01de313a1eecd0d1dc23022163c4ff1049079633088ce83b300543eb85b903ca076437a820313dd07663eb81e503b20f744ea8203058d0f7636585490086080c40782c713e6415441f41d98fae07940ec801511f20f7407d868087bb400c02185b90382080c1ee8e2b0bc2203482a43dd80861cea0f2c1d9002a1f5c2dc81c109ce1f7437a86e30d561b2c89c85410a9217ac32281e50cc2225c4468d191e9e27f48a883dd0d7e03fc3a784408c8b00543eb84e70b721bd4355913903b223d43ee820f067a0ccc8a844e7804e076447c86810c8a03fc273464583b2191447c820f067a0ccc48a46458c8a1cb248ac1d909cf139c39648f987961cb247ac6450cbd236e7b384271ed1233e7b7865b1ed5079677b8f191ede313c7b5865b03c91986330866d1fd5026669e8cfb0132325a017c02f189e34340768f68915f205c4b586ec913b1c3c62743e188ca25041f08a008faf076411a44e789ce1f5a44acac508de2b6a446c8171c11218647a88f70e0a23e242dcb790ba5076642d81d920221b2c375896a83b3076442dc027124121262da86c090573b6c69c82371e751fe64158cc28fbb0f2c32f47d79dee3c641458f6e8f7f243c38089128ee33b2472c427984f21dc2016c033005a34d23baceb1189e3d9c38790e68e43313c6bb8f670d463daa387cf6707e23daa333cf91189d118e11087b4851b118c1464657a42a0b3a18ecc0b109207c2072c0e506390efe75883bf1ecd12b62568c328b5b0fc492187328b5316a41438cfb01da3ce22d4cfd101da34ca267c28919f512b60dc8c6e88c7118c69b80df1b21118e07680e7192d10966c882891e710fe602c87dc87972d1443042cd80a63dc2155cc29198603b473d42838a36147c40842618a82133a035c54100d5095e6788c3701da3c220ecc7210e5903463ba826080ab147c90a8463166d005600a805501a207640f981f90cce195c360826f0b9a095c3558fb70d8e0adc28f914f0abe006c3a791fc83b3034402a801503b207fc66c888d0d821bd435586c709ea146c505832304aa0c0c7cd86631f3107660688055002a09bc37a885b0bea076415b807f045208841fc92270696003c00f87bf04aa0c0c333888d020e0cf40f1c1e30315095666387d71545076602a86f50d56034400a82bf0cce0764102833d05061aac2568895096246ac8a7918b03161afc37781b70b76068c63441d98d8e453c2af85ad003506f62af91b681a3015400a80d103e609bc0de82b70dea3edc01341bd81a200540fc805503e609bc36081c30dea225c2b586ab0d8e147c0de902503b2157c15585bb23f9076628f851b11d60b320dec01500aa03440fc86c10dea1aac363851f1b321b2c3a785410a92111c16640d181a2015400a86f50d5607640ff82b70d821b1c843851b0a3e062c4088107088610940de41d980aa1bd4355889701a2070400a82bf04aa07fc0ec81270d8e1b0428d8a0b20450b360de914f08490346137801501a20b342af82b70bf211140838190859b034402a826f10b6005432686f50bea06f444e82b7067a0ce403f85f920ca44cc5e48aa507f21b44913834b001e007c2d485c50bae209409b87f91b72064c0c5870f020e3e2c2128e3f07960b3424e864a913b0154137801501a21bd415b807f04420fe4913834b154a1efc1818f228f7f3e6c68f82511d81034602a80150dea1aac15f80d10abe006c2d6833d050516b610686c121121b1c020851b0a3e024481591fc81a3015437a86ab037a1efc19e88db002a09bc42d80550c9a1bd435581bd0f7e081415f822b03163a7444a85ad013605bc55d80d0912b453c44e91aa8f7f015410686c70a36453c28f87bf0849216e02a857c8caf216c7f486571fd522367df86631f79216e32d86631fdd201e8a086a0866f402c19b47758eea1c0c38388c68eeb2244380889a892312444a646678cce3f943318fe28ccf199c3358fe884c3233c46187051129015600a826103e6098400a826f00aa157c3ba84a1057207e42fc844713fa1d3c360440180c21c9a130c0150802098412a80550abe17e4401844684c3005420080550abe4374403867704c21cb40ff82c684c3098432286eb22a1201e22188038b7e012c15c873a8803005402a855f100619dc15c807f07f21004013872c880322bc14a8401122a1bac0c8480384de157c3bac445057217e2262c36d24290776620828718d9030e06181dc859f131416742c783820b1a398c4f90dc10a5e7ef8f07052e363a146cc711812038c60941d583aa3c22136cfeb0132364a0f3c77518ed029e06181e680ab)) (q (ReplayFast.packedGroup 6 0x3f403f86210b721fe2080c5e902021174444864b095e10e42e589f30a3e08142044075800600bc355856b002a01c42f48075028603841468201040a1b04424852d0c3e08ac12c865f084a48342e383050cd6157c21184ce828717a415b86250c421604875832509e20ee203ac071005e000c00a8075127610ec32f82bf04b2050c4bb84330ad61ba42a540e191821efc0cf8cda80eb17a415b888c800700bc355800300ea19c407088c107ba204c10182350136233a070c00300e2038411a820b226603e4115827e81c301d4338801500e200bc32f85e90b721fc4310861f03ae0384325858d024e0ce41018255022606cc2af856f070207547b286391e09075637491892345038635580d10c8e020c20987d907fe267203ac003005e1aac00a80710bd21174325903d0876372c07f8190800700bc355801500e217a400180750c4216042dc90eb046a13c42fc906880eb08ac00180150cbe0f2c12e8671061e0dac4bc827d1d2a33c4439803700e9000e017801500e217a400180e10c421e6c2dc820710921d740ea823481c3000c00a802f127610e4219843b08421aac03885e90456187432f83cb061e09741a98645095e192c28f8731055a20fc26083bf080a19b446080e112f11916068864701050d4e25e86cd107e1bba001c01500e217a44468003020a40fc00181050456005403885e90c3e16e413f427d8cda09f44bc430f9ed63c2c13e8d9284ff1f5c1a940038456037400a80710bd2082c10387f10c3e0f2c21084390c8a000c1e587290e5e1dfc13f9109007d09fe7858f3b061e364a12bcfe31e1634e47038c731fb61c747f641dd84ae09fc0ee484d909a06da467d045230123164708f68884b1094784488d8c4a188424c91948cc31984686407980f238b41398f371ba6130c7a0483f8ad622ca057c641015e0ad221fc6710c7a10fc4bc827d1e1633c47a18f089027082436390890086147c82a45a9944626d213fc6eb0555083e338827f041d07762d481dc899f33c45b38c9713f6133a3eecfe318e20fc47ec47d79cfa19b472c403f807e2c7462746718fae19c43358f6a8faf3da43368fe28e2f310411b8c328c8b33c469c8c0903a634d2017c02f0de918e6139827b1e6915c66788d39189230220dccedb03723f6a202ccf104f634ca13fc661056a0bfc3be885d03723a5476d800b1acd07a60f4864504fd0dae3ee8d0c841f343467887d71a7102ae6bb80ab1ed5017602e840480b33cec1188d38807f3bdc6868f6b0592313a017c01500e219cc33a803f00b2186430d90030e5a02cc017820f0382097471582030bc21b1c35c82cf0a3618f428c8f0704e63cda107c03f002a01c402c802f00ae186c05984612006186411586730cea194c2f4826722f6026c715820f010a023485a836b15060b3c25f843f0a32146c1ff900b16e6167a21fcd351e0e3b5c2118fda841f015c059872d20060054393843f0b3e0ffc01d863d205e0a8c70d8c84805f186c059872d0ce619d42f48055059e082c107825d20ba0ce4017863d205e044c2b881a5072115c631c8571018609d479c4059807e005403886752266016457c82348c8333c41398cfa80b301c400a85e900b216e4313871713f918f646d8d0c8ae33f4469984271f9d13ae6378fdb07e63f6202cc01500e219d4105403f802a01c433a803f00b2097447c4059802a00fc03886750bd21cb41e58229001e45b201fc01500e219cc1d786750ca60824105833d0e5a0f2c0e2803f0456186430d8e2b12f202cc31e805900fa02341678a830b4a14640e283af0ae2450202cc4eb00b118f6059872d002a01c433986750bd219442cf83ff076e00ec2d283b5059e147c40045a59ece09f478344eb8a7615b41d8c1b70321016600a861b0b96071433983af1c5618641d884eb0aba19948d180590ae3088c89a44eb855a13d428f81af236206dc0c543b18c82027c2c680b3002a19cc33a834d069620941db803b0d420ab428f82cf2362321428c8db500f23f6447f8ebe807f005403886750ce60ebc39683cb041617a403f83b1174a185c01f808d099b08a400785f9038a157c4fe86f1133a18f43a784cd13b100fe00a80710cea1cb41e583b1084201fc87085e90452082419e820b0ca604940798ef71d620fa428f9013007e19447b383c105590ec600a80710ce619d432985e90166189c2db85b50afe0b3c85e85191ece3c1c1d88fda83b30764870444b8dee226a1ffc51b0d3a1afa1d8cd8f171a3f821d7c3af076238f20f4c1e9192d0c6e007883c852f17bc0e288170e1909fe6bb80e31ed101c60138070841b090c46240e181c21f720f4cd0d01d234da0ecc4eb177901c637a801503b201c412e80898b72204c0b14071802a0764038861b01121a0425284a1041608240eac33d02c603ce00b906a81130af400a867916b60764877829b00e2186c30b85ef038a1cb40b1879303aa005c007880d011208142254089841a0a3419c9001029a1e2455c89fd02422cf42b88e4880e3194c00a82970d02082c079822b01120374253810501f62a0c0388ef71d623dbc6bb8c551ecd022600a80f30c320764115829704120c9c10580690d0211b432985ef038a0ce419e80b3200638ac1ff859f097a0d4c0db827f0fba0c6c070897901360ccc044849b15061cb42d28f0f03d23a52044c20b0956) (ReplayFast.packedGroup 6 0x394817406781ca00c400180150bd203844308653024a019c03f8fb7211a16e4353862708420402033c0e50062038409286ab002a19cc1d780030b9a17a40e18619141a151c1ff8079046a08441a5833923c2207435e80670816084a03cc0150062038430d83af10c2000c0e181f504ba188c0618079116207bc49189190e0a2422092c0150ce60ebc00185cd0bd200c402a82cf028604946278e811ed5050e16780030386005430d8e2b141a02cc1ff8519234213aa080c66700f216b4458407980f23daa07ed0110de9030e42487930bc101c628c82ce80af021456840518b16189a018c031056e01fc15e800303f607e40f980dd002a015c32f8051018601c425184c4818717bc424862080e3108439e8ecb1d9e20ac32d85ad00e210e421a90db08d20fcc57f86c100ee11343a785b280e3363c1488f3680af00c415e800303f200542f485cd0c96015c02840598e2e3022028c031056e0af43128014809f045428c4031806201fc02780710006016434084a7094a07d400a908d0bde01442db862680a3005400181f500fe42342f780510c4e16d401380b3059e42f428c40518f6234d2018c04f002a18640388681094e12941248031096646840018015038638ac28d86bf09a2468a018c071004e013c3298071000601640fa81fd0456026400a8249038638ac19c833d02121a0425384a501ba02cc1678031157206cc28c83b507fe45040288a0d025e0dd42e881ed02a60e445f8866481333f7c76b8fdb08d631ba018c015059e000c0e18e2b03ea08ac0fe8653006e0e7c1da83ff0062283418a85d10ada068c3324031806e00c4028877d05320ad444e8876810b2254240847115810166042807f00e2013c001801500b207dc84686810bde1294424862680b300540278071010a01fc32980dd021a41b4253821120ba16e42f5872104f201640558099074a0acc2d385dd0bae0fc42e18c76815702ac69a408580e2013c124865301ba000c0e1801504561864309861b010a07dc0468a830d0204146bf8037115e02be30d80b31c5627a41cf40379a6a3b5c7ed80371ecd0216027801500e2186c115865301ba0434253821120ba09743908085074a02667e08d29043a3caa042c65301ba08d408684a720ba1c8415a877d0ef21ff43918a690132079c04280ab0b4e0fc488190091b2d02ae7ef821d1e6d02161368f3a80e3013c00180150ce601c40fe810c80a300c43be82b11aee313c0288774806321743d684ad037200c476b807580660ef2038c07500e208844684071802a000c027867300e101e66c982771e7501d600a804f0ce6000c2e685e90492194c06e81c320621b04424836d0fb201c4384869d16220b3c10884131506189c059822b0a32198469a8ed71fb63ee41d28037806e209a038c1f70219013e37a804f004d01964248d18809f1bd42b580dd000600542f485cd00e207d40fe86ab067a0ce412a864b0cbe07c43ec800d0032013c03380650f3a199431291710c3e2794826822b05aa16d46da877500ea3e2c19a8a9680eb19b41528fdb1da629d2038c5cd0bd22124876864b00af1264209836d08cd00fe7688ae4805f13c428190ea800700fc01780710006190c00a8675010a01e411a8ddd002a01c4001867500f208d401f802f00ae058c2bc800f003e213440781e280af01c400a80030cea01e411a867303d20714042803f005e21b431f86530bd208ac30c861b141a015c40b8861061e0ffc1b58979007609f403a85a480f300bc0e08003002a01c4339886d0b7201e401f85e9102e021433a82031025022623a848915b501e600a8071000619d433981e900f10216001801500e219d4105801500e2000c339803f005e21b432185e9038216e440b8dcb00e2000c00a86730cea0f7403cc03f00f2218404483ca80f309741e5886080eb3d0c678403f805e01c40018643002a19d403a803f041608d403e80f901360eb406d403f80ea037400a803f011a021407c820322da01c400a80030b7219d430d86b904ba08ac6bf802f03823a2c339886d0bd2205c3298d6b0d820ffc27a8a0b064601e446280ab059618f454e40ab8c8202bc2138e7880f3005403880030cea35fc3398079147a28ec52140799e123eec7cb8d7f060628da01fc02f0382000c00a80710ce621b42dc854700ea190c33a8113034a21c48b6801500e200bc001864300ea07042f4867310da16e431f85470cea044c0d288711d1608ac30d825d08c2070443680150b72044c40b80dd0ca615ac1ff91db2126408c3e68a0b030a095c01f88c500f2030c3f38afd08e22c0a01fc03f05621df43bc87fd0ed629a42ee8571081a030c622407581ba000c017801500e219cc33a86530ad617a4086808d00ea08d407e807f09ce1b4481a855f1506189c2da81d9041a02aa07ec01500e2000c33a8235038a00bc339886d0c7e194c2f4822b0c32186c50688171506083c33082ff0006194c00a80710cea19cc02b802f0c8618ac1ff80fd061e10fc1f685b081fb26843828a5080eb01c400180150cea19cc0868085040645b4038802f000618fc0e080150ce621b42dc87770bd2205c2cf825d0d820ffc505835680af3da46c88fe30c1a3c22001c02f0d56005403885e9000601d4877865f020203f407081dd040a015c4f988492112265c4fe861e81fb005487785e9056e))) (q (q (ReplayFast.packedGroup 6 0x94c6b44335849e093464d432585ce388a191c2f11d790c8635384d8863b14fc0c843158d3a0b4212cc3c104b1099e13389171232247c496430f816e294a133c49304ce2c242428b18860b23dc4cd892486071b0434a82a485ff1ac43634081810232ea165c5551b4d0afe0b285088573205c81c42b78a22132215aced505ca3e4a159c013207d0ac671082db1c450aae32189c6854b482c80c850e853317c402a420d901a08343f4429788fe02ec31a90070fbe1e0c2bb84530a660a0a148c4a902250a368fd9200850b146c06a82af02a105261ed8285085d031e24f8bbf0a0a052406342858a3e2d3a141c6a50706488a13fc6f7155109f622588a0829b14740a6427981be1c6a13bc2bd18d509b61f7891a843b13e410e4211849608420bfc46f02fd099e06e849084bb017c7f842258daa089212cc51f1659095e2a18c0e84931aa41ff40d58d52035210ec4ed0dc1084e27f875a84232a3c513420f944a134a106c33d162d027627e809c840f422c48141f7892a411a0f7c481121107b623f8acc81e7092c07941eb8b9a1a020f4c4a50d01079e6f48f8109863e220f2c50d221d078e5678ae283bb157c476881a83b3123c2448abe83ab08143634143828612da0bfc3b50aaa05fa0dcc37100fd05a628b816882ff0f543dd41698aaa04a41da817f11a505360b486fa82870d943724125827a369a080c5110f9d03f61c8835881f7180c30489c081e7094475940e596be08dc5cf40af92aa22a2055c2030f15029e05b8d58813305d4666409394f60fdc4b94083883e209203cce0b1cda0bf4710406791c6243446c88fd2352244a032c9b9070a2a9a02cc4b91e2d013e6718cb105ca348a002cc35183a0b94002404d89ee322201dc0e901de2fe201bc0ed192500c66038bc5187d00b65ff8c0d0472300200ac107095d000e001802d03f600b401d82b900fe000c0fc80150cf219d401b803121de131402682cf0ff21bac808404d80b20494415403b8dea1aac2b58037000600c4016801503f21b1c42484ed2272108401d80fd0d961bac2a08e3304560adc07082ab0872389473e8c290c5239e201dc015000600b40fc884900621b0437a86ab038617a42e68f8d0a5a192c15b808301c21b3415586eb0ddd00de00181f3005b0054001803100f200b40fe86c100c2029c28d851f09e61a5418e81f7046a286430d803b006e265c2ba904501660b3c1db805b0a1e3d9c7dc8ed71c06177c1d282f10fc240044ba91c914ed00de0188003002a08d450c822b0ca6070c06e80fb01f21a046bf8463006e400c057402d80f2000c01681f50672013c026405b80e202ca026c00300621ed4340806103e2173c2e8858f0b02194c0e18015046a009c2008575143243dc24b849b045602cc02691a1096619940d084dc809b0b3c11a809b0132146425c851b066e44d4026404f802a000c0188079005a07d419c87b50d0201840f8858b0b02194c25284a701fe189c11580270166013c08a91a0809f0b3c0278098805b000c0188061002a084404980a7050600b402d806700c9029e91e889880cf016c0168211000600c4030831d06661dc46bf8f792001019651780030062018418e90110e5a0b3c621870f18f24004037897480b700b41088031000600547c687b507ba131491e81010506029c3ee402d802a000c01880790422024c424865300c2070c06e802d0d02275425284a701fe1ae46bf805b00ce0194313851b0b1648f40f8409384ba2862032c84900ce189c2c58065073e02ca033c84913de02ba016c0dd0422000c01880610d8200547c687b5022648f428d828314160c840d2802d0de21d2406d402d80f2194c0188003002a3e3410887b5247a0a0c033851b098a17342f486c11092018431386a10b32050c32180db012600b41d28fbd1a523eec78d8fb8805b17a47c6862707ba08ac03382b50efa1dec3fe872b015600b40548d371a72029c2ee40ab98e630246388f1b18dd019e6278f6b00ce3d9a03cc003002a01e4001803100c202ac19c81f10b1e162c2c087b503ea005437a8621052e099a055c211000600c405580610d820c7437a80e1024e1aac0f886c70a36282c19083330ee102ae10886f50d561b1c14181270d56005442491390006070c05581e5112e0192055c5e913d9019e31e85ac80b702ac7b340318006019c0fd8067000607dc11a8015000600c403380e5029a393c02d81fd063a21240e185ef01861e4c6d480f30d8e058c28d870d0c360edc39682cf01660ed46c78fdf050a3d9a0a6c01501ca19cc001806703ee07f4468805b00620db418e82350442053c87e84670a7e0ec2072c0150006019c03cc57d03fa07dc2f485cd11a2088432440518b020142033c0790006019c0fc8015109227bc072410192322424382891c81cb000c03381f906da039400a86790cae1cb426282b900fe01e472781f3051a04042f7873d06d204961f990da820300c480082b900fe005433c800303f21b0442481f30386189c3c9855f101a1b1c0a684ed09de04040f58ab9065a1334765410180fe005442480310006070c2cf87890d1a0cbc81a8eca81cb000c03381f906da01e401886f513e61b2c80887f7095e0a340704079802a17a400185cd00ce19d4324832503f2070c424836d0d5643b436384130106119c366843b15ed019e03380270062) (ReplayFast.packedGroup 6 0x186e115862e82fb08ac0be45198a3201fa30cc22b13e918561158a18899708ac26541cf8456073a296c22b0a59184e11590908c1b40fc03f4603a18e01fa2fcc22b0bf117c68e9807e8bd708ac84245dd84561e6a00dc01b00fd175e8d1807e8ba308ac81a45cf845645b22e3c22b22f916ce8ae807e8b6308ac89945a5845641922cfc22b210d16761158658816308ac05841e1845607822cdc61500fd1666115900483af075c03f459784561cea12fc25f00fd1646309807e8b1f08ac31245878456189a114c22b0451126630e807e875b186403f437184561e62111c22300fd013659d8aeb07720d7c026807f06e2000a055c35d0dc901361158aeb14ba463459d8361077216440268b270156273437e8221063e2a92055c3ad0b2101361dc8aeb16760d8400185890dfa489c4e68373009a15740c4818716621a5c30587a71315013657583b90dfa0884552832904562cec1b080030da21b2c91383410d5615a402686010c4a463424c852f22aa161c08680ab0fb5161e57583b90dfa0884552832916760d84001922706821624115804d0c02189452e85871e6636243b1828903e63c0a2c3c205067a042c2c3898a89332f6c5b5800117de08dc0ff8baa809b102c1dc859115d62cec1b0822b231a297455286f50da20eb44e6858f0abe06f424c88ed13ea01321d6c6f503660eb22c8c92d0dea0ee45758b3b06c208ac8c68a5d04422a940a185891399050e1ba81428b132aec37a458794ba161c552813d118627342c48b3116761bd41af91010da21b2c28d800303060dc41b5918d0c8e163e18f8b268b1342c459d458784421bf2205c2210de903ce40580f3081515e67c28de505fa3ada2bac27b171d0e9e172840504a20e9a064c1e10cf9007600e80c886d700741b542b9803a0ae2142c01d0509030e00e80c287c300741f04337803a0cda2b8c01d2191159e00e900a860f00741834555803a38aa0a8c01d02a1151e00e91e08a6700745e54531803a1e4a109c01d0425147600e85468a3300745064503803a42d2140c01d050113de00e870889e7007438844f1803a193a275c01d0f99137e00e91ea872b00741ca44d9803a44d2269c01d13ed04b600e812c86df00741b744d1803a205a267c01d0eed133600e9020877f00742cf4029803a00a21a7c34f077e093c1298ce280bf007428084fb00be40cc01444b386e21b12257d1dd158a2b6c23c8aea83430074284900b03420282158c4af0a620ac2257cda31b4a0b646ce44ad8b6a0f62254c56b0de9128e8fc8821121d12462488b5889272f545f08b7a851f333c65e828f198912461188ba088eb2edc46e88a905b20b6c231446b8abe0142234c01d0b2600846bd91350895119e5ae8b9d04862ed2231cdb10462327a230c01d239a18842cb85e91a310efe773824d1a8903ee07d83be88a7114c4ff82090986281a229c233047e22aa108c45308ba0b6c1088dd088bb28cc67b445392b208cc11f82db1a110b261f882c8889b1e2c21f82db084d112e2c98806884b10942258f8f05d23f32225c42505ea0b6c7da443f9eb6349c1188f28886b09ec164442f85b6349a213c9591bb1109670c8df705ba37f2206c51b09bd102e771880b04863dda202cbb91eb6090c6934401a14a43a21ffc3ff1b610f6e1ed8eaa87ff370c11f8c9e87b73bb411f8ce88797060c41b43bf93a618144e143a7848a34221d2c20f039d09ae777824b19d5082678e8cfe840f3bec7c081d31f0d070e10390971d79020e00e867f0c6e44d2010c1c7038a0efc13580211086367c13e402184d6082441a83bf10ea00840e281c101a209f4355870d07b6060c1b8807f114e19d434d40218276226c0e18557111e034413e85970042020c26e41c38386071c193832b10fe45e491e40838ad61b4400990a701050826068820904d60efc527827c8413034419e826b0a46226c1df859b0b1208241c981330d421bdc36188a0841309ac445833d0f0a165c01081c30b22071c104880f057a228480a88632302242c3288635152908260e081c3067a0822159c2b300fd09ae06883bf07961c142cd85970b221624135807f053a21ba135c3cb07460e941ce83bf0dfe1c142cd85970b22162446a826b10620a8c437426b853607140e081c304d6186c45a83a704161a04046862b0c86390a1d3c59b0b2e16442c484a7093e22b445e851312fa0e9c43743cb877e1c142cd85970b22162443783cb077e1c1443e86ff0e0a0ffc46a822111090ffe37f8705065223541ed86d106b6034442790a70c1e22f21e5c3bf0dfe1c141e543dd8e0a159a1e5c1c5038e367c46a43bf838a071c465889110f60efc6cf884a877f1b440e281c706b221ac895837100fe0a741c5888107960efc06890a70c1e22e21edc6d122550f2e1af88c6877f0ca4440832f0d6620ea10cc1c5038245ec10c43b987722a421dec58121810ee690f8a78876b467c03f401d87720ed400e83bf077a293c46643bf877223221dec3b90df2224a1dcc89f076a16642ce85871d16009a1daca1d112d0ec61d18002875f3ab475e82e91b6503260d980c8873f004c8a8436b8aba0dbc40441db827a416a064c1db01910da656b85d885570aac531864311e10aae1b488e713a602ec1554369816e0d96452864312650a3609986b480af0a3402b4353978e448a19ac3351922)) (q (ReplayFast.packedGroup 6 0xddc0ca81b506020e4419e8e7080830d6c08c832900821bfc01283770602050428a80590e0a1c1c260854f0e1636dc0948a130a6a1d043a187450d2a40ec3c185df0f42475426386e5016a0a6c14e814316821d9c196805a82871b44365862b1072429c3ae8a55089e29320a0c04102320ca41ad81410da21c1438386cb092a190c4a78eaf1309050602086ff1bf101660208119065200841ad86ff0e0a1c1c02c814116821b4435589950d960cfc32a8eaf09762bcc269869d0d25050628d84b900821c1437f802506ee0c040ca80210aba0c840888143165e15a41ca839114ca24ac14e81410306054c3af414386b61574088811906523abc39641118a3600842b586d10d96486431f836e80b30104383870502320ca41ad83b70da21b2c52d8eaf080500960ca8041023201641bb80ab0f3e40ec8ea80250da21c1c36587050555009602086ff11f60444020837702320164055879f0f461cfc1ad81990a561bfc01286e7028a050c37e41458e0a2cba0a1c521059d0446020837702320164055879f207647543d1873f0f421d141ad81990a561bfc0888e4b028605e44a8411180820ddc08c805901561e7c81d91d50f461cfc3d0874506b60664295819502221c1c0a18145092a05e628a906101ce21620a2c6d1214e1c1447841118da201041bb811900b202ac3cf903b23aa0444382865306ca1b2a088c19f008101660208705237d010608886d1008201641bb811906b61c0c02690a7028a40ec3cf8ebb0dc905168ea830f06090446020805902320d6c37c89310552050c5304041808205e40a2805902320ca409f837706020654010835b072204442ab86f914c20a7418f8b3502822cac25c855d0a360c840c18569072a24ac4048153874a1d920a0c2bd1cb5044637c898e808305e40a2856b0da2009c853863f008201641bb81190042061c0c180af0222054c08c835b129605044c1411182320d6c52b8141164502be28d836f1011010602c81790da226541a090a7004e051408c837706020654020851b022202bc14e8a571296054e34b860a8223146c0c68af7209a420c06d817b0be502be0bc86d1214e06540578871057a4712057c189032a0c0408c8329028a05e401386d1132a0d04020833f057a046401080af0d7a151c08885b90d1104465db81c305d20b9c6d940418c7e18ec36890a70d5615ac90c804107fa06341d2853d022217ac3224111801a004443881530a12423c1f34041804206241b7904d2106036c13b81370222010433b810884ef3bf40bdc2bd237105e60bc8058828b203c0a241798e0601320a2c05902320ca41bb8301032a051434b81b5067a1e9c1c88bed17d634ac0c48fc51256167c79682371d99051650183b682830a7418f405980b205e49138b3e80b305ec0bc8b3f0ad60d0413b81411666157428d832100b21a6a0a0c27702f205ec52f829d06b604640a1892f167e1b442b5832906ee05044c68db713e202aa0a0ca5f004248b43d3833d09f605140a081310312410420d812d00be2ca420b80c10b1e18046c4427782f22cfc52f829d06b604643688329214e183c594417b82f2297c14e835b0232050c4978b3f0da20ddc0c181b5063e02ac4c68b290f421d146db8b330042146c404869f0d3a134c365417994be1a9408c8329027e0ddc1ad829d02f606643cf853720761e342bb8f9523a905560c18178823309dc08c923112ad046613b8a7706aa18cc0dc815504ee046431e8a6b14ee19c44d5835b0da2429c5188eaf1511046613b8221023107460e88549214d19fe32186b68ce32aec31946679c6a29da32dc2bb022505fe318817f0f861b64525463384ee04621aace3507710c1e1108a2d096e299a13bc63306aa0c1c13b88fd14f629f438086d1244e0ee436590a706e618ac05c8a728c670c1c53d8abb14f909de1838a7b14fa0c1c0dc86d10cb62aec1aa90a70442009c5398a2d14ce18ac060899b0c6611dc537851f10ce407c13b46619712111a32dc307242d0cb600991b8860f1c1432d8a3512b60c1c1aa835b03720a745e1870704421b441dc8a6d214e0cb43078a8a8cb7203c5e146598e0a28d2183cabb178504d609a84b909b20c1c031856689b704d426d435593520d544d6412b8b4604aa32bc8151932037c68941cd8b720732327c8bb12dd19267bb8efb050e3c8231cc5b90c7113ce4ff8f89047e346a229cf15087e08fc68441e788a6079a20ec5310cc903162fa86508107169c504401d804200742ae80a1036619fc262856d031a020c27a80c50042136404f841d0aba06e427983210c8b0af43ed44f3a3a2161a062c343104902860d9867f004215b41fe84f309b2031420b80a106922092279c4a5057a1a0c0d983fd004213cc25282bd022601048418e2f0b9e058c453411982322a4a320cea519c608c475b463d933e29da262c1b3018d1256026899112e108ae047880d098a1b0424a871880ff461c03f40c984560322235c22b08d504e611581388c7308ac4f5436784560d9a230c22b08c11036115840c874b08ac1d2432184560c8231bcded00fd0146115805080b308ac02c40af845602ba300c22b0c0118be115899884ef08ac13b462984562c1a112c22500fd189e726807e8aab155403f4625845638ca0b1c22b02c5139611584e48c4308ac540461f84562b2a30ec22b10d1) (ReplayFast.packedGroup 6 0x137a006c59f0b7a17ac5c48043040e2ba4015915f244a1a3400681570106307c5a1807682af37a432b83670ca6108417540838b3e081c8af8a0b244a164c04183270bd6003c08c81570bba08a42264157801a457c91285931416081c0418327171204642cf865302ae10841b38273089a384470b80eb01621a8c6a941578ca600341038b890b3e055c70885ad1c2d055e329800d22be4894346802b0b7a2ba45c4859f02ae16b45c0807682af00348af92250d1a00ac2de8ae90b3e2e0c03b400da2be48942c98a0b040e020c2f5800f02320b6c00685dd045210fa006c59f1712081c8af8a0b244a046404182db04f20b740ab8653001a0d9c1398fb11f4e03ac211400d8bd6010c04183270ca6167c5c4820722be282c912811905b609e416e868d0b2600ac00785bd084211a411884530b4a02c4164800d15ee0bfa16ecf5b1eaa195c1b38653084216b47ac4279a2be00ac2de8ae9040e17ac0218a0b244a318c5a5868d00ef00342a5402b810617ac021802b001e2e2408c859f0b7a14fc1bc84cb05ba195c1b3842108660da416d8077201a312c6308c5d180a19741188c650b4a30f203bc2db0842194c0ab80771eb216b47aa40778ca61084234823101d6114c30a80771f4a3eac6c183ef04f101de2d6807707e63e8a234cd250b5a3482229cf270b5a3c921b4c5eb0086167c5c482dd0cae14fc265836708661084329800f0d021694175836907be16b4217cdd5046232ba1efcc1704622fea1b4cdd7046232ca175cde7183216b46f1403b8076205400442dd8a7e16f42cf8b8906f2081c0418327023217e422642c99f62318c7d38f5b1f660bac6c242b9954a0cac24a4273885e32d2103c217040d08465548025135d081e2fe80830232167c2de82110b3e1a3c5c48206842f17ac0078b890b3e16f42258228810717ac0078b890b3e16f42258229010508261ce83b7025225d2041c59f1712081c3478082840f4504912407398921dbc3d9876d0e4a171402985a707e2074c2ec83df00e506fe77d8f87040e0294164411796922d1c2a540a397ae2f642a54083857207d423485eb008600ac5c4808305ba114c78e80a3047e09ac2d5842b1e3e30ec2e287330cc60fc42ea40a388d22e2416e8f1d075206fc15c81f50bd6010c01581190b3e109c7908c571df63e1c08b809707e2014c2e285a70c7a1c5405182c31892085c39c40838106092c118863301d6311a041c2090cd2020a104cd05181a350c6798d4704e60fc42d385c50cda0da2041c23304d608246818c01171e187404142b988d21e2c5c4859f0b7a070432a834108960ae232ac4690bd6003c3c586f50b4a19f2322c68304ae19f2234c6550c8a00365c485eb001e00342de84688cab289432a818709961a341b388ed0b2616342cf8b890cae17ac021800f001a19c43408651157606dc06d906c8ce302fc252856d036d00ee40a803a8cab2e242f5800f001a16f423486548caf163c31788a31af511a62af84690b0d19562cf818c8c8b132c345880c8aeb08cc135820919fa340c2ba8c008c6708c478e8f4b1dea18cc623463d8bd6010c5c482dd18ae3e0477d8f8700a6418c2d383f1014518ce336808285bb17ac0218c030b3e3294015800f171234441d481191a2e16ac31985930d0a1a3c68481bf05b6045c68581f51a2a33b416e80530b8a08a467a85e5042a1fca319c4cb0aba489216ec2031712300c5c78d1085af0b5c50f81830c660b7431982d7143e060c718463385ae287c0c182f305b239b216ec2dd1c4118061a490408be740ec3ef87550f8e25f427188228b931c044dc455797162e5416c8b928a7b084c33e45378b7a0bfa211c3f100ed007e2118f748033007c00c80db03664492211cd0f1d66108c77c45219c820b9c72944d19d6a3ae466b8f431ac90ebe2118de684ff2a9c13f8aa281d303a40718c0281e3039c32b4037993203c401b430f875e0c3c6ed82e71bd50c3e1728bba860b0c3c18244c786220cfc0d5407980f244ec6d6406180c242a2241c4ed144a1afa227c48315890c9673b83251ccd10ee37884d887cf153c4b98ac9091a0dfe830879503b502fe21d80be86f31a3c83e436589a21c321aac4cd06b10cb675b83299eae0b946f2431f81fe06da187c30f1dca0ba4761430f85fa0b947d043059be236ec1738e0e85570aac7748ec505d236fa155c2ab1f5e0b9470a42ab85ce0bf46f942a99c92243a0f7cdef091207ba14ec29d121e122c026429d8912121c488416782ce06da13bc4b90a36136c2b342598b92096428f893884d301348b18ad2833f12bc0ccc02504d106564e2802515b505e64df802515a1054e4728025121d0516012837882873a9c6eb82e51e4d050674b8daf05d23a4a07dceeb004a03ea088cf311f9608fc697404197162e441218b54804b01046058111004a2ae2088c80f0083044401281410442010412a4141804a2ae42ad81118232050c0a0822102220dfc37c83b7131a05143054143804a1bfc38287070286054c552802502322ae44b291c30da2429c6db8a39155e480c3a04153804a1bfc3828143023208844c9832f10f2051634a8dfe82872acc1108b388283009408c8963156204ec8588ab6822304644c78b35027642c459f4059a0a616dc2c340418aba0442012c1b9004a1aac4068040804b010408c8329004a)))) (q (q (q (ReplayFast.packedGroup 6 0x15ec90a808482f3121c2c780fb020e06d4380819908161bd404986d1132a3f241a081ff0af5054e0a981b50dea01340c381830da208844ca834102f22e2489f81990c9d05e62c7817901f6060c08c8195036e054c0528ce7196a0bc419e8762832b163c1a9817901f6061c0c18021020e06d42bd8473032a066420582530c9e1b443658647015d0a861f88456831f3d347548b891e8e16bc1668f3d05420bbc0c742cd9e9a0b346ec818314510a865c482a11e8d0b365c48f470b5e0bd479982a18406311c01c81f503fe3d2c77a8f2107e2171403982cd0542176221fc23919450f9668382391a9105ce6718d450472340203ac3f10b4e05cc03a40ff81fe0cca1d4c54515d228948fb4397869216c405f868086db087c2da8354866b04244ed831ba002009421f42c3a30a111c8fe84172339039600080e5045a08c45ab42c1830e01e2129c6530de9093e291833d055d08f609e87ae8477008434e869f083a0f941df40e786da344a033c90701ce112c195823b00ce4004355882d01c21c3425d82491d1508ee55d9000842b0abc1df40e7901e4002071c0e701c630341278bfe84230e5c001406580ca2bd20c7c211031e3ccc1298cf8831f08ec0c7421186363caa0ecc33503b2094c1278cde83b3241476a41558a0e055430341bb83b244c2095c2110f022a8a088cdc5091e47fa04cc0f50131014e5d98cb480673a9411f8ce280631d8c088878b00660804018403385861e2c3b1803300a608fc0f98ef080a707cc67740338586119c01983a90b4606ec2e28053171e11948bb812b19f208f42f28287042a34a46958119067e0b0468e412b8586119c1f882cd0cc604aa233c78b0ec6119c11f82531e5e108c79544678f161d8c6968cf9084608f418d44658ede1ecc3b487ab07e21ccc302812a85871e2c3b18f331a620804232803085830b0416187f288cb08ec7df84231f8e169c1f881f31e06115e2e285db059b0fc43fd87ff0f561c9439980a50599115666586a086ef07fc363424d86ee139c123824d173d114e01d835f1215114607c895c887f10fc474444d887e24d2225c8df0f0e236221fc43f0dfe278a21fc6e3200110ee2fa867c886712e425f8e74885316f457444239712097a208cb5116de0ba45b143f3970a2fdc1748be487c72fd45bf82e917c50dde1bb84e687c3060c45343a588ce124411b822d16c10dde5af824116ad0db67b4824d1d6d0c966688cb905ce330216bc2d7064906b62b6892b0b4a061c0d64361825a148c04043359dc635041268fd4807700ec45288e686373efc11f8d28860f17e40ad866083a30d8c03b418f847a34c20b0c3350851056e18d816280ef0d8403b811914ee0fcc4a98515060e26a41d286ab08461f8c3a281d114de01bc1bb8a730c86429c33f86f30a82299c09e816102b60c9c090836d031e06944c3437780ee0fcc4a9836103a229bc0378a77091e0e9421187eb0e6e1f7c3c18a7b0aa60f8405d83d7197e24a43fa83b3053e29c4207855f1c5e111a0e8c3a508461f7c3c18077060e26a41f9895314ee0f841b081d114e611fc05d837709d204f422a8a670c561ada1bbc077074a29dc53d811900061b741f0836103a229cc05d847f0d561784193851f08461f8c3a287e10f7a1f7c3c1855307e6254c28a816102ba01a409089fd14e210441bb8e6f07660f8a181c32706050c1e03b8a77242601dc1b084230fbe40ec183442380ee29dc53d855307e6254c1b086e720c229bc23f81d114e50fce40783a580ee12d21b0c07714f60e944d483610232251454c8a7714e20fcc53e43a580ee108c1d28a70884701dc53b8119073d0e9603b8a7b00ee29dc53e842306c10dde238904e86c301dc47e41978a3e41d203bc19700ed081e2d8867c80ef01dc9174197978601de1d28a9302320e84110880f074a008403b8271151229ac4ab86ab02322aec4d583770e1a18ac31d863f06c2481c0cb87530eaa2a143a287c70abe12948d68193081e048422b84e3142d065e03b83a5004209c45448abb06c229ac4d5837712ae065c103851f14fd065e2ac83a5004201dc1388a8908221aac55d870d0c5629ac4d5837712ae04f490c86950866081c9038a7f0eaa1f1c0cb4433874a00841388a8912ae04641b081b3022a2a348f2818a86c30e941b089aa80ef0e9403b890086c303041f0407787c22aec1d282a30da2429c06b89ab14d606dc54480770c1e0d8459043a595760e92211ca9907e70f8401089530d5609c4539841108e20fcc55d89a887e704ec06086d1201d0f86518865914590e9638289ad074a293c545402fa14e1524321867b005e1192138d0a70a92190c24f8e730cf600be0178270874b04641d2839f150d0e960cd8a3486f7129c340419b882211c41bd80c10be606740cd84e9241d0e861d0800286f31ab442d43698b06112a198cb210c6d05262b4814884570cf411542dd88de217a164c3a50371076e28881da822b06cc08a428d8406187a112c591044909e62ae828c84e717740dc41cf839e06e20e3c1c70d1e0efa0eec64d03b909c61f08570840f17ec9034157899a0cc41df40f198f630e414a8c8681d30f0421d89dc8077037401d88f0814f08044018406807722945b6403788a220442f84009806e002401d80e91821020e0eb827080ef0a8c053403781e200da015c4130c2e) (ReplayFast.packedGroup 6 0xd1408c8e5d066a026c11485830b32165c1fe803522b221c407d849f217d01ce1a09227049e06e41a2834910a600f401081190272087439680810b4a06b42fa8531077e1afc4e890372106157c235830502e602cc1ba860900e502061a081b9068a0d2442982590d8204e42fc821d244e093c08c80c9044e17bc33e81f9010213fc0be8601058102061a092270e5a06e42fc834502321afc4e884ef0a3e1804314830501020f2402d8309052a3ea2064c6c1004214c41df82290d7e0de481b81f908d6032209cc1390b0616041a09227049e06e401e8349068a04642fc872d0452005c04d81f103c2420c16389d083c30c14040830905260a546c341398b42160c2c08b4d068209640dc9227027219dc310865082730d040dc85b103c209643299227049e00f41a281190272250c182830f01020edc1ce830912ea04a46fa83171a9d04e61a081830272389c0d541398d820d040c19227049e06e41a2826b023204e44d282430f5109ae2ce81fd0669098e27e8232849f2ae413f42338b960dba0b6c48509020aa2027c04f04661c1c33341559f162a920a8c36306ba2bc20a0c35d06c62b9a098c43b045d04ae0ff85371cb901460288587099e18ec376409d86e640e2047c5211c39021e04e81a88103050404082fd05ca3c02040cdcf05ce3722039caf5070a26e201ec7e9067a098c09881b9051a0204043808f01160cf42918393049e00f40bb81d518161aac18d86ab0d5213e40c3802102a224ac45b8d7b0eca0edc167872d028a16a4095848f070645ac4dd403d901a020419e86a903720a340108087011e093c08c81511af600f4039415182a2207a098c4ff1019020619e852302aa0204099816d0d52093c19e8131244a1fa2098c6af21ad020619e818302660624291826b0402075427c84ff05fe2124040854b069212ca040c133026209ac047833d0d8220640c4802103060d8429181d505fe212442b85830d56022c040841b09563ff433d86f484d70cf4131c52302ab05544064259a44e1bd2129cadf15aa2bb44178ac8848b16ec350423f82d64222119ca7b0e0229da0f3c1e705ea0bcc6d941e7864637aa0cac69d1285043e08491c1021d03e607c819483a7090c1168ca2839b13ec280892a81330af40db811900a60d241a285f905620b5c2ab88250e9a420c1144093836e0262012c11901260fdc012893e80a706dc34d4035806a014a0e4c183209a420c51040ed864a03b46138c2105ce30ba044c08915a101663898058833f034c55340a3994a37a42158de2812f1d2c08c819f0146025c5d9419f8e96072411f8233033d07264ff82e908b906fe1f9841107c6092c21584930fcd067e6848d1b05d232920c7c487089d045e08b818f1d360ba41ff418f83923a6c173811682e705cc0c78fb505ca38620c7c2fd05ce37da0b9ceed1b860ba47634139864a046208bc3db07ca08dc1288f4c81df460c148407380e62372075c55f088d013e03b83b8806700cc19680eb0e3e489c1a0804f04861902019c2ab01d61c7c01392270a5a0d0401940eb81d637cc17b8ec481d70b8416f8dbe81a7153c286837f12e501ce03983190f4a2ee412582db21d101ce12182451a620b64202403d868a1f6a000cb89010a003400081190306061c270803d068a0d2403984110dea15ac2e84073810a00040c1800d030e2e24270803d069201cc125800d1712138418380fb027215b424985d080e702140008183001a061c5c484e1007a0d141a08119084a080c01ac0a3084a07d4075803501a6322c7fd8f131fee01cc7f940eb9c2e38447068c1f1b9a0fc4075843481a700d41748fa71f623bfc7cf8c6300e709ec03940a39f1237a41748f5a807b2e2400681c9023200f427980a31e3a034c213818f175e0bd419f8f63040607d462b8649037d034e006803d09e6046411f8dd105ea1e2c0fa826b040630ec5c48f1d0b5e0a8478f40a3801a00f42798b8903ce046468b8cf5194a344427282e905ea34243c5833f040607d46878c0319da0a1c0e98d14807b2e240068119012e028c4ac82331766350c6a4833f007a0bd46a0878b04ea080c60681f519e601cc6a340a3801a025c5c481191a0a27fc65182e905ea33dc3c5833f040607d42ba4097823208c412582cc8003021408c80970306061c3f881cd0c72173c0068b890daa17b4008804301a612a4829841107c6000411880a317be045c24985c300e9034e317840b05a9025e2c78421010a04640c18187020e12a40b981c301ca18942d085b722e605e41a380bf11da1bc40778579032a335c75c8e991d6a134404b83ed21e609b406e8c310b12034a0cac2fd108103be0c1811901de03e6121822d05fa328a077c183203a021432080ef19c233941f683bb0cde490a077c23101de36c47538ea3098619bc7a183ed121a358c58280f9080d05e60e1830f176e0b9c174846282e71bd40a9c341244d041e2c783a90b6a09cc31285ef074902be1078272810b021437a86d10d96186413140858b1202bc04281870dea1b441628107236e111420a85f900661b2c0cf82590c9502be5c48201030e060c0428443020e06dc8fe81ff240900ce2bd817304a200ca042c0d9058a0374042817902a502162c780fb030e060c0108107020606d40cc840b0dea09545f486d10d9626547c58341015e146c19085cb0c8e)) (q (ReplayFast.packedGroup 6 0x844a19173032a0b240f485cd077d00ce0c180850066021c01a403380161bd404281b9003a0204000811906860d1c3698053049e00cc33c867503f20af43968061051e1ea41678175046e03342bf86a1011d00ce01981b8806b02140dc8081000200d41ac80af01420d9c19c8ffe815f047404084ef067241ec7484035801600d404083390721028604281b9031201642a5905300161bd401a801d0102008447680bf0c2e105c2038531059e0184085816f01b50186005803d01f606e401a801d00020c6c0378bfd184208dc6114035810a17f4090800b0ada060c0c48035007a0d0c37a808720a6152c03084f50a36147c1db9083059e02bc47680a1039102be20786f50166107c34380c702d901861c4808706860cfc05780610351021e27c848280c3020400586f5007a03ec2b681b9003a008408c805900c2082c33c82bd080e021c81782cf0a1201bc35686bb0d5242f4076853300b631fa057c00b0dea00f407d83430ada06e400e802109f6141428381a71c4e152c02c82c9082e13c4204817b017e09dc167902f076e01bc06a8c2a806b1d8427a8507010a060c04090eb0ada062427d90530372002c00086f50b0e389c26383590da600d445340858002087c005808516421bd2042c18301f900ce00088a6803b020400e8001030606e410288a6803b020410280330002087c0dc83a50592000410f81b9074a00cc2da8a250016157c00e86f5041e0d0c02c88ed017e41f4340858d0ca10076000821f0372286c0198a2501021af435d83a507f216d4010820f003a071c1b6401d80161bd42af8033010200f403480210b1a1a8483e839513ba0ecc6d482cf003a0ce40a285a915c201942a983d6806702040198001023206e410280f9110e002c4a181068067000401981c30371014e19c808080670814040400b8002014c0dc83e10002014c00587db0371002e040922703721b4436580530d5600f42b580010232088455d833f0906021405782c90ca645fc2af871300662edc0c681b708a204340fe800b09a20b94420400b8002046408b800b0462090c6b141178002046408b81430272072c1728243062e328209cccd51e863a8a08bc22d0462334c6708d8b19c902160dc9227067e014c00081790231014e0428b21010a1b443658675007a000455d82bd00a502169138001023206e436886cb058a021409c8619067e045a09cc1b9058a060c36886cb0002186434d4085837215ac057808501f903266ec8237196902c60ee86ca8153122c244804c810302040dc409980021f6a040c0810002046410f88a9074a02c423a80a9013102c6000808107c102660e181e701f20bd423140818192000408c8763007a020409a8abb01320096012825505720664380832b016104d608c80fb0656093a040c0c9007a00042058221247e48f404c82bd205e03ec16784f50a360e24040806f0ec2041c0fd8c1f07fe08e460b40fd80021a6a064c0c90dea212423040c980420af433c86750d8216d442384cd01922fcc817803d01f6289401081190592083c054855f11da0a1406183b7059e01bc06a8313236237ea06ac11900de044423d848f065e46bc59440c98b6a27ba058c03d12dd00d601081b90a5a0d9433c8183000235ec28d8531025e135c01a86f118be0ce409a902d01f902a610785b5006a0f62000c001037102063578448807300e41e88a0f015101066e383af1b65002e6488c8d05ca3252000c00b008243bc1a085ef069200042da81cf144a09cc2af8679039a17442fc8163035e13bc27f84fd0882003c01e86c7040a0af490a81b70e9e13741e740418002085c2fc83490682265401e8041104a1d34058822921060d242fc882506820d1400581190e5a041c0408e0d0632354c14981f91b990206396834906820d14005808116ee17440c38d9c810304641288cad191a329c14982d9194207e4654404186820d241a2800b132a04640208bad17ce0b945c38183172d010637a856d007a01045c582bd036d010637a856d04a20af40db8b54801700040408a250016060c0c4800d008224aa040c001001a0f2c005c153000203242da85ef039e157c1a48a2500161c4c83e80bf04e602041a281190d3a041c06a82431bc60ca46f383971e86353206ac001019216d42f781cf0abe0d24512800b0e2641f434e8107001603240008a25069217bc0e780bf001a36fc3898dbd04e602046e083971e86352a064c00b068a000400681190192186c06a8107823200f41db812901f725d4079cabd1bf103561a480fa81030004006808119ae002c06a834101e60e741a48c9f023200f44ba8129076e03ee2fc882481ab327c5ab81190bde073c1a083490e2600f4451820919bd02061a28001001a046404080c9874e1002040c00b000217bc0e78a250692157c2e8400b8002003408c800b16a62d64172834516c9002e08c800b04862df417283451799002e000800d0ad215b429d8ba104962eb42f781cf020e0d04329818d007a2e9c0db839d01ba12945d486810b6243f45b8800b173101ce2a7850d06fd00d601080d50a360852000c6c100020ce403940019cba00d40dc815b1c4e06e41a081ab035e081c0004035807a0d141a481b902b600d40008b89036e46ec0c38183217a046472e8947037e127c04f845f15ee13fc35f4035868206e41468b89244e) (ReplayFast.packedGroup 6 0x2632072c51b0a3e148c28580e5007d022e07081b7016e0a9c7468e611d12357a03dc80f0de900fe37a86ab01b2096401f857d0dd208841c6865f154a26dc09f80f0807f1bd4355870d01b21bd412c86e900f60a7401f407b8dea0964374804d01b200fc24087d9158d00fe3658a45000a2bc436e80d9009a154412c83730ad608841c680f5154a26dc07c80e100f6125483087df0fc240ec3de8c7d239e14d405a842d01261274412803e80f703643658a4504422a9412c838d136e03e407080f501a20014291833d01161e9c361807b20f6013c0a8812d0c4e026c01840f9809a1b242898515158e08ac24a40f584422a945228647136e0134068856b01ea03840db916b0a462b94099836a81eb00140688221154a191c57886dd0db61aac2b581b51f1612e428d855d0a5e320c1b78ff881e32b74134907281df0a9417d888281db14544dc813b08f9039e12c812507160952071c4950e0226444b9407f82be0ada02bc0e30d561afc291850b13a21d7412c804f00ae0c341a58255009e0014073815502a2013424a8e3f002e01fc2a7891706fd039e00280e506ba38fc3818707002e01fc497898d161623bc58d40e583c60394380905f12dd03961f38aec81c707fc35580330d7e148c4e892210eba001400b80e30962099c0278e6b05c63a3a071c03d0a821b2c10180ee8003000409840d580020842069c0010499032600083a08107000404140c7800205c201bc001006d02f6000894480ff000403f40af80022142055c00113f9029e00085f0814b00041d840a180020d3a04cc001073d025e00081148127000418e408f800209e2043c001045d02160008e9c8103000442240798002462a038c001174901960008bce80c3000405e4059800208d202bc0011cd1014e000826e807b00040c840358002064a019c001031500c60008356805f105c2a5402d800200b415a8e00805b00b46dd82e11d8500b617b9098802f00048a8400f800200b486940038002167c11a85ef0b6a161c2af85dd000609345d282190bf245441b886130ba2005c007851d0d1a1cb4298823f01f601dc6bd836306ba135c1ca911d0882129433984a120020244167829f00de3162016c00101ce09041238ce2804b3adc16f8f56803b417c54d400d95da244c2478ac8801701dc00086c1000609bc2fc81c500160d3c1ae800d005e19ec355875d0b4a2744007899d00ad0036000800306ba002c1a7884504de19ec2d88161040a038c800400b800211b4137884516d21b0433b85f9004e01dc001835d06c61cb457a8aed067a37fc127838301a607641db834d10490016001800180021bd40dc801d000200140dc85b908c100060168005004a06e42e78043001600345c485c70ca6000401e840d169a03ec0838833059e00c402d807105d60f7c1f8806f07de40bc2528e12806300140dc8b890b8e002c000842f1bc500b600280250372002c00685b90042147419f8547004d00ae23b837e804b06e400ec00b000a00045c4800d003a060c0c3874b004a13849138106803b002c00e4025800a002c0068001067e025a00ec0010d11002e00e800b044200b400e8961005600f4012402d83fe0012012c01d000a097c0008119057a0094018402b803a001412f85b9057a118200ec00504be007436882c50846000401e86cb0cea19dc2218abb01250076002825f03fe07cc1628423040200742e38679014e00f472e9141095a40bc09580fb059e041c8bc806f026a306a00ec0051cba0004002825f03fe00c40f984230b3e16f40938369007a45040e3813522f204aa005c2bd0de900160dc80050002229c00586f5005600740028081000200840fc83390cea00b40d584f50a0a141c71383110ba643ac1aa402d80161cb40028001005a391c71c828b1d0d00b6396824f028a01941c0910c80570074002800b0102000404c81f90e5a03d47428e3b050e28a200ec00501fa020419f800b067200140198119072215b41fe82c900f100160dc80350ada00cc0008005005a0204005818700a606cc0439053067200f400e829b0042046437a805901f640bc1278679076e076c052872d20be1d1405987a10056018457a8adf052e193a00ec033000200140168053006a020400e800b02322fec64f8ca3039600f40d981f91966328437a80fb205e194c33a806f075632da016c3ff0192094421f400580a600d4040856d00660074005800100421bd401e81b3030e041c07d902f0972250c8a081950a3607e434f86bb00b2001405980a5005a01bc16783c3010a0a6433d40858ada19dc1fd85d302ae159a002c0590016020401e80fb00a60ce4127813d006645041d989430d76146c25c8035036640bc37a872d030e0a6c2b6801d064e0004010811913ba47c41e382cf0a2e01bc3f787470e8a1ee43d08061022200141fa843107a60682030c375015501660408053006a06cc0fc800b0672093c0199141128612e481786f50e5a00f407d8187053615b400e802106b619e42969053059201644ee802b06860b3c28b806f01e20444247847b0eae2caa029c0350ada00cc00e800b00020084029821f01ca1bd40c3810720a6250c8a0819522e60b241df843903d6082a029c0330002014a01ac033003a002c00086f5007a06dc0c381b9057a087c1d280e520a6082c01a810700a7221c0e98840806b))) (q (q (ReplayFast.packedGroup 6 0x14e40c2802e803b01dc0158039101e48f435586c7004e190c55d856b0d7e18fc81c804d0da200c4027862b00ae0144086906d094e027c129882506c60072028c56b0056008401c923d0d561afc013863f1576190c4078077020a023403e84f70d0609942c284bd0d3a142400e81650156014202bc0850212043c15f8032809f06dc00284531ab20e8c0338d5b05be355410189da809b008483d836b0099002602c8087040619cc004401d803a0794327404d8696282c256821e8077022424481ec80731aac03b8b21057a00141ae836312262aec368870d15da26e404e90a70c5602e456f402b8072147c291851b00ee00ac002835d006e2aec01d402b949e00ac01c851f0a46146c03b80270c5600a401fcb1b1616263459989e1165100ae5278abb0da200e428d8077005600fc3f3800506be296c4e5819b164900fe015851f0a46146c03b8005028200dc01dc1b70c1900ae01c851f0a46146c03b802b000a0d7c1ae8037036e035c01d80a516423562015c6cb0c5600e428f85230a1601dc110800506be00fc0158afb149a2c040cd89bc8057153c077898100562c4a01fcaaf155a20bc55540398a3e148c28d850b0d5601dc1108abb0da2429c01f8005003b193c01c8ac3159200744b3403980721b440268ad9148235bc4d9404d81de013449b82b312d1013634b905f029611dc54f403992e62bb401c8ae6807f1b4485382210a3e148c28d850b00ee00140a0836312e62b24576803995be2a9c2a7802a80031644000402986be001200dc12105c20bdc014835f06ba00cc17d81b5003600e44c4898d13020a944bd80070576424c311805901f60e8c913834b1d5900e6090801b015e01e409489cb0fce001c5998653076e1b2c52d819b080500be05789cb1666006c3f38a5b03362c940038271076d00a61ae855d0bad005e2ae8034802b3dd462883f11ee5001e0038005009e0d741b1858901162bb2003c03f0036001c37a801500ae1b0200ac121000e1bd401f8039064e05ac3ae8015005e1f940f18e83002e00a45788aed12e62b2433590070bc61f8c1f88c14805f1bd4003875d00d61aac0264015807205ac09080070dea1aac03586bf13a2142c00a804f000a0d7c2c4802e80d7001c5a6404d93a20056024803f000e1bd4355825910220f3c35f8581093213b404086eb016209843fb80148073001c360402f81e2032401f81b70e92022c0268b0b139e2ca423c813b142e0f543a287c50182197a014c03f03c6005c5788aed12e62b242468539200e1f8c3db8745073601bc07080bd0115005e01f80050dbe1b6c26487cb0fa61e0c34c8017036e1d242578539009a2b144da8adb185a197a00bc6f504b200fc05e838f01c2128c12a8539158a08f44b740078dea1aac38686f504b21ba401f80170abe03440148647000e23b2014c5890dea0964374803f002e166c24c855f0d5615ac0688ccb0c96172c57486a10a36136c20e82210c1a006c15781650236017c05f81671ca2043200bc03f0abe1bd4355856b04b2034403586cb015601ec26084b90a3618b426d869d026604bc26b802f09a600a432f8443002e0fe407f836f046617042b382c301ba3944045804d00ea00e4052866915b626d40608d9a807335f47bf8d151f0e025401c40758cc619b462b80751f01022e01f80990ade1c1c2e4407b80d61b2c2af807b01d6104c1de845480f71d3c2dd86a103ee332a035c6cd00d601e426b8244807f0364072807b08da02a4070808b012600fc3ec818e8127013c37a86ab01a20014064835f06ba1b44110870d0c8e028434a80e30b660ed4049854d0aba41ec0658e3f0062039c111812d01e1038e34a86f5000a088412a86ab0e1a0d7c064856b01a206d4078813d01c606141b782cb1c7d038e37a80050442095409e86ab0e1a0d74064856b01a20dac2eb8e3f0a9a369a050d2190de9022e07286f50d5615ac12c80d10da21c3466583bd0d7e1a84574855d04c6199407c811f006101ee03d86f504b20e3406c80e50116038c0268703139e03c432f80ed0ea61d543a287c722b62ca40508e3f1b6e013a076c6f50442095432f80d901ca022c071804d0e06273c078899b096e2ca4070804f014238fc0b487d91615028637a86ab0972157429780a081c71bd4355856b01a21544382870701c615bc110865f0e1a09540cd80f515e5022e06c808b15da154403d8973007e039437a86ab0ad609641b980d104420e3432f870d04aa03b456f80f58c8e013c83087e30e8a14541bf89df159e04841b5408b80f600fc37a80e519061aac2b58259000a1b74380896f0da208841c6865f0e1a26d4027808b06c6028472880870446095c41288ba81431bd4355870d0dea039464186ab01b203d436386bf067a16ec2de80fd0142394437a8259020e17fa07ac0f500f61bd40728c8301b2042c019803d0aba42042ff410b8dea096407e80e5190602847288107871a06da07ec6f501ca320c04040f58dea039464186ab06ee021c10e86f501ca09642b580d101f2134c12486f501ca320c355837701b2188c07e8ff51f06029401f880101e903f606c80fd1efa10ac68940fd814a19a401f40f9942a409c2ae82ac81eb28fc38088be81cb1bd406c822104aa013c28d851f0a46142c00280e51c7e0d7c078812913be1d0c2ef856316161c1c47940f19322) (ReplayFast.packedGroup 6 0xbb200ac00700ee0014007800d15da0d8c15e88cb0d061554034800700ee000c00980310d8e0c9c063802b000a001c03b800f001a2bb41b182bd008a016411180030026232c2ae86fb025e140a009c015000d003e003800f0062004c00ac2bd234e0dec25385e9011a0152009c00d0016001c00780310a3e01dc00a9075226e01a491f824f009e02cc2a8848900260cac8244015801e00c45708015247e093a00ac00b000e01dc00780310a3e006c00a83b70aba006407d832b027a009405980cd09420f0402e80e8804b002c28a91c90fc61d140ae8021824200d200cc72d0176003c018808f2366007405985f3096d0056005847f000e01dc007803100e6004e10680fa801f001c007846d0902123c059800b00070af400a800300b2020405386f102c5003e28983e90e5a001c00780fb00420034047801d140643940058013049e006436482d30166013c57040138aba0cec0a38865246e004c0a64021801e03ec1db85230e5a1fa4406923d0d2a141c1278539024205dc26a800b22d606c400ec37d124d003e28983e9000a001c010801d00de002c15e8011076e00940598015094a003c01b402581de01da008c0070a36157404b923d00ee00344938391049e00644ef8121227e2024012905120ba0044816802c804b005400140218a26006c2b0872d000e1d043a2903b0aee1f8c2b9803f200e14ac29485250aa602cc1db84b90a3618b491e84db001a093c57a813d0f820e0c3528283124e1f542b28ae10ada025c1e9862b092e0a0406783370d210076289801d076e153c80387e10bbe0084055812102b238a42644021876e401c3f183e90166016c1818180803b001c28d923d00ee2164127401b87ba09f200cc38110aa2922001c003014d005600a84a5000d005600a80ab0036110a00ac0211ca2005400e810d0abe111401e81b5082e10542a18035037a098402585bf038202f400c80db026e017c031841c802b0054010c003000d007602181c10abe00f401a8105003a20f42218445082e023403e84d9102100762af803d0206021c01a801b8b8e00567178006801b0014003807706ba2c8400a80a501aa03240068f6100660014003807706be0d74010803915720e4439681a5034606cc0d88d75001603cc05d813d003a1bfc5978603044a02cc00d855120fe00c200ec0f3001600141ae806506be032405280071652180c112801b006201bc0158c4d0a3615743f6809104761b0200dc49b01861a0a00ac039000e01dc35780a501aa03240068f6107120df400d80150976302c36083b71f3a03ca00dc039014a0354064800d1ec20e241be800700ee1abc16883150d2a0edc305880d01f500562ad86a11bfd0036003801d067200cc00d816b000e001403b835f06ba035406480a500420004079800d1c5e15541d68009002a3acc023883d00c1005617c82df1ef641ec7a9400982d6001c10e80b30bfa1cb40c28077000a00841c881a30ada06cc0d2800b001201641a588b3142a103c0a4804d004e009422c841c8013011c0fa8203107a00244eb8595002a037c1448c3a802b35c414589f8801b05ac0c280210102020c33e8683010e10cc2f38203042600542b681b30016010402488b30446116c32280c5162a12842c6827700624894037800c8093314468780df1af101060b790c50e4d005634181b707220c7c8d3906d00620f3400a401b867a0ce402081f5000a001c03b835d03ae179c01980d5014a03cc396801b0366012441e8017076e04a46f083331b55006e0db839100363782024c0ab016600d42ae825b076e04a40514041867a001c19c800500ee0d7406480a501e62ae409e85d7000a15342ae83b70252369c17c8db280670014003807706ba00cc19c80c9014a001c5908e5680670294002800700ee0d7459080490192395c00e833d157203cc0198041007a04f40909221076e153472a82e307310126002800700ee0d740528b210053387c17c82f705be39946d0907b1ca9002e028800b009200a448040498092014601c9000809f000c30140498e0a002a020c55d0079002e01c844c80072e24010800b000618442db8057057a08742988713101a0102001c00b087a18442db84391712000c0108531099a00d4024805103aa013a001c00300b1002e5c480530bf2235c040800b094210dc3a7803480af01c404080d30e25014628f86ce809f27643cb874e80170af4005400d806201dc396800d089a0a8c0028c5b005603541718e2f18a2312c1a58086801b2b9c327800d033d013601881ef090a12041af892e808314ec2b681b7007900fe28985510ee500e600e80068063001c00e82ce800700c42528c5f010217dc0e286170a62152403c800300921b4c29989d913a2147c4ce4031810201e400180790bee071430b85310a820d3401e823f1c4e06dc30a81ae805f06d4089402b81f602cc1e283b6804f03ec1db812901660edc34382ce803b00ac35586bf247a00e42b580270c7e190c55d86d120720134018801d21ea097404d910501b6082c03184290a110076002856b0d5600ac01c880f247a009c31f8643157601dc01086c70d7e40e402686d10062013c02b863b0ca600741ae835f0036088c017804503fa140c0538efd030a02940208ca4805f00c4315869500ee0084086906d08da19cc253809f010220942de803f09d6)) (q (ReplayFast.packedGroup 5 0x93c35780030016001c60580fb032e00c4008806f0d821b1c28d8017037628fc4758c8118fe19e40098c52802f00240078aed000a006400340158002093c19c8001049e1abc2f080150fa21cd400180690012003c57680170016001400381bb0033074430140178002093c001800b0e5a004c07b80b5016e053c00e4015800e0004127923d0a360edc357880d01f6003c576806d00ed004e0038001049e48f428d83b70d5e203407d850b001200c4002800f15da1b6c001800b0e5a0a7c30180b3147e143c3e887d30f721a641fa84e9020201da008c0010672093a004c001049e0ce439680030016003c56d800515da1b6c36f8aef0002093c35785e1006210643e185df001248f4285851b076e132409080aa8013000412786af0bc200c405980110ab60eda000c007000a0004590800f001a07445764001801e0034002800700ee2bb436b8aef0602000c005872d00260c9c19e80fb027a000400a80090e82006400b81210036048c018401b800a003c57686d715de000c005872d000e45bc0668adb007602cc05d8635100a0a0a00cc55d064e008472f400987061a941a8400180260cf407d813d064e001c396800f001a2bbc1c1800515da1b6c36f80770602006c00083b70a2201b409487cb00fe1e3403483eb06150006180800f001a2bbc39683830026006c003800500ee2bb41b186db0dba232c124802303fa002400085190d3e3e22004c00700ee0014007800d15da157428d86dd119616042c586ad13b200640148005000e01dc007800d15da0d8c71786530bae002400f4023800e0014007800d15da146c009833d01f604f4193872d15de0e0c36b80030016082c0ef830b0f221e3c10d882905062b6c83a87ef0061006e19e8007001e0034002807715da0d8c36e88cb0bce005428d855d049200042c586ad13b2006471780ad0bae00f40048060803315745ee867d1eee098c1c8841d034600f2000c001077d0056007800d0c9d004e003800f001a001403b8aed06c60c044658331024e004c28d855d04921b1c28c853c8027003c006830105fe148c3274011801e1cb45768aef15b618d40bf4003801e1cb40028007001a2bb457786dd0dbe1b5c0098031000611b4252849f01662b6c1ea86350a4e18c43dd8aa30f9228fc0118759140626d407d813b070e42ea001c0130062001c03b8005001e003457683630db62bbc15e872d000602cc00a802f0cb6043407d81b3016a145c4da813b070e06743a887530bbe1d1449e8011076d00560038077000a003c0068aed000602cc00980310dba01a400a850b0a36148c1db80fb00da04a43e982dd0d322b6c26289b50276) (ReplayFast.packedGroup 0 0x72003400a8009000a003c57686dd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29541 : (runProg 6 (evenMask 217) (s29541,get4 s29541 0) p29541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h84 h87 h90 h93 h96 h112 h116 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3800,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1027 84),(R Z5469 u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1874,(R Z6718 u70 70),Z1874,Z1874⟩,⟨Z2748,Z7257,Z2748,Z2748⟩⟩,⟨⟨(R u84 Z175 84),(R Z4494 u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1156,(R (R Z5623 u90 90) u126 126),Z1156,Z1156⟩,⟨Z2060,Z6865,Z2060,Z2060⟩,⟨(R (R Z2891 u116 116) u128 128),(R Z7367 u16 16),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z389,(R (R Z4833 u90 90) u112 112),Z389,Z389⟩,⟨Z1360,(R Z5800 u126 126),Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R Z6965 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3278 64),Z7520,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R Z5034 u126 126),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1589,Z6208,Z1589,Z1589⟩,⟨(R u113 Z2506 113),Z7119,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3553,Z7669,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1068 u29 29),(R Z5497 u126 126),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1943,(R Z6764 u16 16),Z1943,Z1943⟩,⟨(R Z2782 u126 126),(R Z7296 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R Z4586 u96 96),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1205,(R Z5666 u96 96),Z1205,Z1205⟩,⟨Z2087,(R Z6903 u70 70),Z2087,Z2087⟩,⟨(R (R Z2997 u90 90) u126 126),Z7415,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z459,Z4879,Z459,Z459⟩,⟨Z1409,(R Z5837 u126 126),Z1409,Z1409⟩,⟨(R u107 Z2277 107),(R Z6985 u70 70),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3352,Z7574,Z3352,Z3352⟩⟩,⟨⟨Z755,(R (R Z5225 u87 87) u96 96),Z755,Z755⟩,⟨(R u64 Z1638 64),Z6304,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2522,(R Z7176 u16 16),Z2522,Z2522⟩,⟨Z3616,Z7710,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4200 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,(R (R Z5545 u87 87) u96 96),Z1106,Z1106⟩,⟨(R Z1991 u70 70),Z6809,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2819,(R Z7321 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z320,Z4680,Z320,Z320⟩,⟨Z1257,(R Z5754 u96 96),Z1257,Z1257⟩,⟨Z2155,(R (R Z6921 u16 16) u70 70),Z2155,Z2155⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z7435,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4956 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1494 93),(R Z5871 u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R Z7012 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3432,Z7603,Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5288,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,Z6426,Z1768,Z1768⟩,⟨Z2575,(R Z7197 u116 116),Z2575,Z2575⟩,⟨Z3680,Z7738,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4352 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R (R Z5580 u87 87) u112 112),Z1134,Z1134⟩,⟨Z2038,(R Z6834 u116 116),Z2038,Z2038⟩,⟨(R u64 Z2849 64),(R Z7339 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z356,Z4750,Z356,Z356⟩,⟨Z1313,(R Z5773 u96 96),Z1313,Z1313⟩,⟨Z2206,(R Z6939 u70 70),Z2206,Z2206⟩,⟨Z3176,Z7459,Z3176,Z3176⟩⟩,⟨⟨(R Z590 u16 16),Z4994,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1534,(R Z6056 u70 70),Z1534,Z1534⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7065 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3493,Z7644,Z3493,Z3493⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5429 u87 87) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u107 Z1827 107),Z6486,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,Z7230,Z2681,Z2681⟩,⟨Z3759,Z7780,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z5475,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R Z1887 u116 116),(R Z6722 u70 70),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2754,Z7261,Z2754,Z2754⟩⟩,⟨⟨(R u84 Z183 84),(R Z4560 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1160,(R (R Z5633 u90 90) u112 112),Z1160,Z1160⟩,⟨Z2064,Z6872,Z2064,Z2064⟩,⟨(R u49 Z2902 49),(R Z7377 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z400 u70 70),(R Z4859 u96 96),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1371,(R Z5807 u112 112),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R Z6971 u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3317,Z7533,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z716 78),(R Z5045 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u93 Z1610 93),(R Z6234 u16 16),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2510 113),Z7133,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3569,Z7683,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1091 u87 87),(R Z5504 u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1959,(R Z6770 u16 16),Z1959,Z1959⟩,⟨(R Z2786 u126 126),(R Z7300 u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z268 u14 14),Z4600,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1215,(R Z5671 u96 96),Z1215,Z1215⟩,⟨(R Z2096 u112 112),(R Z6907 u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7419,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z475,(R Z4889 u112 112),Z475,Z475⟩,⟨Z1414,(R (R Z5845 u112 112) u126 126),Z1414,Z1414⟩,⟨(R u45 Z2300 45),(R Z6992 u70 70),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3372,Z7584,Z3372,Z3372⟩⟩,⟨⟨(R Z772 u77 77),(R (R Z5237 u90 90) u96 96),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6332 u116 116),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7182 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,Z7715,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1110,(R (R Z5550 u87 87) u96 96),Z1110,Z1110⟩,⟨(R Z1995 u70 70),Z6815,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2835 u87 87),(R Z7325 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z331,(R (R Z4704 u112 112) u126 126),Z331,Z331⟩,⟨(R Z1276 u29 29),(R (R Z5759 u96 96) u126 126),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2178,(R (R Z6926 u16 16) u70 70),Z2178,Z2178⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z7442,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4970 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1501 93),Z5984,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2325 109),(R Z7032 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3437,Z7619,Z3437,Z3437⟩⟩,⟨⟨Z883,(R Z5298 u112 112),Z883,Z883⟩,⟨Z1778,Z6438,Z1778,Z1778⟩,⟨(R u113 Z2612 113),Z7204,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3688,Z7755,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,(R Z4392 u87 87),Z141,Z141⟩,⟨Z1143,(R Z5590 u90 90),Z1143,Z1143⟩,⟨Z2046,Z6842,Z2046,Z2046⟩,⟨(R u64 Z2855 64),(R Z7344 u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z363,Z4783,Z363,Z363⟩,⟨Z1317,(R Z5778 u96 96),Z1317,Z1317⟩,⟨(R u43 Z2223 43),(R Z6944 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3252,Z7477,Z3252,Z3252⟩⟩,⟨⟨Z602,(R Z5013 u96 96),Z602,Z602⟩,⟨(R (R Z1542 u14 14) u29 29),(R Z6068 u70 70),(R (R Z1542 u14 14) u29 29),(R (R Z1542 u14 14) u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7078,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3500,Z7654,Z3500,Z3500⟩⟩,⟨⟨Z962,(R (R Z5438 u90 90) u112 112),Z962,Z962⟩,⟨Z1837,Z6536,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z7234,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3763,(R Z7787 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z5483 u112 112),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R u45 Z1892 45),Z6736,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2763,Z7274,Z2763,Z2763⟩⟩,⟨⟨Z189,(R (R Z4570 u96 96) u112 112),Z189,Z189⟩,⟨Z1164,(R (R Z5643 u90 90) u112 112),Z1164,Z1164⟩,⟨Z2068,(R Z6886 u70 70),Z2068,Z2068⟩,⟨(R u113 Z2937 113),(R (R Z7388 u16 16) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z404,(R Z4864 u96 96),Z404,Z404⟩,⟨Z1389,(R Z5816 u126 126),Z1389,Z1389⟩,⟨(R u43 Z2246 43),(R Z6975 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3321,Z7537,Z3321,Z3321⟩⟩,⟨⟨(R u78 (R (R Z721 u70 70) u77 77) 78),(R Z5052 u126 126),(R u78 (R (R Z721 u70 70) u77 77) 78),(R u78 (R (R Z721 u70 70) u77 77) 78)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z6248 u16 16),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2514 113),Z7139,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,Z7695,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4042 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,(R (R (R Z5516 u87 87) u90 90) u112 112),Z1098,Z1098⟩,⟨Z1970,Z6781,Z1970,Z1970⟩,⟨Z2795,(R Z7305 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z272 u14 14),Z4624,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1224 u20 20),(R Z5693 u112 112),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2101 u112 112),(R Z6911 u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u107 Z3037 107),Z7425,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4897 u112 112),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1434 u20 20),(R Z5853 u112 112),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2308 45),(R Z6997 u70 70),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3382,(R Z7592 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z804 78),(R Z5270 u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6366,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z7189,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,(R Z7723 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4248 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R (R Z5564 u87 87) u126 126),Z1114,Z1114⟩,⟨Z2018,Z6821,Z2018,Z2018⟩,⟨(R Z2839 u87 87),(R Z7329 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4716 u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1293 93),(R (R Z5763 u96 96) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,(R (R Z6930 u16 16) u70 70),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7449,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4978 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z6034 u70 70),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 Z2331 45),Z7044,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,Z7634,Z3462,Z3462⟩⟩,⟨⟨(R Z906 u20 20),(R Z5306 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1782,Z6458,Z1782,Z1782⟩,⟨(R u113 Z2617 113),Z7215,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3712,Z7770,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4416 u87 87) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1147 u70 70),(R (R Z5609 u90 90) u96 96),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z2051,Z6850,Z2051,Z2051⟩,⟨(R u64 Z2860 64),(R Z7354 u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z372,(R Z4811 u126 126),Z372,Z372⟩,⟨Z1321,(R (R Z5784 u96 96) u126 126),Z1321,Z1321⟩,⟨(R u107 Z2228 107),(R Z6950 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3261 u128 128),Z7491,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z608,(R Z5017 u96 96),Z608,Z608⟩,⟨(R u93 (R u78 Z1553 78) 93),Z6112,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u64 Z2452 64),Z7095,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3517,Z7658,Z3517,Z3517⟩⟩,⟨⟨(R Z988 u87 87),Z5446,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1853,Z6572,Z1853,Z1853⟩,⟨(R u113 Z2718 113),Z7240,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3769,Z7792,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1063 u29 29),(R Z5489 u112 112),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u109 Z1930 109),Z6752,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2773,Z7288,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4581 u96 96) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1168,(R (R Z5652 u90 90) u126 126),Z1168,Z1168⟩,⟨Z2079,(R Z6895 u70 70),Z2079,Z2079⟩,⟨Z2971,Z7411,Z2971,Z2971⟩⟩,⟨⟨Z429,(R Z4871 u112 112),Z429,Z429⟩,⟨Z1398,(R Z5828 u112 112),Z1398,Z1398⟩,⟨(R u107 Z2270 107),(R Z6979 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3327,Z7569,Z3327,Z3327⟩⟩,⟨⟨(R Z747 u16 16),Z5214,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1630,Z6296,Z1630,Z1630⟩,⟨(R u113 Z2518 113),Z7143,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3599,(R Z7700 u116 116),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R (R Z5530 u87 87) u126 126),Z1102,Z1102⟩,⟨Z1981,Z6800,Z1981,Z1981⟩,⟨Z2809,(R Z7312 u16 16),Z2809,Z2809⟩⟩,⟨⟨Z309,(R Z4654 u112 112),Z309,Z309⟩,⟨(R u84 Z1240 84),(R Z5701 u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6917 u16 16) u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R Z7429 u116 116),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z512,Z4928,Z512,Z512⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5862 u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2312 45),(R (R Z7004 u70 70) u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3401,Z7599,Z3401,Z3401⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5275 u96 96) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1749,Z6410,Z1749,Z1749⟩,⟨(R u113 Z2555 113),Z7193,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,Z7734,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4332 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1125,(R Z5573 u87 87),Z1125,Z1125⟩,⟨Z2023,Z6826,Z2023,Z2023⟩,⟨Z2844,(R Z7334 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z351 u87 87),(R Z4741 u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1309,(R Z5768 u96 96),Z1309,Z1309⟩,⟨Z2202,(R Z6935 u70 70),Z2202,Z2202⟩,⟨(R u64 Z3169 64),Z7455,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4987 u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z6044 u70 70),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 Z2337 45),(R Z7056 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3467,(R Z7638 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u84 Z922 84),(R Z5419 u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1807,(R Z6476 u116 116),Z1807,Z1807⟩,⟨(R Z2651 u20 20),Z7223,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3721,Z7776,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4440 u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1152,(R (R Z5613 u90 90) u96 96),Z1152,Z1152⟩,⟨Z2055,Z6854,Z2055,Z2055⟩,⟨Z2882,(R Z7363 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z384,(R (R Z4824 u87 87) u126 126),Z384,Z384⟩,⟨Z1325,Z5792,Z1325,Z1325⟩,⟨(R u107 Z2233 107),(R Z6961 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3268 64),Z7504,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z615,(R Z5024 u112 112),Z615,Z615⟩,⟨Z1579,Z6182,Z1579,Z1579⟩,⟨(R u49 Z2495 49),Z7110,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3545,Z7664,Z3545,Z3545⟩⟩,⟨⟨(R u84 Z1020 84),(R Z5465 u96 96),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1863,(R Z6713 u70 70),Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z7246,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3793,Z7838,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1029 84),(R (R Z5471 u96 96) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1876,(R Z6719 u70 70),Z1876,Z1876⟩,⟨Z2749,Z7258,Z2749,Z2749⟩⟩,⟨⟨(R u84 Z177 84),(R Z4496 u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1157,(R Z5626 u90 90),Z1157,Z1157⟩,⟨Z2061,(R Z6869 u116 116),Z2061,Z2061⟩,⟨(R (R Z2892 u116 116) u128 128),(R Z7368 u16 16),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z396,(R Z4834 u90 90),Z396,Z396⟩,⟨Z1362,(R Z5802 u112 112),Z1362,Z1362⟩,⟨(R u107 Z2238 107),(R (R Z6966 u70 70) u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3279 64),Z7527,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u78 Z709 78),(R Z5037 u112 112),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1590,(R Z6216 u116 116),Z1590,Z1590⟩,⟨(R u113 Z2507 113),(R Z7123 u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3555,Z7674,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z5499 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,(R Z6766 u16 16),Z1949,Z1949⟩,⟨Z2783,(R Z7297 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z251,(R Z4588 u96 96),Z251,Z251⟩,⟨Z1209,(R (R Z5667 u96 96) u112 112),Z1209,Z1209⟩,⟨Z2088,(R Z6904 u70 70),Z2088,Z2088⟩,⟨(R u43 Z3015 43),Z7416,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z462,(R Z4881 u126 126),Z462,Z462⟩,⟨Z1410,(R Z5838 u112 112),Z1410,Z1410⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6986 u70 70),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3353,Z7576,Z3353,Z3353⟩⟩,⟨⟨Z756,(R (R Z5233 u87 87) u126 126),Z756,Z756⟩,⟨(R u64 Z1640 64),Z6314,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2523 49),(R Z7177 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,Z7712,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4214 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1107,Z1107⟩,⟨(R Z1992 u70 70),Z6810,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2821,(R Z7322 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z322,(R Z4694 u112 112),Z322,Z322⟩,⟨Z1258,(R Z5755 u96 96),Z1258,Z1258⟩,⟨Z2175,(R (R Z6923 u16 16) u70 70),Z2175,Z2175⟩,⟨(R (R u124 Z3101 124) u128 128),Z7436,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4961 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1496 93),Z5964,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R Z7018 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3433,Z7608,Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5290 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R Z6430 u116 116),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z7198,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3682,Z7739,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4382 u87 87) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1136,(R (R Z5582 u87 87) u126 126),Z1136,Z1136⟩,⟨Z2041,Z6835,Z2041,Z2041⟩,⟨(R u64 Z2851 64),(R Z7340 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z357,(R Z4774 u96 96),Z357,Z357⟩,⟨Z1314,(R (R Z5774 u96 96) u112 112),Z1314,Z1314⟩,⟨(R u43 Z2212 43),(R Z6940 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,Z7464,Z3211,Z3211⟩⟩,⟨⟨(R Z591 u16 16),(R Z4997 u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1537,(R Z6058 u70 70),Z1537,Z1537⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7069,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3495,Z7648,Z3495,Z3495⟩⟩,⟨⟨(R Z958 u20 20),(R Z5430 u87 87),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u107 Z1828 107),Z6506,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),Z7231,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3760,(R Z7782 u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z5476 u112 112),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1888 u116 116),(R Z6725 u70 70),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨Z2756,Z7263,Z2756,Z2756⟩⟩,⟨⟨(R u84 Z184 84),(R Z4562 u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1161,(R (R Z5636 u90 90) u126 126),Z1161,Z1161⟩,⟨Z2065,Z6879,Z2065,Z2065⟩,⟨(R u113 Z2921 113),(R Z7379 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4861 u96 96),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1385,(R (R Z5809 u112 112) u126 126),Z1385,Z1385⟩,⟨Z2242,(R Z6972 u70 70),Z2242,Z2242⟩,⟨Z3318,(R Z7534 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u78 (R (R Z718 u70 70) u77 77) 78),(R Z5047 u112 112),(R u78 (R (R Z718 u70 70) u77 77) 78),(R u78 (R (R Z718 u70 70) u77 77) 78)⟩,⟨(R u93 Z1611 93),(R Z6236 u16 16),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2511 113),Z7134,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3570,Z7688,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨Z1095,(R Z5508 u126 126),Z1095,Z1095⟩,⟨Z1962,(R Z6773 u16 16),Z1962,Z1962⟩,⟨Z2787,(R Z7301 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z269 u14 14),(R Z4604 u112 112),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1216,(R Z5678 u126 126),Z1216,Z1216⟩,⟨(R Z2097 u112 112),(R Z6908 u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7421,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4892 u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1416,(R Z5846 u112 112),Z1416,Z1416⟩,⟨(R u45 Z2301 45),(R Z6993 u70 70),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3373,Z7588,Z3373,Z3373⟩⟩,⟨⟨(R Z773 u77 77),(R (R Z5242 u90 90) u112 112),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6334,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7184 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R Z7718 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4234 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R (R Z5554 u87 87) u112 112),Z1111,Z1111⟩,⟨Z1996,Z6818,Z1996,Z1996⟩,⟨(R Z2836 u87 87),(R Z7326 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z333,(R Z4706 u112 112),Z333,Z333⟩,⟨Z1278,(R Z5760 u96 96),Z1278,Z1278⟩,⟨Z2195,(R (R (R Z6927 u16 16) u70 70) u116 116),Z2195,Z2195⟩,⟨(R u45 Z3111 45),Z7444,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4974 u87 87) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1503 93),Z5988,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7038,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3439,(R Z7623 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z901,(R Z5301 u126 126),Z901,Z901⟩,⟨Z1779,Z6442,Z1779,Z1779⟩,⟨(R u113 Z2613 113),Z7206,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,(R Z7759 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4402 u87 87) u112 112),Z146,Z146⟩,⟨(R Z1144 u70 70),(R (R Z5593 u90 90) u112 112),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z2048,Z6844,Z2048,Z2048⟩,⟨(R u64 Z2857 64),(R Z7347 u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z365,(R Z4803 u96 96),Z365,Z365⟩,⟨Z1318,(R (R Z5779 u96 96) u112 112),Z1318,Z1318⟩,⟨(R u43 Z2225 43),(R Z6946 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3255,(R Z7479 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z603,(R Z5014 u96 96),Z603,Z603⟩,⟨(R (R Z1543 u14 14) u29 29),(R Z6086 u70 70),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7083,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3501,(R Z7655 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z971 84),(R Z5439 u90 90),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1841,Z6538,Z1841,Z1841⟩,⟨(R u113 Z2712 113),Z7236,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3764,(R Z7788 u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5484,Z1042,Z1042⟩,⟨(R u109 Z1918 109),Z6739,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2764,(R Z7278 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z194,(R (R Z4572 u96 96) u112 112),Z194,Z194⟩,⟨Z1165,(R (R (R Z5645 u90 90) u112 112) u126 126),Z1165,Z1165⟩,⟨Z2069,(R Z6889 u70 70),Z2069,Z2069⟩,⟨Z2942,Z7400,Z2942,Z2942⟩⟩,⟨⟨(R Z405 u70 70),(R (R Z4866 u96 96) u126 126),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1390,(R Z5821 u126 126),Z1390,Z1390⟩,⟨(R u43 Z2247 43),(R Z6976 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3322,Z7562,Z3322,Z3322⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R Z5056 u126 126),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1626,(R Z6252 u16 16),Z1626,Z1626⟩,⟨(R u113 Z2515 113),(R Z7140 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3581,Z7697,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4044 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,(R (R Z5517 u87 87) u90 90),Z1099,Z1099⟩,⟨Z1972,Z6784,Z1972,Z1972⟩,⟨Z2797,(R Z7307 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R Z273 u14 14),(R Z4632 u112 112),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1226 u20 20),(R Z5696 u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6912 u70 70) u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),Z7426,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4899 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5855 u112 112) u126 126),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2309 45),(R Z7001 u70 70),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3392,Z7593,Z3392,Z3392⟩⟩,⟨⟨(R u78 Z805 78),(R Z5271 u96 96),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1731,Z6402,Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z7190,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,Z7727,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4329 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,(R (R Z5567 u87 87) u112 112),Z1115,Z1115⟩,⟨Z2020,Z6822,Z2020,Z2020⟩,⟨Z2840,(R Z7330 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z348,Z4720,Z348,Z348⟩,⟨(R u93 Z1299 93),(R Z5764 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z6932 u70 70),Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7451,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z559,(R (R Z4981 u90 90) u96 96),Z559,Z559⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z6036 u70 70),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2332 45),Z7049,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,Z7635,Z3463,Z3463⟩⟩,⟨⟨(R Z907 u20 20),(R Z5308 u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1784,Z6460,Z1784,Z1784⟩,⟨(R Z2626 u116 116),Z7218,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3715,(R Z7771 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4420 u87 87),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1149,(R (R Z5610 u90 90) u96 96),Z1149,Z1149⟩,⟨Z2052,(R Z6851 u116 116),Z2052,Z2052⟩,⟨Z2869,(R Z7356 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z375 u16 16),Z4812,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1322,(R Z5785 u96 96),Z1322,Z1322⟩,⟨(R u107 Z2229 107),(R Z6955 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3262 u128 128),Z7492,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z610,(R (R Z5019 u96 96) u126 126),Z610,Z610⟩,⟨Z1572,Z6118,Z1572,Z1572⟩,⟨(R Z2457 u16 16),Z7098,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3519,Z7660,Z3519,Z3519⟩⟩,⟨⟨(R u84 Z1016 84),(R Z5449 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1856,Z6588,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z7242,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3771,Z7813,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3855,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1064 u29 29),(R Z5492 u126 126),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨(R u109 Z1931 109),Z6754,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2776,(R Z7293 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4582 u96 96) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R Z5663 u96 96),Z1201,Z1201⟩,⟨Z2081,(R Z6897 u70 70),Z2081,Z2081⟩,⟨(R Z2972 u60 60),Z7412,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4872,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,(R (R Z5830 u112 112) u126 126),Z1400,Z1400⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6980 u70 70),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3328,Z7570,Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),(R Z5217 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1632 64),Z6298,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2519 113),(R Z7163 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3601,Z7701,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4102 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R Z5542 u87 87) u96 96),Z1103,Z1103⟩,⟨Z1983,Z6806,Z1983,Z1983⟩,⟨Z2815,(R Z7316 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z310,(R Z4656 u112 112),Z310,Z310⟩,⟨Z1243,(R Z5703 u126 126),Z1243,Z1243⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6918 u16 16) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3082 124),Z7430,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4929,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1449 124),(R (R Z5864 u112 112) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2313 109),(R Z7005 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3413,(R Z7600 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5276 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z6414,Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z7194,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3671,Z7735,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4337,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,(R (R Z5575 u87 87) u126 126),Z1126,Z1126⟩,⟨Z2025,Z6827,Z2025,Z2025⟩,⟨(R u64 Z2845 64),(R Z7335 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4746 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1310,(R (R Z5769 u96 96) u112 112),Z1310,Z1310⟩,⟨Z2203,(R Z6936 u70 70),Z2203,Z2203⟩,⟨(R u64 Z3171 64),(R Z7456 u116 116),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4989 u90 90) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1519,(R Z6050 u70 70),Z1519,Z1519⟩,⟨(R u109 Z2360 109),(R Z7057 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z7639,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z5421 u87 87) u96 96),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u107 Z1815 107),Z6478,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7227,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3733,(R Z7777 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4450 u90 90) u112 112),Z172,Z172⟩,⟨Z1153,(R (R (R Z5615 u90 90) u96 96) u126 126),Z1153,Z1153⟩,⟨Z2056,Z6857,Z2056,Z2056⟩,⟨(R (R Z2887 u116 116) u128 128),(R Z7364 u16 16),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z386,(R Z4825 u87 87),Z386,Z386⟩,⟨Z1326,(R Z5794 u126 126),Z1326,Z1326⟩,⟨(R u107 Z2234 107),(R Z6962 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3272 64),Z7508,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z616,(R Z5027 u126 126),Z616,Z616⟩,⟨Z1580,Z6186,Z1580,Z1580⟩,⟨(R u49 Z2496 49),Z7112,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3546,Z7665,Z3546,Z3546⟩⟩,⟨⟨(R u84 Z1021 84),(R Z5466 u96 96),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1864,(R Z6714 u70 70),Z1864,Z1864⟩,⟨Z2731,Z7251,Z2731,Z2731⟩,⟨Z3794,(R Z7844 u116 116),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1032 84),(R Z5472 u96 96),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1884 u116 116),(R Z6720 u70 70),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨Z2750,Z7259,Z2750,Z2750⟩⟩,⟨⟨(R u84 Z179 84),(R Z4506 u126 126),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1158,(R (R Z5627 u90 90) u112 112),Z1158,Z1158⟩,⟨Z2062,Z6870,Z2062,Z2062⟩,⟨Z2893,(R Z7373 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z397,(R (R Z4836 u90 90) u126 126),Z397,Z397⟩,⟨Z1365,Z5803,Z1365,Z1365⟩,⟨(R u107 Z2239 107),(R Z6967 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3280 64),Z7531,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u78 Z710 78),(R Z5040 u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1591,Z6218,Z1591,Z1591⟩,⟨(R u113 Z2508 113),Z7124,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3557,Z7676,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R Z5501 u112 112) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1955,(R Z6767 u16 16),Z1955,Z1955⟩,⟨(R Z2784 u126 126),(R Z7298 u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z263,Z4592,Z263,Z263⟩,⟨Z1210,(R Z5668 u96 96),Z1210,Z1210⟩,⟨Z2091,(R Z6905 u70 70),Z2091,Z2091⟩,⟨(R u43 Z3018 43),Z7417,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z463,(R Z4884 u112 112),Z463,Z463⟩,⟨Z1411,(R Z5841 u126 126),Z1411,Z1411⟩,⟨(R u45 Z2298 45),(R (R Z6987 u70 70) u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,Z7581,Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z5234 u87 87),Z758,Z758⟩,⟨(R u64 Z1643 64),Z6316,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2524 49),(R Z7178 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R Z7713 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4216 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5547 u87 87) u96 96),Z1108,Z1108⟩,⟨(R Z1993 u70 70),Z6812,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2827,(R Z7323 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z328,(R Z4696 u112 112),Z328,Z328⟩,⟨Z1270,(R (R Z5756 u96 96) u112 112),Z1270,Z1270⟩,⟨Z2176,(R (R Z6924 u16 16) u70 70),Z2176,Z2176⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7438,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4964 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1497 93),Z5978,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),(R Z7023 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,Z7612,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5293 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1774,Z6434,Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z7200,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3683,Z7746,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4384 u87 87) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R Z5586 u87 87) u126 126),Z1139,Z1139⟩,⟨Z2043,Z6836,Z2043,Z2043⟩,⟨Z2853,(R Z7341 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z359,(R Z4779 u112 112),Z359,Z359⟩,⟨Z1315,(R Z5775 u96 96),Z1315,Z1315⟩,⟨(R u43 Z2214 43),(R (R Z6941 u70 70) u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3220 64),Z7466,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z593,(R Z5000 u126 126),Z593,Z593⟩,⟨(R (R Z1540 u14 14) u29 29),(R Z6060 u70 70),(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7070,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3496,Z7652,Z3496,Z3496⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5433 u90 90) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u107 Z1830 107),Z6518,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2688 49),Z7232,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3761,Z7783,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1039 84) u116 116),(R Z5479 u126 126),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1889 u116 116),(R Z6727 u70 70),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨Z2757,Z7268,Z2757,Z2757⟩⟩,⟨⟨(R u84 Z186 84),(R Z4564 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1162,(R (R Z5638 u90 90) u112 112),Z1162,Z1162⟩,⟨Z2066,(R Z6884 u70 70),Z2066,Z2066⟩,⟨(R u113 Z2924 113),(R Z7384 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z402 u70 70),(R Z4862 u96 96),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1387,(R Z5810 u112 112),Z1387,Z1387⟩,⟨(R u43 Z2243 43),(R Z6973 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3319,Z7535,Z3319,Z3319⟩⟩,⟨⟨(R u78 (R (R Z719 u70 70) u77 77) 78),(R (R Z5049 u112 112) u126 126),(R u78 (R (R Z719 u70 70) u77 77) 78),(R u78 (R (R Z719 u70 70) u77 77) 78)⟩,⟨(R u93 Z1614 93),(R Z6242 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2512 113),Z7137,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,Z7691,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4010 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,(R (R (R Z5511 u87 87) u90 90) u96 96),Z1096,Z1096⟩,⟨Z1964,(R Z6775 u16 16),Z1964,Z1964⟩,⟨Z2790,(R (R Z7302 u16 16) u116 116),Z2790,Z2790⟩⟩,⟨⟨Z270,(R Z4614 u126 126),Z270,Z270⟩,⟨Z1217,(R Z5685 u126 126),Z1217,Z1217⟩,⟨(R Z2099 u112 112),(R Z6909 u70 70),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7423,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4894 u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1419,(R Z5848 u126 126),Z1419,Z1419⟩,⟨(R u45 Z2305 45),(R Z6994 u70 70),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3375,Z7589,Z3375,Z3375⟩⟩,⟨⟨(R Z774 u77 77),(R (R Z5245 u90 90) u126 126),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6336,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7186 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,Z7719,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4236 u112 112),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1112,(R (R Z5557 u87 87) u126 126),Z1112,Z1112⟩,⟨Z2006,Z6819,Z2006,Z2006⟩,⟨(R Z2837 u87 87),(R (R Z7327 u16 16) u116 116),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z335,(R Z4708 u112 112),Z335,Z335⟩,⟨(R Z1279 u29 29),(R Z5761 u96 96),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2196,(R (R Z6928 u16 16) u70 70),Z2196,Z2196⟩,⟨(R u109 Z3143 109),Z7445,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4975 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1507 93),Z6006,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2329,Z7041,Z2329,Z2329⟩,⟨Z3445,Z7628,Z3445,Z3445⟩⟩,⟨⟨(R Z904 u20 20),(R Z5303 u112 112),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1780,Z6452,Z1780,Z1780⟩,⟨(R u113 Z2614 113),Z7211,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3708,Z7764,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4404 u87 87) u112 112),Z152,Z152⟩,⟨(R Z1145 u70 70),(R (R Z5596 u90 90) u126 126),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2049,Z6848,Z2049,Z2049⟩,⟨(R u64 Z2858 64),(R Z7351 u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z366,Z4805,Z366,Z366⟩,⟨Z1319,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1319,Z1319⟩,⟨(R u107 Z2226 107),(R Z6947 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3258 u128 128),Z7484,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z605,(R Z5015 u96 96),Z605,Z605⟩,⟨(R (R Z1544 u14 14) u29 29),(R Z6088 u70 70),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7086,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3505,Z7656,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z5441 u90 90) u126 126),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1849,Z6540,Z1849,Z1849⟩,⟨(R u113 Z2713 113),Z7238,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3765,(R Z7789 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1045,(R Z5486 u126 126),Z1045,Z1045⟩,⟨(R u109 Z1924 109),Z6742,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2770,Z7281,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),(R Z4574 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1166,(R (R Z5646 u90 90) u112 112),Z1166,Z1166⟩,⟨Z2076,(R Z6890 u70 70),Z2076,Z2076⟩,⟨Z2946,Z7402,Z2946,Z2946⟩⟩,⟨⟨Z406,(R Z4867 u96 96),Z406,Z406⟩,⟨Z1391,(R Z5823 u112 112),Z1391,Z1391⟩,⟨(R u43 Z2249 43),(R (R Z6977 u70 70) u116 116),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩,⟨⟨Z724,(R Z5208 u87 87),Z724,Z724⟩,⟨Z1627,(R Z6256 u16 16),Z1627,Z1627⟩,⟨(R u113 Z2516 113),Z7141,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3582,Z7698,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4082 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1100,(R (R (R Z5519 u87 87) u90 90) u126 126),Z1100,Z1100⟩,⟨Z1975,Z6787,Z1975,Z1975⟩,⟨Z2807,(R Z7308 u16 16),Z2807,Z2807⟩⟩,⟨⟨Z300,(R Z4642 u126 126),Z300,Z300⟩,⟨(R Z1227 u20 20),(R Z5698 u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6913 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3042 107),Z7427,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4903 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5856 u112 112),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2310 45),(R Z7002 u70 70),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,Z7597,Z3395,Z3395⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z5272 u96 96) u112 112),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1742,Z6404,Z1742,Z1742⟩,⟨(R u113 Z2553 113),Z7191,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3653,Z7728,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4330 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1122,(R (R Z5570 u87 87) u126 126),Z1122,Z1122⟩,⟨Z2021,Z6823,Z2021,Z2021⟩,⟨Z2841,(R Z7332 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z349 u87 87),(R Z4730 u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1304 u90 90),(R (R Z5766 u96 96) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2200,(R Z6933 u70 70),Z2200,Z2200⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7453,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z565,(R Z4982 u90 90),Z565,Z565⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (R Z6040 u16 16) u70 70),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2334 45),(R Z7053 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3464,Z7636,Z3464,Z3464⟩⟩,⟨⟨Z908,(R Z5312 u126 126),Z908,Z908⟩,⟨(R u43 Z1789 43),Z6466,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2649 u60 60),Z7220,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3716,Z7772,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4430 u90 90) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1150,(R (R Z5611 u90 90) u96 96),Z1150,Z1150⟩,⟨Z2053,Z6852,Z2053,Z2053⟩,⟨Z2870,(R Z7358 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4816 u87 87) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1323,(R (R Z5788 u96 96) u126 126),Z1323,Z1323⟩,⟨(R u107 Z2230 107),(R Z6959 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3266 64),Z7497,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z612,(R Z5020 u96 96),Z612,Z612⟩,⟨Z1577,Z6134,Z1577,Z1577⟩,⟨(R u49 Z2490 49),Z7108,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3521,(R Z7662 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5452 u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1859,Z6646,Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z7243 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3773,Z7819,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,(R Z5494 u112 112),Z1065,Z1065⟩,⟨(R u109 Z1936 109),Z6758,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2779,(R Z7294 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4583 u96 96) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,(R Z5664 u96 96),Z1203,Z1203⟩,⟨Z2082,(R (R Z6901 u16 16) u70 70),Z2082,Z2082⟩,⟨(R u124 Z2975 124),Z7413,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4874 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5831 u112 112),Z1401,Z1401⟩,⟨(R u107 Z2272 107),(R Z6982 u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3339,Z7571,Z3339,Z3339⟩⟩,⟨⟨(R Z749 u16 16),(R Z5220 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u64 Z1634 64),Z6300,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2520 113),(R Z7173 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3613,Z7703,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4114 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R (R Z5543 u87 87) u96 96),Z1104,Z1104⟩,⟨Z1986,Z6807,Z1986,Z1986⟩,⟨Z2816,(R Z7317 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z315,(R Z4666 u126 126),Z315,Z315⟩,⟨(R u84 Z1246 84),(R Z5707 u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6919 u16 16) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3094 124),Z7432,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4931,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5865 u112 112),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2314 109),(R Z7006 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,Z7601,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5283 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,Z6418,Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z7195,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3672,(R Z7736 u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4338,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R (R Z5577 u87 87) u112 112),Z1128,Z1128⟩,⟨Z2032,Z6832,Z2032,Z2032⟩,⟨Z2846,(R Z7336 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z353,Z4747,Z353,Z353⟩,⟨Z1311,(R Z5770 u96 96),Z1311,Z1311⟩,⟨Z2204,(R Z6937 u70 70),Z2204,Z2204⟩,⟨(R u64 Z3173 64),Z7457,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4992 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1530,(R Z6052 u70 70),Z1530,Z1530⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7059 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3489,Z7641,Z3489,Z3489⟩⟩,⟨⟨(R Z934 u90 90),(R Z5423 u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1818 107),Z6480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7228,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3756,Z7778,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4462 u90 90) u126 126),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1154,(R (R Z5616 u90 90) u96 96),Z1154,Z1154⟩,⟨Z2057,Z6860,Z2057,Z2057⟩,⟨(R (R Z2888 u116 116) u128 128),(R (R Z7365 u16 16) u116 116),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4828 u90 90) u96 96),Z387,Z387⟩,⟨Z1327,Z5796,Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R Z6963 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3273 64),Z7509,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z617,Z5030,Z617,Z617⟩,⟨Z1581,Z6188,Z1581,Z1581⟩,⟨(R u49 Z2499 49),(R Z7113 u116 116),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3547,Z7667,Z3547,Z3547⟩⟩,⟨⟨(R u84 Z1023 84),(R Z5467 u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1867,(R (R Z6715 u16 16) u70 70),Z1867,Z1867⟩,⟨Z2734,Z7253,Z2734,Z2734⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1036 84),Z5473,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1886 u116 116),(R Z6721 u70 70),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨Z2751,(R Z7260 u116 116),Z2751,Z2751⟩⟩,⟨⟨(R u84 Z181 84),(R Z4556 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1159,(R (R Z5630 u90 90) u126 126),Z1159,Z1159⟩,⟨Z2063,Z6871,Z2063,Z2063⟩,⟨(R u49 Z2895 49),(R Z7374 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z399,(R Z4839 u96 96),Z399,Z399⟩,⟨Z1367,(R Z5805 u126 126),Z1367,Z1367⟩,⟨(R u107 Z2240 107),(R Z6969 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3284 64),Z7532,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u78 Z713 78),(R Z5042 u112 112),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1592,Z6220,Z1592,Z1592⟩,⟨(R u113 Z2509 113),Z7125,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,(R Z7678 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),(R Z5502 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,(R Z6768 u16 16),Z1956,Z1956⟩,⟨(R Z2785 u126 126),(R Z7299 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z266,Z4596,Z266,Z266⟩,⟨Z1211,(R (R Z5670 u96 96) u126 126),Z1211,Z1211⟩,⟨Z2094,(R Z6906 u70 70),Z2094,Z2094⟩,⟨(R Z3021 u60 60),(R Z7418 u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z474,(R Z4887 u126 126),Z474,Z474⟩,⟨Z1413,(R Z5843 u112 112),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R Z6988 u70 70),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3359,(R Z7583 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z767,(R Z5235 u90 90),Z767,Z767⟩,⟨(R Z1646 u16 16),Z6320,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2525 49),(R Z7181 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,Z7714,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1109,Z1109⟩,⟨(R Z1994 u70 70),Z6814,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2830,(R Z7324 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z330,(R (R Z4702 u112 112) u126 126),Z330,Z330⟩,⟨(R Z1275 u29 29),(R Z5757 u96 96),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2177,(R (R Z6925 u16 16) u70 70),Z2177,Z2177⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z7440,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4969 u87 87) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1499 93),Z5982,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R (R Z7027 u70 70) u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3436,Z7614,Z3436,Z3436⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5296 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1775,Z6436,Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z7203,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3684,Z7750,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4388 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u70 70),(R (R Z5588 u90 90) u96 96),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z2044,Z6839,Z2044,Z2044⟩,⟨(R u64 Z2854 64),(R Z7343 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z360,(R Z4782 u126 126),Z360,Z360⟩,⟨Z1316,(R (R Z5777 u96 96) u126 126),Z1316,Z1316⟩,⟨(R u43 Z2216 43),(R Z6942 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3237,Z7475,Z3237,Z3237⟩⟩,⟨⟨Z597,(R Z5012 u96 96),Z597,Z597⟩,⟨(R Z1541 u29 29),(R Z6066 u70 70),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7073,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3498,Z7653,Z3498,Z3498⟩⟩,⟨⟨(R Z960 u20 20),(R Z5435 u90 90),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1833,Z6520,Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R Z7233 u116 116),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3762,Z7784,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1040 84) u116 116),Z5481,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1890,(R Z6732 u16 16),Z1890,Z1890⟩,⟨Z2759,Z7270,Z2759,Z2759⟩⟩,⟨⟨(R u84 Z187 84),(R Z4566 u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1163,(R (R Z5641 u90 90) u126 126),Z1163,Z1163⟩,⟨Z2067,(R (R Z6885 u16 16) u70 70),Z2067,Z2067⟩,⟨(R u113 Z2928 113),(R Z7386 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z403 u70 70),(R (R Z4863 u96 96) u112 112),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1388,(R Z5812 u126 126),Z1388,Z1388⟩,⟨(R u43 Z2244 43),(R Z6974 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3320,Z7536,Z3320,Z3320⟩⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R Z5050 u112 112),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1617,(R Z6244 u16 16),Z1617,Z1617⟩,⟨(R u113 Z2513 113),Z7138,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z7693,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4012 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1097,(R (R Z5513 u87 87) u90 90),Z1097,Z1097⟩,⟨Z1965,(R Z6777 u16 16),Z1965,Z1965⟩,⟨Z2793,(R Z7303 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R Z271 u14 14),Z4620,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1223 u20 20),(R Z5691 u126 126),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2100 u112 112),(R Z6910 u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7424,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4896 u112 112) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1425,(R Z5852 u126 126),Z1425,Z1425⟩,⟨(R u45 Z2306 45),(R (R Z6996 u70 70) u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3378,Z7590,Z3378,Z3378⟩⟩,⟨⟨(R Z776 u77 77),Z5257,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6350,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),Z7188,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,Z7721,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R Z4246 u126 126),Z88,Z88⟩,⟨Z1113,(R (R Z5561 u87 87) u112 112),Z1113,Z1113⟩,⟨Z2017,Z6820,Z2017,Z2017⟩,⟨(R Z2838 u87 87),(R Z7328 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z341,(R Z4714 u126 126),Z341,Z341⟩,⟨(R u93 Z1292 93),(R Z5762 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R (R Z6929 u16 16) u70 70),Z2197,Z2197⟩,⟨(R u109 Z3145 109),Z7447,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4977 u87 87) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1510 93),Z6008,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2330 45),Z7042,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,Z7633,Z3460,Z3460⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5305 u112 112) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1781,Z6456,Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z7213,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3710,Z7769,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4414 u87 87) u126 126),Z159,Z159⟩,⟨(R Z1146 u70 70),(R (R Z5608 u90 90) u96 96),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2050,Z6849,Z2050,Z2050⟩,⟨Z2859,(R Z7353 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z369,(R Z4808 u112 112),Z369,Z369⟩,⟨Z1320,(R (R Z5782 u96 96) u112 112),Z1320,Z1320⟩,⟨(R u107 Z2227 107),(R Z6949 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3260 u128 128),Z7489,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z607,(R (R Z5016 u96 96) u112 112),Z607,Z607⟩,⟨(R Z1545 u14 14),(R Z6094 u70 70),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u64 Z2449 64),Z7092,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3506,Z7657,Z3506,Z3506⟩⟩,⟨⟨Z982,(R Z5444 u96 96),Z982,Z982⟩,⟨Z1850,Z6554,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7239,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3767,Z7791,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,Z5487,Z1046,Z1046⟩,⟨(R u109 Z1925 109),Z6751,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2772,(R Z7283 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z200 1),(R Z4576 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R (R Z5648 u90 90) u126 126),Z1167,Z1167⟩,⟨Z2078,(R Z6892 u70 70),Z2078,Z2078⟩,⟨Z2965,Z7409,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z4868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z5826 u126 126),Z1397,Z1397⟩,⟨(R u43 Z2251 43),(R Z6978 u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3326,Z7568,Z3326,Z3326⟩⟩,⟨⟨(R Z746 u16 16),(R Z5212 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1629 64),(R Z6280 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2517 113),Z7142,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3598,Z7699,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4084 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R (R Z5522 u87 87) u96 96),Z1101,Z1101⟩,⟨Z1980,Z6797,Z1980,Z1980⟩,⟨Z2808,(R Z7311 u16 16),Z2808,Z2808⟩⟩,⟨⟨Z308,Z4648,Z308,Z308⟩,⟨(R u84 Z1239 84),(R (R Z5700 u112 112) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6914 u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3044 107),Z7428,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4927 u96 96),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u84 Z1447 84),(R Z5858 u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2311 45),(R Z7003 u70 70),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3399,Z7598,Z3399,Z3399⟩⟩,⟨⟨(R (R Z828 u96 96) u112 112),(R Z5273 u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1748,Z6406,Z1748,Z1748⟩,⟨(R u113 Z2554 113),Z7192,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3654,Z7733,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4331 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1123,(R (R Z5572 u87 87) u112 112),Z1123,Z1123⟩,⟨Z2022,Z6825,Z2022,Z2022⟩,⟨(R u64 Z2842 64),(R Z7333 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4732 u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1308,(R Z5767 u96 96),Z1308,Z1308⟩,⟨Z2201,(R Z6934 u70 70),Z2201,Z2201⟩,⟨(R u64 Z3162 64),Z7454,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨Z579,(R (R Z4986 u90 90) u112 112),Z579,Z579⟩,⟨(R u93 (R Z1517 u77 77) 93),(R Z6042 u70 70),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 Z2335 45),(R Z7054 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3465,Z7637,Z3465,Z3465⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z5418 u87 87) u90 90),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u43 Z1801 43),(R Z6474 u116 116),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7222 u116 116),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3719,Z7773,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4436 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1151,(R (R (R Z5612 u90 90) u96 96) u112 112),Z1151,Z1151⟩,⟨Z2054,Z6853,Z2054,Z2054⟩,⟨Z2876,(R Z7360 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4821 u87 87) u112 112),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1324,(R Z5791 u112 112),Z1324,Z1324⟩,⟨(R u107 Z2232 107),(R Z6960 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3267 64),Z7503,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z614,Z5022,Z614,Z614⟩,⟨Z1578,Z6174,Z1578,Z1578⟩,⟨(R u49 Z2491 49),Z7109,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3525,Z7663,Z3525,Z3525⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5464 u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1862,Z6694,Z1862,Z1862⟩,⟨(R u113 Z2725 113),Z7244,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3774,Z7828,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1067 u29 29),Z5495,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1939,Z6760,Z1939,Z1939⟩,⟨(R Z2781 u126 126),(R Z7295 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4584 u96 96) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1204,(R Z5665 u96 96),Z1204,Z1204⟩,⟨Z2085,(R Z6902 u70 70),Z2085,Z2085⟩,⟨(R u124 Z2986 124),Z7414,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4878 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R Z5833 u126 126),Z1403,Z1403⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6983 u70 70),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3351,(R Z7573 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z750,(R Z5223 u87 87),Z750,Z750⟩,⟨Z1636,Z6302,Z1636,Z1636⟩,⟨(R u113 Z2521 113),(R Z7175 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,Z7708,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4116 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R Z5544 u87 87) u96 96),Z1105,Z1105⟩,⟨Z1990,Z6808,Z1990,Z1990⟩,⟨Z2818,(R Z7320 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z318,(R Z4668 u126 126),Z318,Z318⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5753 u96 96),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6920 u16 16) u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z7434,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4935 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1493 93),(R (R Z5868 u112 112) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z7007 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3418,Z7602,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5287 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,Z6422,Z1756,Z1756⟩,⟨(R u113 Z2558 113),Z7196,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3675,Z7737,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4350 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1132,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1132,Z1132⟩,⟨Z2035,Z6833,Z2035,Z2035⟩,⟨Z2847,(R (R Z7338 u16 16) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z354,(R Z4749 u126 126),Z354,Z354⟩,⟨Z1312,(R (R Z5772 u96 96) u126 126),Z1312,Z1312⟩,⟨Z2205,(R Z6938 u70 70),Z2205,Z2205⟩,⟨(R u64 Z3174 64),Z7458,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z589,Z4993,Z589,Z589⟩,⟨Z1532,(R Z6054 u70 70),Z1532,Z1532⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7064 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3491,Z7643,Z3491,Z3491⟩⟩,⟨⟨Z936,(R (R Z5426 u87 87) u112 112),Z936,Z936⟩,⟨(R u107 Z1819 107),Z6482,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7229,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3758,Z7779,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z174,(R Z4474 u96 96),Z174,Z174⟩,⟨Z1155,(R (R Z5620 u90 90) u112 112),Z1155,Z1155⟩,⟨Z2058,Z6863,Z2058,Z2058⟩,⟨(R Z2889 u116 116),(R Z7366 u16 16),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z388,(R Z4829 u90 90),Z388,Z388⟩,⟨Z1333,Z5798,Z1333,Z1333⟩,⟨(R u107 Z2236 107),(R Z6964 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3274 64),Z7518,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u45 Z631 45),(R Z5031 u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1582,Z6206,Z1582,Z1582⟩,⟨(R u49 Z2505 49),Z7115,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3550,(R Z7668 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z5468 u96 96) u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1870,(R Z6716 u70 70),Z1870,Z1870⟩,⟨Z2742,Z7255,Z2742,Z2742⟩,Z3799⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29541 ok29541)

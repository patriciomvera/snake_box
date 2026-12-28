import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
set_option maxRecDepth 524288 in
private def s27665 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214393) (lf 3589) (lf 3589)) (node (lf 5299825134215644166) (lf 7049401782529048) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 97855) (lf 31197024304) (lf 97855) (lf 97855)) (node (lf 124651) (lf 34402754596) (lf 124651) (lf 124651))) (node (node (lf 27017941639) (lf 13426109218846) (lf 27017941639) (lf 27017941639)) (node (lf 6556273527833738) (lf 7894102402167838) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 11406618186253316) (lf 34395414536) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 62245549) (lf 12667215437866) (lf 62245549) (lf 62245549))) (node (node (lf 2285640201) (lf 15420862808142) (lf 2285640201) (lf 2285640201)) (node (lf 16380782793870) (lf 7893279647489068) (lf 16380782793870) (lf 16380782793870)) (node (lf 31729226948) (lf 16240641856524) (lf 31729226948) (lf 31729226948)) (node (lf 51031095356) (lf 32809996336) (lf 51031095356) (lf 51031095356))) (node (node (lf 14868143220872) (lf 12526305176592) (lf 14868143220872) (lf 14868143220872)) (node (lf 8739122713) (lf 7262024408537146) (lf 8739122713) (lf 8739122713)) (node (lf 114393) (lf 17623898707982) (lf 114393) (lf 114393)) (node (lf 205107) (lf 17623910766652) (lf 205107) (lf 205107)))) (node (node (node (lf 83595) (lf 215423) (lf 83595) (lf 83595)) (node (lf 7661178405) (lf 7894513913724952) (lf 7661178405) (lf 7661178405)) (node (lf 17062196767) (lf 32807681086) (lf 17062196767) (lf 17062196767)) (node (lf 61196965) (lf 17618535745572) (lf 61196965) (lf 61196965))) (node (node (lf 71179) (lf 13424770706476) (lf 71179) (lf 71179)) (node (lf 8200149541) (lf 14040012724254) (lf 8200149541) (lf 8200149541)) (node (lf 14114132549) (lf 7331424369671176) (lf 14114132549) (lf 14114132549)) (node (lf 67493613) (lf 8175853869497386) (lf 67493613) (lf 67493613))) (node (node (lf 21258769) (lf 7047339124469776) (lf 21258769) (lf 21258769)) (node (lf 32664022707) (lf 13217258045484) (lf 32664022707) (lf 32664022707)) (node (lf 8389164252630158) (lf 34406425612) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 222127) (lf 17618539415602) (lf 222127) (lf 222127))) (node (node (lf 96410) (lf 13763254194192) (lf 96410) (lf 96410)) (node (lf 13219017609368) (lf 14044576127040) (lf 13219017609368) (lf 13219017609368)) (node (lf 31765017) (lf 12251944214548) (lf 31765017) (lf 31765017)) (node (lf 200005) (lf 8389851421921360) (lf 200005) (lf 200005)))) (node (node (node (lf 43330181) (lf 13770105589776) (lf 43330181) (lf 43330181)) (node (lf 14107828777) (lf 6063278089326622) (lf 14107828777) (lf 14107828777)) (node (lf 13219823971486) (lf 34395396104) (lf 13219823971486) (lf 13219823971486)) (node (lf 64868007) (lf 16790412874790) (lf 64868007) (lf 64868007))) (node (node (lf 9434640309819908) (lf 26218131502) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 31720821924) (lf 11842331629608) (lf 31720821924) (lf 31720821924)) (node (lf 7614145052117128) (lf 13075775757324) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65923827) (lf 12668289180720) (lf 65923827) (lf 65923827))) (node (node (lf 76435) (lf 10877037722640) (lf 76435) (lf 76435)) (node (lf 21173666596884) (lf 7190417102631982) (lf 21173666596884) (lf 21173666596884)) (node (lf 54894281) (lf 34409577484) (lf 54894281) (lf 54894281)) (node (lf 213273) (lf 17617735679032) (lf 213273) (lf 213273))) (node (node (lf 25443865) (lf 6766277536267288) (lf 25443865) (lf 25443865)) (node (lf 25685227187) (lf 15420843147342) (lf 25685227187) (lf 25685227187)) (node (lf 104091) (lf 17617726241812) (lf 104091) (lf 104091)) (lf 214359))) (node (node (node (lf 43855495) (lf 13216056901656) (lf 43855495) (lf 43855495)) (node (lf 15967659052168) (lf 11840989452318) (lf 15967659052168) (lf 15967659052168)) (node (lf 34544647869) (lf 6485350165793800) (lf 34544647869) (lf 34544647869)) (node (lf 29152811) (lf 6909078489036838) (lf 29152811) (lf 29152811))) (node (node (lf 27824824975) (lf 15418975371328) (lf 27824824975) (lf 27824824975)) (node (lf 14910510631) (lf 12804404311080) (lf 14910510631) (lf 14910510631)) (node (lf 14649955853) (lf 16239836547084) (lf 14649955853) (lf 14649955853)) (node (lf 25854794584152) (lf 15968178829360) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 48053911) (lf 7259819748120592) (lf 48053911) (lf 48053911)) (node (lf 25683650199) (lf 12806283359286) (lf 25683650199) (lf 25683650199)) (node (lf 64336533) (lf 6485350971100174) (lf 64336533) (lf 64336533)) (node (lf 202023) (lf 17617736727612) (lf 202023) (lf 202023))) (node (node (lf 87715) (lf 6415395885439000) (lf 87715) (lf 87715)) (node (lf 8809174868251802) (lf 15972892200996) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 17622443339984) (lf 6274522567693348) (lf 17622443339984) (lf 17622443339984)) (lf 201065)))) (node (node (node (node (lf 34315) (lf 221561) (lf 34315) (lf 34315)) (node (lf 24606232199) (lf 12527377345560) (lf 24606232199) (lf 24606232199)) (node (lf 17062723131) (lf 34418287666) (lf 17062723131) (lf 17062723131)) (node (lf 124579) (lf 6627328363884580) (lf 124579) (lf 124579))) (node (node (lf 27015844485) (lf 14182426123294) (lf 27015844485) (lf 27015844485)) (node (lf 8245948290253962) (lf 7190827272011806) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 52791941) (lf 7331012052807688) (lf 52791941) (lf 52791941)) (node (lf 17074789935) (lf 16240641859626) (lf 17074789935) (lf 17074789935))) (node (node (lf 4464137) (lf 30107562080) (lf 4464137) (lf 4464137)) (node (lf 8737021457) (lf 6767929488075820) (lf 8737021457) (lf 8737021457)) (node (lf 6020685853485732934) (lf 24710766604) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 13449173378055230) (lf 32811572272) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 81563) (lf 7894100523119632) (lf 81563) (lf 81563)) (node (lf 17068585) (lf 14181209775162) (lf 17068585) (lf 17068585)) (node (lf 126687) (lf 11289871009812) (lf 126687) (lf 126687)) (node (lf 210231) (lf 16793908840510) (lf 210231) (lf 210231)))) (node (node (node (lf 68101) (lf 11221713563664) (lf 68101) (lf 68101)) (node (lf 6587436553) (lf 7895063669542936) (lf 6587436553) (lf 6587436553)) (node (lf 17062190623) (lf 34422242926) (lf 17062190623) (lf 17062190623)) (node (lf 64342725) (lf 17620146364452) (lf 64342725) (lf 64342725))) (node (node (lf 40705675) (lf 14041878648867) (lf 40705675) (lf 40705675)) (node (lf 14645748269) (lf 15414400696350) (lf 14645748269) (lf 14645748269)) (node (lf 5911824443228325896) (lf 8177086256685064) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 67493585) (lf 8176266186360874) (lf 67493585) (lf 67493585))) (node (node (lf 54600334) (lf 10464720859152) (lf 54600334) (lf 54600334)) (node (lf 16655124874386) (lf 7262022529488940) (lf 16655124874386) (lf 16655124874386)) (node (lf 13040393805) (lf 32797388812) (lf 13040393805) (lf 13040393805)) (node (lf 206089) (lf 16798737551410) (lf 206089) (lf 206089))) (node (node (lf 16530971) (lf 14038133676048) (lf 16530971) (lf 16530971)) (node (lf 25818386584) (lf 15418964099136) (lf 25818386584) (lf 25818386584)) (node (lf 59093705) (lf 32787947540) (lf 59093705) (lf 59093705)) (node (lf 211273) (lf 17624184446032) (lf 211273) (lf 211273)))) (node (node (node (lf 69127) (lf 15412515341840) (lf 69127) (lf 69127)) (node (lf 22726658697) (lf 7048440515153950) (lf 22726658697) (lf 22726658697)) (node (lf 98881) (lf 17611280620552) (lf 98881) (lf 98881)) (node (lf 12674634408839240) (lf 13491315433510) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 10615529999) (lf 26220228662) (lf 10615529999) (lf 10615529999)) (node (lf 6589011495) (lf 7189591663598632) (lf 6589011495) (lf 6589011495)) (node (lf 8177645701662856) (lf 19876816908) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 17212950832818) (lf 32795812912) (lf 17212950832818) (lf 17212950832818))) (node (node (lf 76421) (lf 6555857423192080) (lf 76421) (lf 76421)) (node (lf 5588619561984091158) (lf 7050091930091566) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 54893257) (lf 15970863194124) (lf 54893257) (lf 54893257)) (node (lf 210207) (lf 16795517886520) (lf 210207) (lf 210207))) (node (node (lf 17052177) (lf 7892177451498520) (lf 17052177) (lf 17052177)) (node (lf 25416263323) (lf 29966229512) (lf 25416263323) (lf 25416263323)) (node (lf 49757) (lf 16795508449300) (lf 49757) (lf 49757)) (lf 218459))) (node (node (node (lf 5509489161) (lf 14182424550424) (lf 5509489161) (lf 5509489161)) (node (lf 6320051723) (lf 7893277768440862) (lf 6320051723) (lf 6320051723)) (node (lf 17618139969720) (lf 17614501858312) (lf 17618139969720) (lf 17618139969720)) (node (lf 65920747) (lf 17617462523942) (lf 65920747) (lf 65920747))) (node (node (lf 27829018251) (lf 25812597824) (lf 27829018251) (lf 27829018251)) (node (lf 25681548967) (lf 13216721174568) (lf 25681548967) (lf 25681548967)) (node (lf 14649952781) (lf 11704602217484) (lf 14649952781) (lf 14649952781)) (node (lf 25854790905912) (lf 15968447265840) (lf 25854790905912) (lf 25854790905912))) (node (node (lf 14955029) (lf 6415532250651664) (lf 14955029) (lf 14955029)) (node (lf 33201942183) (lf 13218600222774) (lf 33201942183) (lf 33201942183)) (node (lf 64073876) (lf 12938336296974) (lf 64073876) (lf 64073876)) (node (lf 197931) (lf 8387374836385852) (lf 197931) (lf 197931))) (node (node (lf 5263725831013024772) (lf 7259820821862424) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17070651) (lf 29974093862) (lf 17070651) (lf 17070651)) (node (lf 52837) (lf 8174478674646052) (lf 52837) (lf 52837)) (lf 199021)))) (node (node (node (node (lf 75397) (lf 212349) (lf 75397) (lf 75397)) (node (lf 31052353159) (lf 7190414149841944) (lf 31052353159) (lf 31052353159)) (node (lf 8740691487) (lf 34408015416) (lf 8740691487) (lf 8740691487)) (node (lf 27576901) (lf 16792291405860) (lf 27576901) (lf 27576901))) (node (node (lf 27022140041) (lf 26213940254) (lf 27022140041) (lf 27022140041)) (node (lf 6588487181) (lf 13215378997278) (lf 6588487181) (lf 6588487181)) (node (lf 20746823) (lf 17616917786632) (lf 20746823) (lf 20746823)) (node (lf 12886153763527726) (lf 8175029235770410) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 4463113) (lf 51182712) (lf 4463113) (lf 4463113)) (node (lf 10700453750265896) (lf 7894104281216044) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 6020685853350202382) (lf 31165800460) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 199555) (lf 7331017689952306) (lf 199555) (lf 199555))) (node (node (lf 41760403) (lf 7190825392963600) (lf 41760403) (lf 41760403)) (node (lf 31748649) (lf 7191381591232576) (lf 31748649) (lf 31748649)) (node (lf 126615) (lf 17614236567572) (lf 126615) (lf 126615)) (node (lf 212283) (lf 16799546006590) (lf 212283) (lf 212283)))) (node (node (node (lf 5511685) (lf 13421542128656) (lf 5511685) (lf 5511685)) (node (lf 14103629321) (lf 14039205845016) (lf 14103629321) (lf 14103629321)) (node (lf 25954184879) (lf 9776422983688) (lf 25954184879) (lf 25954184879)) (node (lf 29151847) (lf 17623904475172) (lf 29151847) (lf 29151847))) (node (node (lf 53302923) (lf 12530341407790) (lf 53302923) (lf 53302923)) (node (lf 14641547789) (lf 6415398032922664) (lf 14641547789) (lf 14641547789)) (node (lf 31327621831) (lf 17620139024392) (lf 31327621831) (lf 31327621831)) (node (lf 67490513) (lf 17620147937322) (lf 67490513) (lf 67490513))) (node (node (lf 40708755) (lf 6414432739015696) (lf 40708755) (lf 40708755)) (node (lf 16016933) (lf 15416281317420) (lf 16016933) (lf 16016933)) (node (lf 13040393745) (lf 14318905096204) (lf 13040393745) (lf 13040393745)) (node (lf 203021) (lf 17624176581682) (lf 203021) (lf 203021))) (node (node (lf 25677344399) (lf 15412521648144) (lf 25677344399) (lf 25677344399)) (node (lf 8202774059) (lf 7895482428857416) (lf 8202774059) (lf 8202774059)) (node (lf 63069) (lf 8315763772384276) (lf 63069) (lf 63069)) (node (lf 212301) (lf 17624190737512) (lf 212301) (lf 212301)))) (node (node (node (lf 10235399) (lf 26210267152) (lf 10235399) (lf 10235399)) (node (lf 31317118601) (lf 6133921711937566) (lf 31317118601) (lf 31317118601)) (node (lf 17071673) (lf 5851894024521736) (lf 17071673) (lf 17071673)) (node (lf 12674634408300584) (lf 32792666150) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 4866635143709728266) (lf 15418170064954) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 8468586023) (lf 6556822717099048) (lf 8468586023) (lf 8468586023)) (node (lf 54368971) (lf 34398545932) (lf 54368971) (lf 54368971)) (node (lf 31780407) (lf 13493731356720) (lf 31780407) (lf 31780407))) (node (node (lf 14433815) (lf 11564230922256) (lf 14433815) (lf 14433815)) (node (lf 24878343831) (lf 13217524908078) (lf 24878343831) (lf 24878343831)) (node (lf 54893201) (lf 32809996300) (lf 54893201) (lf 54893201)) (node (lf 205089) (lf 17623372845112) (lf 205089) (lf 205089))) (node (node (lf 19799807111184) (lf 6133646028722200) (lf 19799807111184) (lf 19799807111184)) (node (lf 25684694683) (lf 29973563404) (lf 25684694683) (lf 25684694683)) (node (lf 65119) (lf 17623900280852) (lf 65119) (lf 65119)) (lf 215393))) (node (node (node (lf 4757210232804084740) (lf 15419375140888) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5372023466279846922) (lf 6767927609027614) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 35395) (lf 8315212405953544) (lf 35395) (lf 35395)) (node (lf 61707947) (lf 8177090283216934) (lf 61707947) (lf 61707947))) (node (node (lf 27829026447) (lf 15420057501768) (lf 27829026447) (lf 27829026447)) (node (lf 32128196267) (lf 14041353328680) (lf 32128196267) (lf 32128196267)) (node (lf 5984586550283113484) (lf 15965226028044) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33355323) (lf 14319978842160) (lf 33355323) (lf 33355323))) (node (node (lf 24870464137) (lf 11976547785744) (lf 24870464137) (lf 24870464137)) (node (lf 8668024526163094) (lf 15417621921846) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 45639) (lf 6908800389902350) (lf 45639) (lf 45639)) (node (lf 208171) (lf 8317830725410876) (lf 208171) (lf 208171))) (node (node (lf 11842341913732) (lf 6415533324393496) (lf 11842341913732) (lf 11842341913732)) (node (lf 33341) (lf 34403302950) (lf 33341) (lf 33341)) (node (lf 118501) (lf 12254091698212) (lf 118501) (lf 118501)) (lf 209261)))) (node (node (node (node (lf 75399) (lf 221565) (lf 75399) (lf 75399)) (node (lf 8104935117636742) (lf 12802256827416) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8471211551) (lf 34409063996) (lf 8471211551) (lf 8471211551)) (node (lf 26511909) (lf 17617461999652) (lf 26511909) (lf 26511909))) (node (node (lf 7048438653193348) (lf 12804414010408) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14641550885) (lf 13765134815262) (lf 14641550885) (lf 14641550885)) (node (lf 54365831) (lf 8316449356544008) (lf 54365831) (lf 54365831)) (node (lf 62770863) (lf 8316179042037802) (lf 62770863) (lf 62770863))) (node (node (lf 21242381) (lf 6132545443344400) (lf 21242381) (lf 21242381)) (node (lf 10700453749739536) (lf 7190829151060012) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 32132402831) (lf 14317562913804) (lf 32132402831) (lf 32132402831)) (node (lf 203659) (lf 8316454993688626) (lf 203659) (lf 203659))) (node (node (lf 49100427) (lf 13213499949072) (lf 49100427) (lf 49100427)) (node (lf 25952612009) (lf 13769698218048) (lf 25952612009) (lf 25952612009)) (node (lf 31769177) (lf 6696732888421396) (lf 31769177) (lf 31769177)) (node (lf 211265) (lf 17623375990852) (lf 211265) (lf 211265)))) (node (node (node (lf 18106885) (lf 13425300239376) (lf 18106885) (lf 18106885)) (node (lf 7661177353) (lf 14176646372376) (lf 7661177353) (lf 7661177353)) (node (lf 25684700831) (lf 12937530972168) (lf 25684700831) (lf 25684700831)) (node (lf 64869095) (lf 11704603792422) (lf 64869095) (lf 64869095))) (node (node (lf 9434636550935556) (lf 13426113413166) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 31859235499) (lf 7189454224644136) (lf 31859235499) (lf 31859235499)) (node (lf 31325522569) (lf 17624165571592) (lf 31325522569) (lf 31325522569)) (node (lf 34422247632) (lf 16799272327210) (lf 34422247632) (lf 34422247632))) (node (node (lf 12252775786643) (lf 7188488930737168) (lf 12252775786643) (lf 12252775786643)) (node (lf 16019989) (lf 7190142224722990) (lf 16019989) (lf 16019989)) (node (lf 13040390673) (lf 34409052172) (lf 13040390673) (lf 13040390673)) (node (lf 197903) (lf 8316455798995000) (lf 197903) (lf 197903))) (node (node (lf 15281266961550) (lf 6062590089247768) (lf 15281266961550) (lf 15281266961550)) (node (lf 5658706694147429402) (lf 14183625694284) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 63003) (lf 17616920932372) (lf 63003) (lf 63003)) (node (lf 215375) (lf 34423823470) (lf 215375) (lf 215375)))) (node (node (node (lf 52236935) (lf 13423423281176) (lf 52236935) (lf 52236935)) (node (lf 31321313929) (lf 7048715393062942) (lf 31321313929) (lf 31321313929)) (node (lf 17070641) (lf 8174062599686152) (lf 17070641) (lf 17070641)) (node (lf 16042568028328) (lf 6697697377021990) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 21378702983) (lf 13769707917376) (lf 21378702983) (lf 21378702983)) (node (lf 14914708015) (lf 12529526402088) (lf 14914708015) (lf 14914708015)) (node (lf 61707915) (lf 12666410125324) (lf 61707915) (lf 61707915)) (node (lf 64868023) (lf 34408001584) (lf 64868023) (lf 64868023))) (node (node (lf 48050839) (lf 6556132301101072) (lf 48050839) (lf 48050839)) (node (lf 33201943223) (lf 15416549752878) (lf 33201943223) (lf 33201943223)) (node (lf 59089553) (lf 34422184972) (lf 59089553) (lf 59089553)) (node (lf 207141) (lf 34423795768) (lf 207141) (lf 207141))) (node (node (lf 22051) (lf 7892864646271000) (lf 22051) (lf 22051)) (node (lf 6697975103968410) (lf 34418272276) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 114335) (lf 7329778860313636) (lf 114335) (lf 114335)) (lf 202083))) (node (node (node (lf 20573393543) (lf 26212367384) (lf 20573393543) (lf 20573393543)) (node (lf 25144153739) (lf 6768202486936606) (lf 25144153739) (lf 25144153739)) (node (lf 102083) (lf 13074970468360) (lf 102083) (lf 102083)) (node (lf 28613165) (lf 17623904999462) (lf 28613165) (lf 28613165))) (node (node (lf 7259959083474570) (lf 26894728264) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 32123997839) (lf 22581669928) (lf 32123997839) (lf 32123997839)) (node (lf 31863445189) (lf 12254897001484) (lf 31863445189) (lf 31863445189)) (node (lf 51034773596) (lf 15970863194160) (lf 51034773596) (lf 51034773596))) (node (node (lf 12664958429320) (lf 7190138198191120) (lf 12664958429320) (lf 12664958429320)) (node (lf 17068599) (lf 7894518477127738) (lf 17068599) (lf 17068599)) (node (lf 61011) (lf 8316450161850382) (lf 61011) (lf 61011)) (node (lf 204081) (lf 16798740172860) (lf 204081) (lf 204081))) (node (node (lf 15691169481860) (lf 11977621527576) (lf 15691169481860) (lf 15691169481860)) (node (lf 50690747) (lf 34418283562) (lf 50690747) (lf 50690747)) (node (lf 117411) (lf 14315683864612) (lf 117411) (lf 117411)) (lf 218023))))) (node (node (node (node (node (lf 5637) (lf 215971) (lf 5637) (lf 5637)) (node (lf 5299825683971458054) (lf 7190139271932952) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8740697655) (lf 67223088) (lf 8740697655) (lf 8740697655)) (node (lf 120515) (lf 7330603494040612) (lf 120515) (lf 120515))) (node (node (lf 27022135943) (lf 13765814292510) (lf 27022135943) (lf 27022135943)) (node (lf 8245948290520738) (lf 12803060560926) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 11406618723124228) (lf 7330599735944200) (lf 11406618723124228) (lf 11406618723124228)) (node (lf 62233261) (lf 12942094393386) (lf 62233261) (lf 62233261))) (node (node (lf 4464141) (lf 27700031566) (lf 4464141) (lf 4464141)) (node (lf 16380782791822) (lf 11980305882156) (lf 16380782791822) (lf 16380782791822)) (node (lf 31730014916) (lf 32793711628) (lf 31730014916) (lf 31730014916)) (node (lf 13449173917031518) (lf 34420609072) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 79387) (lf 6768200607888400) (lf 79387) (lf 79387)) (node (lf 16257413687) (lf 7895343110854714) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 16799533423630) (lf 111303) (lf 111303)) (node (lf 212277) (lf 17624179203132) (lf 212277) (lf 212277)))) (node (node (node (lf 99979) (lf 217471) (lf 99979) (lf 99979)) (node (lf 5513169417) (lf 13214572118040) (lf 5513169417) (lf 5513169417)) (node (lf 8470158879) (lf 34418293822) (lf 8470158879) (lf 8470158879)) (node (lf 64346853) (lf 8177090014781476) (lf 64346853) (lf 64346853))) (node (node (lf 3938827) (lf 12804950881324) (lf 3938827) (lf 3938827)) (node (lf 6588484109) (lf 7895476791712798) (lf 6588484109) (lf 6588484109)) (node (lf 10890807817) (lf 17617723096072) (lf 10890807817) (lf 10890807817)) (node (lf 62773969) (lf 8316591358901290) (lf 62773969) (lf 62773969))) (node (node (lf 28089589385) (lf 7188076613873680) (lf 28089589385) (lf 28089589385)) (node (lf 12806297306258) (lf 7191378906877996) (lf 12806297306258) (lf 12806297306258)) (node (lf 8389164117101710) (lf 12943973445644) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 198921) (lf 8177091893829682) (lf 198921) (lf 198921))) (node (node (lf 49362068) (lf 13763255767056) (lf 49362068) (lf 49362068)) (node (lf 25818393768) (lf 7895481355115584) (lf 25818393768) (lf 25818393768)) (node (lf 115417) (lf 12664262647828) (lf 115417) (lf 115417)) (node (lf 202053) (lf 16798745415760) (lf 202053) (lf 202053)))) (node (node (node (lf 51718789) (lf 14038120564240) (lf 51718789) (lf 51718789)) (node (lf 14105727497) (lf 6415121812836382) (lf 14105727497) (lf 14105727497)) (node (lf 13219823967390) (lf 9776431897608) (lf 13219823967390) (lf 13219823967390)) (node (lf 60657319) (lf 17615046595622) (lf 60657319) (lf 60657319))) (node (node (lf 73231) (lf 13425310200886) (lf 73231) (lf 73231)) (node (lf 31724755626) (lf 6415535471877160) (lf 31724755626) (lf 31724755626)) (node (lf 8177095005538440) (lf 34396969996) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64349875) (lf 14317562913840) (lf 64349875) (lf 64349875))) (node (node (lf 40184453) (lf 6063276210278416) (lf 40184453) (lf 40184453)) (node (lf 93751) (lf 7260785847333934) (lf 93751) (lf 93751)) (node (lf 59089615) (lf 15969252575244) (lf 59089615) (lf 59089615)) (node (lf 214297) (lf 8176268065409080) (lf 214297) (lf 214297))) (node (node (lf 17055249) (lf 7047752515075096) (lf 17055249) (lf 17055249)) (node (lf 25685227179) (lf 15420844720206) (lf 25685227179) (lf 25685227179)) (node (lf 128667) (lf 17618531551252) (lf 128667) (lf 128667)) (lf 218455))) (node (node (node (lf 52252295) (lf 13426107645976) (lf 52252295) (lf 52252295)) (node (lf 15967659051144) (lf 6415534129699870) (lf 15967659051144) (lf 15967659051144)) (node (lf 34544647865) (lf 6626087655197704) (lf 34544647865) (lf 34544647865)) (node (lf 62773995) (lf 8175715893671974) (lf 62773995) (lf 62773995))) (node (node (lf 27829019279) (lf 15419385626688) (lf 27829019279) (lf 27829019279)) (node (lf 14914706987) (lf 7050091124785192) (lf 14914706987) (lf 14914706987)) (node (lf 14651005509) (lf 16377276024844) (lf 14651005509) (lf 14651005509)) (node (lf 25854794584120) (lf 16243057784880) (lf 25854794584120) (lf 25854794584120))) (node (node (lf 48049799) (lf 7893138450438160) (lf 48049799) (lf 48049799)) (node (lf 24608853655) (lf 7190830493237302) (lf 24608853655) (lf 24608853655)) (node (lf 64326293) (lf 6485625849009166) (lf 64326293) (lf 64326293)) (node (lf 204071) (lf 7331843665856572) (lf 204071) (lf 204071))) (node (node (lf 91811) (lf 6556133374842904) (lf 91811) (lf 91811)) (node (lf 96829) (lf 16247770109988) (lf 96829) (lf 96829)) (node (lf 30257295568) (lf 6485628801799204) (lf 30257295568) (lf 30257295568)) (lf 202089)))) (node (node (node (node (lf 4650039322884967428) (lf 199555) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31048683143) (lf 12527378918424) (lf 31048683143) (lf 31048683143)) (node (lf 8740695599) (lf 15972897443896) (lf 8740695599) (lf 8740695599)) (node (lf 8530729332999330) (lf 7331015810904100) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 22722974341) (lf 15419376713758) (lf 22722974341) (lf 22722974341)) (node (lf 88621) (lf 7261196016713758) (lf 88621) (lf 88621)) (node (lf 60136133) (lf 8175436989231112) (lf 60136133) (lf 60136133)) (node (lf 12886153764588590) (lf 32793714730) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 6581132809) (lf 30115950688) (lf 6581132809) (lf 6581132809)) (node (lf 8737020433) (lf 7893829403307052) (lf 8737020433) (lf 8737020433)) (node (lf 6020121941324106766) (lf 25248686092) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 6885977045520137278) (lf 34422185008) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 79507) (lf 12801181512720) (lf 79507) (lf 79507)) (node (lf 17068569) (lf 15418158792762) (lf 17068569) (lf 17068569)) (node (lf 114327) (lf 6274108103346196) (lf 114327) (lf 114327)) (node (lf 213303) (lf 17620153180222) (lf 213303) (lf 213303)))) (node (node (node (lf 3412485) (lf 10464705392656) (lf 3412485) (lf 3412485)) (node (lf 14105727527) (lf 13764327936024) (lf 14105727527) (lf 14105727527)) (node (lf 25954186935) (lf 67233875) (lf 25954186935) (lf 25954186935)) (node (lf 64342693) (lf 8389845516341284) (lf 64342693) (lf 64342693))) (node (node (lf 44899979) (lf 14041901471788) (lf 44899979) (lf 44899979)) (node (lf 14642600461) (lf 15414402269214) (lf 14642600461) (lf 14642600461)) (node (lf 5912387943877872648) (lf 8317823746088968) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 67492585) (lf 8317003675764778) (lf 67492585) (lf 67492585))) (node (node (lf 27955371144) (lf 5921851526102032) (lf 27955371144) (lf 27955371144)) (node (lf 16020019) (lf 7895341231806508) (lf 16020019) (lf 16020019)) (node (lf 10892384785) (lf 34408001548) (lf 10892384785) (lf 10892384785)) (node (lf 208137) (lf 17623371272242) (lf 208137) (lf 208137))) (node (node (lf 16530959) (lf 7895474912664592) (lf 16530959) (lf 16530959)) (node (lf 95803) (lf 15418965672000) (lf 95803) (lf 95803)) (node (lf 59093657) (lf 34398560276) (lf 59093657) (lf 59093657)) (node (lf 213321) (lf 34423808080) (lf 213321) (lf 213321)))) (node (node (node (lf 3936775) (lf 15419373043728) (lf 3936775) (lf 3936775)) (node (lf 31317118629) (lf 7892865451577374) (lf 31317118629) (lf 31317118629)) (node (lf 8740698673) (lf 5991532002289672) (lf 8740698673) (lf 8740698673)) (node (lf 12674634408839208) (lf 14315952300070) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10615537167) (lf 13426116558906) (lf 10615537167) (lf 10615537167)) (node (lf 8468586027) (lf 7893279110618152) (lf 8468586027) (lf 8468586027)) (node (lf 104011) (lf 14313536366604) (lf 104011) (lf 104011)) (node (lf 64349412) (lf 34406425648) (lf 64349412) (lf 64349412))) (node (node (lf 77335) (lf 6766963657297936) (lf 77335) (lf 77335)) (node (lf 5588619561984085014) (lf 7190829419495470) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 28105347729) (lf 32803692556) (lf 28105347729) (lf 28105347729)) (node (lf 213279) (lf 17620151607352) (lf 213279) (lf 213279))) (node (node (lf 25440785) (lf 10878109891608) (lf 25440785) (lf 25440785)) (node (lf 25416259227) (lf 15349175054344) (lf 25416259227) (lf 25416259227)) (node (lf 47693) (lf 17620142170132) (lf 47693) (lf 47693)) (lf 207763))) (node (node (node (lf 9804456457) (lf 15413589067288) (lf 9804456457) (lf 9804456457)) (node (lf 7931188747) (lf 11978426833950) (lf 7931188747) (lf 7931188747)) (node (lf 34410429628) (lf 11700577260552) (lf 34410429628) (lf 34410429628)) (node (lf 62772939) (lf 17617730960422) (lf 62772939) (lf 62772939))) (node (node (lf 23529856647) (lf 26222853184) (lf 23529856647) (lf 23529856647)) (node (lf 23533014671) (lf 7895065817026600) (lf 23533014671) (lf 23533014671)) (node (lf 14654151181) (lf 22292745228) (lf 14654151181) (lf 14654151181)) (node (lf 128635) (lf 16243326221360) (lf 128635) (lf 128635))) (node (node (lf 7656974857) (lf 6556269740055568) (lf 7656974857) (lf 7656974857)) (node (lf 6697699689188502) (lf 7895067696074806) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 32805849236) (lf 13075775774734) (lf 32805849236) (lf 32805849236)) (node (lf 199979) (lf 16793908316220) (lf 199979) (lf 199979))) (node (node (lf 23264053893) (lf 7893139524179992) (lf 23264053893) (lf 23264053893)) (node (lf 16021037) (lf 15349182918694) (lf 16021037) (lf 16021037)) (node (lf 54885) (lf 8315216164049956) (lf 54885) (lf 54885)) (lf 200045)))) (node (node (node (node (lf 83589) (lf 213919) (lf 83589) (lf 83589)) (node (lf 6415535501558918) (lf 7260782894543896) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17062723119) (lf 34408021560) (lf 17062723119) (lf 17062723119)) (node (lf 27576869) (lf 17616925126692) (lf 27576869) (lf 27576869))) (node (node (lf 27022144137) (lf 11842341328936) (lf 27022144137) (lf 27022144137)) (node (lf 14642600491) (lf 7191377027829790) (lf 14642600491) (lf 14642600491)) (node (lf 19172871) (lf 6909074462504968) (lf 19172871) (lf 19172871)) (node (lf 62772943) (lf 8315766725174314) (lf 62772943) (lf 62772943))) (node (node (lf 6581131785) (lf 5569595485728784) (lf 6581131785) (lf 6581131785)) (node (lf 10699422554935312) (lf 12804939609132) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 28105873039) (lf 31703719948) (lf 28105873039) (lf 28105873039)) (node (lf 199939) (lf 8316180115779634) (lf 199939) (lf 199939))) (node (node (lf 41760395) (lf 7261194137665552) (lf 41760395) (lf 41760395)) (node (lf 31748633) (lf 7261750335934528) (lf 31748633) (lf 31748633)) (node (lf 16934844337302) (lf 17614505004052) (lf 16934844337302) (lf 16934844337302)) (node (lf 215355) (lf 17624179727422) (lf 215355) (lf 215355)))) (node (node (node (lf 9705989) (lf 11976533892112) (lf 9705989) (lf 9705989)) (node (lf 7663276581) (lf 14039207417880) (lf 7663276581) (lf 7663276581)) (node (lf 25954184863) (lf 11288257239048) (lf 25954184863) (lf 25954184863)) (node (lf 27577895) (lf 16799539190820) (lf 27577895) (lf 27577895))) (node (node (lf 13904191757451) (lf 13424771230766) (lf 13904191757451) (lf 13904191757451)) (node (lf 14645746189) (lf 6556135522326568) (lf 14645746189) (lf 14645746189)) (node (lf 28104298121) (lf 16798726541320) (lf 28104298121) (lf 28104298121)) (node (lf 34422249704) (lf 8319477576945706) (lf 34422249704) (lf 34422249704))) (node (node (lf 47000211) (lf 6555170228419600) (lf 47000211) (lf 47000211)) (node (lf 16016917) (lf 23118540844) (lf 16016917) (lf 16016917)) (node (lf 13040392777) (lf 15968178829324) (lf 13040392777) (lf 13040392777)) (node (lf 204045) (lf 34423792690) (lf 204045) (lf 204045))) (node (node (lf 15277104901262) (lf 15412523221008) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471209515) (lf 15420037840968) (lf 8471209515) (lf 8471209515)) (node (lf 47643) (lf 17616115622932) (lf 47643) (lf 47643)) (node (lf 218445) (lf 34423820392) (lf 218445) (lf 218445)))) (node (node (node (lf 37556871) (lf 19360417296) (lf 37556871) (lf 37556871)) (node (lf 24874666633) (lf 6415396690745374) (lf 24874666633) (lf 24874666633)) (node (lf 17071665) (lf 11288260397064) (lf 17071665) (lf 17071665)) (node (lf 61197993) (lf 34403278886) (lf 61197993) (lf 61197993))) (node (node (lf 21378702987) (lf 15419384053818) (lf 21378702987) (lf 21378702987)) (node (lf 6589009423) (lf 6767928951204904) (lf 6589009423) (lf 6589009423)) (node (lf 53843595) (lf 11704333781004) (lf 53843595) (lf 53843595)) (node (lf 33353331) (lf 15967641956400) (lf 33353331) (lf 33353331))) (node (node (lf 40185491) (lf 11564232495120) (lf 40185491) (lf 40185491)) (node (lf 33200369331) (lf 13217526480942) (lf 33200369331) (lf 33200369331)) (node (lf 59089609) (lf 34420609036) (lf 59089609) (lf 59089609)) (node (lf 198949) (lf 16799275997240) (lf 198949) (lf 198949))) (node (node (lf 19804110994448) (lf 6415121007530008) (lf 19804110994448) (lf 19804110994448)) (node (lf 33738815147) (lf 67151372) (lf 33738815147) (lf 33738815147)) (node (lf 48671) (lf 34423777300) (lf 48671) (lf 48671)) (lf 218465))) (node (node (node (lf 4758337232222555140) (lf 21917397016) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5372024290913567754) (lf 7893827524258846) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 36419) (lf 17615038731272) (lf 36419) (lf 36419)) (node (lf 121453) (lf 17620146888742) (lf 121453) (lf 121453))) (node (node (lf 6132957785691270) (lf 26886336584) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32123999887) (lf 14178792283176) (lf 32123999887) (lf 32123999887)) (node (lf 5984586550283110412) (lf 32792661004) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65922747) (lf 15969252575280) (lf 65922747) (lf 65922747))) (node (node (lf 29165431433) (lf 11976549358608) (lf 29165431433) (lf 29165431433)) (node (lf 8668436978551958) (lf 15417623494710) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 61017) (lf 8175437794537486) (lf 61017) (lf 61017)) (node (lf 198961) (lf 17620152655932) (lf 198961) (lf 198961))) (node (node (lf 15691170269858) (lf 6556270813797400) (lf 15691170269858) (lf 15691170269858)) (node (lf 17070637) (lf 34418281510) (lf 17070637) (lf 17070637)) (node (lf 120549) (lf 12666410131492) (lf 120549) (lf 120549)) (lf 197999)))) (node (node (node (node (lf 83591) (lf 210303) (lf 83591) (lf 83591)) (node (lf 8104935922943110) (lf 7050088977301528) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062196791) (lf 34409070140) (lf 17062196791) (lf 17062196791)) (node (lf 62247653) (lf 8316590553594916) (lf 62247653) (lf 62247653))) (node (node (lf 7048439726935172) (lf 22591369256) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8199099917) (lf 7262020650440734) (lf 8199099917) (lf 8199099917)) (node (lf 60657287) (lf 8386818101245960) (lf 60657287) (lf 60657287)) (node (lf 62758575) (lf 17616926699562) (lf 62758575) (lf 62758575))) (node (node (lf 10884489741) (lf 6414020422152208) (lf 10884489741) (lf 10884489741)) (node (lf 15494707) (lf 7261197895761964) (lf 15494707) (lf 15494707)) (node (lf 8389164252632262) (lf 15966836646924) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 205711) (lf 17617465669682) (lf 205711) (lf 205711))) (node (node (lf 49624725) (lf 7191375148781584) (lf 49624725) (lf 49624725)) (node (lf 25952611993) (lf 7262025213843520) (lf 25952611993) (lf 25952611993)) (node (lf 25473561) (lf 7330051590738964) (lf 25473561) (lf 25473561)) (node (lf 220481) (lf 17623912863812) (lf 220481) (lf 220481)))) (node (node (node (lf 39129733) (lf 13213484482576) (lf 39129733) (lf 39129733)) (node (lf 14107824677) (lf 15413595389976) (lf 14107824677) (lf 14107824677)) (node (lf 25684696735) (lf 13074970449928) (lf 25684696735) (lf 25684696735)) (node (lf 61197991) (lf 6274522836128806) (lf 61197991) (lf 61197991))) (node (node (lf 4830535838627795972) (lf 13770113454126) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31859235493) (lf 7259822969346088) (lf 31859235493) (lf 31859235493)) (node (lf 31329723081) (lf 34423771144) (lf 31329723081) (lf 31329723081)) (node (lf 34421723344) (lf 17623906048042) (lf 34421723344) (lf 34421723344))) (node (node (lf 76309) (lf 7258857675439120) (lf 76309) (lf 76309)) (node (lf 14961173) (lf 7260510969424942) (lf 14961173) (lf 14961173)) (node (lf 11827525788405776) (lf 15968447265804) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 200975) (lf 16792833521720) (lf 200975) (lf 200975))) (node (node (lf 7824008685366414) (lf 6132958833949720) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 5660817894048293930) (lf 15420574711884) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 6237280849675981850) (lf 7331288541329428) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 216399))) (node (node (node (lf 39657095) (lf 12528862129176) (lf 39657095) (lf 39657095)) (node (lf 12667110115464) (lf 7189452882466846) (lf 12667110115464) (lf 12667110115464)) (node (lf 17068593) (lf 8314800089090056) (lf 17068593) (lf 17068593)) (node (lf 120427) (lf 8175441015762982) (lf 120427) (lf 120427))) (node (node (lf 23526186631) (lf 13770118172736) (lf 23526186631) (lf 23526186631)) (node (lf 14911036943) (lf 6768203829113896) (lf 14911036943) (lf 14911036943)) (node (lf 8247326714725514) (lf 12941289080844) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33215335606) (lf 13081949796400) (lf 33215335606) (lf 33215335606))) (node (node (lf 41758355) (lf 6767238535206928) (lf 41758355) (lf 41758355)) (node (lf 24878337687) (lf 23386976302) (lf 24878337687) (lf 24878337687)) (node (lf 7895689420968080) (lf 67233804) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 208165) (lf 6909218880781372) (lf 208165) (lf 208165))) (node (node (lf 26147) (lf 11565304664088) (lf 26147) (lf 26147)) (node (lf 8809175004832938) (lf 15346766466084) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 115297) (lf 8174203796737060) (lf 115297) (lf 115297)) (lf 207203))) (node (node (node (lf 22720877191) (lf 11841668929566) (lf 22720877191) (lf 22720877191)) (node (lf 31590275755) (lf 7049677465744414) (lf 31590275755) (lf 31590275755)) (node (lf 104131) (lf 14311925768200) (lf 104131) (lf 104131)) (node (lf 12814616116631596) (lf 16799539715110) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7259959083474566) (lf 15420585984076) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32128196239) (lf 6415536008748076) (lf 32128196239) (lf 32128196239)) (node (lf 31864494789) (lf 12667215434764) (lf 31864494789) (lf 31864494789)) (node (lf 51034773564) (lf 32803692592) (lf 51034773564) (lf 51034773564))) (node (node (lf 14863981684872) (lf 7260506942893072) (lf 14863981684872) (lf 14863981684872)) (node (lf 14970409) (lf 13219135520826) (lf 14970409) (lf 14970409)) (node (lf 60999) (lf 17617456232462) (lf 60999) (lf 60999)) (node (lf 207153) (lf 17623373893692) (lf 207153) (lf 207153))) (node (node (lf 7394316839) (lf 11977623100440) (lf 7394316839) (lf 7394316839)) (node (lf 49641133) (lf 29977240624) (lf 49641133) (lf 49641133)) (node (lf 120551) (lf 15964957597732) (lf 120551) (lf 120551)) (lf 203659))))) (node (node (node (node (node (lf 5639) (lf 217465) (lf 5639) (lf 5639)) (node (lf 24607806119) (lf 7260508016634904) (lf 24607806119) (lf 24607806119)) (node (lf 8740697647) (lf 16247773780018) (lf 8740697647) (lf 8740697647)) (node (lf 120483) (lf 8315765919867940) (lf 120483) (lf 120483))) (node (node (lf 20573393541) (lf 13770109259806) (lf 20573393541) (lf 20573393541)) (node (lf 8245123388097674) (lf 12803062133790) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 53842629) (lf 17616112477192) (lf 53842629) (lf 53842629)) (node (lf 16317982808236) (lf 13491852304426) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 6581132813) (lf 27691646030) (lf 6581132813) (lf 6581132813)) (node (lf 6589012497) (lf 11980307455020) (lf 6589012497) (lf 6589012497)) (node (lf 106063) (lf 34404324364) (lf 106063) (lf 106063)) (node (lf 13449173917023294) (lf 32811046960) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 15482395) (lf 7190413076100112) (lf 15482395) (lf 15482395)) (node (lf 16255315497) (lf 14043770820666) (lf 16255315497) (lf 16255315497)) (node (lf 126681) (lf 34423774222) (lf 126681) (lf 126681)) (node (lf 214325) (lf 34423797820) (lf 214325) (lf 214325)))) (node (node (node (lf 83603) (lf 219519) (lf 83603) (lf 83603)) (node (lf 14103629349) (lf 13214573690904) (lf 14103629349) (lf 14103629349)) (node (lf 17062194735) (lf 34418303056) (lf 17062194735) (lf 17062194735)) (node (lf 62245573) (lf 8388196248887332) (lf 62245573) (lf 62245573))) (node (node (lf 11278859) (lf 13217267744812) (lf 11278859) (lf 11278859)) (node (lf 14642600485) (lf 14177450105886) (lf 14642600485) (lf 14642600485)) (node (lf 14112033289) (lf 7331836686534664) (lf 14112033289) (lf 14112033289)) (node (lf 67493609) (lf 16793098288170) (lf 67493609) (lf 67493609))) (node (node (lf 38083720) (lf 7891764060893200) (lf 38083720) (lf 38083720)) (node (lf 16655125669538) (lf 7261747651579948) (lf 16655125669538) (lf 16655125669538)) (node (lf 107089) (lf 15967641956364) (lf 107089) (lf 107089)) (node (lf 200969) (lf 17620150034482) (lf 200969) (lf 200969))) (node (node (lf 96404) (lf 7895337473710096) (lf 96404) (lf 96404)) (node (lf 25818393752) (lf 14182013508672) (lf 25818393752) (lf 25818393752)) (node (lf 111305) (lf 14313536380948) (lf 111305) (lf 111305)) (node (lf 206149) (lf 17623379136592) (lf 206149) (lf 206149)))) (node (node (node (lf 51726981) (lf 14044983498768) (lf 51726981) (lf 51726981)) (node (lf 14107824649) (lf 6555859302240286) (lf 14107824649) (lf 14107824649)) (node (lf 13219822918814) (lf 6624438387743752) (lf 13219822918814) (lf 13219822918814)) (node (lf 119401) (lf 12666678566950) (lf 119401) (lf 119401))) (node (node (lf 6316368399) (lf 15417633194038) (lf 6316368399) (lf 6316368399)) (node (lf 31724755620) (lf 6556272961281064) (lf 31724755620) (lf 31724755620)) (node (lf 8177644761352328) (lf 11289867855884) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 64874163) (lf 15966836646960) (lf 64874163) (lf 64874163))) (node (node (lf 78485) (lf 6133644954980368) (lf 78485) (lf 78485)) (node (lf 8470687271) (lf 7894104549651502) (lf 8470687271) (lf 8470687271)) (node (lf 30253883025) (lf 32800540684) (lf 30253883025) (lf 30253883025)) (node (lf 218393) (lf 17618540988472) (lf 218393) (lf 218393))) (node (node (lf 25443857) (lf 7188490004479000) (lf 25443857) (lf 25443857)) (node (lf 33738816187) (lf 30097862752) (lf 33738816187) (lf 33738816187)) (node (lf 33612731546) (lf 8177087867297812) (lf 33612731546) (lf 33612731546)) (lf 210267))) (node (node (node (lf 6977933276680327) (lf 13770107686936) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 87595) (lf 6556271619103774) (lf 87595) (lf 87595)) (node (lf 34544646841) (lf 7329775102217224) (lf 34544646841) (lf 34544646841)) (node (lf 62248651) (lf 8316453383075878) (lf 62248651) (lf 62248651))) (node (node (lf 23529856651) (lf 25812594752) (lf 23529856651) (lf 23529856651)) (node (lf 14910510607) (lf 7894516061208616) (lf 14910510607) (lf 14910510607)) (node (lf 10891856397) (lf 32792135692) (lf 10891856397) (lf 10891856397)) (node (lf 25854794575928) (lf 32798439472) (lf 25854794575928) (lf 25854794575928))) (node (node (lf 78361) (lf 11839108831248) (lf 78361) (lf 78361)) (node (lf 33199842983) (lf 7894517940256822) (lf 33199842983) (lf 33199842983)) (node (lf 64073924) (lf 8174475721856014) (lf 64073924) (lf 64073924)) (node (lf 207143) (lf 8176268602279996) (lf 207143) (lf 207143))) (node (node (lf 84517) (lf 6767239608948760) (lf 84517) (lf 84517)) (node (lf 17070651) (lf 32807667748) (lf 17070651) (lf 17070651)) (node (lf 34418834648) (lf 6626366291203108) (lf 34418834648) (lf 34418834648)) (lf 207209)))) (node (node (node (node (lf 69253) (lf 201607) (lf 69253) (lf 69253)) (node (lf 24607805063) (lf 6768201681630232) (lf 24607805063) (lf 24607805063)) (node (lf 8740695583) (lf 16247775352888) (lf 8740695583) (lf 8740695583)) (node (lf 117349) (lf 8175440747327524) (lf 117349) (lf 117349))) (node (node (lf 22722978441) (lf 26213937182) (lf 22722978441) (lf 22722978441)) (node (lf 6588487205) (lf 7894514719031326) (lf 6588487205) (lf 6588487205)) (node (lf 53840517) (lf 8316174478635016) (lf 53840517) (lf 53840517)) (node (lf 12885122300288046) (lf 34404327466) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 12853775) (lf 30107565152) (lf 12853775) (lf 12853775)) (node (lf 8737018385) (lf 12530061700140) (lf 8737018385) (lf 8737018385)) (node (lf 6020685853485732878) (lf 25517645836) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 67486401) (lf 67233840) (lf 67486401) (lf 67486401))) (node (node (lf 79499) (lf 12801183085584) (lf 79499) (lf 79499)) (node (lf 31752761) (lf 15418160365626) (lf 31752761) (lf 31752761)) (node (lf 126663) (lf 7329639273875476) (lf 126663) (lf 126663)) (node (lf 214327) (lf 17623374417982) (lf 214327) (lf 214327)))) (node (node (node (lf 9703941) (lf 13420736819216) (lf 9703941) (lf 9703941)) (node (lf 7661178377) (lf 13764329508888) (lf 7661178377) (lf 7661178377)) (node (lf 25954186927) (lf 67233887) (lf 25954186927) (lf 25954186927)) (node (lf 60132005) (lf 17623367602212) (lf 60132005) (lf 60132005))) (node (node (lf 53288587) (lf 15416291016748) (lf 53288587) (lf 53288587)) (node (lf 8199096845) (lf 21239492638) (lf 8199096845) (lf 8199096845)) (node (lf 28104298181) (lf 8388192490790920) (lf 28104298181) (lf 28104298181)) (node (lf 62247633) (lf 17618537318442) (lf 62247633) (lf 62247633))) (node (node (lf 54600328) (lf 6062589015505936) (lf 54600328) (lf 54600328)) (node (lf 14968357) (lf 7895478670761004) (lf 14968357) (lf 14968357)) (node (lf 13040393801) (lf 13081949796364) (lf 13040393801) (lf 13040393801)) (node (lf 198925) (lf 16799274424370) (lf 198925) (lf 198925))) (node (node (lf 5155429569463331854) (lf 14175571057680) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8471737907) (lf 25802895424) (lf 8471737907) (lf 8471737907)) (node (lf 56988313) (lf 6626913899537428) (lf 56988313) (lf 56988313)) (node (lf 214345) (lf 17623922301032) (lf 214345) (lf 214345)))) (node (node (node (lf 10228231) (lf 21915299856) (lf 10228231) (lf 10228231)) (node (lf 24874667657) (lf 11566109970462) (lf 24874667657) (lf 24874667657)) (node (lf 17071677) (lf 7328538151626760) (lf 17071677) (lf 17071677)) (node (lf 12673603213496360) (lf 15965226033190) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 4865508142411944966) (lf 13770116599866) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 6589011471) (lf 11979769011240) (lf 6589011471) (lf 6589011471)) (node (lf 20748875) (lf 16237689055244) (lf 20748875) (lf 20748875)) (node (lf 126583) (lf 12943973445680) (lf 126583) (lf 126583))) (node (node (lf 8139287) (lf 7189176125509648) (lf 8139287) (lf 8139287)) (node (lf 25684176563) (lf 7261198164197422) (lf 25684176563) (lf 25684176563)) (node (lf 59089613) (lf 34414305292) (lf 59089613) (lf 59089613)) (node (lf 217375) (lf 8389848200695864) (lf 217375) (lf 217375))) (node (node (lf 25461273) (lf 10878111464472) (lf 25461273) (lf 25461273)) (node (lf 33738290859) (lf 15352396292104) (lf 33738290859) (lf 33738290859)) (node (lf 49759) (lf 17623363407892) (lf 49759) (lf 49759)) (lf 211297))) (node (node (node (lf 9808650761) (lf 15415080173592) (lf 9808650761) (lf 9808650761)) (node (lf 5370334616419582986) (lf 11978428406814) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34410429624) (lf 6485625043702792) (lf 34410429624) (lf 34410429624)) (node (lf 62772907) (lf 8176265649489958) (lf 62772907) (lf 62772907))) (node (node (lf 27824823943) (lf 14045667956808) (lf 27824823943) (lf 27824823943)) (node (lf 32123999911) (lf 13766475419688) (lf 32123999911) (lf 32123999911)) (node (lf 5984586550283113540) (lf 12666678561804) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 65147) (lf 32798964784) (lf 65147) (lf 65147))) (node (node (lf 14955017) (lf 6767375974161424) (lf 14955017) (lf 14955017)) (node (lf 8668436978558118) (lf 7895342573983798) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 64063636) (lf 34396987406) (lf 64063636) (lf 64063636)) (node (lf 203051) (lf 17618542037052) (lf 203051) (lf 203051))) (node (node (lf 30781297317) (lf 11840182573080) (lf 30781297317) (lf 30781297317)) (node (lf 31291) (lf 15972892725286) (lf 31291) (lf 31291)) (node (lf 54887) (lf 16790412350500) (lf 54887) (lf 54887)) (lf 203117)))) (node (node (node (node (lf 99973) (lf 215421) (lf 99973) (lf 99973)) (node (lf 8104935923207842) (lf 7894101596861464) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062723103) (lf 34418290744) (lf 17062723103) (lf 17062723103)) (node (lf 28625477) (lf 8316453114640420) (lf 28625477) (lf 28625477))) (node (node (lf 5921439234722948) (lf 13423427475496) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8199099941) (lf 7261745772531742) (lf 8199099941) (lf 8199099941)) (node (lf 54366919) (lf 7331286930716680) (lf 54366919) (lf 54366919)) (node (lf 62772911) (lf 17616121390122) (lf 62772911) (lf 62772911))) (node (node (lf 10876099081) (lf 5921439209238544) (lf 10876099081) (lf 10876099081)) (node (lf 10700453750265872) (lf 12804941181996) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 32132931215) (lf 63987724) (lf 32132931215) (lf 32132931215)) (node (lf 201607) (lf 17616928796722) (lf 201607) (lf 201607))) (node (node (lf 49102491) (lf 7894512839983120) (lf 49102491) (lf 49102491)) (node (lf 16257413657) (lf 7895069038252096) (lf 16257413657) (lf 16257413657)) (node (lf 111193) (lf 11702187873300) (lf 111193) (lf 111193)) (node (lf 220475) (lf 34423798846) (lf 220475) (lf 220475)))) (node (node (node (lf 18094597) (lf 12526289710096) (lf 18094597) (lf 18094597)) (node (lf 6587435529) (lf 7895475986406424) (lf 6587435529) (lf 6587435529)) (node (lf 25954180767) (lf 18266200072) (lf 25954180767) (lf 25954180767)) (node (lf 29150759) (lf 17624172911652) (lf 29150759) (lf 29150759))) (node (node (lf 10346570253) (lf 12805219316782) (lf 10346570253) (lf 10346570253)) (node (lf 25412589221) (lf 6767241756432424) (lf 25412589221) (lf 25412589221)) (node (lf 31327621829) (lf 17623360262152) (lf 31327621829) (lf 31327621829)) (node (lf 32005804240) (lf 16798735454250) (lf 32005804240) (lf 32005804240))) (node (node (lf 47001235) (lf 6766276462525456) (lf 47001235) (lf 47001235)) (node (lf 13388309) (lf 6556823522405422) (lf 13388309) (lf 13388309)) (node (lf 10891858449) (lf 16243057784844) (lf 10891858449) (lf 10891858449)) (node (lf 206093) (lf 6697974670850104) (lf 206093) (lf 206093))) (node (node (lf 15281266963606) (lf 19360444432) (lf 15281266963606) (lf 15281266963606)) (node (lf 7932237339) (lf 15420039413832) (lf 7932237339) (lf 7932237339)) (node (lf 63051) (lf 7331013663420436) (lf 63051) (lf 63051)) (node (lf 210255) (lf 17624191786092) (lf 210255) (lf 210255)))) (node (node (node (lf 39654023) (lf 13421544225816) (lf 39654023) (lf 39654023)) (node (lf 31321313957) (lf 6556134180149278) (lf 31321313957) (lf 31321313957)) (node (lf 8740172337) (lf 6485212726839304) (lf 8740172337) (lf 8740172337)) (node (lf 61196969) (lf 8175028698899494) (lf 61196969) (lf 61196969))) (node (node (lf 23526186635) (lf 26221277242) (lf 23526186635) (lf 23526186635)) (node (lf 14911036967) (lf 7893828866436136) (lf 14911036967) (lf 14911036967)) (node (lf 61710027) (lf 22024308748) (lf 61710027) (lf 61710027)) (node (lf 33353271) (lf 16242520911920) (lf 33353271) (lf 33353271))) (node (node (lf 41759383) (lf 6133919832889360) (lf 41759383) (lf 41759383)) (node (lf 25684176551) (lf 7895341500241966) (lf 25684176551) (lf 25684176551)) (node (lf 30253879953) (lf 32811046924) (lf 30253879953) (lf 30253879953)) (node (lf 199973) (lf 17623909718072) (lf 199973) (lf 199973))) (node (node (lf 18979) (lf 6555858496933912) (lf 18979) (lf 18979)) (node (lf 25145726619) (lf 67157516) (lf 25145726619) (lf 25145726619)) (node (lf 115423) (lf 11429457447972) (lf 115423) (lf 115423)) (lf 220075))) (node (node (node (lf 4758337233298133510) (lf 26212364312) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 25144679083) (lf 12528182651934) (lf 25144679083) (lf 25144679083)) (node (lf 38467) (lf 12662652035080) (lf 38467) (lf 38467)) (node (lf 28628557) (lf 16798734405670) (lf 28628557) (lf 28628557))) (node (node (lf 7258857692533894) (lf 26894725192) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25681546895) (lf 15415742873640) (lf 25681546895) (lf 25681546895)) (node (lf 28105348805) (lf 34403273740) (lf 28105348805) (lf 28105348805)) (node (lf 65918651) (lf 16244131530800) (lf 65918651) (lf 65918651))) (node (node (lf 29173822101) (lf 6556819495873552) (lf 29173822101) (lf 29173822101)) (node (lf 8668436843023510) (lf 7190831030108218) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 45591) (lf 8316175283941390) (lf 45591) (lf 45591)) (node (lf 201009) (lf 8319479992864828) (lf 201009) (lf 201009))) (node (node (lf 8033879178167428) (lf 6767377047903256) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 31277) (lf 34404345386) (lf 31277) (lf 31277)) (node (lf 124645) (lf 12941289087012) (lf 124645) (lf 124645)) (lf 205711)))) (node (node (node (node (lf 99975) (lf 211867) (lf 99975) (lf 99975)) (node (lf 86569) (lf 7190826466705432) (lf 86569) (lf 86569)) (node (lf 8471207455) (lf 34418292796) (lf 8471207455) (lf 8471207455)) (node (lf 64344805) (lf 17617730436132) (lf 64344805) (lf 64344805))) (node (node (lf 7048439728771718) (lf 26216558632) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14645746219) (lf 7895339352758302) (lf 14645746219) (lf 14645746219)) (node (lf 8106588688450694) (lf 16792820938760) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16455422287022) (lf 8316453919946794) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 12853769) (lf 6554757911556112) (lf 12853769) (lf 12853769)) (node (lf 30174771) (lf 7894516598079532) (lf 30174771) (lf 30174771)) (node (lf 7825252091006094) (lf 16241715602444) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 206083) (lf 17617734106162) (lf 206083) (lf 206083))) (node (node (lf 78996) (lf 7261743893483536) (lf 78996) (lf 78996)) (node (lf 24878338713) (lf 7895343916161088) (lf 24878338713) (lf 24878338713)) (node (lf 31765065) (lf 8315214016566292) (lf 31765065) (lf 31765065)) (node (lf 222127) (lf 17624181300292) (lf 222127) (lf 222127)))) (node (node (node (lf 43324037) (lf 13426105548816) (lf 43324037) (lf 43324037)) (node (lf 14103628297) (lf 15413596962840) (lf 14103628297) (lf 14103628297)) (node (lf 25683648159) (lf 14311925749768) (lf 25683648159) (lf 25683648159)) (node (lf 62770887) (lf 6485629070234662) (lf 62770887) (lf 62770887))) (node (node (lf 9434640309819914) (lf 14182430317614) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 25278370980) (lf 7893141671663656) (lf 25278370980) (lf 25278370980)) (node (lf 31327621769) (lf 19071507468) (lf 31327621769) (lf 31327621769)) (node (lf 124531) (lf 16799540763690) (lf 124531) (lf 124531))) (node (node (lf 40184467) (lf 7892176377756688) (lf 40184467) (lf 40184467)) (node (lf 16009749) (lf 7893829671742510) (lf 16009749) (lf 16009749)) (node (lf 54894285) (lf 16243326221324) (lf 54894285) (lf 54894285)) (node (lf 206095) (lf 17617467242552) (lf 206095) (lf 206095))) (node (node (lf 8139281) (lf 6414433812757528) (lf 8139281) (lf 8139281)) (node (lf 5660817894048293914) (lf 15420576284748) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128735) (lf 8316450967156756) (lf 128735) (lf 128735)) (lf 201041))) (node (node (node (lf 43851399) (lf 12803740038168) (lf 43851399) (lf 43851399)) (node (lf 15967659052196) (lf 7893140329486366) (lf 15967659052196) (lf 15967659052196)) (node (lf 11263474171670576) (lf 17614233421832) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 29153899) (lf 16792291930150) (lf 29153899) (lf 29153899))) (node (node (lf 27821153927) (lf 14044996081728) (lf 27821153927) (lf 27821153927)) (node (lf 8468059687) (lf 7894103744345128) (lf 8468059687) (lf 8468059687)) (node (lf 105037) (lf 13078728558604) (lf 105037) (lf 105037)) (node (lf 16271594041) (lf 13494268229680) (lf 16271594041) (lf 16271594041))) (node (node (lf 48049811) (lf 7048713514014736) (lf 48049811) (lf 48049811)) (node (lf 33200369319) (lf 6768205708162102) (lf 33200369319) (lf 33200369319)) (node (lf 42563) (lf 17612087502862) (lf 42563) (lf 42563)) (node (lf 197927) (lf 8316593774820412) (lf 197927) (lf 197927))) (node (node (lf 84643) (lf 11565306236952) (lf 84643) (lf 84643)) (node (lf 8809175004832922) (lf 29973569572) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 12391577405141072) (lf 17614509198372) (lf 12391577405141072) (lf 12391577405141072)) (lf 209251))) (node (node (node (lf 27015844487) (lf 13423424854046) (lf 27015844487) (lf 27015844487)) (node (lf 25144678027) (lf 7190414955148318) (lf 25144678027) (lf 25144678027)) (node (lf 100933) (lf 15961199501320) (lf 100933) (lf 100933)) (node (lf 62248653) (lf 34423786534) (lf 62248653) (lf 62248653))) (node (node (lf 7259959083209862) (lf 15420594372684) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16380782793894) (lf 6556273498151980) (lf 16380782793894) (lf 16380782793894)) (node (lf 27971130564) (lf 12942094390284) (lf 27971130564) (lf 27971130564)) (node (lf 51034765372) (lf 34414305328) (lf 51034765372) (lf 51034765372))) (node (node (lf 14868143221908) (lf 7893825645210640) (lf 14868143221908) (lf 14868143221908)) (node (lf 14970393) (lf 13219137093690) (lf 14970393) (lf 14970393)) (node (lf 60951) (lf 8175850111400974) (lf 60951) (lf 60951)) (node (lf 208177) (lf 8390123615475772) (lf 208177) (lf 208177))) (node (node (lf 5298136284355380230) (lf 6556820569615384) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50690733) (lf 29978816560) (lf 50690733) (lf 50690733)) (node (lf 124647) (lf 16239836553252) (lf 124647) (lf 124647)) (lf 211321))))) (node (node (node (node (node (lf 34311) (lf 219513) (lf 34311) (lf 34311)) (node (lf 31050257063) (lf 7893826718952472) (lf 31050257063) (lf 31050257063)) (node (lf 8740697631) (lf 32807674930) (lf 8740697631) (lf 8740697631)) (node (lf 124611) (lf 17616119817252) (lf 124611) (lf 124611))) (node (node (lf 22720877189) (lf 14044987168798) (lf 22720877189) (lf 22720877189)) (node (lf 8245948021818506) (lf 7050089782607902) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 60134085) (lf 6697693350490120) (lf 60134085) (lf 60134085)) (node (lf 122479) (lf 15965762904106) (lf 122479) (lf 122479))) (node (node (lf 10876100109) (lf 27700034638) (lf 10876100109) (lf 10876100109)) (node (lf 8737021481) (lf 6556823253969964) (lf 8737021481) (lf 8737021481)) (node (lf 14919441935) (lf 23903887372) (lf 14919441935) (lf 14919441935)) (node (lf 13449173914926142) (lf 34421659696) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 15480331) (lf 7260781820802064) (lf 15480331) (lf 15480331)) (node (lf 16255315481) (lf 7895480549809210) (lf 16255315481) (lf 16255315481)) (node (lf 111255) (lf 5992633124538388) (lf 111255) (lf 111255)) (node (lf 219445) (lf 8176268870715454) (lf 219445) (lf 219445)))) (node (node (node (lf 6836920372497540) (lf 221567) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7663276583) (lf 7191376222523416) (lf 7663276583) (lf 7663276583)) (node (lf 17062194719) (lf 32810057320) (lf 17062194719) (lf 17062194719)) (node (lf 62245541) (lf 16795512643620) (lf 62245541) (lf 62245541))) (node (node (lf 11279883) (lf 13426112888876) (lf 11279883) (lf 11279883)) (node (lf 8200149517) (lf 14177451678750) (lf 8200149517) (lf 8200149517)) (node (lf 14114132489) (lf 17618528405512) (lf 14114132489) (lf 14114132489)) (node (lf 62771921) (lf 17617732009002) (lf 62771921) (lf 62771921))) (node (node (lf 27955371144) (lf 10464719286288) (lf 27955371144) (lf 27955371144)) (node (lf 16654588003474) (lf 7895066353897516) (lf 16654588003474) (lf 16654588003474)) (node (lf 10892384841) (lf 16242520911884) (lf 10892384841) (lf 10892384841)) (node (lf 201993) (lf 8389847395389490) (lf 201993) (lf 201993))) (node (node (lf 81439) (lf 14038132103184) (lf 81439) (lf 81439)) (node (lf 24878076056) (lf 14182015081536) (lf 24878076056) (lf 24878076056)) (node (lf 111257) (lf 16237689069588) (lf 111257) (lf 111257)) (node (lf 209221) (lf 17623916009552) (lf 209221) (lf 209221)))) (node (node (node (lf 13491068014725) (lf 14175560042000) (lf 13491068014725) (lf 13491068014725)) (node (lf 24874667685) (lf 6766965536346142) (lf 24874667685) (lf 24874667685)) (node (lf 13150432353438) (lf 7328125834763272) (lf 13150432353438) (lf 13150432353438)) (node (lf 16267907625) (lf 12941557522470) (lf 16267907625) (lf 16267907625))) (node (node (lf 10611335695) (lf 15419383005238) (lf 10611335695) (lf 10611335695)) (node (lf 89647) (lf 6767379195386920) (lf 89647) (lf 89647)) (node (lf 8177645701663880) (lf 11702186289164) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65922739) (lf 16241715602480) (lf 65922739) (lf 65922739))) (node (node (lf 40184453) (lf 6415119933788176) (lf 40184453) (lf 40184453)) (node (lf 8470160935) (lf 12805209617454) (lf 8470160935) (lf 8470160935)) (node (lf 54894225) (lf 34411153420) (lf 54894225) (lf 54894225)) (node (lf 220441) (lf 8177092699136056) (lf 220441) (lf 220441))) (node (node (lf 25461279) (lf 7258858749180952) (lf 25461279) (lf 25461279)) (node (lf 25416263339) (lf 15346490689544) (lf 25416263339) (lf 25416263339)) (node (lf 25475661) (lf 8388194101403668) (lf 25475661) (lf 25475661)) (lf 212315))) (node (node (node (lf 70153) (lf 14044985595928) (lf 70153) (lf 70153)) (node (lf 7931189803) (lf 6767377853209630) (lf 7931189803) (lf 7931189803)) (node (lf 25953925304) (lf 8174200038640648) (lf 25953925304) (lf 25953925304)) (node (lf 62248619) (lf 16792828803110) (lf 62248619) (lf 62248619))) (node (node (lf 27824823947) (lf 26222850112) (lf 27824823947) (lf 27824823947)) (node (lf 14910508559) (lf 13216719601704) (lf 14910508559) (lf 14910508559)) (node (lf 14651005453) (lf 34402748428) (lf 14651005453) (lf 14651005453)) (node (lf 13237654827085880) (lf 34409052208) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 6564361) (lf 11839110404112) (lf 6564361) (lf 6564361)) (node (lf 25683644055) (lf 13218598649910) (lf 25683644055) (lf 25683644055)) (node (lf 56723604) (lf 12663457341454) (lf 56723604) (lf 56723604)) (node (lf 208167) (lf 8317006091683900) (lf 208167) (lf 208167))) (node (node (lf 11817509) (lf 7048714587756568) (lf 11817509) (lf 11817509)) (node (lf 8740173357) (lf 34418280484) (lf 8740173357) (lf 8740173357)) (node (lf 34418834640) (lf 6907841270010916) (lf 34418834640) (lf 34418834640)) (lf 209257)))) (node (node (node (node (lf 71301) (lf 211325) (lf 71301) (lf 71301)) (node (lf 31052357287) (lf 7049676660438040) (lf 31052357287) (lf 31052357287)) (node (lf 17062723127) (lf 32807678008) (lf 17062723127) (lf 17062723127)) (node (lf 28627557) (lf 8316178236731428) (lf 28627557) (lf 28627557))) (node (node (lf 27017945737) (lf 21918972958) (lf 27017945737) (lf 27017945737)) (node (lf 8200149547) (lf 13215377424414) (lf 8200149547) (lf 8200149547)) (node (lf 8036082504795268) (lf 16792284065800) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 12886153764576302) (lf 7330604299346986) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 10884489743) (lf 30115953760) (lf 10884489743) (lf 10884489743)) (node (lf 5478632320136138768) (lf 12530063273004) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 6020685853485730830) (lf 26324525068) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 67485888) (lf 6697698987634738) (lf 67485888) (lf 67485888))) (node (node (lf 95899) (lf 7050087903559696) (lf 95899) (lf 95899)) (node (lf 14963225) (lf 24997589050) (lf 14963225) (lf 14963225)) (node (lf 102039) (lf 8314801699702804) (lf 102039) (lf 102039)) (node (lf 210235) (lf 16799277570110) (lf 210235) (lf 210235)))) (node (node (node (lf 18092549) (lf 10877022256144) (lf 18092549) (lf 18092549)) (node (lf 14107824679) (lf 7895338547451928) (lf 14107824679) (lf 14107824679)) (node (lf 25954186911) (lf 67234015) (lf 25954186911) (lf 25954186911)) (node (lf 118375) (lf 16799270754340) (lf 118375) (lf 118375))) (node (node (lf 44906123) (lf 15419380383788) (lf 44906123) (lf 44906123)) (node (lf 14645746213) (lf 6133923054114856) (lf 14645746213) (lf 14645746213)) (node (lf 31325523653) (lf 16795505303560) (lf 31325523653) (lf 31325523653)) (node (lf 67492561) (lf 8177090820087850) (lf 67492561) (lf 67492561))) (node (node (lf 13380115) (lf 6132957760207888) (lf 13380115) (lf 13380115)) (node (lf 14968341) (lf 15416279744556) (lf 14968341) (lf 14968341)) (node (lf 10892382737) (lf 13494268229644) (lf 10892382737) (lf 10892382737)) (node (lf 199949) (lf 17623908145202) (lf 199949) (lf 199949))) (node (node (lf 25677346447) (lf 14175572630544) (lf 25677346447) (lf 25677346447)) (node (lf 8471737899) (lf 7895344989902920) (lf 8471737899) (lf 8471737899)) (node (lf 47691) (lf 7330601346556948) (lf 47691) (lf 47691)) (node (lf 216393) (lf 16799557016680) (lf 216393) (lf 216393)))) (node (node (node (lf 10231303) (lf 19358844432) (lf 10231303) (lf 10231303)) (node (lf 31321313959) (lf 11566111543326) (lf 31321313959) (lf 31321313959)) (node (lf 8740696625) (lf 17612085929992) (lf 8740696625) (lf 8740696625)) (node (lf 12674634408824872) (lf 16240104988710) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 4866635141830415366) (lf 14182433463354) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14911036971) (lf 11979770584104) (lf 14911036971) (lf 14911036971)) (node (lf 20223499) (lf 32787933196) (lf 20223499) (lf 20223499)) (node (lf 33354359) (lf 13081412923440) (lf 33354359) (lf 33354359))) (node (node (lf 14430743) (lf 7892863572529168) (lf 14430743) (lf 14430743)) (node (lf 24878343847) (lf 7894516866514990) (lf 24878343847) (lf 24878343847)) (node (lf 30253882001) (lf 16386402865164) (lf 30253882001) (lf 30253882001)) (node (lf 218399) (lf 16798739124280) (lf 218399) (lf 218399))) (node (node (lf 25461265) (lf 6063277284020248) (lf 25461265) (lf 25461265)) (node (lf 25684698795) (lf 15972884860936) (lf 25684698795) (lf 25684698795)) (node (lf 48719) (lf 16799266560020) (lf 48719) (lf 48719)) (lf 213345))) (node (node (node (lf 9808654857) (lf 15413589083672) (lf 9808654857) (lf 9808654857)) (node (lf 5372024291182269986) (lf 6556821374921758) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34410428600) (lf 7330049980126216) (lf 34410428600) (lf 34410428600)) (node (lf 65918635) (lf 17618536269862) (lf 65918635) (lf 65918635))) (node (node (lf 27829018247) (lf 15420049113160) (lf 27829018247) (lf 27829018247)) (node (lf 25681548943) (lf 7895340694935592) (lf 25681548943) (lf 25681548943)) (node (lf 5984022775292528652) (lf 12941557517324) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 63035) (lf 34409577520) (lf 63035) (lf 63035))) (node (node (lf 5047131659050690568) (lf 7893275889392656) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8668436978558102) (lf 7895480012938294) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 45651) (lf 17616114050062) (lf 45651) (lf 45651)) (node (lf 207147) (lf 8177093236006972) (lf 207147) (lf 207147))) (node (node (lf 30780246661) (lf 11840184145944) (lf 30780246661) (lf 30780246661)) (node (lf 16021037) (lf 34403296806) (lf 16021037) (lf 16021037)) (node (lf 6381115388755739682) (lf 17615046071332) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 207213)))) (node (node (node (node (lf 71303) (lf 219517) (lf 71303) (lf 71303)) (node (lf 8104385361822854) (lf 12802255254552) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8471211567) (lf 16247776401468) (lf 8471211567) (lf 8471211567)) (node (lf 28625445) (lf 16792828278820) (lf 28625445) (lf 28625445))) (node (node (lf 7047339141565572) (lf 12529536101416) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6051088909) (lf 7895064474849310) (lf 6051088909) (lf 6051088909)) (node (lf 52792967) (lf 8175711867140104) (lf 52792967) (lf 52792967)) (node (lf 62770895) (lf 8175441552633898) (lf 62770895) (lf 62770895))) (node (node (lf 12853773) (lf 6062176698642448) (lf 12853773) (lf 12853773)) (node (lf 10700453750263824) (lf 7050091661656108) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 32132404879) (lf 67133452) (lf 32132404879) (lf 32132404879)) (node (lf 201987) (lf 6697973865543730) (lf 201987) (lf 201987))) (node (node (lf 49100435) (lf 13213498376208) (lf 49100435) (lf 49100435)) (node (lf 16255308313) (lf 13769696645184) (lf 16255308313) (lf 16255308313)) (node (lf 25473609) (lf 6485626654315540) (lf 25473609) (lf 25473609)) (node (lf 209815) (lf 17620154753092) (lf 209815) (lf 209815)))) (node (node (node (lf 9710085) (lf 12801167619088) (lf 9710085) (lf 9710085)) (node (lf 14105727525) (lf 14176644799512) (lf 14105727525) (lf 14105727525)) (node (lf 25684700847) (lf 12662652016648) (lf 25684700847) (lf 25684700847)) (node (lf 62771943) (lf 34423785508) (lf 62771943) (lf 62771943))) (node (node (lf 9432437527680004) (lf 13425308103726) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 31855040165) (lf 7048716735240232) (lf 31855040165) (lf 31855040165)) (node (lf 28104297097) (lf 17623897135112) (lf 28104297097) (lf 28104297097)) (node (lf 34422249680) (lf 17623369175082) (lf 34422249680) (lf 34422249680))) (node (node (lf 47003283) (lf 7047751441333264) (lf 47003283) (lf 47003283)) (node (lf 16020005) (lf 6767929756511278) (lf 16020005) (lf 16020005)) (node (lf 13040392721) (lf 32798439436) (lf 13040392721) (lf 13040392721)) (node (lf 208141) (lf 6909080904955960) (lf 208141) (lf 208141))) (node (node (lf 15281266963598) (lf 5921852599843864) (lf 15281266963598) (lf 15281266963598)) (node (lf 16524273195) (lf 7895482965728332) (lf 16524273195) (lf 16524273195)) (node (lf 38427) (lf 8316176089247764) (lf 38427) (lf 38427)) (node (lf 213327) (lf 34423822444) (lf 213327) (lf 213327)))) (node (node (node (lf 43848327) (lf 11841667356696) (lf 43848327) (lf 43848327)) (node (lf 31317117577) (lf 6767240414255134) (lf 31317117577) (lf 31317117577)) (node (lf 17070649) (lf 7329637663262728) (lf 17070649) (lf 17070649)) (node (lf 61182633) (lf 17616120341542) (lf 61182633) (lf 61182633))) (node (node (lf 27821153931) (lf 26221280314) (lf 27821153931) (lf 27821153931)) (node (lf 8468585999) (lf 12529524829224) (lf 8468585999) (lf 8468585999)) (node (lf 54367883) (lf 12254091692044) (lf 54367883) (lf 54367883)) (node (lf 64874167) (lf 32797388848) (lf 64874167) (lf 64874167))) (node (node (lf 40185479) (lf 6415394811697168) (lf 40185479) (lf 40185479)) (node (lf 25684176535) (lf 15416548180014) (lf 25684176535) (lf 25684176535)) (node (lf 54891153) (lf 34421659660) (lf 54891153) (lf 54891153)) (node (lf 202021) (lf 17624178154552) (lf 202021) (lf 202021))) (node (node (lf 20003) (lf 6766964731039768) (lf 20003) (lf 20003)) (node (lf 33737762475) (lf 67223052) (lf 33737762475) (lf 33737762475)) (node (lf 114383) (lf 6485353923890212) (lf 114383) (lf 114383)) (lf 197987))) (node (node (node (lf 4758337233298133508) (lf 21917400088) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 23533541003) (lf 12528184224798) (lf 23533541003) (lf 23533541003)) (node (lf 101059) (lf 12937530990600) (lf 101059) (lf 101059)) (node (lf 28625485) (lf 17623368126502) (lf 28625485) (lf 28625485))) (node (node (lf 7259957204161670) (lf 26886339656) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32128196263) (lf 15415744446504) (lf 32128196263) (lf 32128196263)) (node (lf 31864494795) (lf 22829618188) (lf 31864494795) (lf 31864494795)) (node (lf 33752208570) (lf 34411153456) (lf 33752208570) (lf 33752208570))) (node (node (lf 29173822089) (lf 6767925729979408) (lf 29173822089) (lf 29173822089)) (node (lf 94777) (lf 7261199774810170) (lf 94777) (lf 94777)) (node (lf 42567) (lf 17616919359502) (lf 42567) (lf 42567)) (node (lf 203057) (lf 8389848737566780) (lf 203057) (lf 203057))) (node (node (lf 15690632610948) (lf 7893276963134488) (lf 15690632610948) (lf 15690632610948)) (node (lf 25953662637) (lf 34404351530) (lf 25953662637) (lf 25953662637)) (node (lf 117443) (lf 13078728564772) (lf 117443) (lf 117443)) (lf 209263)))) (node (node (node (node (lf 75403) (lf 213375) (lf 75403) (lf 75403)) (node (lf 6587436581) (lf 7261195211407384) (lf 6587436581) (lf 6587436581)) (node (lf 17062196783) (lf 15972899016766) (lf 17062196783) (lf 17062196783)) (node (lf 61196997) (lf 8387371615160356) (lf 61196997) (lf 61196997))) (node (node (lf 7048439728771716) (lf 12530072972332) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14641550861) (lf 14040011151390) (lf 14641550861) (lf 14641550861)) (node (lf 102985) (lf 17617454659592) (lf 102985) (lf 102985)) (node (lf 62773993) (lf 17617463572522) (lf 62773993) (lf 62773993))) (node (node (lf 10884489737) (lf 6765864145661968) (lf 10884489737) (lf 10884489737)) (node (lf 5516420955310408722) (lf 13217256472620) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 8389164252632206) (lf 32795812876) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 209815) (lf 8176267260102706) (lf 209815) (lf 209815))) (node (node (lf 49362068) (lf 7895062595801104) (lf 49362068) (lf 49362068)) (node (lf 25952604825) (lf 14044574554176) (lf 25952604825) (lf 25952604825)) (node (lf 23368217) (lf 17615041877012) (lf 23368217) (lf 23368217)) (node (lf 198981) (lf 34423801924) (lf 198981) (lf 198981)))) (node (node (node (lf 51712645) (lf 13763241608720) (lf 51712645) (lf 51712645)) (node (lf 7663276553) (lf 20434186264) (lf 7663276553) (lf 7663276553)) (node (lf 13219823971502) (lf 16236078438408) (lf 13219823971502) (lf 13219823971502)) (node (lf 62770855) (lf 8315216432485414) (lf 62770855) (lf 62770855))) (node (node (lf 9434640309031940) (lf 15419380908078) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 16243074880676) (lf 11842330056744) (lf 16243074880676) (lf 16243074880676)) (node (lf 8177645701663940) (lf 12663457324044) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64875251) (lf 34423788586) (lf 64875251) (lf 64875251))) (node (node (lf 40184467) (lf 10877036149776) (lf 40184467) (lf 40184467)) (node (lf 21173666604052) (lf 6768204634420270) (lf 21173666604052) (lf 21173666604052)) (node (lf 28105874065) (lf 32798964748) (lf 28105874065) (lf 28105874065)) (node (lf 211225) (lf 16793101958200) (lf 211225) (lf 211225))) (node (node (lf 17055257) (lf 6555171302161432) (lf 17055257) (lf 17055257)) (node (lf 5660817894048289818) (lf 27413508172) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114331) (lf 17617457805332) (lf 114331) (lf 114331)) (lf 210263))) (node (node (node (lf 52240007) (lf 13425302336536) (lf 52240007) (lf 52240007)) (node (lf 15965644998792) (lf 11840987879454) (lf 15965644998792) (lf 15965644998792)) (node (lf 25954187961) (lf 11425699351560) (lf 25954187961) (lf 25954187961)) (node (lf 28628523) (lf 17616925650982) (lf 28628523) (lf 28628523))) (node (node (lf 23529857679) (lf 14182435036224) (lf 23529857679) (lf 23529857679)) (node (lf 6319525391) (lf 12804402738216) (lf 6319525391) (lf 6319525391)) (node (lf 10354461197) (lf 15964957591564) (lf 10354461197) (lf 10354461197)) (node (lf 16267915833) (lf 14318905096240) (lf 16267915833) (lf 16267915833))) (node (node (lf 41758343) (lf 7189451003418640) (lf 41758343) (lf 41758343)) (node (lf 25683650215) (lf 7894105623393334) (lf 25683650215) (lf 25683650215)) (node (lf 56986261) (lf 17614234994702) (lf 56986261) (lf 56986261)) (node (lf 200999) (lf 16793103006780) (lf 200999) (lf 200999))) (node (node (lf 85667) (lf 6133920906631192) (lf 85667) (lf 85667)) (node (lf 8809175004828826) (lf 15349182394404) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 34553049809) (lf 11704335356964) (lf 34553049809) (lf 34553049809)) (lf 199017))) (node (node (node (lf 22722974343) (lf 13425303909406) (lf 22722974343) (lf 22722974343)) (node (lf 31590276779) (lf 7260783699850270) (lf 31590276779) (lf 31590276779)) (node (lf 5840188786643076100) (lf 16236078456840) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62248621) (lf 12254897004586) (lf 62248621) (lf 62248621))) (node (node (lf 74257) (lf 27431596108) (lf 74257) (lf 74257)) (node (lf 16378768215182) (lf 7189592200469548) (lf 16378768215182) (lf 16378768215182)) (node (lf 31730014922) (lf 15965762901004) (lf 31730014922) (lf 31730014922)) (node (lf 26129804081212) (lf 16248963387440) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 14868143221896) (lf 12526303603728) (lf 14868143221896) (lf 14868143221896)) (node (lf 31748663) (lf 7895068232945722) (lf 31748663) (lf 31748663)) (node (lf 6165082517612825622) (lf 17617724668942) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 202035) (lf 16799277045820) (lf 202035) (lf 202035))) (node (node (lf 5299825684777029154) (lf 6767926803721240) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25819444396) (lf 29980392496) (lf 25819444396) (lf 25819444396)) (node (lf 118467) (lf 32792141860) (lf 118467) (lf 118467)) (lf 213369))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x637a092832863a3b58e2a3af84020038f3e6558c1e3ee4f3f12398ca12a9952319843a31e83de637a0ca3b58e2a3af84020038eda38c8fb23179906824863a15d992a199989a657a0b63088bde3308f3e656603308b81753cfcd4265843df38d84aa654848e6328c6631e8c5e641843a63d83ba829801e008805202283de020987a652989a2388c22199992a3cf98de825a08a80c863a3b689ba2748e326558fb22f78cb63424f3f6528c222388c664548cce1438d0a1e189ba650868e0ff8eba3888f3e2415153652987a6558a062749151829c3ba8314ec338c8ec13eee0c232f8ee23b1cbde38f8fb938dd8f638da0a66374e3714583ba831a0e214584aa654848e6328c6631e8c5e641843a63d83ba0f7808261e989a155854e097995664a995e333850e1e199421a38d960ff8d7a3b18e3618f60e314598f60ee801e0fca02361e8c4e155995531ecc5e64198f60ee858e31e85168379912123a02263260df0ee865e834d89a834995d31ecc5e64183ba31e98de7fa848e12599126548656197992a626995e0208c560fc857661e99560528c1e32f84e63b48e223f48cf6836c9d282dcac66524c7b16398f60eea0b6650a0d6644848e12a98ca16a85a6656988e3368156144850a1e1995e31e856e3fad87a64a843a63da0da22c8fe9836c8c635d4feb63d874a22282ca0d3822e18c83a23bc8ea33fa8ea1835c3ba195865e64a989a657856a834c08231583f131ee0b665098f65e6878664a86561999912626848e12a86ae1ac98ca16a85a6656988e28ccac22b18b2626188f202f8a3231e893982dc58e63d83ba16c85a216b995a632988e336848e0559912142865615a9929317c3ba317989a020a0b6831e0b20fc602780998dd830ccbe13760b7317989a0eea0b68309912824868683160cf22c8621830cc5e62683ba830a0c782f9f79830e0b6637a0c68328ed23888ee6830a0ce1fd9929833c51610e98f622a8621832e08e63d60c7637a0c663d60c3317989a09983ba83060c77fa85961af9941824e09263760b7317989a09983ba82da0c3812995d82dc56a0f6879e1eb87aa13a84f213da0b682fcd8665760bb3ae90163b960b763d992a650889665789370ee9f7a6508266020979a24d8422828c8f62e24423305804e1088c160138db20b186e524dc3ba7de826602098f65e6848e1cc86a21a998ca1688ac245c8b2630589360134c5f31798de828a0af82ba0b3315995d82bc3ba0fc801e008a0ae1948c0214360af09d878e1ea834581cd87a00798f60ee854e155992a655878e81c60a71489879317cc5e1a1a0a2829995d82acee618960a70ee8c5636183f2008864d317cc5e828c3da827d95e826cd863654c5f825991219c992a317995d825c4ca824c43a63d848e12a98ca7fa995231983fe3af8e2a3b5a08f61ea08b05285221364c5f10e98f60ee8c5636183f2008802a014808a812987a6528782052852265085961368ed23b58e2238a8ee63af8c5e632848e644a02f2278621317c3fe3178c6a80b8c1665689d23319955821cebe3c0d01a3b54e3738d8f01820c31e1ee607f0ee83f181ee06a396607723b808a316891d81cccce143606f0ee8c420f9606b4058ed1819c9a627f60633288345817c17e816cfde39acf9639a60572d28ad1814ce62813cff63d1604b3618651811c14a14f817d810c3ba0f8603f0ee808a31683e980ecfda455cff63ab5153455865e19a991262b83f20f998f612a848e454995180dcce2058850d809c78e64a60173158d8619480220fc515380998ca322845655c8c661639152455802201483de61ea01680c98de1798d6a3338d0980cc14a80b8e223ae8ed20ff84da1a186361d58646641602f396817d80ace323ec8bdd809d8ca45595fe808dfea16985aa623995a0558cda142601f33d8ed24058fd1806c64619280222fa83f1805d87a623824e08292bd804cb462f14e9340e8e9107dcb8227e41f307c802e07d600f62b992a19e9899802c3c60c5831e19460070268c6610060030f18ca201382660ce5fff2c09ffb0c69ff70588b897fcc15633385117fbd00a3fc8f5d7fad8ca63d85926374aab2ea8b522aa8bc57f9c1b27f75fe3115843e62c5fdf0c483657f6cbae7ef5fd737a8de63055fab7ea8376264c32601349872648b062615fd30ee8c5a0fc5fcf3358cd22e25fcb35f8d95328c3160c6804d327cca22f48c9d7f1c3260595fc34098f9d277c99a2775fbf24a8a417eed8be63a845e63e5fb733685117ecce9e3ea90497ebc502142831e33783033388b890bcc3022c382f13dec796057850d1edcf424068f791ecc7b62e187b17eac2b60c883757e9c5f210d5fa30ca83697e7c6361a45f9b2d0870e3725f937e49f977e595520e193617e5c38e0e7927d7e4d51e5d4838a4cb5f877e1951e5d483825115f877e195520df94757e3c3120da5f8b7e287161be96cd7e2d4461bc94117e1c39a0e393957e0cc0a2f99f7f02083f17dec2661935f770ea83d1) (ReplayFast.packedGroup 6 0x3c012641800e62b8662196992a64488ca65858cb2fe8d95626cc023654ed315c87fd004d95a004991200398ae3b4a00e6374ed3632994263d85961d598f600398ae146801264484660ea8676626995e7dfa01a0f48ea64058ed282360233118d09806c00e81798ad632c012644800e62b878263260170578b89803c78e632595b004991200398ae19d989a65789370f18935172ccc2172814e138595309986470f18645632c66e64a588f031842d61ecbda33d490723889d2241559381a8ea53d2c3c6361864d3abcf963d24c7313d8ea528ccbea3008d09225cc46365479f30e8d95136cc7230543f324b804d01bc14a05f401363d800e62b801210f98ca10e869e0f1846e6548c7610c80c203180325e6864e2fa8d8a2c9874e2d68cb1004d8f60f1800e62b83aa28c869e22587561e7858e0fc98de146a00e80584321279592654806e35e84da3a990163b48fae8068012053995a17c988d136c00e62b83aa61e406f00398ae146858e0f183aa7de8eae626995a01b85f20f4988e3a9814e4058ed2136601700398ae2fe8c7e31d995a6548c263ab600f82fa00d0fcd8f628c88961e7858e00398ae174878e650992a15083f11e7c7561a783c600398ae82fa00e10984361278c7e654995a3098eae637878e1e7992a650854216c83f13abc3c600398ae0ea851a1678cc21378eda3fd8eae0f4806e7de9899803c69e7fac3c600c864d004ccc23188011225ca321a7a0150fce00e2258eaa0fc862128cd8f60f198ca28c858e1699fea16a85a2623995a6508156336879e1444a3363d800e62b83aa28c90163a9a022564987b61e83d1803c00e62b87c6150995e00398ae0ea9f7e0f4a00e817cc3282d5f7f00398ae61ec06661e4a3363298f67df8a31809c146082816d7dfced23ae83c600398ae0ea86867df869a0fe8bd22f68c6a6508002002809e656988e80883d21388eaa637901a33685e60558eea144878e64a8896188602300398ae151987928cc3c628ca0be1934a333b498f60f182668178a3200398ae8088542146a025808c75600398ae0ea84de808605f00398ae0998ed23ae98ca63d83aa2f68402002a0161d5a01a808d8de1e3a00d806c3aa14684d9805c3c628c5f7f00398ae0ea86861a798ca10f83fd655cc3a826594b2d28b25564cc1a82751530318431004c4e20048bdd3f1cff63f1432f0cc832e0134feb24f89ba81d4e5f4068e5d3f8d03a3fe4bf717580ba1428bf610d4fbb3ae90163b9861d389ce260054fb33378b893d1e0ba18b4f3f0ee9f7d3a3c9f22e24e433908e8d3bfcefe3fd8ed90fbc3ba31083ed38dc06238d4ed73138e3f0ee83ed38dc22e05b4e3302f8b2538ac0c62c943df32f83b205289d20f74e2302e842d22ace5e0fcd01a3ba43e731583e30ee83e50f7e01e138400f0ee83e200387560fc88aa145a0b20fb802265783de812856e15d9906637876264a4c5f01a814a274a05e33d48ab0fc98f60ee83e6313995638c8c5d0fcc3e2003875622a83f2644a0de641995e0eea0150fcc8aa0f8800e1d583ba6578c560fc8022020a04a6269906199992a38898de1d9994222f87fd388c3ba0f8800e1d58c560fc80228129906020989a61e808a00798f61438cce65585564544cb70eea01928ce0be1924937099a04922ad95e22a99060f6a09922ac8aa63785160f8800e18d876264a857661e99560528cbe24d9912657865e62683e214588aa0038636637876264a987a05285766558cbe1d9994263d83ba5e6a0da32d84966548c1e33d8fd23888ed2138859a167988e65680ba31f9fa61b386d228c4cb76378cbe10e98ca7fa84e23b48ed63888e2a3f48ebe0ff8bd233d4937637843a12384aa6329fea6548c660ffa08613848ab0f8800e15a87da64a47ab38f8fe113dd0163ae43e363d83ba0eb83b20ed98ca63799060f8848e6448cb60f6856a64a867222a989a65782668128d8613c84f613a879e1eb87aa24d4cb70ed99060ec98de0eea0ae83443e30ec98de0ee83e23178c4e15b83e50f8c3b664183b263783ba145a0720f8400f63d83ba0038cb6145a0220f94e33155987932dc00e0ee8cb631383e60fb8576020992a6268666657a09a6414cb70038c5d31ec3ba0228c5a0fb4c5f65783df65598f60ee8c560f983ee008802a014808a020987a6528a0662689d20f78cb632e8cbe65698de15a992a19c86666449906361a04a1938c161e784ea1a78c6e65098ca654845616895910f7d95630a89d22388cf63f68e323d18905003d8f610e8c5e6418c7a0039912195865e835a0de64a989a65798de1458576832987a6558ed23b58cbe3888e2a3b98fd23afa0da1888cf61bc8bd230783fe6548496632400f31e8c5e6418e360f7800e15a856e63d84aa654992a12398ca319843a3ec83fe3ae8e223cf4fb363d84aa654992a12398ca319843a1a1868e6508f3e3888eba3ec8402027988d3ecc4aa1778fe93cfcee6833400f38d84aa654848e6328c6631e8c5e641843a)) (q (ReplayFast.packedGroup 6 0x3d34e7b3e58e79394cf963944bdf4058bdd3e3d0163f94e734058e712f7cfae2f74f8b3ed8bdd2ddcf922dd4f873e28b753e0cf8e2dd4aff3e08afd38bcf862bf401738b8015837cc66101c3ae101604b00f8651193cd8609a86a219360370c4a0130aa8369384cba23845f9b3689f997fcca8283745cb0ec85c9388c3be3885fe72ec9fe57f7cbb27f75fb70f09ff17dec3c6812500b0f09fb53dec3c23de43eb0ee83e910cc3be10c44370ef8435140c3c21404bcf2ea8bcd2f1cbaa2f1442f0ef842d10ac3be10a44270ef842526dc8f626d491f23b891d28ecbae28e493b23c8939144c3c214445070f08505143c3c2143450b0f0850928fcbae28f4a372eb8a35290cbae2904a472eb8a45194c3c6194464f0f1864d192c3c61924ff30f19f790dccbb20dc43672ec83650dacbb20da4f5f0f0a035373c2a60bd472f84d93ca3c6963e1cba1124ada15658b8c8e2d08baa5908d9e373900a3fc8f5e56096362a1a011855cbaa2d48aa62f1615301f89f9853c3120ddc2c221e8bb20dd614b2009f8f2ec9f8d851e0c201361430ca88760dbcbb20db613f55c8dc984dd3ca84d963984ec0ce0b7613758f8f1a1cb838252b83120d087c6590a1332e48dda367a10184bcd62096612b0a48339849cb220be61232eb892a2c9611f0be82fe09f9129830cbb2830611b3398a05817d02e3d9cfaa3d949df24889de254a05e3d8610b06981b201361032cc902237e60e73ff8dc13e9cfa622e4f5b4018f59837cd367ef5657293965540dd03a2e8903638260b73788ba220d8daa382600f2eaa1011c2c70a3688dcd7efcbb20789fbd2f2cbaa2f24e3b0058f9638e5fbb0bc82f60ac87457e8cbaa2d58bc93dad03a3da58f70f0a0b5560cc8e2ce80da2488a5e255557f2ec98f555ecbb27e8556f726848a7ee502337286db1b6902155ace8a37246db4098ffd1b5c6d62c886d9520cdde1f68df94e7e0e637052870a282b22d382f9449cbb28034f1b44994823c6939e0e0957a0de92860df956a559cbaa386a1013c6cf1a55e8baa2d58bca5598e1a55a55673c6957a2ea8b562f191265208386842556332883393c6cb4e3c6555f292825944ac10a03c804d3c6d126520838e55a8f1a1cd82b20a282f9449cf1a55f8bb20c4a0f20b0836a55aa0de20095665608ba23678de2382903640e8ffa449939e2d0872a3725127558957a2ec8f1a0b083120da88025608ba255f8d9e83c956a83795663788e0a40d903a3cc887a557912644a8b562f1956e4a1861255d87c6843c71a22e61071c68dc955bcbb20c483667f981a6091a08e0bd55632ec8f1a0b0831283c956a0d9912644a839a0e7939e4a19fe6069a08e0ce4fe30c2a0fd3c6d56e55f95623688fe252082a23c687c61fc95661bf863620c830a377a0ff1a4a0db1de8f163c8d0263c84f1b3f8948255f95623688f1a4e79f9a3fe903a40d9582827cdda8274f1b5588fe252082a255f9582376884e82790424018f1a836a0a53c4d03a3c460db0c79f9e5594fe33f89581787c6367874fe355b957e5588da2836957a841939e0a7a0fe1fc956620d9f9e3f89f9983fd56e841939e55f95623689f9a3fe903a40da0fe2008e1a23561070c48bb20aa8b567e38bca2308341836cdda2e8831255f9562368a1064e783964a1a0da382a10e40d60db2eca0d9841cb9255f8dda2e88bb25588da20aa9f8e2008e0a40d903a40795761f18df955dc3128294fe33f88f1155ce0b23fe4f7f40e8f7e2bf4bc32ea8aa62d48bc13cdcf3a3cd556f55a956e520837e0e1838e4e7928655e8b562ea8ab22f1556f558956a2eca10655ea1124a183924e78b560aa8bc67f781862928a862a68aa6560957655c956e2e88dda248899a82b8a16845d0463ddcff23dd61132ac98dd843d03a3fe9f99842cab24a161072ec956a449912a0e6839e4e792860aa9fe67f781a62d3a08e1d182f97e7cda21bf9f9d840cab22f360ff2e8957e3688dda38260977f5a09583ec85683dc7f223360f30c4a0c9825c86e1ee87be190a09583bc1ca01360eb2a38a41839caf625560e32ec885e7e860df21c9fa1836c802212836e06f955d835c692834d0063c64e873e890063a159130a0804d3e9d91240d413f3ea8fa504ec13a006813d1f4cdde1f48df9833c6fa1a460cb2ec88660b08369831c3120d05fe70af9fe5830c326069836582fc7e264160b7333850982cd03a40d60af2e88daa2078e09829c28a0cf609f2e88daa2138e09825c4fe305609336a881e7f0608f0a1827a0136073409902119fc63619f605f4098f55806c6361de600f21c82c27e85fc32e88dda6418e0a7dfd022409903d657c2aa0be595b7f090213a7cfaa3a759433e98faa403591340e8f31641cdda37e58f70aa9fa1637cbaa80443d301c83d162bcb4a2b34ebb2428acd321c0e63ae90163914c833218c822c951530ef8c86454588f0ef87461ae8b26321988d5e6cc02302826e1944e8b40380133ea8e89003c00e5e699628048e1d) (ReplayFast.packedGroup 6 0x89c608b367a0898cecb8e2ee63372fca3333048d958cbcd7628a8d658cac0822b66327020808a2b363230c783418c7cd8622560ef8b5a0ea7e383120db82920afa0ed8c6cd963148acd8c5cdda372957238163132c782be28ea30f26b804d3aecb4a3ae4ccb33289b5864c2920d261473448922266a146385610b8b5a109635d8d60b39b291efc7be86487b18c2cca20d0610b84289938b583720db82be264630706a81b601363030c683168bfc10e03d804d8becdde37e62f72a582592dacdf205a8b698bcc1228b362ef2fa86498baca8e8b9c1c209462e33e48eb58b7ca9626162db4df838a48e628b048a2898b5c3220ad83698b4c7ea8b2ccf28b262cf2ab825909cc32209c60db0c287da377a0d98b2cdca1b68e018b1c3120cf62c332680e68afce523f262bb0c88b898adc60a685616b0afa1698acc1be0db60db18d88328369f9d254cf5225462af078836d7e7c2a27e7621f25da21d8aac63620c87da78b62a70c787f20cf62a31fe85897e7c8327e7629f2e4a2112ddcb7640b629b68a852e74562971519c6d8a4d156398628f33c8dfd8a2ccae2ab89856f2c7da84c452b6f2a28a14a9d0615699ed8a2c51a151854267e452b14a852e6855bcb6f29bea66a85366ef5bcb8a299a61539bc98a2c52214799b58a1c51a1519a058a0c08289fcc5681f627b51e95560de936589dc1c6095627336a941125de0d2410a0b5258c9762588b2589bd55a0e0947d89ac3b214683d1899c52a1509d1988bdc6e88b9f0940dd0362ee626350394e60de92f9897d50250a837a4c462433678da24c0623f890a23d896de1a0869b09895c6da641613f376a13e382625304f8bb9893cdca6508bb9892cd9e3689415891cd9e36896e5890e2424e5838a51d62430e5837a554623f493927e0e0936188ec01e1424bcf2a18bcd88dc31e88cc7f20d0622f1989e6588ac4ea1ef62272328bc9888ca9a2f3621f20d9f9d19fc7da19f621b2e1833d885df9a55ca0b5884d02252060d736aa0d64104f033c08ee9883c9120a498ad882c7aa33d503740d8f99881caa20936203007812d87fc1560134bf70558bf587ecc622f761f733685da14261f3378883e38261ef29b8a7259161eb106804d879cd9e37261e381488fd877c46a76c61db3d38eb5875cc4a24743270c981ce0d961d324e8b25873c18e45361cb3778f85871cb56870ca9a2f161bf36a8aff2bf904186ec77a3cacf2a40c61b73608d95862c2ae04c472f1cb828a86261b31bf8dc986bc92a28d61ab0ab82f52dacb6a27861a72668f85868caa227f619f2e089fd801c922801619b06e804d863c1ca075804d3cec0ba3ce470b32387094e7c0da323939d590c11a0bc563f0aaa0c27f9a08d58ec642364563736aa16158cc2aa7f7562f3879eb152bcb220bf53cb0aa82fd4adc0ae12e514b1c98dc91cbc72e4ad93ca0e5963a452872e4ad93ca0e5963a52b8b2a2cf8bc62a9962d52bd3ca1cb92b60de94ae0c4839658ea15658b963e6378a9a2a1963258d892226696423768d9e1c98dca3fe8f6a82c8a168638e09865c29e1be82dd864cd8e3fc618f06188020db4a1b2869045862c33a0d2a1870c787fd860c0a604b617f2be8dc9349cb6a38149ab30589aa3498a35286cf76286617b3768d9e381617301d812d28bdfce28b89b5584c9a627e514f2488a15401c2c6401472f1cb9612452ca4a637472f1cb963a5848a4a452914e85c962e2969636644c25a03d810e64461773768df185cc72e5848a4a840c122096591332882520ce81ae64456138408ab258461478458a11584d3ca58e838252b961258f4f133c49f9d584c3122cd914a4538b922ee8fa284aa0ea3e582828519f9a584616f287a1163834f8b3e29fdd85ac2b60136167367a1633768e090cac3660ca887d851dfe60b0a145857cc522476103637914a453963a84094ae0c49fe683aa12a0a0804e0698251856c0ce09661372668a15847cc267dd61030e093c983ac3120ce42730ad82713e2c1862854e3b38e8f89822cde23825fd30229fd1801c99a2845fe3021891d7ebc40a1b55fab27b8b89005c0163985fa73ac8e6a060503b01d807e2b350270b1901b02c8b25405c0822b550070ae804d400cb4e8474ff72e4a1013fbcbb27ea4fe70f09fad0f7c53e0f74fd72eba0e90f4cc320f44bf70f08bf5241cc2a2414fcf1149fe13edc4628014fab0eca0890fec3ae0fe4f3b0ef9fa518fc3b618f44030eb84010ffc3ae0ff44e30ec84e1139c3b213944df0ec84dd23fc8e223f49032388901285cb9e2854bbb2e68bb9382cba2382435b2e98359383cba23834e072e88e05385cba23854a232e78a21287cb9e2874a132e78a11286cb9e2864f2b3ce8f292ddcfaa2dd4e2f3ea8e2d005cff60054e4f3fd8e4d389d01a3894f434068f413aad01a3aa4faf4068fd52bfd0062bf4f9740190013c2d0063c24f834098f813d8d0263d84f074098f053e1d03a3e14f1f40e8f1d3cbcf2e3fb4f933cb8fcd3d3cf2e))) (q (q (ReplayFast.packedGroup 6 0x25b82f5941ce0a37887ca18d8dd340f8f221de40ef2a98bc503ac0ea00080ed371cdc62b98dd1940cd9e2e587e27f061cb0c2a1c98e0d8be93da38285764ff1ce82fd93ec2ae04082f593dc28a2b464f321d957993bcd9e20a9fc193aca664e18a4a294938e0718d367f664e70b0887a7e34b0748b83864dc47cf18587ce22e4a8b2a28bc62c18b0e28e8b820d964e3201881253b64df93783860e39249937d3920e79225907c1b603d82495edc3be5ed603b158a039847c4568476317367a3153c5c6363c5641b207a41d605d8169065c171489c158eec4768ee64db0ad836582bcdda82b58171639815073c9ae07343d30ea83d1241c06a24164d70aaa0e18c3cb462b34e0b37888123678e09290ca4228f89328c34a1329689222844a2f2e2815a28b5023367902264164b323b8c0e2fba4b179bde7269189d279b62b30c4a2b1701c312701612f84b84c1934c8ee23d8aa227e64cf3578259380cb96380a4cb1f18349931e07264164c32d18ac992fc8ee92ecc0e2fb8b4692c64b723b8c0e2fb8b4e92ccd962b264af37b8b8992ae38a929cf9e925e07252058a362890960de90e1628c3820e290593f3d8a29258fce6ed846a63347a31e88b89928cc3e74c854a7404c3f146853276a457f30f857d62fcb4e62f649f6849a4e14999f5926caae04a649762898fa6fd844672664930e090e937dc38a41e4b7306b89ae28e4777102886e1b947731dd8b721dc4b6337d8b6238063930558cda8e4560f2138842583648f29a972934cc38a48f4d2b34c8d2a305648b89ea4870e2838249464830e292e907ec01a00781f991fc3824eb5e270279e253edc3ae3ed579302b81295e3d78e5e4647b0df838e4f564775fe855660664731aa888991bc6aa91acc7610a646711b85463c664632ea8e1d917cc4212b807a0fa642f128a42d916c82a20494f988ace523ac57c3148a3a55e7cb7e2dea2295e3d78e5e7846a5f0578f11b978d915cc7e10c4ef33bc8629600c86223357935ee979211e9801914c0ae02985fd87ac4ee87a644f4a0880e4c664139049521910c8425ae43df30a83dd90bcc7602b8431902ccbe13858172ec97be605885220f94f1605cbb2548883a5be578f121978d5f5cc7e10a57bf90297bd5a6c8525be418f5a6818e4b657d332e8cf55efcbb25ef968e20a94c95efcbb2203881253657b731da42d5e5d8165ed97965fe844211c97d15edd81610e97ba5ef844e11f97b6910978d5e5c43a10f846611a97d691097955f4c43a60597d29109791912c0ae10b644702b8425910c0ae90fcc7610b57db90fa4425ed846e5f66443115843e5f0643f5ee980211297d190ec20202580e190dc82a207881253764338a4816d90bc42e00e8c1590ace6a05b642721095d1908c812527641f213883653c641b2ec967e53388425a96417026a3e9904c8325be640f31f842d1a2c68a0ff640b2ec8826208880a54264070268405900c94e32663df176a3dd8ffccc213863fb3188c998fdc09e173a3e98fcc82a5705e230029e218fbc2da03863eb31a84018f9c14e8e663e3330a3958f7cbae3368c7e34e63db05590098f5e0b238363d3326a3cf3e48ecd8f2d22a525936e0e5925548ae3ca0e0838a48a63cb4ec837a4a763c7053859a8e5e39618763c356e948a0e093a98efcc7e3885ddb08ba3a575ec0ba07e581775e98165fe846e5ef5d7b75e980211d97b975ec46612097c1171dd7a7769d161719e117c8dc227a7846e76b5d7b75e9f221679d4975ec59616c9d798eec46e11e98e98edc15617585098ecc06a23fa05205c63af0169f758eac0c602e8a3980ecc2e8e8a03a33d63a7052a3998e8c0667dd639f25ba0758e6ccc216786268e5cf02138611f027a11d8e4c5e6142638f18988aa05d611f3199e271698626788e0ba100587b2f49879705c14a16484e1701c86a8ac5b8b3448e0d6dac9222968a156c6db1a6da9c1619a9e216d7c6761979be16c6db1a6d786767015b1b196865e6c65b776dd86761979c096dddc1e19a9e25073c1ce7f14b2f1459b4a6dd9b8a15d9b1a665806611ba11d098cb2e2968bb9054c262054804d8e2cb2e8e1cb922ee4ae3411904a3dd813e2848ae22ee63832d3810a0a382f58dfc28a0ce5beb6859bea1589dc530fc58a141497301f8c3e25c891d8ded2360e293798ddc56e8d163731c886fe1c993a58d3e34e51d86fa5b8634f1bf872650358bf0a28acd629c83278e58a3629846e115848662858a7629847a11298bd629e34e629636f700855a68b636b6ff855a68a636701d81358d8d13e18d9145897e25e8b6e2da0e58382499635f7659db2197865a7869b568a09c01717d9ca71785566ff635b70099ce1559c618d5cf5e3368f7a2e263537539dde1489a8103fc11603f804d8d3c4626ea5f9f5c586365b84f170c29f9e20c8f158d2e34a66b851a683634b14b85226f85bc367c9cfe1519bc18d1cc4e0f84f173c58f221dc4f3b31f8f398d0e2927dd633f2d18bc989ce24a) (ReplayFast.packedGroup 6 0x2e3897e84f90be42e90228c58dca20088520a482821fa8d0e40393e64f1813e8cea1ea294a2da0719425331c6ee2cc8b8e09d89ba1f187fa2329c2e40b902a04f8f0a3e5a33a29286823718c8a35c8d763318d0a3119e1a9199ab54eac1ae86647bb0e087ba8ea8dda3678b322e3897e8b688ce2009e6e40d87222928a664eaa10262b63ab2cc90f243ba48696882922a3a30a06e82511eecb322e387c61fe9c2e407902e82c813e8ce8a4a29487ba8598842214a2da50993e68b4c1c60945c2f5209eb64f147bb2e387ba09d87224f7a5924ecc3ce40a8f0a1a047bb2cc93de92193ba7ada5a240b8a8e04f825a8ce812229998ad1ddc3521dd940e51e897e50a87f20c7885695393b20a4a4e24f5a04233c87ea0f39c2a70b8c461ee497f2e5a5591ddc97e0d444fb1dd840a2b286d612e864231684fa34a85f989dc4ea9585eb733c87ea2d8497f88d897d3cacbe238f49bf3158e3d25fcb968b48b96696a27609d8f2a25f98021cc86ee2188b960a68b4209d89be7ad88428c591a64688d0e0a482828c281b687a5eb72d0971a57b94821f6902e40a80123c28f960b7a55e1a05a5b5afa55a5b9497f25fa27a26fc6ee2e5829a2d0827679b96e65c6873252087da26f95ee40b902a23186aa0048f0a73482de111868126fcb962e9830a377948288487da4078af26969ebe3e18ac626f9eb589ee27a21088525a2627b5c6883a5ac497f233888e23388022d0872625f87da5c69e6f367a13d25fc7262378b962d09e764088ac6487921a79b82928c28ac23578d568ea892e25f4f2b3ca87da966627709d87c61fe8f2b2e5829a2d08ba61c990225c68f2a0c2a21237794822bc901e40b8f86004899a0b7978689e80ce89d6553815a55196edd3e74685426f7631b83694290d4c3528c6939296da2a654065b71c9a5b32d08b961f69022555631b0d4a31a51e8b96956a2a650a631b0d48b422e98b968c683560d287c61fc8726408971a0c28dde520a2124078af23e1899626697862a38f2a96bcd360718a3d3cac30a5ac883a3ca63ab1c98b962d08ba65c6976a487921a0c28dde520a212407902a2bc8f863e589962668dc65e18c8a3238a8e8c295ee8ea80f61cc84c1966c7ea588658f2eb892a652631b2e5a2a68b4e25e956a279894e31a2b44f2b3778b965988f2a5ac6177104804d53dc1de01343530d48da285d94f61bf8b322e383568b4937153dc3568a994f585dc3520e083563688b322e3a1b23fea0b282786fe8b493dd848ca6629b924153dcb8e7e68ffa3ffa0b281c8e0282da175380d50a96194c10d4cb322e3835238094f64e18a662ee8f9e81c83568a99372961937d53dce020d48b322e3a2a653d8a662ee8f9e81c8356520a17654254f753d95321f687264084e030d483822cc8b8e8a998ae2998bba3e7a072380948233c83564f158af2e3941e95694594adcc561ee490f4ad84c50d5c7fa0d243530d483564de90aa2cc8b8e8838b4a81598ae2438d969638aae8a9a122894937d963cb8e489a58e29b937e932e4a62ee6253520a2524e343570d483568838b4a81598ae23b890e966a2a62ab8b322e38d968488726932a5ab2e3950a553a5a78949481966e05662b890e9638b322e387269608d9e965e2128b664cb93290210d5c7268a994de2cc8b8e8848d9e53b4353965a59a0e0a20e2d2a05662ba2a623b890e2ab8b322e38b9a365a1229688d9e376a55a509899a2948bba40d8f9a0d583523da8f862bb8a15968cb8e9649472894d02e294a251848cdae304a121967c7ea70b659b8a983824fe8b8e520901e82ca57e50565972e3a57681598ae243a58e8b6a486956e55a52065935209431963c7f20c788561ee617785d94a93cae5861f784ce3ca658b20f9035961cdde95e4c1733f8c154add2b604b65830e5928195dc38a95d4f2b3ca877d95fc84282261eb181a1ea180657b1f7a28d85dccf285d65770e0923595cccf205a89e195bc1c27f761b3368a1b195ac0ae04c612324aa1222dc9005959cc5636565631ec869e17e655f11e8dc5956d01e210a0b28594f632e594812dae0723d88b9633c8b69955c28a0d247bb86d8d9619087b9954e0762b644ff2d3a4f513ec3c213f84fa108654f1cca0f91ddcb0a2c38775952c28a947903a0bd64e30c787f60d056c3206880e5b0643790da4e254265471f88df9950c01a00781e594fc2820a4804d370cdc294ec6da37c65373688d9e5b465330c6834194bc50e2f9a07d94ac8f22c9652750694f20de9305373d522512837a4cc427f2d3827e37365239489e063569e0d948cd623579dfd947d8be2d3a15e93d5deb7a29eaa2749a55742dd0a15585227555d0b77a853e74261272c2a12589dca8e89d651b6519f1a11e9c39945c31a26b8165944d99a662854a6645e6b0f183be1b85db776d88ae22d9dcd76dddb222c9e79228de6a22b88a222d9db579ae51276788b279a6513229889a76664e3203a4e1943cb5a0bd82fa0498745942cb5a62f828a)) (q (ReplayFast.packedGroup 6 0x2da8f6e40fa09e4ff8dc250f944a2799435370ca6a266a1cd279ca6a1cb8b6a3d58ffe33c816a3768d9e2ce8b961fa9022370939e27986ee32293ae23ea34e102a30e8a284b9851cdce48f93ea5128dce50d8a6a3678dda214a14650fa5ab2a198dd968cdce961c97e51265631a88b25949cb462b443f323c83f193be0722d84dcf0df8dcd7fdcce62d84dcf7fd8dce8c853cf2e59021373c7267fd87f61cba1122d0834e3738b9633c8dda36793cd933ce5e3925ff70df9ff58d3ca8634d8d698c5c51a70c5ff72e5834e844a5269568dcd5e7cdda37796f9258dff63f9486f368870637246cb2e5a5851b1cfb60268c85032c0ca01341bb06e86c65038126510881a94094791b1e53a06ea34e0df8b4204996ca3688dca3ffa0727ada4e21cb41bb04981ba5108b961f8a4ee51e41bb0df812693381ba94e460721b860506ecb4204981ba79b975506ec1262008b962d08e1e5d58d9e376a31640888524f38d0e1f187ea5a78ce61cb84ea5e787b217ea5623598d6e1b2840a10786c67ac8c3a2588cb1032d00610480f606e8932032659b402a1960c68b89965e5965bc882a5c6659720388425d565931f887da5bc65832c3a4b1957dc6e6e9866a799653b049a53a1f8a55d632cbe26326577401a175957e53a2e5a4ee0df947994ed6f225f9755933c71a1c9944186ee1ba52042579338581049c256919812593acbfe3038db694a64af3038c0623da4ad932c8f626ba08d919ce1a7e863ab0ac86e58dcc6e61b58dae19462cf047a2cd83ee20e93e9561049c25626ea3720958b4e0a2a3aa0495a5b5f397b219a9811049cb9626e825604998be2d3a4f6314828a8a9a51e81da54a9558d9601f82b22fe82f283e9a5a32c88be94683518dcc28a2d3a3728eae20e93e98be2d3a4f6314828a92d95633658c1255863730a298be947a55601f88ca0bc41270a298be1cf82f2049807e947633b0208e3d8c6c5de7ed628b020869589dcbe62fa8ded892c266194490f243810613162271519a6955acb4255aa19987ac42610a80c232061cb25b903a247619b2d0829a0b76197058851185dc92e652615b3d78b8984eccce14344b703d841212d61030ee83c215e60fb83e884220c96e583ed71a21396bd825cb0a2c386e1106c41a1ba5c2f2898b896ddc7261bf94156dbc7fa38688dd6d8cb0a2c386dd6c7cb0e2c286e279aa175360cd8237b589b2f99899502c7fa8c854033608dee2f9a1b54fec0a604a53d33688d9e56c53b31b586e60ae865137ce2260d249e72e589e68178df14addb766db9b1e1969b6148acdde3769719447cb022e250df361a5652b6cc463128ad918ec34e18e42570d38256435ce1a8cf47772e9a1c90d4e0da56e42570d4863a0958775403c99a2948d122b88e11331c0a606aa53d095c25688d8cc5380e0727ad4cc72cc8b8e331937e36886fe8844cc73688b8e38082763314cef3338505331cb327e6900e04f80128cea196292a159095c25688d8b322e3937e4e68cc64898a6e9324cc73678b322e39482407902e82c813e87ca33a93a9375095e2360958cc63678b322e38ced331cdda3678b322e3872679ba2123fd8dca4f388021f187ea4038ce6233829252a813e1cc858a8ce8c7a38f89c62738c566a242570958cc5380cb321c9a59533bd4de33ac7268844cc72e38b321c9a2125424257095a5811eec39649842572be8b322e382761ee9122447950a1c9948296a902e2a380120a4a30a0b781ba03382551eec2761fe87262be8b322e38e0296a902e2a3801284e82591ddd3921dd870e36886862d08b968849f9a5408ffa3ff87f20c7a0b281c95568599eb6212880252e87be5344777539877609d88561fca54e23394961bb8cc693894b91ddd39296d950118ec7761ee86392f7ca528ce47bb1ee83822cc8bde32ac84e1bf9e6d2f7cda21bf8dca3ffa0729389eb64f747bb1eea0da8b647bb0e08b322e382a236887ba213a09e376903e412903681c8e9e2929c2e09487fa061835a0c183411eec382836943118ec63a1dd4697313a07d18ec2a236886862e587ba43590de8c6947a213a09e376903e410a0723e5a0d28d3a13e37186921a58df22ce863a3198cee33a8bde3ef8c9a10e83f6115874e4fb885a76747bb1ee9f9a3fe8ffe82ca0728279eb693896611eecda21c38b421ee884e84f47bb83697191ddc3521dd87ba0e08caa95d47bf13a87bd32accaa5058dda89287f22cc8b8e48a88ce2009e6e40da3722928a662949402502a28a32b812224a8abe263522b1bba1321faa4e24f04cab4fe897e50547bb0d487760e0922a1ee44fb13e8caa329a09513ec40a13e92b612e522b09d93b248aa0f94f3e53a372522b36786ee1cc88561fc8b3279b8dca84ca316214900e1fa8d0e04fa33a2928a6629b8a524f3922a89d92314f3e4e24ef93ce4f481c67f6522b0e2922a48b98af1c88cc54ecc27683e86ee1cc93ba331a4e24f74cc71fa93b27ad47bb0e087ba1bb8732331a3aa3678b32) (ReplayFast.packedGroup 6 0xe0943906bc1ae24581ae8b384fa25f81ae5d7a4fa2a584fa25f81ae1cd873e5b695de1c28ffa82ca09e5de4a9703b84fa06b897e5ce91c2471a1a913ec4fa24581ad290c85623344fb06ba2ce13e81ae93e8b921cf87361bb98be13fa51e81d8c52632801a0428cb210c825a3f38a4a4f48dc913ec1ae13e891762f84fe92da1aa245a33118ec72229044fb06b84fa06b80ee2e48b3262f84fe2d3a0fa857a38293e810a0ac86ee0968a4a2ee8dca3e78da281c94825ae43cf3338f7906bc0ee0f3831e06b863a88c944118ec3ce0c7a2320f3831e03b81ae25f973a0d087c61c9833a47191c22a88276096825203380a6866a53e3a089a681c9ff686841af0f3a2360e083ce03ba4f60c7863a50e83421f18aa284a828243190c22e4825a0948a96029943694f89a606ba5d2323943d18ec27643190c22e48b320c7a12a0a0a4e21cb9eb640b902a04f8f962eea1b22928a6629493fe50d943e24a8b7203298ae4eb43cf2bd8ada18e945e2a88af62b6942a18e945e43690e20f3825a09480a639f83420ce87fa4f580a643690e2331a53e4fb9612055883a1338ac675f88c27524e7f2e0a1523284adb0f38af618e8e7e42d8ad92a5ca96242a2f603e961201350b70a082922e48aa2934825a09480a642d9482956902e04f920a42e54272e0a1a1482c90a58490ee94f50bb43b8aa20968252029a3669349912516826251c50b79348aa22e490ba013a30a58489a606b87c6242a1a2509941e3398c8f84682612b6c33a0c5831a2e0a4d23ae8aa28688c8e0968ada00d83c60098c1242e8136365a0da2b49b1e42d518b2e08341323cc8e404c25a029825139fcb92508a55a5194af70e0863a94d8af64624e4331e8a012d7cce6927853e1559d012bdc2761c98aa2934825a09480ce06180a6866956a39f8e823908af63678f6a81c90123718c8a5c687da5208b622d78ce68688d6a26989a2343a53e2889209462c63a0f3838294d833a0c5831a2e0a4d23ae8aa2868825a09489fa2b680a658b891a800813630491a2365a0da2b4918a6c7c7326c765371c98b425c1977a704c84279b562f09180a6323cb82328891a27e43cf18e80ee0f3944250e80ee43190c2323872258b4c8f03b941a2e4948240a8f964078dde1f690c64308ff63718af21dd899694e9436323962f94d93ad0f3c0ee18e838296487265ce91c6470a5361d495ca95d829258b8ed634187fe1cb83ce704562f95d8aa22818ac658b65772a8a57594eca9624289f918ec63a03ba53a961941994ec38294e65d3339a1a1973c25209681aa029804d1c2cb3a1c265cb2a88259971ca9e63765bf8168cf593bcbee01362df2089669244caa2244613f2a8825129fc9a229f89fd846e4ee3e749130cea302096408f244903a8c9808d801ca4e8014f5b0c7a0a5290cc8e37140ef84680ee1c68a420e1838e96f8f5a84f90422ce8f963718c8a8b7934a4cfa5c324298bd8b7cb3a92da5c28b791de86a62df242811e8b765c383e975d96fc38e0e1a11a03b8a425de9366486921e86a611b96f87e203b834e0e3837e937947a3d6a13e40f8b3a81c94522d8890a2a5a11996fc0ee290838e0df945d03bc0ee96dca9a63740ef8448a4296d8b5603b83864d493362cea13d96dc3860df924584fc71a84f61ab8df8b4e0a298be0c68316246804e44aa1a9968caa228165770ce834a2e0a135952cdc61b68b6194dcaa2096810e03d8ca20d0833a94f89a684d624f883a57694f61371ff956334189fd3d5cb92372cb328934ba713a85812b7caea3d54a430e38a4106eca5284d412706e897e2d5828a26e98be2f18ad2314a1ca0bd82b20bc86ee2908126558a37e0d283060c787c62e98a8694d8b965e78dfa407902a3e58dca2b78b3a3e1899a5c955632d5828a26e98be2f18ad2314a1ca23ba20e2d582f60ab956193ed8be947828a01f82f1290ca4295281ba25f8b562f18ab28df831e93e83868369319952c1ba25f8b562f18aa626e82b29526443213a44193ec3864c0613f367882a84f5adb68b99020809ad993dc31e0ce62472d6828a883a4fa62f88ee891634f1c895c98a3c7f60d26247328a37d1f9cb961f9a28d873cb961f4497f06ea1ce25fa24683ed8be2d3828a93da4b6314a0f9891ca425da61cf06e8b3a25f871a873a34e8918dca3ffa07213e971a2e5a0bd8d3c93e0ac89ba5d561cf24f812638781ba0d389ba1d5880e62f8b4e0a2a4f65d5a0763148d960ac8d8685fc882851de3a6e0866a70e57572d3a54925fc12606e975625f96f213ec31e8df41bb04984fa06e539f3b08e61408c40a12f4b6b33889b513ec4fa0e18b693d6c82a8594f573e5a17d2dac4fa373a1124948a4320aa50113ee15613e49e72958a1513ecdce844a14648fa5a250689e61fd944a367943629a8b3a0c790c2431833e0a48282290943e3708f723dd8f963d69046372939e859a09e1bb93ae20084fa4ff4a430a082922a18d3629081de074a53d279cdce512943629a872e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c954c744a96a5206d26a0499321205c81a20594de20294c5205c80620594c9621e05205f5607084820661a5603252a3b1206c80e2064967274a3b124ec53e6ef40b325980b224e55ff621822265e54a359f94ce20c966d0d7c35e70b52ab58092aa58193bd4aacb5687095fe2f18bca2ac8e1a4aa94a21cb4c73016a40631c9f75258c31e1e68961623e1ea1ad988d381cc2e158a3a1346c5aa3464a1b34481922868e05872ce1a2f061bb386a2213a6caee95f497725d8691374c636374a0b53a5e0b62bbd03e2e4a4952b8cd122668ae26e24a233a58e9a3e08f762bb8a21862c81e79b5fbb031842d789cda26055b1b37786361f6a1b957ccb562f145f717d8d7121cc87280d55e70b09f8d42dd03a42d55e30b08369576c50a216850d566c5d631d8e2144ecb0e1ad9139139c14a32f84e5454cd06281513b45484320308b250cac32a2224f4b31a843e7894ecf923932937cc56e9174bcf0b88349260c05e88a80e50fccece3b88153100800a13841032d683f2013810226040fb09682520d0834a04480fa0544aab1fea0c52a7ce1a2f34a8b21aa2ad193ca8a4a8864e4ed83925738df243595e92a2cdf257a864e4ed8f4a5738aaa576837e5268a8a5798a9e5788a4e26689222ac8bc657c8b0e3769fde7e3818606f8802285913a5664a9f37c95ea19393b63d295ce0df949a2aa9fe60c48a9e0cea366096513b8459b893d2cdf255995e937ccb9219393b60e592a20e0949a0e695ce701959a83c95ae44e913637c87c61fe87f23c695be377863620b84ce1dc8f1e407a57a7f195e137cc64e4ed838252683964a89fe644e91368c24c532e4a4a5246e49640f464f193a5c244d913a86a98be246828a2d38c520bea18a0bc4c5344d913a193a1aa4a8a6060a28b4e1d1995e526838a37c95e9193c4fe62f8c520a28b4e3d295ea7e8a60a637a1ca0bd82b20aa864e56b949a7eea4de23188ca8aa95bd3d2d13a44d8f4a0aca60698092a13d2c4fe0a28b4e44d95ae3d28746937995e56f949a18d88320e292a2891a382193834a23288be78e4f4b62f8c7a57884fe314828a2d382fa0bca4fa0a9811e8728f4a4a88a6e6c6660b13f98be314828a2d382f287298dd981e5fe526a2c60e195cd980cb4e891a1aa8e065ff0a2a0e9937c28a8a94b072c183920df92596dcdb7219d866a78a5b736dc865a6d94d33111846a729467b1cb83920e692c5199e4de4e08d32510466397f86626c88666703466319e86626d965ff70c9b7e19a9e3597ed93e2529ed997dc01e97d655b216a55997dc1568b765f3469918e485a0da445622b88a83d197bcda23d5578f87a842a31d978d97ac15614465e73b5858681064ef0eea4ee38f65e37779cd6115845210f9f1a6519c3a977c07a0fb65db05585018c6cd8619255630c282a220c8359268c9a229e95617f1e2362ec83127f9a0c6701833a94f87fa06989a67f1a5762e24203025805608080e566dd9b6162a31a15e59b70208ed638f85862f981561778511156c55a66d468b1138689975ccde14360a32ec831282842870a183498b1c7364a1595f80da2c622f995d079ca3628f893207965d311ba3a1889c09e16984016fac0ae1248135157dbe670684566eb436f0c4836d156c55e1568542889455b1579a261569be9157c55e158854a68559b797499b666a85666fa59b715499b5974dbfa670854e70a61d3320a1d1964c03a00d803200681de8c18ab5961c8921c69f8995dccde141655b1fb88cd94edba67ac867671b62330c4a2312a2c1c22a264db30d8cb1384ce128458a2190dcc3a6328cb18c4c022007878e15a850e30086518a7c94a23f560b15b869510dc64619280322fe8435581e1124aa95fb8cf8e1a0e4872d528d60a0e493be224a29e52882aa57ea50258155fb200881255e95f98a7c72e03b9605338cce214258172cca29d55cd57282b57135c48842203974d5c4d6ee20a971139fce7e90d563b36b96395efd7be60543230c8a4d9865cce2865630b864a3090adc2b68c449df29389dd806c832806653735c89f635963f33418a018cccd623558a058bdcd062a489fd8b7c5863b5857966dc55666d61a33108f3d866cdda37f6153584a53d846e30609360fb1c986fe4ff60577a2894a7a860032c386e95aec83a5ae5ff7214a1657f5cb9252049e333c89e17ecc5367465b1f2e48dfd644dbde718853e67359072e4990562bc9a228f56c36568dfd185c6161868f19107c41e17e54f72468acd074c1d253d4a977f58b8924ac92a2a556a78c1824955ad56a40f56932e0833958bdfb20d6500f2e3900d577c28a0bc54af2c294ad55acf221df53d329996914ebc7261c893ad482c9620578509181c40a181481b206a2dd436c62682e83f942ec80e8fc50b72b3a15e2b44fd704995dd3a0cc7a162428f020a041023cb5a0a3808d39fc82a5b04c8f049944d2dcc4529054af794fa0552b6c08226f4a970718d363f5497f3128c462b241af84481ad1c2c83a5a944fb) (ReplayFast.packedGroup 6 0x2d291b6098a4f245c49e7449a4e921dc8ee62f89e621da2b23d449e70e7a4b22d28b0e23b98be279a0a23758bde2cc8bee3678b9240391768529035403c262403908293491d9440e4b62f7a4be4548bed428d0a2440515344590aa2e48b324548bba3e88f964488d9e452519f3ffa07282f51930df90bd460c39a42f517f216a0f5428c39a42a4bdf92da4be48590ea00a91aa0e0839a44691ce04bc85e9609f8d00ac12e00a8bee2f7921645f911a92d90ea428a0f24648dde9349c0647f918220b8ae2488517f04b8bde485a4b692450a30e590a12f7c02a919812e43a802a04b8e1a481a00e2f750973678b32378a58904be4be04ba4b6425917e285c12647e412f2cc8bb692d90962fb8382628812e285517f93498a1425e4b642551532988a52418a4d244350c70e59115425d20642a8b4200a8bee42590620e5a4be4455097934910e2e595669699115416c4aa8ce4f530e6839e4164f3346790e100ad6ae00a4c537189aae14b9d7500ae4be00a4bdf428837a4464a1793490cd00ad0c62fb802a47a91e22cc91f2382904a04f8bde476a4d20e79081279c39a43c412f3148bdd00acbee04b8029255dd3e77385267c0412f2968b9292a402b00a91fa934812d1f3caa2454412f47e92164319096255812e59e8f3104bd096485804600e87ce45f81ee202812e1c1918e0ac83867f791151f3d1ba485921e20489e6463870604bc7ce04b49e721ea035255c392438412f5a0915d00ad2162fb892243188ee26e8a4e28590962ad895600a894a04b8216778412f4258bee26692165ac89e500acbee26e8ab6293802a00ea4b604b800d255ca4e2ce89225ad89563d4967b82c96795add09623b80d662f90e1285ca4e266921624881ae445a5827f7818628596b33dd904659ece0a48751bb0e1911541ed67a41e50c748191ba41e91ce440838a43191c546ed1ce48191b95abcb4a92c56878c3a28293051bb06b910137ecdfa81ca0e5431cbb604991ba0de8a9a57c90c55a0c8ee23da3f159ec39643156777e3a64a7f7520f0cd8b89481c756480cc0630391bf37ba0a1467c39242550d30a7a1be82d4bef23ba4ba92d90d22fb91be0e69201444cb4e2b34bef92f92022fb88ee62fa4b24348b0e0e0a0e24444bef4678c0e2fb8d9648188ee93092021f6920e1c9a4b6434520f481a132483567312ba5dd59acb7a2c94d23333a3b5347cd1e2f68d21305cd0230555f715a878e94b53e308d86314b5c4a626f516b32f9c15458d8ee3a5c21a622486768499b214699f50add0d60ad885e21a88664b5968a0e58a124f94867284886621a916a45893e23a593f5458c2b621a91620ad886621a88020e5a0ce4b4516b219886a59e96b25aba2164fb51630e592e50adc86a0ad95665ab886a0ad95665ac9162219967a20091672d0870e79b516321a8a124fd885e4f988664f888021f6891b378a0b6374903e2d9a4950adca12217886a20082b62e491624f993f62469635458c86a21782b6458968e1be96b5458c2b62009636412813e36a8dda2cd8b9240d8a4a21a885e833916e45a9fc68b996822f796850adca12219886a4f88b36217966a45991622e483127f9a30a84a9fc61fe967257d82b665686c90add1664588bba2f78a4a0ad96755adde265ad62ef0eb8c6a3b1517b8bb8e3d45dd17629691790ade56e07082b5996c07a04d665720da0cf36aa0cd994d0463dda005110c44276960cf82d9042834829e18da0cd941c81e941664f04992c9992c1be21f66470aaa4f187bc1e28505d430e1872d6bec37a4f65acb6b2859a16b9d416b2dafa1659ac9874e32689f5ae772d9ae616f9d2d38ace2a87452bb87b92be29992b90c0c3021f060ff0a8a0fd990c14670b663f2fe8db219486dd7fbc05e7fb663b0de94b998ddcb611b9c895f5c6aa5f5663321aa0ed83fc6360c287da83f56572fe8cb13f8c6363f856475918a5a59556475938a52591662f4f78382530662b0df93d98eac78219241e707981f152bd4ae8ea66272d38ac98f4c462319894a30aa3d23ed44070268c661188405988c96e947812d987c2e21d4661b01fa1d5985c9ca08a9335984d89a342660f8a2a551981c9ca4cd657b95e977a98194660e498de2ac9351981c0ee97f954195ec0ee55083120e6a37e51961db30c890287683d185ce1720ce632b022a32995ce16a2c964a70468249287c9222978a1d923df7e383616f344a16d349c99a95c4a130a28b4e65742630988d123e68f6a82c8d2628463cf297914d8e0c55664c500f209900d8abe00628585b620088b92b8cb8e2948ae18a7c31258f833988ae1aa891a51d385c83e3448de238562234628a0187ac3c60ef86d57fbcc228a75c2f088816d054cc6a33085c20545bbf100a3ce3255b1b02e85d6109597b3d78cce805850d560c65a7964f2732f814a05fa07a13849e37ad816a81789e13c4c8326c64adf7fb95811decdde1f8871a18d8da21de8b66951a2124078aea3c4477b368877a83f8ade)) (q (ReplayFast.packedGroup 6 0x1559cfd66add16681999b1559d71606c5266aa580b602852214f9b4d602d9921499999476dc9a8c4a07d2d7cb5e47657fb8748ac95fdc51a1519a0914bdc02746852e68b493b6ef97f615889395fdd9aa14c99ed5eee4a25ee57c767285226f657bb6f1852670757a35ee97c65e856c36dc96c26c857c75f1854a602865a60657c75fe865a5fd57bb91d9b425f185565ee5b43196856260258a7530961e18d98a56c4db126d09b4619a9d816d0c6761969b416c4dbe66d79b1166ed9ba6865d336739c021489bdd11dc4766f95d071559c1d726cbe62faa04a1435b33133883e6cc5c978d79d361489a55718c49681b5c4701ea04169ec64a1918c0200f850d30fcc3e74058b714899a1619d8b6152855661958b762d854661f59bb69e854a66e55b38d6854a1519aad524c0d652455a3320a449286c99a2864e432e08e41567c0828928bea38f558b1bf9e1d098e2d60b08372098a63e38855875689586562883656755a3568883e20b95b1568d5a221295c1042c10a0bc5c1b706847211f9bf5706dda611a9c19703c19285b5bfb3418aa2161a19627f5bf38429beb0c4a12903fc73e03f82f16f5c2aa0bd42b70ada0116efd1d66fe9d1214b9a2547cc65a71b466719991f26ef83960de95196efc6660e491f15aec786464cf7a856481720591925ae882e21194f15aed6ba5385bb776b9d921969bfd6eccd8645c5baf9309fe294951f319991f20e6837e49e51f34ca838249a45e717980a628a824647c5bab30a806a23f51f305581ed392d1f2392447b309847a7dd45c3052844614b85c11b1c0561b159f71258d25670cc4e15d8f3d3c0c526085859a1e48f0218959b37b09e361d99d3d5b0dc261979c0d1bed6c22ee467f1be867d669c40a1ba598f0278c661699bbd656cb4e8944fa73e99635633c5de97658c3175a5d9622c226060557316a95715f5c20a5dfc5b618948ab22a86255adcc2a5ab56b339a822e06056af32e89d233d567b115921d17bc48e17b468b168868958ecc1e33d55f7124a44955fcbda705557331a83fd3cbccc24f28c623b88f2e345556f90a8edd528c59e8f853cb167a3fd4ebc59e33084e23b78e6a80c52d73d38e6e060529b13d8b713eecb7216a84523ee43ef12a83ed488c49a5e4521f319a225481cc261128c66326520303991ff002816d2dcc5aa2dc51fb163862529dc09608580e51edc8fe1ed8a7547cce5e05c419f283a3f63b28e7a06751eb25189ca4a68cae4cd51e31479a6914ec5161498f3e663453714d91e267b853a68551e3159853e74145376899d1214d9dc52d7cb5e927852274c51db2d79da9475d1d615185561489bd5475d1ce670851a68051cf149854a66951bb81d8ada2b251ab46a974146dcfbe3f084f6397a0de000817d271c9c66a39f2e2739f3546bc94698549c72719f4e2729aad271c9c62749a9946ae57a5df51a72ce9e6d1e9c7a21ac45c333085c2905a08613847a31e987a1466c05608a80e5136cdae13651971af85ea10d486721991966f985226f15197151852e7404903252890144ecb2244e519320594a1463c05690e486f2e5886d01cc07287651871bf9e25460c5469744793149879145de31257d45ef17b97d545cc69a8ea516f01e9be9454c49e91b479f35f879d452c07a4b543cf15c83cd2dac1622da4ce30588ce1440c612182872d108e1ea10850e3336a599243c01a24350732d09149403c71a4eb4df72e0a37d379c82a9104a1f8458a1d36dcde658e4d2717ca3bd2ffcc2e7dd4793166814e902426f1e4826e7de455f1578bfe6fc84567114bff112843e77c455f7389c9611b9bb111ddc1e15599b1116c45a11d956e120847e633447711698c2722848672d445b11684761148456645447711698ea1189da5116c44e117845a63e444311d8442157844e1179bf511dcbfe98d846611d9c992ffdbae6ea84826ed444310f844a1104bef2ec8b892f7ccce80840470f0801e011815626449e7848924a29a945121dcc2e8eb486f2958d251c1c02a98c46b3179a3d9098c2c28dc412f188a0ba0ff402b04ba23600a412f098812e92f91c504bc12e03b8bdd098cbde04b81ae0e38df500ac12e00a82621ac836b23b8e1a0da91a51acc12e2f781ae00a919604b838641c426300a86b2098812e46991967e891911acc02a09891960e3812d098c02a09891a604b88ee0dac38262f90bd098d56604b802a7e890720de90bd04bd102480910204ba4be0988bde0da90e22d091c61ac918e21b957248746b344991010dad1022ec82aa0da86b22d589e51acd1020daa4d60aa82622ec8bde471921e449957e463a4ea20087062ca9e6d0dad102098802a4698bfe0aa8bb22d5a52a3038db62f183120aa8bb22d5a52a011803a0da836621e86b207b82464f24263440887692d8bde00a8bee5ab812e42f919a83c9186368839641c8262701916d098cb9209891ad375cda20a78f7d21dd10200a8876465a4b646048772f78bee21d91d63678b9292c8b0e) (ReplayFast.packedGroup 6 0x60e9f0215595ca7b993367b6a07670c858a11a88763ac8eaa39a8eea05b8626050814a1638fe674f533764f8556015822623e89d230a9336060a5fa39b9ef61ea8d4e5ab9f05572da727739f02155822627392ba4cd858a25195c9899c942899627b060a05a5f462672728c228ec560330789d25806217864a1d5876c9ce2729f029869ed9869c23a773610f27389d27b9a0ff25b9ed95b2df061799af5572e0767b643a78c883a5064c1924e143f75b2969e0fd95c91b6c6da95143271c583255ddd53a06b977582ac4f682a60878479cd1789caae09443a783183a560dcbe68ce58338859af55e0cc228fe5493382904e3cda10d3f5c5aa7344ef397e9ef5337ccde97a4c8f06f8251186e6564be43a70e98619064cc8e515418f0639386036936d063c0d2524418b064818e06281964c9419349a951606494cd3a7c37a4cb46cb5de81265e2461b8cf861a965a1a67b09f867e4921248588820aca601186d51a55595527899dce76da0fe546866649e861a1ce94950e9e33e3a783a68769dce60c983623588621b28ef23e0d77a20196d93bcc30a049978a5b88de282d8b9640f8f82265899a6f997811b2cfd689943a7554955654e95023a79dce16388922358802822903e81ca08607f83a63a886ca3bc6087773927a3f5c22e69c4e9f89e97ba7b0888e77388de1cd86aa1cc8e9e734a08657a464f3f5864d89ed7ba540953a55595528228f6340fa0723d86087115843e1149ef68219c31899d3620499349885c21a77361eb50e812651161df493812649161db5c181265c561d304993515aae6565b84e9f049977a5c1945e5aa8de2822830a0a6903e4128f223a7877e0d6859a77361bf333a1968058511869c12606b934a0e1973985be16e049a23d85bd34a0de945d856c1265d4614b49c83924e2612b0df83864f9924d849d43a0de9321848c812499570b2e5a199203e1225d0880e5c2612320a88425ba4fb38658fb1845c5de7b0610b81e93c983fc1ae546953a229a50137bccde37b60f7011a139839d6f606b94f1838d03a12f60cf1149bb9741c54674150170f9901681057975e59d397dfdf7e58d60bb2d39fd2874a6252c6c84a58d495b25699492b4cb4e2c68ad1290c7ee2904e133768dde5c74adf20f9b8918ecade18e4d133448e11828c192291608759c993d81bc56278359fb401a58d4b7dd9619a9c01184c02a07099f9183e1d616242ff0bf92de184860e4a76067354824d812cdde2dd94814f8c8129404d1b15593e120cc8328124c7331a8d19111c44631c4dd33788dd14edc8924ed605f30797d1473c5564734903308890111ec05a11e5bab2749ba92f7c5722f7518330991813f8c8323f849e32e589e1812cdde83f49631fd89610d7cbae0d74dd320d8dd180cc43a97849139348911373c2ca3734dd72d08dd5803cc4698453e703b922526acdb226a4b1b36199592a5c82620493e526acb1a36b89a90ccc3322698a95624c20a62456877f496856bfddde0829afd7eecaa2819514f8c98581291c99a45348f323c88f62915f4f0b184121b84a3700a8a8e28d514f293914d789c88239f9ec1787c5da34e5b8b344a6526e250177f49015778e2ee3ad5d9b52f954a6eb953d760c02a8c15d732e7a1a50bfc61a18495950abcc9e8af80e903cc2ae03c82fd74ecb263209fb9578c87a5785c8b39e819971edec22279e79707c57233b5c0b1479dcd0c9c6f250341db0c981da0135be72a3a5ad6f8da2e661821e6a6400f29a800d6f6c07a15e4a1f3858d120648a1d6f1df7a7c246fb2e48dde1f686f9291ca4600a4aef2bba089201c8420c28de26f1477b20187796f1c7da3745bc320095e56ebc86e81787e517ac5ea3884e2b1b386d238a426344982616b9c852065a16d46ee32646e89be9545acf2fca3366eb5ac3110845a01e8ed516fdae616f9ac671ea11e74045bf6b09ace16f9c896b0c5921669ac14edd00e1c587124ed5bbf0e690ed66bd00e7e2454396799ae150854669b59af8da9dc9560d9ae595854a56059af1969c5d47cd1f2799565766b9be21559c092facbea59556431cf964147cd1f27ac5b738d29bc16d7c8666ed865a5f1521f11585a63d1921d6d3c09a319a2c167ec8f667e451f1479d3e1539a09147c5221479a716d1db4673585967215b4716485a27535b4334a85f911cc4726488466640447311ca1dd691e5ba691a3167735a47899851e7004a3723c88f628d8029594d6526919a121549a4d691c5661539da9594dd9a691855679c564b35b8c6e35d5647591965a5948a6659259fb23c8a3a00a58db636a36e150854e67358db69c9c321519dcd34acd3600a8d295eed8da89e94d220f9555478c24e1ac8d6d14dc5365ee99fa14891e167ed7ba74e854e68057bb154855614999f928eca8e28e4c3f5ee8c3d6cbc07a1a558db89e9501625e18e2644c3f30f9be5475c2b27eb840a8dc86e6099a1250b3d1d60b382d263651d762582da6cb493b4758939629d8a658a5b23))) (q (q (ReplayFast.packedGroup 6 0x79e4df331f8cda28a8d39369d7d22dca05e30a9cd27bd9eda7c2849602289bd234ddce71e88d21cb4cb3869993d0e9d93e773834626e9c32016846a3699a726369bc60899eda06089f23988e6a4558ef64609ef60e985b334f9f050e9c2265f09d3e60e83a61899af616385b232c4da764f9dce70c846a016834626e9f021528bfe3ac8e6a6229a7111ec05a90c8479324e06a4f2496730a89652f6ddce74f9a468f94a7711b85923098c664818fbe3f084f63aa84020009f751aec05e3088a768afa3f9172c6ba2c9459f1648c663268f920fc43a7085977d0d1da72172893e0e99eda1678da625b807e25c9ee67bd83465829d3e0529dce08d8c92702a39a7c18dca1898eee3b98fc681a84e22f58bda3264dcb16685926bd9cd21248d25369c3a67b6859e0d1808a773960a1479a72172859e0e99eda0d1808a5829d3e052993e7738c9208983ba01588ee24f816e3988e4e03980927c28ac68184c9310e8ed50d1c3a67b69f0a2b18662361a00a0d14877015a6429338a75167c3a67b685ca167896e25c8d75167df020e99eda23b85ca24f9a7264f805616783ba0229dce089855621d9af63249ee625a9ef61218c1e6d39cd202ea06294f81561619fd1324d93e69c85ca0e99eda7c0859e773855621d9af60898c5a02283ba01588ee24f89ce0608e623938e3e7f4843a161919a055809294fa061260c5167f448770e99eda316808a69c8056172893e9908e62393820210e8e3d167d93e015893e70c8562773822611a88763ac8e6a39492010e9c5ca69c89823d3807a77391fa7c08696172898224f8f4e69c9dce47e9f0237c897a7bd8c2229288e20e9988674f83b205292d62e38d467c1859e3308c624f28f2e3b68fc680aa3fa3248da61208dc9621cc4e333856e3424df37739a727b9823637c8516702a45e7bd8d72899a3920519af537cc9ca08d806a57d81822f58c223969ef681a8df23f59d3d47ec93e8438c2a6ea855634b8eae57d92d60828fde7b9814a6bd91fa74f420f051820d3d3c98269c85ca24f9c3230c8f4e7c09dce63695f67b9897a7bd918211b8eb63e49e2157dc06a08d89ca8788181083c20e89952d701a988623f4f4f70c806a24fa10e6ea85623ab8f4e3f78e6e060817e052814674f9af647e82327b951fb25e85e67bda05e7c1498323e85ca24f9a7264f9dce089898234b9f024b59c0a87591fa26152d769c85ca24f9dce64f822634b9f02260806a4b595f67bd84863089fb6398a02605b9af6002814a0399d3e395856e8e48f928fe9f057edc4863f19e238fe96473519f0557dda721729dce24f993e26092d60898d2e3569f014b5c93e64f822634b9f0201a88fa7b9898627281823988e5a813a06a23f8bd63f59d3e47eccae8dd4fd70529c161389cd2163859a31d84963889af534bc06a15589d24b59ba9260da72773822601a9c32636846a0f489823ac800a90a4c6f0208349289c22a272a3b1172da7277391fa1729eda81d807e25c9c32636a51e7bd80664608eb239aa02634b9af67b9824686045cb47e9dce69c8c6e289807a17286971458695172c07a57d9ee63568d467bd9f065918e5a39aa06a3bd822e1729af60298fd65abc24604c4fd710e84923f58625172cc4e17285b674f862615b843a0fa5647318807a01aa0266bd80a6091813210e849273485aa08b816e788862557dc06a8768d2e3988e5a813a06a57d9ef6308894223f55f734f8df27c1933774f92bb05293c9289cc6e69c806a47e9dce0e98bb660e9c326368c363ac8eaa39a8eea8098d2e6bd9ee60918d5a3518ab67bd9f06289846e08b86265f0858e16c9d3e32cdfb61e89ec130ddc320f4918210e843e7bd9cd230d8c7632c4d2f08da1da0604c6f69c806a47e9dce7c085562748c6e7b992ba4cd9f0230a9dce155806a0e98bb62ad96466bd820a8098e6e1ea96ae7c18d4e34b8d367bd95f6821564701e80a68cb84ae04c52bb69c9f022749dce155806a16292ba4cdc1fe0608e6281389054aedf022749dce155822e4af4c6f69c9f022748c2a773855601a91fa0e98bb608da27a0609f0639891568139baa2509ef631b967269c9dce7c0855670c858a0f4964610e843e34da44a73451fb4ae9eda885993e77392ba7b6a07670c846a63688ee47e9a72015822660e9f0216288763ac8e6a809816e6bd81420529d3e0d283c202182828c18fe54aed2ba7b9993e7739a724cd9f02875cd5a3519ef65729f056f1da720159dce0899c32636846a30ca34206053377b98056089855630a89d20608e6239ba04e1ea9fee5ab9ef63539f054aed55e47eddce69c993e08983a660e93364ae9ee63568d467bd9f0612197c274f95ca7b6a0763129c326369fe2460a21a0d18eaa0c78eea47ea1bd572c48608997c274f8cce015894a308a3fa6d38fc23f29cd23aa8e52460820270c9af615ba3b54aeddce69c82265729eda81d8c4a87598da7f880224aea28e6f18661572c946981533769c993e0159dce08983a6) (ReplayFast.packedGroup 5 0x31f9af691285da74f89560e940937c087027bd8c1e773817e05c834626e9a7215588760249f061989cd21158c660fc9d3e1799af62ffc20a847466301e80ae1248aa204c40937c0834605c817e1c09a7221d9dce1559ef626e8cba318a05e3f48fde1ea84f681a8f8e39a8efa1989cd211585aa59e815231c9572345862218984026bd9d3e282881e07f8092055a11607b466301e834626e80ae124866204c9af607f814605e487705c9dce47ea0fd1e9c516810470305f967205c466302996ad16cdef616bda7208d80667e991810fcccbe164a20a0fc417f7c09dce05f9ee670c854a30b834626e9a721628236019818289e8e6239b9f0627f91561ea89a63818cf610f8cbe734a1f674f43a732fa01e1e4417f7c09dce70c854a0d189ba69c858a01983a673485ae7bd846e460a03a3ac8cba32f8e6a7c19d3e05f814287d43a70199dce1528c2e05c834626e843e2ff8ea63ac8eb681a8e6a1ea916a0e945af05c897a70c9dce15280ae90b84a23c6846679e869e08086610e9e0265f496ca74f42030b8a36505cddce0d189ba64f85ae1e985161c09ee608f9a721478cce05c9ef6121894e0809af68e4a3b67c19cd216a86c5080c0560518e4a080417364f9dce0e985ae1e985161c09ee61479c6273485b2114809a0d19a72015823e26e8b7216a8ebe3b284f63978e523b98172466862e050814625198f66bd9eda177a03e12a9c791c0d6460d19a7227d9eda57287011e9c5ae0e9993e773834626e87a67b9823e69c80560608e623968e6a3f18ec2393a06a3bd8d1a3489ef6121894e3278632466887603a872a0269af679e9cd2353c48e3494d2316b83460e99dce64f87a669c805626e9ee608f81823988ec2396a06a34f8d1b69c993e7739f062dc9cd24cd9f06773993e7b9823e15b8d226bd824e62b8a0e4b049eb100859274f47a70d189ba27d9eda69c805e0898182398a04e7fb87033569ef516bc3a664f9dce0d189ba7c09a72015855608981823988e5a39b8e6a3f18ec28138e4e81a87aa3bd87a674f85ae7b98a0661e87027bd8c1e121a4011c0da7215580560d189ba089818239b87aa3968e623f18ec28138e4e39a8ef681a87a674f85ae7b9987a02289ea734809a114a40634680e21c083ee79e49eb1258c791e9c55632f8fd658e9ef516bc9ba1558da67c1822660e8d4e7bd8c1e1219fee61e862618c9eda32589ea16b9cd288985a26bd87a67b045af1638df26bd918e16b872a7b085ee)) (q (ReplayFast.packedGroup 4 0x7b9834626e85ad087cbd670541a305f8d3e024417f024817205f85166cb98d905fc32e7b99dce7c1834626e817e74f9a7208d814a06893c905fc17e024817201e9609068c6623b7417f0cb9ee6773834626e9c3216c9c320cb9ee67739f0605f9af608781a23d29cd1068c32e7b99dce70c817e6bd821e7c1817231da42e128a44a0688bda18084661aa9e79068df067739af616d832e7b98a0e087834626e85d27b09a72051817a3968e6a39c8f8e3bd81a2347882a18a417f0cb9ee67739f060d189ba05f9cd210f85aa69c806608d88aa060417f7c18172773834626e817e74f9a7201983a50cbc1720cb809201e86960249646024832e313817201e834669c89f67b6806a27b9dce26e983a0e99d3e333856e0fa843a12484a673488d216a87a214398ce0509af6082a38d0e9c14a4eb432f02483466369c3269c89f67b6806a77389ba0e99ef60cb91810e9c0920d198da69c89f67b6806a05c9dce26e897a30d832f5ac8eb105fc4a2566409305c9dce0d189ba7c0817e0ee807a1c09ef630780927b99a72281855608d88ee21d9f060e99cd21158c6684783f26bd9d3e02986b20cb834121dcc1e817a27a3f78006198ce6a05e43a77c09dce1248d26) (ReplayFast.packedGroup 3 0x1a316aa3e905fc93e247417325286b901bc06e8a4a3a101bc06601b40930d189ba60e9dce05c80920cb9ee605f83a601e8c4e0689ef612885160fa843a12484a673485ae7b689f269c851e08da3926bd967a16984f63b9862e71e85e21e88ced16bcc6630889423268fbe3f084f63d0967a23f9af6000a39227a44a3773832e7b981a27bd83a605f809205c834626e9a7208d84a274f8dca052817a3968e6a81a8ef63ea862610e84561209cd279e80ae91585ee1a799b1128cc4e01e856e8e483ea6bd849282143a76369c3277381a27bd832e)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,7327705597223432),(4,219929),(5,4848197706489269252),(10,105667),(17,25546276491),(27,1804116892665793037),(28,4957074903077),(35,52769413),(36,67205180),(44,15833585258121),(50,979322498721404693058692),(58,9293627408785417),(59,31752735),(60,14868143219335),(62,7332188096906385),(63,1792816911374168958090),(64,984109663875323186975876),(66,12664957903493),(73,16265550367),(75,941938772593326706727),(78,13766483845257),(79,220001),(84,5378642594998538279),(92,2003297341852884489),(95,15695472822345),(98,3717733470827479055),(99,3608801554493612553),(100,3681985048455712792),(103,524930602805904386298886),(104,10351839843208710),(107,38072863),(110,11758256690334734),(115,27827715723),(116,3735818307338051204),(118,1912738515754624294532),(121,2198916658883004014218),(124,14179607584911),(125,27971127451),(126,14179607584389),(128,7049610108670598),(131,7226434788877),(135,10491890137583117),(149,9054294956384904),(152,6697699688140959),(155,32932980379),(156,23932512403),(159,40183432),(161,49361541),(163,23129574037),(171,2165427133384499209),(173,13284240077358),(179,6485626675287065),(188,24736245896),(191,4041358911092064817),(192,4511883236085687450),(200,41756302),(201,7893826718958137),(202,6768549334428814),(204,2125490676380944123019),(212,2069391933680700379167),(213,50682516),(214,10066995192540174),(215,8810483226066575),(217,21381065870),(218,9055809877603359),(219,49888910),(220,25543126158),(221,12599194104974),(243,31859234459),(244,20075359784997),(247,7499696068109),(248,30646816933),(249,32928518309),(250,15691170269828),(251,31321311876),(252,515680534697786913607719),(253,2069500516304773218343),(254,10347922430381574),(255,10351222040580135),(256,10351220965264902),(257,20217633197577),(262,4438239663630396551),(263,8389780305698474),(264,586227236880787430946968708),(265,12530342776454),(266,15829952975015),(267,15828877659782),(268,15829951401606),(269,12806297312423),(272,15967658264617),(273,1840990801943611913),(278,15967658250281),(284,17616917778981),(285,8316178223094308),(286,1893062500639052809),(301,6486522854449799),(310,4457805617201508002),(311,10492234943715371),(312,10492233332577802),(313,10492441101620749),(317,199463),(318,3681703153774919711),(319,125081),(320,12805221734026),(321,16105367754923),(322,16103756617354),(323,16105367230090),(324,16105367754378),(327,17617463566893),(330,25277581357),(331,17615046074413),(333,31724753965),(334,2105997085067906918412),(336,32798492717),(342,31724750893),(343,8177090298945577),(351,4259644135578360484),(359,501541105224551053938727),(367,1097289192778657041242128),(368,3908425483557385),(369,16799546037295),(370,4006809924810919574),(377,16452051345033),(378,15831159361167),(381,9023170140790415),(385,8386755707097742),(387,3681987733367376004),(388,51199633),(389,11842315641361),(390,2069319032074050220560),(398,8325679043089),(399,10774259678340626),(401,25012299410),(402,32529542323),(403,7895340694917151),(404,32529540754),(409,15418974089360),(414,7894516610652185),(415,21173532111380),(418,10351223251427879),(421,31852922925),(428,32126883471),(433,969752721797568010761),(434,15420576284703),(437,13081444705446),(438,50632112193),(446,7434745716795),(449,14182162187423),(450,3464895261824546335),(459,25814925356),(476,11052161512006698),(477,14537478889829919),(478,16257414711),(484,20493046666767),(487,64875241),(489,22591899693),(490,208749),(492,13081982624938),(493,923799119578130554884),(494,3284189568153697305),(495,1755833985930248926357),(499,27566103185),(500,51026887227),(505,26129795940909),(513,17061146143),(515,7190831030107679),(517,6768205737049151),(518,1885032229074855034896),(524,8116831809055),(537,12667243753517),(539,22825489685009),(540,25146769049),(549,64349421),(552,25550745665),(572,62490254),(576,22279221416452),(577,43515152909),(579,4185826014307360903),(580,14110218070161),(581,53818001),(582,8735710803511),(583,15695473642116),(586,27835850385),(589,32932193941),(590,31720032301),(596,7425033918024812552),(598,8670639361985174),(600,15281140096171),(601,3840053625231882),(604,31326309001),(605,1173496133197724673046),(607,62245592),(608,51726893),(609,15970888681608),(612,6838846670838916),(616,54368941),(618,4457592790163484322),(621,16108059989642),(623,32927468164),(625,17623916054605),(631,850138279326084241416),(632,5507912325649),(633,4042272605250820632),(644,50675353),(645,7895344325378079),(646,1173570162562801360401),(647,2291985805262741009),(648,1356446416869584292819982),(649,1804294742154155017),(651,8812546827039887),(652,32677140652),(653,62490257),(654,14252095644302),(655,16383207117966),(656,13288006053549),(657,22962928652814),(669,1894048491457236517),(671,31729752721),(674,14250881662618),(677,3356810665930292760),(679,59088577),(682,50682527),(692,47002260),(694,32927468181),(695,2292126543291643439),(696,2292127780511710255),(699,8743639350331),(701,8598825485276294),(703,6903672856501586966),(705,6062590115480108),(710,51304492591),(715,1381121138841382933264404),(727,16242537164845),(728,99670076),(730,27702433451),(732,20218437193225),(733,6867784797507851290),(745,16242941188772),(750,24202299093072),(752,67224265),(753,59093200),(754,67224280),(755,25281507977),(759,16868134976171),(762,32676090024),(763,33607466650),(765,12530075127439),(767,3697732239498765),(773,8530935482505890),(783,8316179056717869),(788,9023439911311405),(791,1967305862195205645),(795,49367685),(798,51728549),(800,15904052170390),(801,5316783586016496644),(803,27963244177),(804,13694355192698378),(807,24755145314344),(808,13353362459780),(810,8743636987423),(812,17617454659601),(813,12806297311397),(817,3500961728546807433),(818,16314218419850),(823,17273598858895),(824,27291900075),(826,4265430292133401),(836,1173496732364723215886),(841,32122162831),(842,16662251265698),(843,3840053633884173),(844,17614476954121),(851,16448829082255),(864,33752995002),(877,32812922551),(880,11757019470249489),(881,50497638456),(883,7929694120066585),(884,8735442103834),(885,7444210364093853209),(889,6768205724679711),(891,33752183979),(893,104089),(894,2202022050060611644),(896,109353517),(897,20080727443981),(898,26267917517371),(899,26267917802558),(900,48821880),(901,13449173369910831),(904,15828877659791),(905,7081983121665035268),(906,4006810476582104743),(907,7732335187937758230),(908,8670640288112263),(909,9432784885258762),(910,276136600307031751799606276),(911,30645766788),(912,16245355268763),(915,203529),(916,207625),(919,201485),(922,207629),(924,199439),(926,207631),(927,12806291751487),(928,16244286773928),(929,181017),(930,193305),(931,8812409388370586),(932,211743),(933,3391712454533980680),(934,8743639348767),(935,6765311168626201),(936,204577),(939,207685),(942,53842580),(944,203559),(945,7335878509758284834),(947,2069644981265318058560),(948,16312335430827),(949,31853726340),(956,4619862287038059068),(959,157483),(960,3838469593898505),(961,213813),(962,215861),(964,6330125139482),(965,4261440124638239),(966,23129511976),(967,211771),(968,213819),(969,1966246616825076228),(970,31048419972),(972,7894720084754497),(973,222017),(974,32125832847),(975,30646815381),(976,201541),(977,10383794401464336),(980,13420736856641),(981,8330919845944),(982,49378969),(983,27295045803),(984,100440635),(985,219981),(986,211791),(989,217935),(990,16105769883291),(991,7444104811786046486),(992,4042415397879707167),(993,7444245549811274778),(994,6022413736008782918),(996,208745),(997,215929),(1001,2290119863565315632),(1003,201581),(1004,8283608174909082),(1005,20217631100425),(1006,2001853407536357385),(1009,203625),(1011,15965241806889),(1016,1127379202644706606614),(1017,15279122896522),(1018,26484185673),(1019,1792762621681473227908),(1020,32528492181),(1021,4300824314673208),(1024,3501278388433789578),(1025,6838365632402564),(1026,16448965138058),(1027,13216728019513),(1028,54600327),(1029,29036204197),(1030,8670640288109191),(1032,8175373521340552),(1033,8670640296759943),(1037,1173570163732780195902),(1038,56693381),(1046,16042288302741),(1052,50497645593),(1054,6874167135748672),(1061,2292092597885236783),(1064,6874167943152158),(1069,14870839896201),(1070,6555846821302303),(1073,7894720860140049),(1076,1173064704009599479321),(1077,115393),(1078,498946417027274514438),(1079,64317093),(1080,8812546822331563),(1088,13217237851665),(1092,51458708),(1095,33611420826),(1097,49114783),(1098,3500503712831706249),(1102,8107686178672279),(1106,32931924617),(1107,16246832977029),(1108,16037322251431),(1109,203557),(1112,6624438387745288),(1113,8743630171673),(1114,10492439893397005),(1115,13766353039497),(1116,16655798596275),(1117,13012050987658),(1118,6556824222386820),(1119,25953136815),(1120,20080192932365),(1121,16265803319),(1122,104124),(1123,9291426235685385),(1124,4511848051579115691),(1125,13150431563407),(1127,50633422913),(1129,8743633058872),(1130,27430812748),(1131,3681984076846471689),(1133,1705744125377083522947594),(1134,14870839906469),(1135,16661571531935),(1139,11704351351341),(1141,3429292679001625241),(1142,6662652217611941),(1144,4620003848900911752),(1146,1102195555332212230461961),(1148,17624983495844),(1151,9432437527678468),(1153,24753123380773),(1154,8812203221801131),(1155,17209718569621),(1159,3698763702738959),(1160,6520605427962500),(1162,30113592928),(1185,48328345),(1190,26746787483145),(1194,11980299590700),(1197,8316180130506860),(1198,10492577332614669),(1207,17616119816213),(1255,151309),(1258,3735817411837107844),(1260,4440069733091471014),(1261,22588457529),(1266,10492577332614666),(1267,4476742143342648),(1268,1848139300642200256558),(1272,8743634108987),(1273,2851632900917702672),(1278,5921439236297348),(1280,65923770),(1282,50689709),(1289,31729202833),(1312,99661883),(1316,2292090394830206512),(1320,1024948944659158147082),(1323,6697699686036104),(1329,1792492405290978055300),(1341,29044844677),(1367,38080593),(1368,19661703626254),(1369,59081361),(1370,6903811391202546714),(1371,10523153062433796),(1372,10351840516657191),(1373,49364633),(1374,25550470806),(1375,10492027576536589),(1376,4403829002220102189),(1377,6556823551245864),(1378,3429221889589409335),(1380,153381),(1382,16034633436815),(1383,12805891771029),(1384,4006808273257573513),(1388,17623904444973),(1398,8246431608559242),(1399,48312968),(1400,24607800986),(1401,49901215),(1404,59089049),(1405,1804294742163609613),(1406,15484979261969),(1407,9776431899150),(1408,1967268540397655049),(1409,18266202639),(1410,31854512772),(1411,3357093515296004127),(1412,27971127435),(1419,13479879285156878),(1420,41759374),(1421,51304496183),(1423,6836922121267857),(1424,13285581990033),(1426,34421722832),(1428,16243077705773),(1429,8315765904661028),(1434,17281662946454),(1436,61164169),(1437,6768205733112977),(1438,20217631886863),(1440,53839533),(1441,59070629),(1444,104084),(1446,3465313213546520095),(1449,3500961728144150660),(1450,4041637565349000729),(1453,12814753950095373),(1454,4511848051848337579),(1456,17616928852116),(1474,26130475162172),(1476,7261199774809631),(1493,27432923798),(1501,7895339365613644),(1504,12674015925668392),(1507,1995533114137430265897),(1508,5922471102452356),(1509,1163697723928867171806249),(1510,31590016667),(1511,25818625600),(1512,8318860999084077),(1517,4367733624648847527),(1518,7894104565923903),(1519,15350261963839),(1520,3908838338076685),(1521,8596691125295652),(1525,5480285985354817037),(1526,15972892756009),(1533,17615015926309),(1534,29042497701),(1536,13288140271279),(1538,16237672551956),(1541,8330919835192),(1542,8601211174671884),(1548,17617456232465),(1549,31585290901),(1561,8314800073628168),(1566,25028546304044),(1569,31863166629),(1571,4006809512491700391),(1572,4616691551693969928),(1573,3501490389229839492),(1574,125675),(1576,15419375165471),(1577,1210681617395565259717676),(1581,9017376325785108),(1583,100505),(1584,12804953034383),(1586,125671),(1587,13150429730447),(1589,5991532003873817),(1590,34409105453),(1591,115408),(1601,51036078652),(1604,9023439911279140),(1616,193377),(1618,16934840405142),(1620,25012299413),(1621,64344755),(1622,63517332),(1623,14869352755860),(1630,8812409383377067),(1635,2165429058742013455),(1638,4403828437026100237),(1641,4438239663630406294),(1642,16799272294954),(1643,13218611277881),(1644,4618383992321243195),(1645,3447377582350215823),(1646,8316590541527564),(1648,31859231381),(1661,16455271533199),(1662,2272685586972710343812),(1686,17622163343508),(1694,12806297311403),(1712,8354663843843113),(1714,4186037186293948975),(1715,30252568739),(1718,17611280637969),(1721,2292126612278763039),(1726,6062173477420561),(1727,9020275030499853),(1732,12668317542448),(1734,12529940123279),(1735,26129804083772),(1736,3212551775088563213),(1740,1755508350771393223188),(1744,4367519556364225698),(1745,9020278815875631),(1747,970258039749507813892),(1751,4401999415704839725),(1752,14937676148402),(1754,11758256689549838),(1755,30249676973),(1756,12254926890029),(1757,12527378952761),(1762,2292126543291644975),(1771,4297932585327121),(1772,16861957026483),(1773,16792295131184),(1775,11221708882497),(1776,48053823),(1778,8743639348792),(1781,14864787777672),(1782,12942525928069),(1784,17620140565004),(1785,27836112529),(1786,81541),(1788,13357122403985),(1790,7225740550036113),(1793,25949978257),(1794,17617463572525),(1795,1173568825486730616337),(1796,4476742138621983),(1797,10492233734966797),(1798,8175440747319817),(1799,16311931985067),(1803,9432437124239876),(1809,23129574025),(1815,16799270722084),(1816,31317905061),(1826,7297451941192012806),(1829,4618172198088634413),(1830,15761771681963),(1857,4257883250225338893),(1858,8317003665267213),(1868,17615046072868),(1870,4439367830741274262),(1872,13217236532753),(1884,7444245411029359130),(1886,7259960295104138),(1888,3717134510257938052),(1894,974692167410739608566801),(1901,34409115713),(1910,3908838473093133),(1912,5282237423811593255),(1914,9023443406199352),(1927,8425176210953895),(1929,52765326),(1946,16929735394966),(1947,8743636991032),(1965,99654189),(1992,8600954447360041),(2003,8668024526164615),(2014,32932193938),(2015,51170278455),(2016,31586339477),(2017,15418974089336),(2018,13218607067193),(2019,49888918),(2020,15418974085240),(2021,15414407000129),(2022,50497613337),(2023,7894105629704243),(2024,67224217),(2026,8812409389423258),(2027,6697699689193129),(2028,9018889765673485),(2030,31729197707),(2031,8388202044153503),(2032,8743235386428),(2033,7226153803267729),(2034,64875236),(2035,32139754650),(2036,51730597),(2037,99664443),(2038,16383207117454),(2039,41757838),(2040,15695473642133),(2041,41755271),(2042,32528492167),(2043,22279223282185),(2044,27835850399),(2045,26267917508127),(2046,33612715659),(2047,33611404939),(2048,8670293209736358),(2049,22967089928777),(2051,32945576108),(2052,25543128217),(2053,17209718560395),(2054,5660817756474064410),(2056,16868142848172),(2057,9432784883685892),(2059,5478597685923043368),(2060,17617730960425),(2061,49888921),(2063,26486067365),(2064,23129574020),(2065,9436912354597380),(2066,3313664193492506),(2068,166669),(2069,4619862286484664329),(2070,187149),(2073,17693021641864),(2074,199467),(2075,9023423505517069),(2076,213885),(2077,27432946341),(2078,153357),(2079,30646815364),(2080,17205419931314),(2082,26267917515835),(2083,6836921314907270),(2084,8739738646583),(2085,14936870577318),(2086,64342195),(2087,51304492575),(2088,11757019470257681),(2089,49362073),(2090,10382763206135824),(2091,51304497719),(2092,211839),(2093,51304494647),(2094,45173401),(2095,51036076097),(2096,21380014731),(2097,96415),(2098,25952075418),(2099,4617537900775753737),(2100,215863),(2101,6903987312525075478),(2102,16255839775),(2103,10351428197436934),(2104,8177640457980037),(2105,6768202508173370),(2106,81556),(2107,13357125813407),(2108,50687647),(2109,8351777895306911),(2110,6767926818668601),(2112,49371811),(2113,25854794575937),(2114,9472230542038538),(2116,115345),(2118,1921962345393937518724),(2120,1718398549105181473808),(2121,3681703160083152927),(2122,10878116200991),(2123,9055050736935560),(2124,8743639349304),(2125,7332464049617594),(2126,16311525660298),(2127,53813902),(2128,25144671886),(2129,9020279889143870),(2130,3680506891432133150),(2131,24607800974),(2132,3754221181348686470),(2133,115401),(2134,7894506392551455),(2135,16863704746628),(2136,51304524862),(2137,51304526398),(2138,6836922120737924),(2139,4042413756146303007),(2140,7047477656097414),(2141,16934840380551),(2142,51304526446),(2143,1210700064139637895538750),(2144,7047339143139972),(2145,25819437211),(2146,4476742140194871),(2147,3500961729889246852),(2148,96389),(2149,27295046827),(2150,26130475169852),(2151,31730014875),(2152,31317904021),(2154,14113573515921),(2155,16383207118025),(2156,50497630263),(2157,65923812),(2158,59087553),(2159,8812409383378091),(2160,59093197),(2161,59087513),(2162,59085505),(2163,51022955067),(2164,3680012520434712080),(2167,3680295228989517840),(2169,25855600668728),(2170,3681703153637539352),(2171,27832180383),(2172,26267916727855),(2174,3589949276530274239522),(2175,3500820990655270020),(2176,7047339142091398),(2177,27552717960),(2179,103045),(2180,4265430292133432),(2182,65894548),(2183,8743629385238),(2184,31729223868),(2186,13353361941124),(2187,17624984544420),(2188,50689695),(2189,99003),(2190,16103756617349),(2191,15414409109624),(2192,12526303899152),(2193,52774041),(2194,32529540757),(2195,2272955802950352579210),(2196,63549588),(2197,50633422908),(2198,34423774225),(2199,7894102416891962),(2200,4041639699960348726),(2201,3699934612167178),(2202,10278584881795109),(2203,10878111510625),(2204,12527379213848),(2205,65915578),(2207,32928516740),(2208,32928516757),(2209,16790382205477),(2210,31854774933),(2212,150285),(2213,9023988831640077),(2214,16790381943333),(2215,13353363518097),(2216,31726066340),(2217,50689684),(2218,6697973864754719),(2219,108592257658300456583219064828096559),(2220,25547325073),(2221,6618791441342988),(2222,17209718554259),(2225,50687641),(2226,1118156958503443394605),(2227,52769425),(2228,27971640977),(2229,49888915),(2230,6555171324740154),(2231,12942525943940),(2232,185125),(2234,54345361),(2236,52777617),(2237,27567690413),(2238,51026884667),(2239,3500750621911618697),(2240,6837403560780425),(2242,26087605382),(2246,32932195507),(2247,64346803),(2248,96443),(2250,64047749),(2252,34555140804),(2253,125603),(2254,30645766805),(2255,131297),(2257,31854776485),(2259,4041992226702655545),(2260,17617732009005),(2261,4512023973439559851),(2262,17623904442916),(2263,17616928856112),(2264,6556823281493548),(2265,7048439730082438),(2268,3429292678999256210),(2270,3284190124229028888),(2271,79001),(2272,2180107296821870860808),(2273,47270113360),(2274,47270109257),(2275,359352628141093658301444),(2276,32123213455),(2277,501162027321578617839626),(2278,2001325298223685642),(2279,14389802781321),(2280,10280714513697293),(2281,2001325298223685645),(2286,12662664876581),(2288,4041781125450855464),(2289,978832084474884268047),(2290,7892865466310696),(2291,11757019067589134),(2292,3842321375841801),(2293,28398221581374),(2295,32136582823),(2299,4757809466641222660),(2301,20218434833935),(2302,12674015933009960),(2306,10492439491008010),(2307,16447352950406),(2308,3465319681634631223),(2310,6768202503454263),(2311,23532479111),(2312,3031982555620200478),(2313,3464679894849179679),(2317,32944525480),(2319,16035036089990),(2321,12530342776457),(2322,15828877659785),(2323,3356247166086839824),(2324,16378768200327),(2326,3681492463885779519),(2327,31317904009),(2328,67485376),(2329,59081369),(2330,16036111405223),(2332,6768549737090718),(2334,7893139516053535),(2335,3464685946727845919),(2336,3357091587122818079),(2337,10464720896543),(2338,7892177464130591),(2339,26199198325822),(2340,13420730565151),(2342,3772092912580758660),(2345,22722978446),(2347,29847549082),(2348,110787),(2351,115395),(2352,64078532),(2353,56002132028),(2354,7297136859622022),(2356,53839505),(2357,25953123993),(2358,16317849112744),(2359,50689689),(2360,95917),(2361,48062111),(2363,5922332856618116),(2364,25144671894),(2365,95892),(2366,27432939673),(2367,7612422758411400),(2368,8743634108990),(2369,4476739051613722),(2370,28104274582),(2371,7085277397200020),(2372,8314801683179532),(2373,27827707019),(2374,4619861871499967529),(2375,27432923780),(2376,28079870000),(2379,6556135953077380),(2380,96395),(2381,17624190786245),(2382,17624983488660),(2383,13353360888966),(2384,11978433175173),(2386,8329579493432),(2387,25953136297),(2388,32802687636),(2389,96409),(2390,13288006049453),(2391,17624981915796),(2392,4439367833966964403),(2393,64349349),(2394,7048441742037636),(2395,27824827537),(2396,1163753641468051568006276),(2397,17273598859435),(2399,26267917514271),(2401,24467505721),(2403,33071927958),(2404,4042592845553278599),(2405,7894518477127199),(2408,31729223825),(2410,115407),(2412,1059269568069842283543577),(2413,115405),(2415,9472100768192556),(2416,53842585),(2417,59087505),(2418,53813896),(2419,3753832705847534212),(2421,17273598334602),(2425,12942122764932),(2427,8328096804919),(2428,7894724658150496),(2429,12942525406859),(2431,81561),(2432,13353361943697),(2434,30252560537),(2435,16799415490725),(2439,13219013929609),(2440,3772200457488108676),(2442,6062173482932255),(2443,6062590110777900),(2444,13357528466591),(2446,4041287848697016849),(2449,25144671897),(2451,3103549700627774992),(2453,17061146137),(2454,7048441475699334)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27665,get4 s27665 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27665 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276d42e03b937d258c82a84841db0b09e6a076836521bd2be99392591f9c37e3aa472b1ca903d1dfc3924df472b81c9709037c37e54f40130378e1a004872a54783121dfa37e511477f0378012386872a547a5b65cfa1565cb975a37698de2ac8a86357932e5d280d61df87f65bda6565b3a4e657996a22009b891dfc72e5a18cf261998fd1cac0de38680125d687c61ca944657ca1562a68ab22a1972e5cf932e5d28b96370a4c63db472b0378e1a00498de2ac8e9d004c0de3868bb61ca801251295f22a6a5fe3d240132ed8b4296d8f4a5d0a1560c48b965cca11263793322928a860ce80d65d3872609d899a278872e1fd96fa520a21240b8afa00482dd1cac0de386872a57c8a9a97fa1563678bb61de87f698297561bb82960ac877e04994f288794e11dfd5125ba88325b1477b861a37d1cacf8e36780de3868baa1caa1560c4a5b61f9877a1fda4ae376877e6379ace2928a8621b89622768f62859a1f282d8802579966d276d6ee286967d258d6ea5c897365a5892220f9c0d21bcd9e83b8802392477f2d093221df93051dece1a037872a96d87e60c4a1562ea872e1de8a86357802a1ff96866b3833a24e82820a489621e198951f9e15636787c648f943650e8b3a2e587e61cb87f65069482884901e1bfa0b24ff9bc285947e733c970a407902e82c8f66859886e200943e2a18e951dece962008f4d1cacd9e0378e1a2ed877a1fda5b63d18b421ca951253c877f2e58ce91dec0de3868bb61f1872e96d881a1de951233c970a40b8f6621ba5aa545477b2ed872b049a1251b6c8424c140df03786da1ca95f22ac936a0e1a5fe556472b03786da3cb8f8e4da46db037a1561b695f22a68ab22a1a5fe1f1872a1fd877a8df97560c182b20e1950637494e91ded27e4c588063f592fd1cad5f22928dda1ca8386766472b4d6934e4b2899a2e587e633c902e3d989da23e98bd1b6cf8e1b6a1560378e1a1ca98de2a68a86357839200a8dda4d393424d6877a1fd9316204a6566e292fe93992e11ded09a2ea92ca5a187fe40689391cae15637687c649394566378a9a2a1946251b8b966eb93da1fd942e2049b8a4fca4e682494111b6c0de3e38e31185cdda36786da84140df1df83128df872a1dfa156386871a6378a4a2a68ab22a18d5e35891aa1de87f6449874a2a5968618584c64d192ce4a980de37c4a974f79472494899a278477b46a871a1f1877a2d083922e593464c6935e520a212248899a407a2423da82c23e2477b2e5871a50c945a51c877a52089222669416407903293995e63da8f368ab93f51cacf8e1dfa15638698de2a68a863588bbe1ca8a961fd9126961874a185d6861318616453d8ea0889a112a5c39200a8baa6b38a9645386ee403a5861308e2a579514f940914d2a5c80283b8a95453d44e5088b3a458472b36787c61ca9126961914e2d091522e5919e41c515386292f1453d2463f892351cac7c64538b421ca9152458c81279b5153367930a41c8b96895514f48e93e2491501b258878683b4fab4e68eab0e492811dfe1563868bb61df8eaa57c8b562928a9a2ac8a8646a812654c9282553899a18e89e252794c21fd950a1de94ee0aca4fd3aac77e03b8eaa3e392813aac77e03b8ea91dfe15638687c63678faa57c8b562a68d5e37680ee5d5a37e94782b20c1831e39f87fe8599fc2453903e2e584ca3c8877e53e4fe32e5a0913f5c2b25d54fab3e38b0703b8dda36787c66378a9a2a1a14a2c187f63ea83924f8937d3ead3e24994b0703ba14a2c18faa6eb83924e34fab03b871a4f9925a49c8b422e5a2c93e3cab20964f4f3678e4b392a1653d2d52204997413d1e1ea4e04f2f0e4947d3aac3924e64e977e38b0e2f14e4b4108f9641c4e3338c83920e1939538cd24e0df927d37cc75240398aa646856261b40d337c80d2036945537cd342037924d348e1de4894c2f30b8d21372df8e19945cb1ad85c9369c39a5714cef33b8a662949725240c05e24049935a593d25a744f301e82590cac3c2264832a13c887d09ac26a1914d237b7992a2529ec5347c07a38f416b05aa2b5150cc461504d1b00ba201345c02219145072158862141423f3458d1a76f823e64a4d1b08a823663b4d17685823e61c4cef5ca8a4e5d1497b125897a01ea569336cd761798d650e9c5aa3d18b71084d1620e982126b44cbb085a3c502ac0aa406462b026862931cc3e28108be688e4c372ec866530bcc2e7b2894e6494c2f250894664b4bdb1a6887d2f0c65a19d9b5927cd00e4ed871e51149ef3198c26325a2e28e849eb3198c95255e1b62e2413700b801e04d48ff2528d2d13cc4f285a48d3145850522adfd288848775c495151e8cbb295c470385a9fdd08fc23e0899a611aeccda31f9e1d198c07a5e4418340186e105ec08a280400705e800606044a307a84a238c462f0a88fe118ac05603945ef0899a6916cdfa22f0813916bcec206844a302d81e9054e06a05443a708e8e950d1c5d2454432f0909ee1) (ReplayFast.packedGroup 6 0x5aa43531f683821dda272374981650440fb03e85b1034c212106940a084828655980d24db42871fea1020d5940a1cf828609e82e20d4a2de092825a23586b297d8d5e28d94c614498368a845b3537950636890fd0d4c3561fe940a0b88961084c0d20d487321fe940a1bb87362a78e1a2f285b22358b2a200886207c874e28787da0844a1f50792a11d3d5be79b95c11cdc0d20d487361cc874e1fe8e82193474f2eda3c90d4d40a1bb83521cf874e20c90d624cd55255595022ba94e520ccbb6511a25d1d3c3521cf940a1d390d61fb837a4fd474f1bba2da0e0933515fcbe60f6857d0d4c0d2502874e919835252694965219186522435320c95aa0d495e920cc38a3da40d3034843a20c841b1fea1020d5940a864a5320a083428b78b7e2e08b86106a2a286f88626f988d600a8d5e97347772e4830a377947e43c94667f598164078af275c8776864a30a0a0947226589324ea8a3903ed3ba0e0942e50c90be5088d9e3d58a4a29980f920cc0d210e874e1fea1020d5843a502828609e82e28b7824a096896297d9b1a1ac88d628d8d625318fce60d85111fbd42a51e8806503418f0e093664c488324be40d34e9843a1fe940a3a08a1e1bb937a1cd818e1f680d24359551034c43a85ba1ca38685b2034418f1fb843a32c87da348a1ca38685b2063993d348d39296c953932cc43a3488e1a16c87da32c4d230de93d11fbc43a34887ee4d8a1ca38685b21f680d3034993d1fbcb421fb8d9e79ba2122108b9649c537b287843a1bb874e919944e5b895527e7937a5e2544f9198f825398aea5554f830498f814fdd3f64d84a1f1bb8a1e1cd94474cd83964cd8bb688f83826f292814cdcbb64cda23e0e29bca4e653374939bca4944a1f10e86ee1d38a1e4cd838a53a955a1f68dd20c1a0a54cdd2fe49f88064da4a1f2e48b325118a1e4cd54470e28b322e4a242884542750b937e50a812686e94214e9d0d650293a61cda25d4e9c43a1fe940a3a093ba4e9a48253753bb5c5950204997054e9c6ee4e9935b4c592664d693194e9d3a629b838a97b95054e9c38a53e4e833418e82888536f8f0936e4e9838256aa65657b53a7521a656527536f4e9936e20193b92eecb922cd8bb9106c2821cc8c7a26fa33a93b959e2b28be60b18b0a1448862106541f4959c124a9482f1d386361f69426231a2aa78b911a20ba2fe5a994d543fd50243f8f5645ee2fe55740fb03e941d3c4c30a3c44d17345917918bcde236a862d509de366549b7d19fc27619f476378e8762753483336a88312bac8368878aea79b53f74c4927a83692f94f9c0861834d334fd93e634ca0cd3e2cf8a51f541777799460899a814fdd3e662e843e63453e76408d3270053e36f6a2dd4f4d4764e4812651752d34d88b4279b442710a84262fe9fe9193c64e52547bb0e087b9214d2d221492614f3d39a0e292514ebcd9e41c537b0a8884e835a09d4d6cb3232a534f911978d1fbe1d24a047bf2cc831e1fb937a4e69e6e212a2a620087be4dd53472cc8caa92153438e098ed4cdd18653b51eb299a3893dad2924a391864a8496366d8249183e076183457f340857d1b6c9621b649ef11289ed27cc43a27c4a272518a2501fc07e9884a771468a7514ec55614e4bc39618f6919bc66e2f041731218171475c5565ad4663124866144ecb1644e51cf1459c950ccc0420cc422b08a91e9118c4626d34deb1ce91d50c0cdea0c0453b14e91cd4b8c43a6b046c711886c54b5e2865f152c3115998d4afc1e200aa18d480c52a84e855947eca664c7519f34194252dbcb6e8f34fef0e38fed466c39e4d1516329b9095346c556346515356ca35a81b9a2d14bc52e5fd9d313cbc8123cb514f68285626f74fef0e6937d3a1c3c287f8fed2eec2de3a18bb9434ca7229b972130fc74a3da8c3d426c74a9618c3d40cc37a4c74a9b68b8a9a7834fab624988139fd94e62089d265b4a9b2749ded004c0128cf4a1f367a211278ce7e278403b6a09f1608d9ddd00dcd9e28740138448a9a96d8faa00e8e1a0048bb600d8f453eae1120b2803a38680122ed87c600da5b62068eaa0de951e3d895122d093cd3a2c29e2d082de2c1ce8a86c403b2a6a11200e8b0684a8fa9037c0de5184b078448b05406c4ee9454d1b1589bed2d5c2b21ce82f92c1ca9a4068e322c18a9b57c8b5600484fe62f903a25b8a9a8574b078448d1a2c1501b00480378558035346e15600e82aa871975500ee156004a11200dc31200d803a85c40370c4a172346801a00d80a61c04f673d9923d3f5cba24344f8b4e681265194f6b83e9f893d9c7264cb4f631c9951d2b7cde22b74f4b3d2960657f4f4b08e821a08b98613cbc84220f94cd3aacf4a5d64e9f05585d675e4e4b392822e08e98753a5d48e90995b5392da1a08898f137cd14e08b823a61b481b206932d379cde255a4ceb8499511278c9e290496d12a5c6da4cc461f3bd861d1b6c6da49a49e337989e12a1d99619a9a31286c66a79149e390694e1)) (q (ReplayFast.packedGroup 6 0x19fcdaa104872e937a2c60a298be5908f1a80f866e8d891461bd897519bc28a59098be23b84fe2d3a1aa891a22a93e90b686488ca22fa436946445f62f88ee104872e937a2c6284828a2d390f652994aa496a1aa20da24688aa60259091ba93ea19209a88ca22fa145104c296224839a0e7838e19b8412117466f19f90b242b937248b91261ff866d19fd8be0ac88ee19f90f6980925919fd1261ff9575117d4a64f0913e450a29e4ab441382b903e81c82962e4a0bd0a5c296104845d193c6ee233445f0a5845e1cb96660da93da19394be0c4a0ca88c867b586a656589464f19382960da9af9193c296117872e559864e0a58012831886d193c296117a1ba1cb445f0a5845e193867a4b28ab257ca62919ec386193c45e52f83560a545cb99592b115fc0128c8445f10482950b7c0120d0429715f965e0a594ba91e872e88d96224f58b421c99c125984297172857e4f5872683a845e03382762d082960b082de2c19615117d15a457845e4b1a0ea7f9a53e0698249172df8e200857e4f58f4e598457f97f965e52e845e06b92c5117c5ca1cb845e0c4857e19385ca07f915a457867a4f596320aaa012061887e07281d6078a08e596965e598857e588864e585a0b64118f76172872e943a5062db964d193c57e58885ca1cb9662204864e52e8312578965e4aa8e0a1c691024138f361f288b9193dd42172c57e58885ca4f5864e585965e2d0a0da86c94ba3ffa0ea3c1867d193c5ca4f5a0f298e45cb1728a1252e45cb15f9622597a0da8b1961515fe2361cb845e15f93d699192aa44096620c7a0122008872585872e1bc87e23e9457f07f867a88ca639117c38652e441b2108de682244130d58b4687098de1048bb62ac886d104c012955841257e83564dc441303b90d61cb436b004a5550d5c01283143534268c3d0aec45e27a427b03185c9060cdb22fe86e61b8878289241372188de903ec56678340d37f4a5a1032dfd25fe403700d87fa84087ee1fe803603488ce200a102237835603281361ef8182600a54e1cd9bfa03e93d294c82823d392168c2a2fe104a12d060c7fa00d80d2233a10203281361efa4e297c888e907a309032c7fa00da1021fba4e21fe803603488ce200a1020d5873604d827a600818237682ba0d48b361ee94d6446a19294c82826fe80ca54f8ae255243534e58aee4df42bb0608dda03487fa00d81361cd835623388de938827a60088028408382864a5320a09bfa0ae90ea4fc94620328ae251b42bb3768b9200d8b323678aee0da917a40d4183938813600d87fa03487360d588ce09e980215fa1020ae8382542955a44881828c29fca24d9f4d0aecb9200d83561fea10243c947e50c8b32520902e04fa5320a0917a8e1427b462a102223a41e6f9802a8c241371ef803603481360ae87fa0d5917e7018e8260088ce84099b625880764ee864e1b2827a24c830a0d442bb1ef813600d80d21fe88de0d5917e7018e8260088ce66d82762588076200825203393e22928aae35785d24f9a2a22b6827a2b2841a2ca8e1289b8b9240d8afa89c8daa0ae8bb9106cb328e18f9a82ca1666dd871e4db427b0d587fa09e84191efc0d26db413700d80d21cd87fa0d588ce2aa87be29099b678981351fbc61219b47bf03487fa233a4e2223471f72e9dae10f84521159c2264796727a746732cda38519bdfe68c2413704d8961106c03603488ce929841a09246570719d8104dc1364f885123338be63478589106e1028b784ee17785e223c91290aec7261c795ad084c66e19c86566c5418f084841900dc0d26db818e8b1803683ca23d074e58e0aea20e1ef81d240647bf88399f9060c7261f69e7500dc03606387fa83c87be200818203ea1664108f968b193ae4f44183063a0f200d87fa1ef885603498022008b9206087ee0e283964e2939a4dd91624df47ef1fb83824a08aee49947ef48e874f2bb9251060e2c606340371fe83422e08b7e0d2a532938818e034980283c87be20087ee8b18d062689682840858a88889fe16180822af8a4a1448e2a5e68182366882e20c874e0de955654b94d25408036551474f1c9874d20cd45251e942651a93ee00d924920bcb328e18f9a3e8a0b23e5a16641c93cd1fbc7fa0d08b828bd47bb1c99e6d063c0d26db818d1dddada3ea82160899985063c7fa83187761fea0c6063474f4b49365063c74e1cda2621d387fa1ee818e555916620087bd063c7ba1c3837a938818d1eec74e1cd939293887ed1d3c74e1ee882d1efc0d2233474f1ef83821c38b3203483964a0874e79ba55a08447bf1cd88461bf87be20c48471cd934520bc7368de47771cda23d1d3d1864d647371fea5551b2c7221bd96e116ccfb21444213084925e2128851106d3024a088464b9428729ca389084c84e21440fb1b29555034c7fa83182120a183561fea10250280d20d0919e0d083061cc99520a0a532864827655986ee03e87da0d4893210694ea84c94ed106d18620b43530d487ee1b28f82) (ReplayFast.packedGroup 6 0x13ac4ea08445831d0824a12985811eed9ba34687b9168c4aa129848e1459fd202488c61fa834a8a0a28a7bc993a7729cce7af9ed67bf85a28f440931fa80911f2c5221f2415313d8151161cc72161441b0c2841928dc02628d402b00a9bf1117c02a11741d300a81d12a7c02a3a141db00a81d90cac02a0ca47a300a87a11c0c02a1c049ab00a89a903fc02a03f44db00a84d92a2c02a3054a7300aa169290c02a88a4a3b00a8af5040c02a0404a3700a9fc5289c02a9804a1f00aa119285c02a8c04a1300aa24d27ac02a33149e700aa53d25dc02a401496300aa30924cc02a58f491700a9001244c02a82348f700a8ca1013c02a01348ab00a80262b1a15114ccc526448532453473f00d802667089128d1467f0d2a28a22a466f3678dda1fa867d042c66e1cf810919bc91619b48f300aa1a919bc02a2d3803619b8026405845e13fa37e803989a3de8939042c28a00a810a009a22923bc0361c1866d237ddfe770856668845631589c5d235c03624e866d1bdc6f61c896cd0ccc02a0cc470b3cb870a54848b391f948d22bd00e4ed95cd223c2365f0486f7009db21969d95215d82a5f3865a60448537cf9ab665d9f5675f8c320528a25211d9ca694865a68f48375f397ae151980520bdb726c48866196865e20b483371885f920bdb0e1489989209c9e6517482314f9a2914ec822209865e14e9b29209db2267c4823602852614f865e68346c774285227759c9e63f9dfe16e82221b147cb7449d567519c7e6389d661f29a011b1c94a1b147bf2d787f619787bd1fedea66e7865e79647f77639a3a1489d251f5dba21979e5d1f2c22e25285a21b147bf6029b391eedc3666e8546775477b5959d8e1519a391b9c7f200d831201186e51dccb7e0ce45631dc85461589e091dcdaaa1529a291cddbb65609d06694472f6d79b711c7dc7215599d11c1d2d68a69bfd1b9cf5e9758bed1b2c02a7f9a0c294f43c31608211009c0261b283c247243c77df99050f0c0261b286e643087260f08bb60ee83c68cd8e1e474a22e1f1a1311b9cc122fc8d9613f46cb1b2828a0f086e61859bbd1b9c6ca0f0828a0e690e51b2c3c21b2839a304995a43b46cb0f086160e68c1265690e5185cb922cc8615146c2b21ba44231f294910f0c02610891c248683c20ee804214682121fd858246886ca34191f51b2c8129409211146c02610883c20ee8e1e14b44230048041012c7e23f840430f083ba840852a084402700a8c0a01286ca14688ca00980422fc8c1223084220f083ba0ef83c61fc86e63558d4212e92e217e913644c9586562912d146c03619b8c122fc8d960f083ba7869d7e1469c6d1b9c03619b83c20ee89391b2c3c20ee803614a866d1a4c02a0f0a1fd161e34614d44cf1fd82110c1e0b640f8f2220d803619b87d618d85861dc830613382b5161c7d6374402b00a858623b98be92f86923cc91c51a4c8ee62f802a3d488ee62f802a161907900ac6e6161802a23b98be92ca4be2c3a56e1b24587161a4be1c186e61a4458700d866e23b8bb662fa4b22d287061c790ca161a4d243391ea3808f9d1c7c70692c8b0e00d866e1c78f9e81c88ee62f8bb60e0858600aa4d295b9eb6443471f92c8b4a2c3802a0e083961c7908295b91091c7e4b22c3802a47a871e934a56e443471f1b990891c1cc06303a23246f46e700a88ee23d8a7a27e46cb1a486ca06b90a11b2e492446451f1479c091a4d2162859115184c61222c88b679c461377188ae76a4587628906243190a9147c51e7ec9a2d14dc53616182110a5c296532968e20a967d0a5c29620896990a5d50a20994f1084c29619b872e0e7861208492cd19bc66e18482120a5a0f24b3961e0e593de93586c919bc61208482961b9838a4b3461308486920a298be13f8b4e82e88ee184995e8b1a4de590a31a3c687061c7845e891a1aa19ba4fa20088ca629471f0a58b924518f1244f47071a4828a1848b4e65786e708494c1184c6920a5872e0e3877a18446931a4821298b82951a4c2120a586921cba0f288c961e1b2d62a46196651a4c2120a5839a4f7467b1958249184e0c686490fa43da229117e19288a44132d3828a2d542870c48a8a1c142131178212104872e184831283282861fc867a1848dda0a582861f18212367867f1c98ff5184c612104a2361cb46130a582120e094be36794aa172c726605445f0a582120e58382104872e4968312832a23217292ad0a1c4121cba53208483128329fe60cf861294fa232451a65644f421308493da0a1829608484121cba2363a693c50a1c21242b90b2104872e0a593720c4a0ca98c93c24efa23221293c62bb93d9084c4121cb8296284a2c693782120e294a652aa0b640f904a81c813e11794b6970828652c445f0a58b8e520421362f88ee104872e937a2c60a28b4e117960e084913e4aba1aa891964246e866e3c64213104872e937a2c6117960e0a8867e4ac830a4aca0b6410a0d236a828a13fa0ba8c6863637486921f18211))) (q (q (ReplayFast.packedGroup 6 0x5409556204a50255441c7047804a044803a15c801207181d229a8a5654b976213381e25bf976a180963221e945299596d5074c1120478012071804a00e8a4a15c80361e2933e29384ce4d59312078897e180963221e861a49241c70128a6e2948a664ce926e07896320e69241047c112004803604781c63b38a6e47e41c70478036004803a0448aaa33981c64ca8a565d19ff28569519071c0362928a6e29493267f6818600d9ff249a80261f184ce4c18dde6c7901e3a495624bb89aa074411f00d80120448aea5ce93224348a625cd9ff20e29511044c01200d811e04481c62ba9739071c11e0448a4a004804a3238aea54e411300e8a4a15c81c60968026914811223d825227a8339071ca4a00d811e071804a323801254b8a4e8b487f5071ca4a0048036071a2d233b41c7047803a2928ce600d81c63448d71071c0121f18c8a32b97528d3a549047c3262998a522928c8e004803604781c68b48cee0e0a2ce50f41c7545892a543411f323804a0e6825209681c654a811e4e343272928c8e00d8aea0c995120e6938a8b3825254981c629695350c9caea00d804a06b973d00ecd363438a4a33987c600d8aea133803a0c9880e29b8a524c9974e5e7970a323901e21da3d5203c32629287c65cd96ea5d08a6237893226c78c8e407951282c880e3834327292804a0c98a5229888f24d48c8e55048f31f18dda6c7901e82c8e0e916881232393090c9c7c623c97725c08b920c948f30128a4a1f18a6e2e385f622e8327376832522ed4fe323930d17dd35e323954d00ec4ce2ba8d0e33980121f1803634f8d4200e88f25d1970e5e18b9648a8327204a48e866403b29280121f187a25de97065ce8c8e37688124d28e0e00e904e17d887a3cd9be258c832608d88b923cc0121338d0e2928036295899a23c8cee5bc932a5e78b96323951a0c2a5960948186269835a0a6a2ce51049a72e78a2123cc4ce339804a25f8dda23c497f0049556323936523cc04a00487c65c2901e82c8e0e20088124c4a2b2540482309692891fdc012551804a5d147a3004953a01297391e2c01249e804a4ca472b1e38e0113ec4fa5ce46cb2fd8339012c38e012462f10285fd012c0ee0d38892004804a7e145bf1aa85fd012c012009804a5b882b228980120d39f95160cbf614c44f303b9715012c4f213386f20d3802600487c616f862e0e383860df931250a88f2012858116fc0120e380ee5e244f322487fe0c780ee0d380128df9f85107c02615c841e2a24363626850d0d4c292279870202f87a10c0c72a82d42130c08e11070d69228041bf66a882278241b373f87f614f9a0d069caa209481be0698c7a1f341a706f81a600881b22a88bba28141b331383ea2ba41a706f81a606c8aa20ee804e02287ce3018a0506fc3522a881be35a84ae97241bf2a8835203481be59280369718e1d06fcaa208481be0708d39084c1a606c8cd633482110d4caea2a884f21a5432b387851d084cbb28ae83ba013808a27e4167308894a118402b009802a0c4a37e2699fe68ba8bb20d3833a1b289e62c382c20d88cc60848b8a1e2816628d82861ff4167009802a0c4833a1b283627f989e60d3a2ea2699bea8df8b0e0b08cc6084816600d84ee0ca42132ab8026279814207f8b6a26c835225f8036092a36610e8f3208483c28e784ae45b8bc216f8f5239c9d026849daa0f79da139cc6263b98eea39c8e5e3cf4f536b89aea65f83de6b14f3f0668002027a0266764f3310e80363518d5e21f85fe1268bc27ab9d368e69db125fc0ca25f89390d4c7f2133897e0328351331c02600a83120ce86ca0d8825125fc97e2b84a372e281661e28cc5269c3127f980262ec8aa20ce8a3627981a626981662e2879a84d4d130048e1d161cdaa34445830049775084c582084451714585853c8c5164764a331458a3120cc51620c467f145867d074c1d20844f1b1459201034c51603440cb14580c93c4d3e6084403700d8211183c60e0844f0746782112e9cba6084450714585050cac32a0844e9b145a0f53a1c5167114e831459c9938ac5168684e131459209380c51669e4deb145919136cc5165ae4da31459979366c5166334d2314598c1346c51684e4a8b2a282110a3c5160a347cf1f38211342c5169834d07145a00d340c51680843e714583e533fc5165764ce3145a5d5331c51695d49a3268821132dd9b60844cb31458ce1328c51689f4257095821131cc5168a24c53938821130fc51694b4c17145a45d304c5168d54b2f2cb8211303c5168e44c0b145a35d301c5168d14bf7145a2812fcc5162fd4bef1458f3d2eec51680f4b6f1458f5d2d5c51632d4b431459f8115dc57608443d70f582112cdc51681f4b071458f7915cc572084456f15b821115ac56a08444ef13b82110f8c5160f843eb14583e9140c5161404af733f82112bacd060844ae31458d09143c516143450b1458509162c58a08443db0f682112aacd02084457b15e8211231c5163f947ff14587fd) (ReplayFast.packedGroup 6 0x3558d5a0c9802a0098ac601f849e90d8752912842e023827e00b810101fc60201f9e4901bc32600a857215d80361708a4a01b8d3e35581ca10f82aa2b18352180c5fe1969a4200e9e4117fde8a00e9a550d4c79e00d83262aa8026004a1b62b0827212c828a1d2825a30d866648382c20d4815a7f7427300d82720c942ab00491f273e82aa7dc82e212c85aa565958e0e693a110fc1ca355832615d803610f846610e8d329879cbd072c1ca17dcd560c9857600d843a21ba61e34c41cb3558d3e0c985727469ca67859e1a0548ac63a983d277b406f170832615c81ca7629a22743865a7809da62b19de630c89ca01b8576087c03608741cb170832615d80360729caa678865a73a9cb62b19cda00e821f10ea61e3f341cb170832615c843e17d823600e81ca16486263bb8ee6455a06a087403b08d89ca00e83d117dc43e0c9857267f9aa22b19a8689a8ea60549a9e3509aa5170c5f61709a923579aa517dcd5a3559dfa7398d5634f8d5a0c9857210f9f567d49d622b181527cb8ea689a45c333985c29489df1170c5c27388d5e73b45c315c843e16fc5be7d29d6e351814a08ba39a7d845bf3578d427579dda7d044332508c2257d4427089816d0c9e0ea00d84ce00a85760048e1e22182fa0c9a145107c0123879a59103c012387a55d0a5c2961c28f2e202804a5364327229870a0a543231a784250aadf7275f9ab673e85c265d421f087a3a1080c6aa1ad8dc9075d7be2219845073cd7e2254113362a24900acaea00a407f1969e9500ee292001402b01f8aaa009802a34a8d863518d4234f803a16385767d29c526a69dfa11b81cd00ac11201f857200a869e1a685f900ac07e00a8036080803601f81d6361802a0048e1e7ca84ce27842031e08881075c11201f8aaa15c802600d8a8a45c9b42107840e1d1411301f8aaa826807e00e85760808d5e35082aa09981121948ff21e0841d044c11215c8202350857600e8d5e0aa807e00da46213381d50aadc4e6e486767a441d791480260998076075804d080c11201f803a15c8576009a53a6179f560998076351a45201384ce89281d73639952483815a18086be17f41d32aaa099044c01200d8e1e01f8aaa8268576004803601f802a009a53a09984fe0a4867a199407f15d811235781d25b0820201f8112356857600d81d60aa42fb4b79b550aac0361d282030748112357802a15d8036133811a0aca50a5d5411b278a17d01fc1120748d5e15d96c200d82aa3518572914811a01f98bd046c24604682021d142ab351802a15c801200d866613382460aa8742080c5be18041d30a284ce0448d4600a85720048036074a45208086660aac246180862e220420301da49a8d941d3044802a00480360748665075d0221d441d300980122ab824a96481aa279411701d82020b8a499044c03a15c811607481122a1832207582fa3a98eb2350a06a39a82aa6cd92ba6e34323761866a6d242fb044803a0748a8604585720758eb239a9b960aac66a747814a38d41d71f191822868b2d044c57600e80120449c51074c1d62bd84ce3608336045802a00e801200d828a0aa8d726128a2e07442ab0a2802a15c8576009801200d866609589ea094411700e85763559c52355803a0458d5634f803a15c82aa6a69d6277e9f520bdc22e5f042ab355803a77e843a355803a00d84667a582730a28751075c03a00480363879f55074c25219941cf08b86263bb91564609f45072dd522b19d69071c486706402b00a857600480360718d5a35784ce939a31a191995209aa2d60c8967646581e22ada50e072874294e41cb1d284b9071c02a00e8142133a4e68c69f55050c012044c036387402b00d8d1200a81e20728cca15d80362bd81c604484ce2eca4e61d28141044c1ca07580260aaa4e624482720be82f604492bd071c1e20728cca2ec8b0e93ca4e60508b4e1d241435b091f2360920d00ac03685396321d280360048e1e15d91f20c4833a2b1a14200d857615ca14e58c9fde0db82be2c88b1e2c3803a009801221b8bc2632835200a9e966bb8142073821a3518d5a2ad85fe2628f3210c411f71481176e5866a7924113045874500ec572004803600e811204781c607483262ba87a2133970617d976e2978af65d7861a07581ca26d8aaa2ec8312009895628e461b004860258c887a5de945e99596d917dc7a20048a4a7ef81e258c8392209432707181d204480122ba93490c0d2be1c041d3071811e01281120e781d22ba9271074c1c6047811233987c62ba84ce4c28dde6c7901e82ca4e64d4a0ae4bc41c7047804a044803a292802607181d229b83027f6a1ae7ef81de2e0839a489a4ca0ce43030748a5229b811e01281122928ce61f1927613388ba93985f60c092f5074c11e01281122928ce600487c600d81d21e283122e584ce4c48dde37f901e82c897e82b95e24be41d313380360048a560478ce61f181d21fd97862e58312866901e82ca0ae57896dd074c1c6047804a0049ff2)) (q (ReplayFast.packedGroup 6 0xa803a019807e04583262aa8af610e80c207180c60b18071031d8b212098a9030c43a0098c765eda43e91a8e2203180c213681ca2b0979502cc01200d8e1e15d857202c803a6f740b300e85760509c6a15d803a05099c60c99c662b1807e15c8d5e3559c4a02c9c55050c03a15d801200d814238799cd050c2f601f412b27287b5045c6ee00e832609d8ce61f186823c2902a2d840b310c82366f3a3a670f407f00e857600480363879c01019c06615d857200e807e023cd5634f99ce6f79c020bd9c6901fc06617d80663558d3e00e8aea15c85766739bde71a8d3208b814a4f289723b79c4239a806a05b406715d806601f8441019c03a019857666f9bf608b85726f497c27168d42715407f15d821e0c9406f7099bba6739bde7009c6a08b844e5f040670198686322803a0c9857215d801200d806e02382e23f3807d023c03601b875210e80661a1803a15c8576004807f3879bba6739bde7008c66164822e82a83fd01bc066322803a15d801200d844212e806e01f82b222b407f0c980261b8818236b8a89019cc8a00e832615d801200d806612e806e0a299ad01bc0363879c25019c7461d282e212f403b15d803600e8c8a01f808e01984be1d18686019803a023806e309801200d8e1e73e8c661119975019c3260a2806601f801200d82021d2408f019807e0c980760b8922200e808e01f83260b8806601b8aaa2ba857202c8d420459ab600e8c6611b807e01b857200d91823a984f61d2868675f85920ff411701b9cf902cc0b272099e673d814a09c918102cc46e0b88076309803602c83d28e89a8a6819fe224f8a7502ccc663a98eb613d8f9259e8c9a24f874a860868655c9b05023c06e00e8c2615c808e7459a2a7849ca211281523a9a3a1019c07e0c980b2023806610e812a15c857600d811504ac0b201b9e19023c06e3509e19019c03a30980b22ba8aaa0c9812a2ab9fe20238eb239a806e07f85727459a2a052806605b412b00e8c8a0508d71045e61e09540b302c806e0509ab502cc03a11b81fe01b8c2615c801200d80668e88eb239a816e0528e1e75f407f15d806e05091f101cce1e47c406f050806e0c98ac600e8c260ea857201f808e3a9889635e80727469dee7858cc2238a1f901ccac635180b201c9ded02cddee2509df901fd8ca07380b201b83262b1803a3098c8a2bd802a15c857609e812a0459f3a351807e7569a8e7cb849a052823611e994d09edd5a6a3814a8e8827356493c9073c0b201b803a30983aa00a857223883d23ad8f920738c628fe894a632889635e8ec633098e674aa44a196849a74d41cf01b83d23ac8eae02c83262b1803a3228af600a8576632812a045807224081ce2508d4601f849a65841cf7989972196849a7ab412b2eb8d3a614411710b842a2b0827a0aa40b30048036387889635e857600e8c8a02c84ba00d806e07383262b18c2615c886e01f8d460a2811666b9cbe7a29d367ab88e20f48cc2778411700a80361b886d60b0811502cc01200d8e1e073832615d803a322827212f82e22aaa1b604a98ca2b0806e00d82e21d290263228026133920e27989ae00d874a2bd802a15c801234e8d7202c8b260b086ae0a586667c99d4e7779a8207f97c104ac0361d2802a2ec8b161ba81171338885040dcd627b9a81023c3d28e89a1d01bc1ce0c98ac600e8c8a00a857215d803610e846e112806e72484423f397da71c99d62b082e201d814a1d09026045812a15781fe899406f11b843a00d806e2b0988e4d38b7a2df86aa1f097be5ff406f10e82c68ee403b0c9802a15c857600d806e023803a10e810209f82c6706991611998f90b1d8ca912427f09f8ac26234103040843a7809f22613846a62399660b9875100ec06e023803a0b19f463579f650b1c06e023803a6a89e0215c9d6a08d97c27d78d427d941031969e5100ec06e023832615c8ac6040803a1969a3678f9d8a74882c605283d23518ea63249e4d00edda67a19a4a74b83d2052803a3a99e8e81a8d464f29e990b1de4668d9e3e00e9d890aac02603080ae1318ac23209d3a35f8a89040c06e023832600a85720098036040827e0aa80c603084162a28d7e2b08b250aac03600a806e0b182aa1aa84ce21f42c72bd84ce36042ab00d857200a806e023827e0c980260aa836e483815a27942ab00d857200a806e02383262b182aa13382950aaddd269d9f0e00e85bd09fcbb22de8b7e91c87c25ef983d040c02a04098ca10b41032aa8d9602b80ba2b1802a15c8ce62fe842a1aa81023518d5e9489f626a99d6e1dd97c1040caea00a857209381026b28f4a20841032619df26889de646b98f9023c02a15d8d5631d808e601886e786849e44ea4361e7a17610b408f0098c762a28d5635683262aa8af600a8036023843a10aa44a10b8e22136801a00b803203182c60728ac611c802690d81021d441cb36d8d9259a9fde22181ca1b7408f355832600a857600d808e47c985e127988e072c2ea1d4408f00d8c76) (ReplayFast.packedGroup 6 0x24692f9078c01200d878a0c484ce4c4932a20495e24d88f4e09c924a10482fd065c30a385819658b41bb42790a636782c62cc829e41d81e206e8b9a2ae88e68b1906a0a88e2e412a4de82d906d0a7c1ba0e382c5078c1ba0b1838241541bb0b1829e41d83b206e906e42981e2423905e23988ea80d963221ca646200818641a858641941bb0a790760b18b920ad90560c181e242382c641788e623a963206181ba6da9086970907d0c1cf6e81c87d10adc29e0fc90750a7d05e42782c62cc82b60a790a50adc2c683c906a0c48b9a2ae88e60ad90563758ffa7e641e342982c64278b3241783122ae88e60c1906607896320dd905641a8fd687b906d0c1d09e0b18b32417829e18590750a7c2c62ae88e683c906a0c1829e415430783c906a935830641b429f0a78b9a36a884a2bf96350fcc39a0b143b30e690550b1d09e42482c60d5905d0b1c2c603b90750b1d0d64244217166879208580967228edd090c24233380360b187f22f78a322b88d1a3128dee7ff8ac90b1c0360b1824233385422b842c70908cce0b18035090c24200d81c60fc43af0eb83b20ed9c750fcc34a090c03609080c234243e70f99a51090c03609087050f9d99e1979a3d0f4e2966ad43ab07d836323588ca3558d5e00d8362094825a02988ee8c7824222a882d0d9d4022e243630d8828a2b4882d0d8c01288f88661c187228c782428f2882e24388a90b4d7ba89783620d983960b492826cc925d0d9d39a20f93750d8c842921435f40b813e8e1404755e804629c43530d0a3220c685010c9cc6e0fa42f701d88f50bacc4e02083e90b9c56661a42cf33382c73138ae103eddce03e9a2d0aacd5a064427f97981f5059c05e059427b168803509cc8121084183363818109ac50600d42633c88569095c93a0f042433418029087cd0200a420333f803507dc52a15e41db23d8341074c70e3a241cf14983f1072c45616741931568589037c57e0d5a1120da80de2248bb638c812606488121df86d9064c0de9408e31037e15696d83560da8012037a32291640df03781923d39389064c0de1c68bb620a837e4698191071c53631c852906ccaea28141831eb8ded056c15a68a82426a5415b08c822e77d41530298691036c3d6162400f036800d050cd1a15b412b0268c862dc40c304a80221bb8ca201e89822fd90de054814203087be341873e05098be1bb815a060418f6cf865e74a4183236833a35781f5056c7f21bb801220088c2302810283a85220b3a23e897822e1d39249054c9822fd8ace2ca8b0262f8c5686d989a437812a00886ee32883e66d8a09636c840a1ef8d06054a4f61ff41531bb87be01e898200487f283c88c21cfa5420ce8f4a2e089fa302810229285220b3a25e1be924904ac12a328801e45d80221bb89820f9989a143850a1e19fae030814362f8bc104acce60088bf631590de14e4103690865e66840ff2c2a001030cca200787f20d840231b28ca201e801e00689820f98b8209b80220f3a56628c89fa3578d462a88a7a04080c2236848e1cc85fa03281ee2c38f4a0dc818e8d440c322f91cd008cca2008801e0f98bf60ee810203f81023288b8205e826e01e89820f98bf66268b062d7848e232873212a88be8d4812a03081b274281421b19d11050c53e1c789d2635868e501412b04a9aae1499a0904ac5561f241172e18b7e1e58c11040c31e1ff40c3328807a61a8bf6664805200783e62609a1e2389a2630aa5663008d7a3619a0e0ed865e0979a1212a848e68899d6030809a319858e14299ee32f84d238e40c71298e85030d14a260986a8f49a1d02cc3360b0a4e60d9a196337920d023cc0e094408727c88ad01fc79a33840675f2865a603403b78e9b821979e8100ac03a8c7806600a803601f84ce00482963879f2901fc06600e84ce7e382c209a407370e81027c6406f1af8435019c0360048e1e019857600e803600a878221f869a1af84ba22183122ec86c22ba81d201ca53a363920e0d9815a28b8cca0d78d71019c03a00a803601b80661e08bd9019c06e009807e2a28d5634f8d5a00e802a15c803602180b2023874a15c8d3e355803600a803a009807e2a2806e356808602c84ce019408f1a8864202340b37779f167c99a822239d4d021c43a02187421a8869e190a032023df8e0a5408710e87461a78642019a03101bc03a009807e2a28d8e3618d8a3558d3e3568aea00a857215d803694e985e09984ce0cd920e654808e22186c21af836601b815a33281da01d8086214408f00e8576355802601f8a8a361a53a00d802a133995202382620a59f29023c576355803a009807e2a28d8694e803615c802a2ba8d5a34f9f567868aaa004843a32b808e7f885fe22d85c6264407f355803a2aa802a15d80362fe8ca636584ce01ce24a192a53a1d4869a7ca806780d829500ec06601c80b231f8d3e350857600e807e351802a2bd8d3a282832604591f22b19c5a6739c527108236250806a308812901cc0360048576)))) (q (q (q (ReplayFast.packedGroup 6 0x5a281365af41e3132971a3c5a2c65b9410b04281e20a8936a1fc8b922cc931a0d782c5045c15a3448036090834e0d882d235a81168df4243344815a0d383620f3a37e344815a0d383620f3824233e8d5e00d87f22db850e27e802e055890a094a1723d282860e082a1056cd121fc826234480360cd815a03099c22fb81bf06f8b6e89d911e032415b0988d1223288c200d815a0ad9f8e1b982be235872e0908d5e22a42b705682620cd8d1200d83622db82b60d9cd12232803609087365e883650adcd1200d83622db815a09888ca0ad8a022b187350adcd120d8815a09888ca00d8d5e34696120558ac684f9bb6211822e0ad415b0988d1200d89368929952300a0f20d8850e15881560908d5e84f815a0ad426334488c200d83aa09886e6095c49a09542630ea8d12232803614e80c20f98036098849914ec3aa344847723280360d8856200d8476826878e3a0447711d80350eacd1214ea0ea0ea83ce0ce453b00d80c28ca869514ad51a19c91ea50d426f09b8339113c012113452726fa5660068bfa10b444f11387a2012839a4e2451b1ff8029144c31237d8b89141d79a14444db04f8f0d098c78e09844b73a5804a119e42252243030518199058c4b6141802a0b4885647c8c3a7f28ac686d98be4838ac20f082820a484ce00d802686581620c089e602a846512dc506133802a00d82d200980126548936044a24a363985e13f83c213680b22798a1219984b62fa450b00a83c1141c2d294e99560b496c113ecc2a274847b33da05a00142d334482d200d88ca1fc8d5611e82561cd97a211d8b6e30ea1b6483447b35588ca00d82d20308e2a0f942d36558d1200d87f235582d209885610b4cd1235588c21fc88ca00d9956004825659c8e2a2608b560bca0f22d78d62352825a20c82d213e41bf66a81be11e9819140c8f60ce44fb1719f127c79d4a0f79a7d136dffa0f044c72218296610442701584250f9c7fa0f985561319dad126c0c212681bd11dc4766c44067019981d134d5b213485561539f020309f6d134daae1549a720309ab511dc4d24ad84765958556197a511134c5461529a4e1968779131db521979d91126c0c211e981a03099a911ec522666407f0f3807e3039faa35c44730928f4a0c1c30601282b511bc48e2b6446700486660a08679008c28a008874a004a4e6119866511ac9761ba44670a082920a280221d4989a0048026907867a19589e6129a13e0878e1e095915213b402362686ee00d80221fc8d82232883637a852d113c4fa54442131e1878e1e58211010c0122ea8c520d08b861128c6e004834201088f62ac9011112c57a86f8191111c23a059443f0608b8910dd6f20e294f1108c4222ed843696d881910dc356108442b3d68665108c3060d2932e0a28f6610a84224c1442b4ca87da84c9331108c3068c844172f9850d104c6da9138a950fce21a82043c70e783b30e6829d0ddc3761c4871a1bc95ad0ddc6f657386fe569435b57395d2523841a56d430707893310bfc74614687510adc1e24a042a300481e24d94287494830648f80361fa830648f803607882a20a18cf2491a5b649282b621683590adc30648f80360a18cf2491a5b6492923a0ad830648fa0b648da0f2493a57e48942870c1923e0a890522d8901e82c82fe48e924e95f828648942ff0a8830648f885a0c1923e07882fe492835b493864e84c42ff0c182fe48f42a349482a248f83070a780de49242a30a890d649242ff00d81e296d8e1a491824233c9f010a8c0361fa924e4949232641901e82c8b1a7fd923683c92250a7c29e185924d0a7c1e255d838e185927d09cc0aa23d41e309c87f209c81e20a782a248f84ce19b932d0a8c1e20a7839a0a8429f0bf829e09c81e2185830621c927d0c1c1e21f182fe2e4a09218592fd0bfc29e09c87f207887c649a887280d92ee20083c50a7c1e21f1990640b813e407a0b207882721fc804a2e48dda00487c64cb8e1e2cc8d9e85ea38637e8d0e2928c8a35c427307887c62e8829e09c8de20bf88420c28dd22e482c6407902e3a4a0b204fa1623838afa2b98af2343835a8e18f860618a0e292899628f92f50bfc29e0bf830648d81e20e692ee00d866e4bf43070a782fe4988272078a0362008aee4bf42ff09c87c682d8dd240f8b6681c82c71f1a2f909cc27248e82c60bf92650b1c29e4ba884e0b142ff80d88020b1c29e4ba81e21f183c50add03e81c990509cc1e20b2839a4c1827200d429f0ad829e4c181e218593150adc29e07882b60b18d9e17242c7078839a4cb42b70a782a207880121f1a5fe4a19f921bba1310a8c1e2493861648f429f83c80368b181e209c829e21083822bb924d0a7c1e2489866e49f4273078923a19b9315078c01209c924a07887f24ca878a44992fa207829d078c01209c924a07893121ffa6564bea0f249e88420a7cf4e4d842730048b4e0a282721fc995e4c4927a201a2c64be42730a2a0ea1e241e300487c600d84ce4ca931220481e2) (ReplayFast.packedGroup 6 0x28a8ab624f8c9a3ef8f9213d8efa05841833b6a06a3b08ee6058c3fe1bc862104bcc66058862204b8eee1bf8fc60ae41631c686f246d82b9057c02a59c810a26ea39e35d411f03f859214884a602a849210e967204280b245a8eda3b8a06a3b087aa3b986221bc83fe2f4811a61e40ff148802a12980aa124843a59c810a73b9cf23078cbe02c811a33d87aa3be80fd046ccbe14f89ba273a0768e7893e7d29ce60729df903fc22e22d863102cd67214f810a10e849202c9dee7cc9cde307916a1648eda81a8fc63b982ba1c6862102cc53e32f8c2a31740ab007810a76c9d36148802a0f09eaa01e96727a880aa38f8c7a2f89e8a0f78592163a44a72f40ab7aa8c1e32f843a1249cbe31981ca073893e26ea07677a40731298d1d019c02a007810a7db9d7e6ad9f3e32f822e13e4047007825500fc522786401f01184ce007402301a8906814816d007c066008804600d810a07580aa007803e0c5833601c403f042804602a80360088066075801e0a5a1962e294027ca401f0c4a03616c874a00b801e00f82c22a740ab042804600d80220758066865856a21f88861a6831202c8b8a500840d019c022011856a00a8036042816235980aa4388bb22c484c6019a3de080888902ac022011802a042856a0588d66402815e2de80aa50091f1032c15e14140ab865843d01cc04615a803604288860a59f2a7dea145008c02213f8072163804615a802a00d810a1d4874a10e840a1a19e1a7db9ab671b9cfa02a8e061ac8ea67dc84f655c40ab6c29e1a8969cfa02790d9008c04600a810a02a8d6617685e201c802213b856a00d80ca09b802603fa25235f82fe8388469032c04615a80368c681c61d240ab01c8022011856a00d810a30ea1b6826841e02a874a144811902ac04600d8072008856a30ea09a107807e32b84b2127879e042828e0be86ee13b802a009873a02a80fe1ba846a0b094f603291e204782360c140cb042804615aa1460be8c8a00d801229288a67e1866611381ae371994214a40ab0118036177887a11c407f1e7875290d874662f82b2257994901cc04615a816201f804615a802a00d84ca04287c635986b2176844212e836e12d835a7a0871a01c407f011856a00a810a178816235940672eb8b12011856a00a810a058985e2158d661ae81e5011c0661ff80ca01f80c2019802604280121e187961e682423338c4608798ca7f288360a28ac20a482820849faa0cc804601380aa287866501fc0ca0308066042877206081c20908cce0f38c463b4821e1e1879a3a39faa36582122fe8d7e0be96c2047854601f8ace3ae91122c3a4da669874901fc0ca03080663b4879a0f38cce0878e8e0429c427ea961201f9c5a0839abd090c10a03280c245441c303280c20a38183019878e1ff40cb01982a21ff406703287f270780660f3833a0088d1a007960a0429e1a71b810a1519ab5019c06604280ca1fc8d1a007960a333818236091f1019c0ca1fc8d1a007960a333810a0198836090406703287f2346801e5828cce0428dea019872a09a88d9032c0ca1fc989a14388d200f9f7a09080c25e880221dc40cb1fc81c20ad8b422fb850e032a2767ff42b70429151070c56226081c295442a30a8856a0af99c20ad42bf1e583390adc10a1349e190a8c10a13383d2786428f0429a42673866a668427b1338036009810a1d2828a2d39bd629089e222094160c141d72ec81d5098c0820fb42431438d822dba015080c8861b581e736193b28c641e3303a06503ec4d203e41c700a810a0088ba60f08d661ac9632046403b0428039056d98208b9ad5050ce1e04dc036050815a04d81bf01e8ca104dc15a00d810a04d834a06f87ea772855669b415b042813606441430428136064814200d828e0428349050c10a09e814204288ce071815a092825a05582022f98d6200d84c20c9415b0798f4a042803604d815a0a182f238a81e1056d6520b6815a09841e700d81420908cb2078810a23381563038d9a2178d62079424304288ce05085de3d2803604d96520788c420a8815a0908285056c2da0ad815a153987d0adc5520b942a3078810a233803605085de3d281365948c4209082860b682634d09871090cbee0bc41e3071810a233880205084ca00d84c211681e2177886221a885a3d2929249592a64a387de0c28de682d41e300d810a14541c7050810a23385d20d4803506fc0362fd87ea7bf415b63f82da76a4143042853604dc10a00d834a0d0831e2df8b8636881c5011c0463a641170d0a3220c68141042cd1200d810a03082626708bee1fc833606f410b344815a0d380121f18362132810a04d811688f87f2897841a92241370908d12056834e11d41170908d12056834e0d880360b4808e1fc8aa22db83360d982667de8561023c08e35a410b3448242056834e0d888c204587f200d8a4a042838a00487c604d978a5c588421ee41370e28a4a132834e078841a37693ba29e8a925c396fe248863a2ce9ae656e8caa)) (q (ReplayFast.packedGroup 6 0x73b411b053802a02c806e03f803a0408c7a01880c626f80529598d86005801e04280ce04b97f201f401700783ae0429d1a6d58a9a77b9ca6765814a81188e2026825e0054103031802a007810a10e84aa0408062015815e7468a9a729811a811415f007810a089812e7219cee737814a580412f00a801e04280ce756844675b40cf0158592033406300a80a2007810a639989e64098d239f85920188f25040c4aa0f580c631580a2007810a04098e66279902634996a32f85920188c1e3c981ca26e817d040c0c612a843a007810a01581027469ca60529c2e046c10a0079d1a00a8e623968ec281a81d607984e618d9bb2765410312a801e042810273b821275b4103089843a031801e0428c1e0409c865f797e20528cbe080811a3968e6e39aa06a1ea8ef69028cf618c9b4627089d6377a1ce6ec901e72b876a3e1410301583d6028846224f812e81d40ff01b814e02c802a00e80a2007810a6209a0a6ab9a2e67a8cbe11480fe12a9aa63078c6611181ca0738fea6a340ff05380b20429a2e028988201b99ea5eb803a0318c7a01f9a8e1119aa501bc03a05380b2031802a007810a1238746149a5661a1869e1aa858e35e806e6829aae6689a826908cbe1d9825e18f8efe137406f00e80b2123874605380c6149858e1aa86b626f805231e80a201b80fe17c837211c406f00a80a2007810a639806e65b40ff00e814e02c80c6123852616389be0148c7a00a801e04280fe5fc9d767469d5a01f822607140ff05280ce7839f6a8428201033c14a9028f263b78a9a39a8201031c02a028801e0429d7e65d9ab67869f6e0528202396a06a1e4916a4f29b0a73e8d4e7dc406f39f8f25012c01e0429d6e0529aa500ec0461ff80b200a806e007810a03180ce04081620838176089804a00e865e74a814a0808e5a81a916a4f29cae67d9e6100ec17600a801e0429b3e6d98216046849631d876617a8039012c47e00a8162007810a03f865e6cf804a6ae40ff007810a74a9ade012ccbe03f804a32e40cf01b80c609b802a028801e0429ba675f99767869ab67db82d6052820211f8e623968e4e81a918e45a93ca6c29cfa67d9f71031c02a01180a2007810a0319ba66169d7e65d98567869ab67d99f6e197814a080848a7998e5a0338f0281a9cfa6c2a40a46585967ca40c7437801e0428102057820e120817608980c600e889e18c8eea397820206340c705d815e00a81620838482007810a087865e6cf97b23c080c66ae421f05d815e00a81620838482007810a74a98123c080c66b74177028810a05d989d031c15e083848200a81623078226031420f0429b561979d95058c10a1f540c7007810a058865e6cf80c66d54163007810a74a9d96031ccbe031820d057c10a0579b99031c14a015816e396a06a902858e3988e4e00a810a26e89d227381620318d65058c02a028810a08584c231e8161031c10a1498f3a0f586ce1b480c60b5816203a893e85740c76e19b96256a15d01bc046028801e0429eb26489d366089826053802a7aa8cbe695814a0879db203182020468e5a39b8e6a81a87aa3bd916a1e493ca9029cbe6bb9eae163859634999f67a0843a7a8806e3079e2a18c8cf61da876e8738b962708b75087c10a09b96c1085db566e89b26084ccbe080a07a705420f96f82030528425079da2e7839dde05285ba90241d702683fa1018592781412f09e89ba1a1812e00141c723f9d6d070d9ea0599aa5060d94e7379a8e7cd805645a814a55b414f1ff804713380b205399c2011414f05384ce007810a6cf98b66d54177028810a648865e64241630429e8a1979e41057c10a7a8865e795414f09da4f504bd39e101411b052805655b84e503fc14e08540c769599220899db102ac0a2007810a639853e65b40a302a80a2007810a5e997aa6829a56031807a59c9a2e0479aa600a9aae03399ea12489be6ad40cf3078cbe12085923198182073a40a137899e0c38b9681240c702880aa0429a5600799ce19d865a6ad99a269082667dea31e14c84cd02ac0a203f810a6ad80c603380a902cc01e04280b1031c01e04280c503fc01e04282e20338752031c036031852d033c01e04284a602cc52e14240ab00987520bba25240e833a1dc8d7e09c40a3028801e14280a2007810a14b40a301e80a226f811e00a810a7db80a201e89be0429e1a02a807a04780a238f8c1a08b80b2274810a0288c7a01e89be7cf40b332f847902ac07a02889be007810a75f40a301e811e00a9672033801e042843a129849202a80b275b97ea5fb9d767469c863078c6608b88b618c8eee3ba8fc63b08e5e3258c9a1bf8dbe36ea0de000800a028892605d8f7e27389d225440b312980aa124843a01e811e00a967204280fe7819ca67838c6632f80b2307811a33d8fd23f68fde13d8fc639a8c961bfa0de000a045047c69601140ff03f8592148802a05284a602a843a59c810a004811e7d68bfe3199b0206084e24f28bd67da812e26e815e2718246) (ReplayFast.packedGroup 6 0xf9a6a01884f63b99dc616a9e7200e805e80b9eb9017c012771802a01740630049dc616a8c6a79c803a00a868a8fd9eba6bc805f177861208b92d900fc0127bf81be0084007004802205b800601a89ba8e79ecd00ec012771802200e99320179e72120803d017c012008803a64c80574529efd00ec01200e9af27719a6a082853616d843a008809611f8486114805679c9eea7328c4231d834641683e20049b7a7ae843a44e803a6bc9a6a051802200a803601784ea018869e34540630049eba00a81ba78c83b60978e2639d819a0d38411017c0120c883f20dc841100ec01210e805e64c9dc600e8535017c022004802a10e807a4fe80a604c8b5a60b9dc614d86920a9805a732845600f405b17595a1014c02a1088012771861222983467ae404f02785ce067403f59c9ee900ac03e016824e016803e014802a349804e35a405b004805a7b3803e64c802a07f8ab22ab80627c09eea354894a3089dc67be8486575a3fa3f28e5204d8da603a405b004805d013c01214d959a093403f004802a064807a1e98012014802a02b819201e803e3ca842d00fc01201483be019802a2ab80ae064a65a01e803e016853613b804e0a989162d389124528ad5019c0120198d6a59c8191019c01201480ae00aa40e1768535014c0120149ece017c02a31e8191016c0128e78191014c012732805a0049eea0149932771805e6bc824669a853602384327b8405f0048c2207f809e169967a4b08eca39e9a6a06b8301016c0120648012732805259c9931002c5aa8e3862600285ae3bb405300480521149dc5014c01200a803e016805224f805e7b3a076064405f00481fe05989467ba80627b8405b004805e0168065014c012026802a07f80e63958f920149eea0599206019dece31e9c29014c01207f9f020048d4a7be812a771402b004802a064404b2299eb900ac01207f802a012993201b9eea014848e0199cc901bc012012993200a853669a9dc610e803e07f8cae125a0767329ece0189ee20938946303862a7be929a39140630048d627c04053004804a64c802a14d9dc600f8c8a13080626bc824e2ab9f0281d81e201440633038bf23488d6a4498a8e3a7404b004802a14d9dc607f849212b84a67329eea012921e6bc8c0e0918d69012c012184402b004853669a9dc600d802a64c849212b84a67329eea2ff9af23368612012402b00483da0369a6a771843a00f81fe01b86323bb8fc6393807e79c80627ba802a7c0406301880ea1c98c9d01fc01210e84aa1239eea732806218a406f00480da771803e07f806e79c84aa1239eea73281667b3a2f281d406f00483da10e87161c69f0200a9eea01882ad019c0127ba81662609ecd018c01224f894a2479ecd014dece05c9ef9012c01277181fe10e86323bb8fc6036803e8bc860e7b3804a3588d520919eea7be99322529781012c01269a9ee209689ca12b97222509ee900fc01200f8191011c012831403f00483ba03487ce3c1808a3168e3e0cf9fba00f80f6279403f00489ba07f80d269a81a677180063988e4e29f87ce0228c5a38f843a14d8aa27b89f0264ca20600a8e9e7ba9cca253862900ec0121148486732959a7ba402b004843a35284aa1259efa79c9cca3ee85aa02686f243640230048191007c01231b40170d2801302c801200d80c2005801200d801e042803e75f4017005810a6ad401702c80120308035004c01e042801600e80126ad8582005810a0049ab60079a0a02898820118ac60a29a8e017804a02c802a2b6800a10e9a2e0089a560b688b6038941a39484d6187404b028810a004988208e9a2d00ac012005810a6ad8ac66a3828a00e9aae0079a0a32f97ae02898820cd80b22b6843a68b802269598ca0b688b60a194a28e5824a0969ab21638a2a7f38d39008c10a00580126ad80a2620826211b81c1004c0b200a803a00580a2007810a00498e665d80aa0528ac6653990208b8021004c2220538012005810a2b68c7a0199e19004c43a053802a005801e04280522b180127469dee0528021004c14e005802a10e80522b1805600e801e042801202680ce75689d234b894a0019d6e3988262393a3ee74d4013053801600a843a0148ac6007810a004814a7219d5a1258d2e2528049004c14e005802a10e80522b1803a028801e042801272180220604013015814e05b801600a843a0148ac6042846e125801281589667a240133998ea2005828a00482da22d82860e881ae0d39f85014c01e0429d7e78680c60809eb239a88b63bd863100ac03a028810a65b802a783403b011851900ac016007810a08980b202099c20479d767db8ac60808ada7cd8e62396843a3b08e4e81a802a73c846e1259eaa7d682da25280e900ac09a1648039005c0a2007810a053802a01b80fe005996e75d9e0e73c820216484520268e623968ec281a803b55f8401005c0fe01b803a05380b2031802a007810a0408c7a26fa56601880523618016089811a5f99c86737807e0529602))) (q (q (ReplayFast.packedGroup 6 0x3802600586560ab805603c8ac20b59e7d015c6d6070990e7679cb211482da0ac404319e81bd00dc24a00d400f0b7800e0da8026005807623d80a6010836a8558ab204e40430948bc62d48139003c2de0c683560038f8e00e8f4a96a81e900dcf4a00e400f00982de01983160068042030831e2e183560c6836a8cf803a0148baa0678f4a1778e4a077802205684a22d48bbe2ba805606b8136003889a00d415b2c28d5e2f140e707f82aa03f86d606282ae05640c3005801e2b68e3e316a4c1019c31e0c68016053801e0ba83ea1058059004c06600440af02c80c225280ad031c092031894a039403f2ab81ad00ec03e0b2804600e81bd00fc03e0a1836a011817100fc2860da803e01193f60b180460a7838e4a0410704181ad00fc2c600f82e60b180ee01183c64a042e700e80ee49e91264c4936638290423e5a5fe4eb828509bcb5206b403f0b9803e0b9836a0a1837e09b42e709b93620ec93690b8c1fe00dc03633a42db00d88b10b5c0360dd42d300d84350b1c036108408700d808505bc03605b405700d80550b0c0363d842bf00d8ea90aec0363d142b700da0e5062c03606242b300d83f50abc03620542ab00d88850a9c03646a42a300d8dcd0a5c036472429300d97350a3c036544427f00d973d09ec0365ce426f00d932d09ac0365d2426700d943d098c036545425f00d948d095c03650e424700d9441090c0364ff423f00d944908dc0365bd423300d96e908ac036506421f00d96f1086c0361d4421700d9f85084c0365a7420f00d93e9080c03654741f700d9519079c03653841e300d94f1076c03653341d700d9521073c0364e041cb00d9751057c15e0728aea27f41cb0138b7e2e1819226080520c78da1064c982008417300d8191004c172357801106bc1ca06b81ce07881d5073c1ca06b919a07291ee06b81da54c801624c81cd078c36a516837e0d59531072c1ae03781d607291e60e683c605a9455076c38e06bc03607681d65cb81e2543838a06b931d078c03607681d646ca5fe05894360e5931d076c0360da943607697220d5950e373972d076c0360d5950e0da94369719031072c1d60e381c9075d1de075933e076816254b41db075933e06b9765075c036075972a97f838654b41d700d972a0e49451072c1d6072952e54c91060e683c605a9385075c1ca97f81d65da81da200881e57996d5076cf4e51441d797f8616073c39a51641cb0d580de54c40673558d5a01940db03489d2025406f13b8051019c0da019894601b41c704b801e014404319e8041070c03666b40a3155856600880162fd80a106fc03619940130048c2d045c01204541bb004a191069c01279e419f0048449066c01207641930048429063c0120aa41830048bcd05dc01219f41730048ef105bc0120ca416b004845d058c0121fb415f0049189053c0123c6414b0048f11051c01205a4137004823d04cc012147412f004827d04ac01266c411f004a221046c0128c8410b0048cb5040c01276d40ff00488a103ec01225840eb00499dd039c01273140e30049a5d036c0127b640d30049925033c01276e40c70049cc1030c0127b440b3004993502bc0127bb40ab0049dc1028c012772409f0049c8d025c01261c409300498c5023c012685408300498ed01fc0121ec406f0049ee5019c01264f403704d80120248035018c0126998556237405f0049831015ce9642e8465014c01207d404f0048341012c012636403b435836a0a1835610880de1f9402b00480f9001c0129554003000800601280de00a8039012c012001800200a84223869f0100fc35649f403b0da83561f98285001c0127c081360048e1e7c040030049dc600e80120019dc60009efa01685e617b993100ec21a6bc40070049a6a08c9ee1000c01200f80020019ee200e8022343802a35a8d6e305849664c8bba69aa33208a9ecd00fc01200e9cca771803e01499320e9804a004804e000982e015805b0048535015c15617788c5013c012732803e0019ee200e9af2013814669a405300180020088d0e3058d6900fc01277180060cb400300480067b89a6a08c8012000803e73240030049a6a00e9dc616a86263bb8eea3b08e5e068800247f403f00480360018d0e14d805235a4007004803e0019932771803a00a823a01680564a5929e0e3839a49595760a14057004803a001805e64c9dc608e8055017c01264c9dc608e802a79c82da5778285016c0120019932771823a00a805a79c82da0da8285016c0120019932771823a00f803a00a805a4a5836a0a1837e0d59255016c0120019932771823a00e805700884aa1239eea73285aa2dc816613d9ece3b9808a3168b36189403f004803d001c012001803f04d9f01001c01214d8012008803e0169cca0018012015405b004802269a807a771803a00a982e12480ae198a56a25e8b5a24f896e7ba9ece308a3fa3e48efa5f59af21a482a60164007004803e69a9dc60188ebe397805e6bc820a0518005017c012) (ReplayFast.packedGroup 6 0x28017006836a0d580020b8836a0d5a5aa00080b60d580020238016370a0a207681d68018d0e291820236783560da81ce2cf8b46080800203581860818b9627788fa2b382760b081d218ea212079802e0974017006836a0d58bb600780160ae401f0078356075401f3dc8f96023836a0d5801e0738b3e08082c2879401f006836a0d5806a005c37a00040130e78001003c392000400b0e1800301080020118102085400300a802600380020338059000c00a1c6803a00c803e292801609d800e01180ee1f8801200883ca0008682136a389002c0be007802233980420408046002804a37787da0119b1e407902e3c7813e00d81ce090830a8064037006804619c8382292828e47a8055002c04200a80160028026003801e01b803603289e500dc03a0639021007c00a0058026007803603180c2279401f003801e0098059010c0d2009800e00582de00e80720bd400b009804601381da0038016002820e01480d296a82de01c804223d40530e08211013c01a014804e09e801a011828e00983820028255016c0ca0664053014803e015c0860034053013804601481020128b8e47a8a663e6a0b201581d642580bd015c3827fd823d012c04a07d405301380460a5800a085404f00680462ed80d296a836a01f806a0af80be006804e0a3827e0a4829a36780ad013cade098812609a402b006816e0508029012c01a09e8126072401b014801a05781b100bc60600b401b00680322ba811d006c01a008805a0138b820c6831e05e8c3d006cd5e0068049014c04e0c6811a05d814d010c1fa01d808100cc04201580a6015809e019805e35780a200c8776014815603a80ba018405f01580a20278032022805e1758061017c0320158066027805e008408b00c805101ed3920e18245019c05600f406312f800d017cd5e1dd40570108c4a27d81ba05f40430088033316808a017817e31e809a01e805e0ee808a316803205f800631e805603e810601980420314057015807a0179886316808a05f809231e83ba03e811a01381062df83120188035019c066041809501ec05e316808a05f805602498de3578bc9015cc7a015805a01e83ba0228c5a017803205f80aa1a48066026803e02540ab01e803500cc0320a08501015c07a0178c5a022817e024800631e805600c806602680aa0238043029804e00d8312010407b0178c5a022817e31e83ba04180f9018c0ba00b82aa050807a01840730328039017c016022805600c80060178aea0168152268a5b6013804686780da010c042038405f2af8aea31e805a268a5b6015808a31683ba046804e00d804600b80b212b80ca124807204480e6050a536178805d02fc11a00b40b7099837a098405f01780b61d680bd018c06204a40bf6bf9a8102ddade765820a690406301887621d7875a74a407b00c80be02d864601ea371025c09202a4087025803901fc26e2f1406301f802f00b806203d806200b82ca0d5a5b60378085018c2360188bb60d5a5b6078812608c4063018802f00b80fe0da80f103fc02e2ed81020e7a5fe0b4402f08a80fe03c835600b40ff0e7810203f40630118061040c02600240c7031803503fc0463fb40f70e680f3011950213c821d03ac1fe07b40e307f81f100ec25a00e403f00f8039025c09600e40db2a88039034cab200e40cf0438039032c0f600e40c706d8039030c1aa00e40b32df827102bc83a06540ab26381ad029ca8206b40a325a81ad027c96e06b409b32b81ad025c12206b40932d281ad019c92e06b402f2768229002c16a00e400307d87e20ee802e0b281be002a2f200581ae05280fa314a41e03d95020048002016402f0019391000c1f61d583ba1f880fa0f5960a07d843a00b80f6402825a00d806602e8d62000408f2a981ad021cbb60a98f8a54282a25c74083093803901ec6a6958406b2ed82ba0378f8900ac04a0b38029019c1020fb8d65018c1e20e0821d015c3ba0078199002caa2002401b0458131002c25a0ee807a0138a163b583ba0138a1639040030068d5e0008d520088056002803a018823a088808d018c03a020822e025400b07f8aa22aba07606b80c602b8062020809603480da01a8009018c09a01880aa05980cd018c5aa82a81a1015c01a35780220008d52018805606b808625280662a880a281d80e1021c0821558095019c03a3578002018894a08e819203340570008062307893e2ab803a06480563198c9a3ef8fc213d8fae3d080663ed860a0519fee033406702080d202591d602c4057024809e08980e9006c25a04d8039003c00e0018142006810200980860699db2695822e00e816204687da0ad401b0068182086401b005828a0868019010c03600992be010401b006803600581c60468d9a042401b006803601580ba0b594ae021405700d81c6055801a00980162448085006c01a00980f9006cdf200e80360069fe601581b6046812e032804d015c03602e86d6015803a0b58df1015c03602e86d604680fe00c801a)) (q (ReplayFast.packedGroup 1 0x80060e5800e0028046012400f00380070118006000800a01e8002004838a073400b2d18bc60028016037836a0d5939a0008392005400b) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2269:=zu 43 1 [42,41,47] (by decide)
  have Z2270:=zu 43 1 [42,41,35] (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  intro h16 h26 h58 h62 h64 h70 h78 h88 h90 h106 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u42 := (R u106 (m.sepC 41 (by decide)) 106)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u109 (R u106 (R u78 (zu 45 1 [44,41,13] (by decide)) 78) 106) 109)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u105 := (R u109 (R u107 (R u106 (zu 40 1 [41,42,44] (by decide)) 106) 107) 109)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27665 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 59 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z959,(zp true [11,26,35] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1572,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z1572,Z1572⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z176,(zp true [14,31] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1089,(zp true [14,28,47] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R Z1755 u42 42),(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u120 Z2773 120),(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z354,(zp true [38,47] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R Z1198 u88 88),(zp true [21,22,47] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z1994 u70 70) u110 110),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R (zp false [23,51,57] [] 0 0 (by decide)) u58 58) u88 88),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1419,(zp true [28,37,38] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3559,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 62 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z991,(zp true [11,31,47] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1588,(R (zp false [30,57] [46] 0 1 (by decide)) u58 58),Z1588,Z1588⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z194,(zp true [21,26] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1106,(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),Z1106,Z1106⟩,⟨Z1849,(zp false [3,30,39] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2868 120),(zp false [20,30,51] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 Z373 16),(zp true [7,11,35] [] 0 0 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1293,(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),Z1293,Z1293⟩,⟨Z2047,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),Z2047,Z2047⟩,⟨Z3339,(R (zp false [24,33,63] [] 0 0 (by decide)) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R Z1460 u90 90),(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk43.2.2.1.1.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3633,(zp false [39,51,54] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [7,35] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1007,(zp true [14,19,21] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R Z1621 u127 127),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,20,57] [] 0 0 (by decide)) u58 58),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z273 u14 14),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (zp true [19,21,62] [] 0 0 (by decide)) u127 127),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1885,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),Z1885,Z1885⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R (R u26 Z1333 26) u58 58),(zp true [22,28,37] [] 0 0 (by decide)),(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u120 Z2081 120),(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z3433,(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,14,31] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1493,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z1493,Z1493⟩,⟨bk109.1.2.1.1.2,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,31] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1040 u88 88),(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1655,(zp false [3,18,27] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨bk49.2.2.1.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z335,(zp true [31,47] [16] 1 0 (by decide)),Z335,Z335⟩,⟨Z1161,(R (zp true [19,28,62] [] 0 0 (by decide)) u127 127),Z1161,Z1161⟩,⟨Z1953,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z1953,Z1953⟩,⟨(R (R Z3073 u58 58) u64 64),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,21,38] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1398,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1398,Z1398⟩,⟨(R u106 Z2197 106),(zp false [6,18,27] [] 0 0 (by decide)),(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨Z3501,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1518,(zp false [17,51] [46] 0 1 (by decide)),Z1518,Z1518⟩,⟨(R Z2482 u110 110),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,(zb 51 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 59 5 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z970,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z970,Z970⟩,⟨Z1576,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1576,Z1576⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,27,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z180,(zp true [14,38] [32] 0 1 (by decide)),Z180,Z180⟩,⟨Z1094,(zp true [14,31,37] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R u106 Z1772 106),(zp false [3,27,39] [] 0 0 (by decide)),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2807,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1209,(zp true [21,26,31] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2017,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),Z2017,Z2017⟩,⟨(R Z3236 u64 64),(R (R (zp false [23,54,57] [] 0 0 (by decide)) u58 58) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,28,47] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1424 26),(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3572,(R (zp false [30,33,57] [] 0 0 (by decide)) u58 58),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,(zp true [7,11] [16] 1 0 (by decide)),Z35,Z35⟩,⟨Z995,(zp true [11,35,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1592,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z1592,Z1592⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [21,37] [16] 0 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1110,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1110,Z1110⟩,⟨Z1859,(zp false [3,39,51] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2874 120),(zp false [20,33,51] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R Z1305 u90 90),(zp true [21,37,38] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2051,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u58 58) u70 70),Z2051,Z2051⟩,⟨Z3357,(R (zp false [24,51,57] [] 0 0 (by decide)) u58 58),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z727 16),(R (zp true [7,37,62] [] 0 0 (by decide)) u127 127),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u58 58) u88 88),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3652,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z88,(zp true [7,47] [32] 0 0 (by decide)),Z88,Z88⟩,⟨Z1018,(zp true [14,19,35] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1625,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z1625,Z1625⟩,⟨(R Z2649 u56 56),(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z310,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),Z310,Z310⟩,⟨Z1149,(zp true [19,22,37] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1889,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),Z1889,Z1889⟩,⟨(R Z2942 u105 105),(R (R (zp false [23,24,57] [] 0 0 (by decide)) u58 58) u88 88),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(zp true [7,19,28] [] 0 0 (by decide)),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1383,(zp true [22,31,35] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u120 Z2087 120),(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z3460,(R (zp false [27,39,57] [] 0 0 (by decide)) u58 58),Z3460,Z3460⟩⟩,⟨⟨(R u16 Z794 16),(zp true [11,14,47] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1498,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1498,Z1498⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [9,39,57] [] 0 0 (by decide)) u58 58),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [11,38] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1045,(zp true [14,22,47] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨(R Z1673 u88 88),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨bk113.2.2.2.1.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z342,(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),Z342,Z342⟩,⟨Z1185,(R (zp true [19,31,62] [] 0 0 (by decide)) u127 127),Z1185,Z1185⟩,⟨Z1962,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),Z1962,Z1962⟩,⟨(R (R Z3078 u58 58) u64 64),(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [7,22,26] [] 0 0 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1404,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1404,Z1404⟩,⟨(R (R u106 (R Z2204 u105 105) 106) u110 110),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R (R u106 (R Z2204 u105 105) 106) u110 110),(R (R u106 (R Z2204 u105 105) 106) u110 110)⟩,⟨Z3517,(zp false [29,33,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨Z906,(zp true [11,21,38] [] 0 0 (by decide)),Z906,Z906⟩,⟨(R u62 Z1523 62),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 53 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 61 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z982,(zp true [11,28,37] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1580,(R (zp false [27,63] [40] 0 0 (by decide)) u64 64),Z1580,Z1580⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u58 58),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z186,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),Z186,Z186⟩,⟨Z1098,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1098,Z1098⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2812 u56 56),(zp false [20,24,51] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [59,62] [32] 0 1 (by decide)) u124 124) u127 127),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1223 u56 56),(zp true [21,28,47] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2022,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),Z2022,Z2022⟩,⟨Z3318,(zp false [24,27,39] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,31,37] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u26 Z1428 26),(zp true [31,35,37] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3591,(R (zp false [30,54,57] [] 0 0 (by decide)) u58 58),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [7,14] [32] 0 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z999,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z999,Z999⟩,⟨Z1603,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z1603,Z1603⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [22,26] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1114,(zp true [19,21,26] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1869,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z1869,Z1869⟩,⟨(R u120 Z2883 120),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [7,14,26] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1312 26),(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2058,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2058,Z2058⟩,⟨Z3375,(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z767,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z767,Z767⟩,⟨Z1471,(zp true [35,38,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk45.2.1.1.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3672,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1025,(zp true [14,21,22] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u16 Z1631 16),(zp false [3,17,18] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2654 u56 56),(R (R (zp false [18,23,57] [] 0 0 (by decide)) u58 58) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z324,(zp true [28,47] [16] 1 0 (by decide)),Z324,Z324⟩,⟨Z1153,(zp true [19,26,28] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [23,27,33] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1389,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1389,Z1389⟩,⟨(R u120 Z2091 120),(R (R (zp false [5,51,57] [] 0 0 (by decide)) u58 58) u70 70),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z3472,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(zp true [11,19,22] [] 0 0 (by decide)),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1506,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [11,47] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1065,(zp true [14,26,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,20,53] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z346,(zp true [35,47] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1189,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1189,Z1189⟩,⟨Z1967,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z1967,Z1967⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z605,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z605,Z605⟩,⟨Z1410,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1410,Z1410⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,27,33] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3525,(zp false [29,39,53] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨(R Z930 u90 90),(zp true [11,22,26] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (zp false [18,63] [46] 0 0 (by decide)) u64 64),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 53 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 61 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z986,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z986,Z986⟩,⟨Z1584,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z1584,Z1584⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z190,(zp true [19,28] [16] 1 0 (by decide)),Z190,Z190⟩,⟨Z1102,(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),Z1102,Z1102⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2820 120),(zp false [20,27,53] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [7,11,22] [] 0 0 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1227 u56 56),(zp true [21,31,37] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2041,(R (zp false [5,24,39] [] 0 0 (by decide)) u70 70),Z2041,Z2041⟩,⟨Z3322,(zp false [24,29,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1444,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1444,Z1444⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,20,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3614,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [7,28] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1003,(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),Z1003,Z1003⟩,⟨Z1610,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z1610,Z1610⟩,⟨bk113.2.1.2.2.1,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zp true [22,31] [32] 0 1 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1130,(zp true [19,21,37] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1879,(R (zp false [3,54,63] [] 0 0 (by decide)) u64 64),Z1879,Z1879⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (zp false [20,53,57] [] 0 0 (by decide)) u58 58),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z455 u105 105),(zp true [7,14,37] [] 0 0 (by decide)),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u26 Z1319 26),(zp true [22,26,37] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2067,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),Z2067,Z2067⟩,⟨Z3382,(zp false [27,29,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R Z775 u80 80),(zp true [11,14,21] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1487,(R (zp true [37,38,62] [] 0 0 (by decide)) u127 127),Z1487,Z1487⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3683,(R (R (zp false [54,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,21] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1035,(zp true [14,21,35] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R u16 Z1639 16),(zp false [3,17,51] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2678 u124 124),(zp false [18,27,30] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z331,(zp true [31,35] [16] 1 0 (by decide)),Z331,Z331⟩,⟨Z1157,(R (zp true [19,26,62] [] 0 0 (by decide)) u127 127),Z1157,Z1157⟩,⟨bk109.1.2.1.1.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,21,28] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1393,(R (zp true [22,47,62] [] 0 0 (by decide)) u127 127),Z1393,Z1393⟩,⟨(R u120 Z2095 120),(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z3495,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1513,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1513,Z1513⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,18,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨Z172,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),Z172,Z172⟩,⟨Z1076,(zp true [14,28,31] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u62 Z2754 62),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z350,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z350,Z350⟩,⟨Z1193,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1193,Z1193⟩,⟨Z1975,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),Z1975,Z1975⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [7,26,37] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1414 26),(zp true [28,31,47] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.1.2.2.1.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z3548,(R (zp false [29,51,57] [] 0 0 (by decide)) u58 58),Z3548,Z3548⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u78 Z1548 78),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 8 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z960,(zp true [11,26,37] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1573,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),Z1573,Z1573⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z177,(zp true [14,35] [16] 1 0 (by decide)),Z177,Z177⟩,⟨Z1090,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1090,Z1090⟩,⟨(R Z1756 u42 42),(zp false [3,24,39] [] 0 0 (by decide)),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u120 Z2776 120),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1199 u88 88),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R (zp false [5,20,57] [] 0 0 (by decide)) u58 58) u70 70),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R Z3232 u64 64),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z618,(zp true [7,28,31] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1420,(zp true [28,37,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [6,54,57] [] 0 0 (by decide)) u58 58),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3564,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 62 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z992,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z992,Z992⟩,⟨Z1589,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z1589,Z1589⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [21,28] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1107,(zp true [14,38,47] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1850,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z1850,Z1850⟩,⟨(R u120 Z2869 120),(zp false [20,30,53] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z386,(zp true [7,11,37] [] 0 0 (by decide)),Z386,Z386⟩,⟨(R Z1301 u90 90),(zp true [21,35,37] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2048,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨Z3351,(zp false [24,39,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [31,38,47] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z3635,(R (zp false [39,51,57] [] 0 0 (by decide)) u58 58),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [7,37] [32] 0 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1008,(zp true [14,19,26] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1622 u127 127),(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z300,(zp true [26,28] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R (R Z1145 u70 70) u88 88),(zp true [19,22,26] [] 0 0 (by decide)),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1886,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),Z1886,Z1886⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,19,21] [] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1360,(zp true [22,28,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u120 Z2083 120),(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z3434,(zp false [27,33,51] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨(R u16 Z785 16),(zp true [11,14,35] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1494,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Z1494,Z1494⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1041 u88 88),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1658,(zp false [3,18,29] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk113.2.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z336,(zp true [31,47] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1163,(zp true [19,31,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1955,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z1955,Z1955⟩,⟨(R (R Z3074 u58 58) u64 64),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,21,47] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1400,(zp true [26,31,37] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u106 Z2201 106),(zp false [6,20,27] [] 0 0 (by decide)),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨Z3503,(zp false [29,33,39] [] 0 0 (by decide)),Z3503,Z3503⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,21,28] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1519,(zp false [17,53] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [17,20,27] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,(zb 51 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(m.conC 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z972,Z972⟩,⟨Z1577,(zp false [27,51] [46] 0 1 (by decide)),Z1577,Z1577⟩,⟨(R u113 Z2521 113),(zp false [17,27,39] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z181,(zp true [14,47] [32] 0 1 (by decide)),Z181,Z181⟩,⟨Z1095,(zp true [14,31,38] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u106 Z1774 106),(zp false [3,27,51] [] 0 0 (by decide)),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R Z2809 u56 56),(R (R (zp false [20,23,57] [] 0 0 (by decide)) u58 58) u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z359,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z359,Z359⟩,⟨Z1215,(zp true [21,26,47] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2018,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),Z2018,Z2018⟩,⟨Z3237,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1425 26),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3574,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [7,11] [32] 0 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z996,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z996,Z996⟩,⟨Z1599,(R (R (zp false [57,63] [40] 0 0 (by decide)) u58 58) u64 64),Z1599,Z1599⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [21,37] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1111,(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),Z1111,Z1111⟩,⟨Z1862,(zp false [3,39,53] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2877 120),(zp false [20,33,53] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [7,14,19] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1308 26),(zp true [21,37,47] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2053,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),Z2053,Z2053⟩,⟨Z3359,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,38,47] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1466,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1466,Z1466⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3653,(R (R (zp false [39,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,47] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1019,(zp true [14,19,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1627,(zp false [3,9,20] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨(R Z2650 u56 56),(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z320,(zp true [28,31] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1150,(zp true [19,22,47] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1890,(R (zp false [5,9,39] [] 0 0 (by decide)) u70 70),Z1890,Z1890⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z512,(zp true [7,19,31] [] 0 0 (by decide)),Z512,Z512⟩,⟨Z1385,(zp true [22,31,37] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2088,(R (R (zp false [5,39,57] [] 0 0 (by decide)) u58 58) u70 70),Z2088,Z2088⟩,⟨Z3462,(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1500,(zp false [3,27] [46] 0 1 (by decide)),Z1500,Z1500⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [11,47] [16] 0 0 (by decide)),Z159,Z159⟩,⟨Z1056,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1056,Z1056⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z343,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z343,Z343⟩,⟨Z1186,(zp true [19,35,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1963,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u70 70) u88 88),Z1963,Z1963⟩,⟨Z3105,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z579,(zp true [7,22,28] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1407,(zp true [26,35,47] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u106 (R Z2205 u105 105) 106),(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨Z3519,(R (zp false [29,33,57] [] 0 0 (by decide)) u58 58),Z3519,Z3519⟩⟩,⟨⟨Z921,(zp true [11,21,47] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R u26 Z1524 26),(zp false [18,27] [46] 0 1 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk49.1.1.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 53 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 7 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z983,(zp true [11,28,38] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1581,(R (zp false [27,63] [46] 0 0 (by decide)) u64 64),Z1581,Z1581⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z187,(zp true [19,21] [16] 1 0 (by decide)),Z187,Z187⟩,⟨Z1099,(zp true [14,35,37] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨bk43.1.1.2.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R u120 Z2816 120),(zp false [20,24,53] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z365,(zp true [7,11,14] [] 0 0 (by decide)),Z365,Z365⟩,⟨(R Z1224 u56 56),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2026,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u70 70) u88 88),Z2026,Z2026⟩,⟨Z3319,(zp false [24,27,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,31,38] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u26 Z1429 26),(zp true [31,35,38] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3593,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [7,22] [32] 0 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1000,(R (zp true [11,37,62] [] 0 0 (by decide)) u127 127),Z1000,Z1000⟩,⟨Z1604,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z1604,Z1604⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,54,57] [] 0 0 (by decide)) u58 58),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z244 u70 70),(zp true [22,26] [32] 0 1 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1115,(zp true [19,21,28] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1870,(R (zp false [3,51,57] [] 0 0 (by decide)) u58 58),Z1870,Z1870⟩,⟨(R u120 (R Z2888 u88 88) 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,14,28] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1313 26),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2060,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),Z2060,Z2060⟩,⟨Z3376,(R (R (zp false [24,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1477,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3677,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,62] [32] 0 0 (by decide)) u127 127),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1029,(zp true [14,21,26] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨(R u16 Z1633 16),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u120 Z2661 120),(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z328,(zp true [28,47] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1154,(zp true [19,26,31] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk43.2.2.2.1.1,(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,19,62] [] 0 0 (by decide)) u127 127),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1390,(R (zp true [22,31,62] [] 0 0 (by decide)) u127 127),Z1390,Z1390⟩,⟨(R u120 Z2092 120),(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z3488,(R (zp false [27,53,57] [] 0 0 (by decide)) u58 58),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(zp true [11,19,26] [] 0 0 (by decide)),(R u16 (R Z801 u14 14) 16),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1507,(R (R (zp false [5,63] [40] 0 0 (by decide)) u64 64) u70 70),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [9,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z164,Z164⟩,⟨Z1067,(zp true [14,26,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2734,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z347,(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),Z347,Z347⟩,⟨Z1190,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1190,Z1190⟩,⟨Z1969,(R (R (zp false [5,18,57] [] 0 0 (by decide)) u58 58) u70 70),Z1969,Z1969⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z606,(R (zp true [7,22,62] [] 0 0 (by decide)) u127 127),Z606,Z606⟩,⟨Z1411,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1411,Z1411⟩,⟨bk43.2.1.1.1.1,(zp false [6,27,51] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3545,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z3545,Z3545⟩⟩,⟨⟨(R Z931 u90 90),(zp true [11,22,28] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u62 Z1534 62),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 54 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 62 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z988,(zp true [11,31,35] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1585,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),Z1585,Z1585⟩,⟨bk113.1.2.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z191,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),Z191,Z191⟩,⟨Z1103,(zp true [14,37,38] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk107.1.2.1.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u120 Z2823 120),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z369,(zp true [7,11,26] [] 0 0 (by decide)),Z369,Z369⟩,⟨(R u26 Z1255 26),(zp true [21,31,38] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2043,(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),Z2043,Z2043⟩,⟨Z3324,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z703 78),(zp true [7,35,37] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1445,(zp true [31,37,38] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,20,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3619,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [7,31] [32] 0 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1004,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1004,Z1004⟩,⟨Z1612,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z1612,Z1612⟩,⟨bk113.2.1.2.1.1,(zp false [18,20,24] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z270,(zp true [22,35] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1139,(zp true [19,21,38] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨Z1880,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z1880,Z1880⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z459,(zp true [7,14,38] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R u26 Z1321 26),(zp true [22,26,38] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2072 u56 56),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z3384,(R (zp false [27,29,57] [] 0 0 (by decide)) u58 58),Z3384,Z3384⟩⟩,⟨⟨Z776,(zp true [11,14,22] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1488,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),Z1488,Z1488⟩,⟨(R u45 Z2312 45),(zp false [9,29,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,26] [16] 1 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1036 u88 88),(zp true [14,21,37] [] 0 0 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u16 Z1642 16),(zp false [3,17,53] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2681,(zp false [18,27,51] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z332,(zp true [31,35] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1158,(zp true [19,28,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1939,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),Z1939,Z1939⟩,⟨(R (R Z3047 u124 124) u127 127),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21,31] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1394,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1394,Z1394⟩,⟨Z2097,(R (R (R (zp false [5,57,63] [] 0 0 (by decide)) u58 58) u64 64) u70 70),Z2097,Z2097⟩,⟨Z3496,(zp false [29,30,33] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1514,(zp false [17,18] [46] 0 1 (by decide)),Z1514,Z1514⟩,⟨Z2435,(zp false [17,18,51] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z173,(zp true [14,21] [16] 1 0 (by decide)),Z173,Z173⟩,⟨Z1077,(zp true [14,28,35] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2757 u56 56),(R (zp false [18,54,57] [] 0 0 (by decide)) u58 58),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z351,(zp true [37,47] [16] 1 0 (by decide)),Z351,Z351⟩,⟨Z1194,(zp true [21,22,26] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1981,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),Z1981,Z1981⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R (zp false [23,39,57] [] 0 0 (by decide)) u58 58) u88 88),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [7,26,38] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1415 26),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3550,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z3550,Z3550⟩⟩,⟨⟨Z941,(R (zp true [11,22,62] [] 0 0 (by decide)) u127 127),Z941,Z941⟩,⟨(R u78 Z1553 78),(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 59 3 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z967,(zp true [11,26,38] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1574,(zp false [24,53] [46] 0 1 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z178,(zp true [14,35] [32] 0 1 (by decide)),Z178,Z178⟩,⟨Z1091,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1091,Z1091⟩,⟨(R u106 Z1768 106),(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R Z2785 u126 126),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z356,(R (zp true [38,62] [16] 1 0 (by decide)) u127 127),Z356,Z356⟩,⟨Z1204,(R (zp true [21,22,62] [] 0 0 (by decide)) u127 127),Z1204,Z1204⟩,⟨Z1996,(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),Z1996,Z1996⟩,⟨(R Z3234 u64 64),(R (R (zp false [23,53,57] [] 0 0 (by decide)) u58 58) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,28,37] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1422,(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),Z1422,Z1422⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [6,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3566,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 62 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z993,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z993,Z993⟩,⟨Z1590,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z1590,Z1590⟩,⟨bk113.1.2.2.2.1,(zp false [17,39,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [21,31] [16] 1 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1108,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1108,Z1108⟩,⟨Z1853,(zp false [3,33,39] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2871 120),(R (zp false [20,30,57] [] 0 0 (by decide)) u58 58),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [7,11,47] [] 0 0 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R Z1302 u90 90),(zp true [21,35,38] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2049,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2049,Z2049⟩,⟨Z3352,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(zp true [7,37,47] [] 0 0 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨Z3639,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1009,(zp true [14,19,28] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R Z1623 u127 127),(zp false [3,6,29] [] 0 0 (by decide)),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨Z2628,(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z308,(zp true [26,47] [16] 1 0 (by decide)),Z308,Z308⟩,⟨(R (R Z1147 u70 70) u88 88),(zp true [19,22,28] [] 0 0 (by decide)),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1887,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z1887,Z1887⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(zp true [7,19,22] [] 0 0 (by decide)),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1365,(zp true [22,28,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2084,(R (R (zp false [5,33,57] [] 0 0 (by decide)) u58 58) u70 70),Z2084,Z2084⟩,⟨Z3437,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u16 Z786 16),(zp true [11,14,37] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1496,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1496,Z1496⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u110 110),(zp false [9,39,51] [] 0 0 (by decide)),(R (R u109 (R Z2328 u105 105) 109) u110 110),(R (R u109 (R Z2328 u105 105) 109) u110 110)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,35] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1042,(zp true [14,22,28] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1664,(zp false [3,18,39] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z340,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z340,Z340⟩,⟨Z1164,(zp true [19,31,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1956,(R (R (zp false [5,17,57] [] 0 0 (by decide)) u58 58) u70 70),Z1956,Z1956⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u58 58) u88 88),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z565,(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),Z565,Z565⟩,⟨Z1401,(zp true [26,31,47] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R (R u106 (R Z2202 u105 105) 106) u110 110),(zp false [6,20,51] [] 0 0 (by decide)),(R (R u106 (R Z2202 u105 105) 106) u110 110),(R (R u106 (R Z2202 u105 105) 106) u110 110)⟩,⟨Z3505,(zp false [29,33,51] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z883,(zp true [11,21,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u26 Z1520 26),(R (zp false [17,57] [46] 0 1 (by decide)) u58 58),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [17,20,29] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,(zb 51 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z979,(zp true [11,28,31] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1578,(zp false [27,53] [46] 0 1 (by decide)),Z1578,Z1578⟩,⟨Z2522,(zp false [17,27,51] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z184,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z184,Z184⟩,⟨Z1096,(zp true [14,31,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R u106 Z1775 106),(zp false [3,27,53] [] 0 0 (by decide)),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R Z2810 u56 56),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1218,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1218,Z1218⟩,⟨Z2020,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),Z2020,Z2020⟩,⟨(R u120 Z3310 120),(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u58 58) u64 64) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1426 26),(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3575,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [7,11] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z997,(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),Z997,Z997⟩,⟨Z1600,(R (R (zp false [57,63] [46] 0 0 (by decide)) u58 58) u64 64),Z1600,Z1600⟩,⟨bk113.1.2.1.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [21,47] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1112,(R (R (zp true [14,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1112,Z1112⟩,⟨Z1864,(zp false [3,39,54] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨(R u120 Z2878 120),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [7,14,21] [] 0 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1309 26),(zp true [21,38,47] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2054,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),Z2054,Z2054⟩,⟨Z3372,(R (zp false [24,53,57] [] 0 0 (by decide)) u58 58),Z3372,Z3372⟩⟩,⟨⟨Z750,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z750,Z750⟩,⟨Z1467,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1467,Z1467⟩,⟨bk107.2.1.1.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3654,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,59] [16] 1 0 (by decide)) u124 124),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1023,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1023,Z1023⟩,⟨(R u16 Z1628 16),(zp false [3,9,39] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2651 u56 56),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z321,(zp true [28,35] [32] 0 1 (by decide)),Z321,Z321⟩,⟨Z1151,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1151,Z1151⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2999,(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,19,37] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1387,(zp true [22,31,38] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R u120 Z2089 120),(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z3464,(zp false [27,51,54] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1501,(zp false [3,39] [46] 0 1 (by decide)),Z1501,Z1501⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [11,47] [16] 1 0 (by decide)),Z160,Z160⟩,⟨Z1063,(R (zp true [14,22,62] [] 0 0 (by decide)) u127 127),Z1063,Z1063⟩,⟨(R (R Z1676 u80 80) u88 88),(zp false [3,20,27] [] 0 0 (by decide)),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,33,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z344,(zp true [35,37] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1187,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1187,Z1187⟩,⟨Z1964,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z1964,Z1964⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (R (zp false [23,30,57] [] 0 0 (by decide)) u58 58) u88 88),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [7,22,31] [] 0 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1408,(zp true [26,37,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R u106 (R Z2206 u105 105) 106) u110 110),(R (R u106 (R Z2206 u105 105) 106) u110 110)⟩,⟨Z3521,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z3521,Z3521⟩⟩,⟨⟨Z922,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z922,Z922⟩,⟨(R u62 (R u26 Z1526 26) 62),(zp false [18,51] [46] 0 1 (by decide)),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [17,20,57] [] 0 0 (by decide)) u58 58),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 53 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 61 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z984,(zp true [11,28,47] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1582,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),Z1582,Z1582⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z188,(zp true [19,21] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1100,(zp true [14,35,38] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2817 120),(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z366,(zp true [7,11,19] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R Z1225 u56 56),(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2032,(R (R (R (zp false [5,23,57] [] 0 0 (by decide)) u58 58) u70 70) u88 88),Z2032,Z2032⟩,⟨Z3320,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),Z3320,Z3320⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,31,47] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1432,(zp true [31,35,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2242,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2242,Z2242⟩,⟨Z3596,(R (R (zp false [30,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [7,26] [32] 0 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1001,(zp true [11,38,47] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1606,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),Z1606,Z1606⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z263,(zp true [22,28] [16] 1 0 (by decide)),Z263,Z263⟩,⟨Z1126,(zp true [19,21,31] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1875,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),Z1875,Z1875⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (zp false [20,51,57] [] 0 0 (by decide)) u58 58),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,14,31] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1315 26),(zp true [22,26,28] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2062,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),Z2062,Z2062⟩,⟨Z3378,(zp false [27,29,30] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1483,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1483,Z1483⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,27,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3680,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1030,(zp true [14,21,28] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1636,(zp false [3,17,27] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u120 Z2667 120),(zp false [18,24,51] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z329,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z329,Z329⟩,⟨Z1155,(zp true [19,26,47] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [23,27,53] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,21,22] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1391,(zp true [22,37,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2093,(R (R (zp false [5,53,57] [] 0 0 (by decide)) u58 58) u70 70),Z2093,Z2093⟩,⟨Z3489,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,19,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1509,(R (R (zp false [5,63] [46] 0 0 (by decide)) u64 64) u70 70),Z1509,Z1509⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z166,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z166,Z166⟩,⟨Z1070,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1070,Z1070⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R u62 Z2742 62),(R (zp false [18,51,57] [] 0 0 (by decide)) u58 58),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z348,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z348,Z348⟩,⟨Z1191,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1191,Z1191⟩,⟨Z1970,(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),Z1970,Z1970⟩,⟨bk109.2.2.1.2.1,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z607,(zp true [7,26,28] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1412,(zp true [28,31,37] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,27,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3546,(zp false [29,51,53] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨Z932,(zp true [11,22,31] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (zp false [20,63] [40] 0 0 (by decide)) u64 64),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 6 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z989,(zp true [11,31,37] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1586,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z1586,Z1586⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z192,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z192,Z192⟩,⟨Z1104,(zp true [14,37,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1833,(R (zp false [3,29,57] [] 0 0 (by decide)) u58 58),Z1833,Z1833⟩,⟨(R Z2839 u127 127),(zp false [20,29,53] [] 0 0 (by decide)),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u16 Z370 16),(zp true [7,11,28] [] 0 0 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1258 26),(zp true [21,31,47] [] 0 0 (by decide)),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2044,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨Z3325,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(zp true [7,35,38] [] 0 0 (by decide)),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1447,(zp true [31,37,47] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk43.2.1.1.2.2.2,(zp false [9,20,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3620,(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1005,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1005,Z1005⟩,⟨Z1615,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z1615,Z1615⟩,⟨bk113.2.1.1.2.1,(zp false [18,20,27] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zp true [22,38] [32] 0 1 (by decide)),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [19,21,47] [] 0 0 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1882,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),Z1882,Z1882⟩,⟨Z2893,(R (zp false [20,54,57] [] 0 0 (by decide)) u58 58),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,14,47] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1324 26),(zp true [22,26,47] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u120 Z2078 120),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z3388,(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z782 16),(zp true [11,14,26] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1489,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),Z1489,Z1489⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,28] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1037 u88 88),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1647 u64 64),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [18,27,57] [] 0 0 (by decide)) u58 58),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z333,(zp true [31,37] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1159,(zp true [19,28,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1943,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨Z3061,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3061,Z3061⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,21,35] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1395,(zp true [26,28,31] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(R (zp false [6,9,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z3498,(zp false [29,30,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,19,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1515,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1515,Z1515⟩,⟨(R Z2456 u64 64),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨Z174,(zp true [14,21] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1082,(zp true [14,28,37] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1731,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z1731,Z1731⟩,⟨(R u120 Z2763 120),(R (R (zp false [18,57,63] [] 0 0 (by decide)) u58 58) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z352,(zp true [37,47] [32] 0 1 (by decide)),Z352,Z352⟩,⟨(R Z1196 u88 88),(zp true [21,22,28] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z1991 u70 70) u110 110),(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(zp true [7,26,47] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1416 26),(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [6,30,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3551,(zp false [29,53,54] [] 0 0 (by decide)),Z3551,Z3551⟩⟩,⟨⟨Z957,(zp true [11,26,28] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u78 Z1559 78),(R (zp false [23,27] [46] 0 1 (by decide)) u88 88),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 59 4 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z969,(zp true [11,26,47] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1575,(R (zp false [24,57] [46] 0 1 (by decide)) u58 58),Z1575,Z1575⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z179,(zp true [14,37] [32] 0 1 (by decide)),Z179,Z179⟩,⟨Z1093,(zp true [14,31,35] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R u106 Z1771 106),(zp false [3,27,30] [] 0 0 (by decide)),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2787,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z357,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z357,Z357⟩,⟨Z1206,(zp true [21,26,28] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2006,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),Z2006,Z2006⟩,⟨(R Z3235 u64 64),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [7,28,38] [] 0 0 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1423,(zp true [28,38,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3569,(zp false [30,33,51] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 62 5 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z994,(zp true [11,35,37] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1591,(R (zp false [51,57] [46] 0 1 (by decide)) u58 58),Z1591,Z1591⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,39,57] [] 0 0 (by decide)) u58 58),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [21,31] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1109,(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),Z1109,Z1109⟩,⟨Z1856,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z1856,Z1856⟩,⟨(R u120 Z2872 120),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R Z1304 u90 90),(zp true [21,35,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2050,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2050,Z2050⟩,⟨Z3353,(zp false [24,51,54] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z724,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z724,Z724⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 (R u106 Z2272 106) 107),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3641,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zp true [7,38] [32] 0 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1017,(zp true [14,19,31] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨(R Z1624 u127 127),(zp false [3,6,39] [] 0 0 (by decide)),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2648,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩⟩,⟨⟨Z309,(zp true [26,47] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1148,(zp true [19,22,31] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1888,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z1888,Z1888⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u106 Z500 106),(zp true [7,19,26] [] 0 0 (by decide)),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1371,(R (zp true [22,28,62] [] 0 0 (by decide)) u127 127),Z1371,Z1371⟩,⟨(R u120 Z2085 120),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3439,(zp false [27,39,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,14,38] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1497,(zp false [3,17] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨bk45.2.2.1.1.1,(zp false [9,39,54] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,37] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1044,(zp true [14,22,31] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨(R (R Z1672 u80 80) u88 88),(zp false [3,18,51] [] 0 0 (by decide)),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨bk113.2.2.1.1.1,(R (zp false [18,29,57] [] 0 0 (by decide)) u58 58),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z341,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z341,Z341⟩,⟨Z1167,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨Z1959,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),Z1959,Z1959⟩,⟨(R Z3077 u64 64),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1403,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨(R (R u106 (R Z2203 u105 105) 106) u110 110),(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),(R (R u106 (R Z2203 u105 105) 106) u110 110),(R (R u106 (R Z2203 u105 105) 106) u110 110)⟩,⟨Z3506,(zp false [29,33,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R u26 Z894 26),(zp true [11,21,35] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1521,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1521,Z1521⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [17,20,33] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,(zb 51 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 61 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z980,(zp true [11,28,35] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1579,(R (zp false [27,57] [46] 0 1 (by decide)) u58 58),Z1579,Z1579⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,27,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z185,(R (zp true [14,62] [16] 1 0 (by decide)) u127 127),Z185,Z185⟩,⟨Z1097,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1097,Z1097⟩,⟨Z1780,(R (zp false [3,27,57] [] 0 0 (by decide)) u58 58),Z1780,Z1780⟩,⟨(R Z2811 u56 56),(zp false [20,24,39] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z363,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),Z363,Z363⟩,⟨Z1222,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1222,Z1222⟩,⟨Z2021,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u70 70) u88 88),Z2021,Z2021⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(zp false [24,27,30] [] 0 0 (by decide)),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [7,31,35] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1427 26),(R (R (zp true [28,59,62] [] 0 0 (by decide)) u124 124) u127 127),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,17,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3589,(R (zp false [30,53,57] [] 0 0 (by decide)) u58 58),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [7,14] [32] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z998,(zp true [11,37,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1601,(R (R (zp false [57,63] [46] 0 1 (by decide)) u58 58) u64 64),Z1601,Z1601⟩,⟨Z2575,(R (zp false [17,53,57] [] 0 0 (by decide)) u58 58),Z2575,Z2575⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [21,47] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1113,(zp true [19,21,22] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1866,(R (zp false [3,39,57] [] 0 0 (by decide)) u58 58),Z1866,Z1866⟩,⟨(R u120 Z2880 120),(zp false [20,39,51] [] 0 0 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,14,22] [] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 Z1310 26),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2056,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),Z2056,Z2056⟩,⟨Z3373,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z3373,Z3373⟩⟩,⟨⟨Z764,(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127),Z764,Z764⟩,⟨Z1468,(zp true [35,37,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk45.1.2.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3656,(R (zp false [51,54,57] [] 0 0 (by decide)) u58 58),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,59] [32] 0 0 (by decide)) u124 124),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1024,(R (zp true [14,19,62] [] 0 0 (by decide)) u127 127),Z1024,Z1024⟩,⟨Z1630,(R (zp false [3,9,63] [] 0 0 (by decide)) u64 64),Z1630,Z1630⟩,⟨(R Z2653 u56 56),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z323,(zp true [28,38] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1152,(R (zp true [19,22,62] [] 0 0 (by decide)) u127 127),Z1152,Z1152⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp false [5,9,57] [] 0 0 (by decide)) u58 58) u70 70),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,19,47] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1388,(zp true [22,31,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2090,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),Z2090,Z2090⟩,⟨Z3465,(R (zp false [27,51,57] [] 0 0 (by decide)) u58 58),Z3465,Z3465⟩⟩,⟨⟨(R u16 Z797 16),(zp true [11,19,21] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1503,(zp false [3,51] [46] 0 1 (by decide)),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,53,57] [] 0 0 (by decide)) u58 58),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [11,47] [32] 0 0 (by decide)),Z161,Z161⟩,⟨Z1064,(zp true [14,26,28] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R (R Z1677 u80 80) u88 88),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [18,33,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z345,(zp true [35,47] [16] 1 0 (by decide)),Z345,Z345⟩,⟨Z1188,(zp true [19,37,47] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1965,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z1965,Z1965⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z589,(zp true [7,22,47] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1409,(zp true [26,38,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3524,(zp false [29,39,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨Z925,(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),Z925,Z925⟩,⟨(R u62 Z1528 62),(R (zp false [18,63] [40] 0 0 (by decide)) u64 64),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2505 49),(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 53 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 61 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z985,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z985,Z985⟩,⟨Z1583,(zp false [29,53] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u58 58),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z189,(zp true [19,26] [16] 1 0 (by decide)),Z189,Z189⟩,⟨Z1101,(zp true [14,35,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2819 120),(zp false [20,27,51] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [7,11,21] [] 0 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1226 u56 56),(zp true [21,31,35] [] 0 0 (by decide)),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2038,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u70 70) u88 88),Z2038,Z2038⟩,⟨Z3321,(zp false [24,29,30] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1433,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1433,Z1433⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3613,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [7,28] [32] 0 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1002,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1002,Z1002⟩,⟨Z1609,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z1609,Z1609⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [17,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zp true [22,28] [32] 0 1 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1128,(zp true [19,21,35] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1876,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z1876,Z1876⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,14,35] [] 0 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1318 26),(zp true [22,26,31] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2064,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u58 58) u70 70),Z2064,Z2064⟩,⟨Z3380,(zp false [27,29,33] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R Z774 u80 80),(zp true [11,14,19] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1484,(zp true [37,38,47] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨bk45.1.2.1.2.1,(zp false [9,27,53] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3682,(R (R (zp false [53,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,21] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1031,(zp true [14,21,31] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u16 Z1637 16),(zp false [3,17,39] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u120 Z2673 120),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z330,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z330,Z330⟩,⟨Z1156,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1156,Z1156⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u58 58) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,21,26] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1392,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1392,Z1392⟩,⟨(R u120 Z2094 120),(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z3491,(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,31] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1510,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),Z1510,Z1510⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,18,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z167,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),Z167,Z167⟩,⟨Z1071,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1071,Z1071⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u62 Z2751 62),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z349,(R (zp true [35,62] [16] 1 0 (by decide)) u127 127),Z349,Z349⟩,⟨Z1192,(R (zp true [19,47,62] [] 0 0 (by decide)) u127 127),Z1192,Z1192⟩,⟨Z1972,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),Z1972,Z1972⟩,⟨(R (R Z3153 u126 126) u127 127),(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z611,(zp true [7,26,31] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1413,(zp true [28,31,38] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3547,(zp false [29,51,54] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨(R Z933 u90 90),(zp true [11,22,47] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1547,(R (zp false [20,63] [46] 0 0 (by decide)) u64 64),Z1547,Z1547⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 54 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 62 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z990,(zp true [11,31,38] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1587,(zp false [30,51] [46] 0 1 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,33,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z193,(zp true [21,26] [16] 1 0 (by decide)),Z193,Z193⟩,⟨Z1105,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1105,Z1105⟩,⟨Z1837,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z1837,Z1837⟩,⟨(R u120 Z2867 120),(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z372,(zp true [7,11,31] [] 0 0 (by decide)),Z372,Z372⟩,⟨Z1280,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1280,Z1280⟩,⟨Z2046,(R (R (zp false [5,24,57] [] 0 0 (by decide)) u58 58) u70 70),Z2046,Z2046⟩,⟨Z3328,(zp false [24,33,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(zp true [7,35,47] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1456,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z1456,Z1456⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3632,(R (R (zp false [33,57,63] [] 0 0 (by decide)) u58 58) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [7,35] [32] 0 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1006,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1006,Z1006⟩,⟨(R Z1620 u127 127),(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,20,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zp true [22,47] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1143 u88 88),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1884,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [20,57,63] [] 0 0 (by decide)) u58 58) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u106 Z489 106),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R u26 Z1330 26) u58 58),(zp true [22,28,31] [] 0 0 (by decide)),(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨Z2079,(R (R (zp false [5,30,57] [] 0 0 (by decide)) u58 58) u70 70),Z2079,Z2079⟩,⟨Z3432,(R (zp false [27,30,57] [] 0 0 (by decide)) u58 58),Z3432,Z3432⟩⟩,⟨⟨(R u16 Z783 16),(zp true [11,14,28] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1490,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u124 124) u127 127),Z1490,Z1490⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1038 u88 88),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1652,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z1652,Z1652⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z334,(zp true [31,38] [32] 0 1 (by decide)),Z334,Z334⟩,⟨Z1160,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨Z1950,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z1950,Z1950⟩,⟨Z3072,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3072,Z3072⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,21,37] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1397,(zp true [26,28,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u106 Z2196 106),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R u106 Z2196 106),(R u106 Z2196 106)⟩,⟨Z3500,(R (zp false [29,30,57] [] 0 0 (by decide)) u58 58),Z3500,Z3500⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,21,22] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1516,(zp false [17,27] [46] 0 1 (by decide)),Z1516,Z1516⟩,⟨Z2478,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2478,Z2478⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [14,28] [32] 0 1 (by decide)),Z175,Z175⟩,⟨Z1083,(zp true [14,28,38] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1754,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z1754,Z1754⟩,⟨(R u120 Z2764 120),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z353,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z353,Z353⟩,⟨(R Z1197 u88 88),(zp true [21,22,37] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R (R u62 Z3182 62) u64 64),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1417 26),(zp true [28,35,47] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2225 43),(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3557,(R (zp false [29,53,57] [] 0 0 (by decide)) u58 58),Z3557,Z3557⟩⟩,⟨⟨Z958,(zp true [11,26,31] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R (R Z1567 u90 90) u126 126),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u58 58) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 59 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
